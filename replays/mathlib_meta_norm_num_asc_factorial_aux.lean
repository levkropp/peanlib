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
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n11
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
* 23 5
s 49
+ 50 3
s 23
* 52 32
s 53
= 51 54
imp 55 9
all 56
imp 57 9
* 3 54
+ 59 49
= 39 60
imp 61 9
all 62
imp 63 9
imp 64 9
imp 58 65
imp 66 9
imp 48 67
imp 29 68
all 69
all 70
s 39
+ 72 3
v n9
s 74
* 75 5
s 76
= 73 77
imp 78 9
all 79
imp 80 9
* 3 77
+ 82 39
= 13 83
imp 84 9
all 85
imp 86 9
imp 87 9
imp 81 88
imp 89 9
imp 90 9
imp 71 91
imp 92 9
imp 93 9
imp 22 94
imp 95 9
imp 96 9
all 97
imp 98 9
imp 99 9
all 100
imp 101 9
+ 1 3
v n8
+ 74 104
= 103 105
imp 106 9
all 107
imp 108 9
v n7
+ 104 110
= 103 111
imp 109 112
+ 105 3
= 114 1
imp 115 9
all 116
imp 117 9
= 3 0
imp 118 119
imp 120 9
imp 113 121
imp 122 9
= 31 104
imp 124 9
all 125
imp 126 9
= 5 0
imp 127 128
+ 104 3
= 130 5
imp 131 9
all 132
imp 133 9
+ 25 32
= 135 39
= 24 74
imp 137 9
all 138
imp 139 9
imp 140 68
all 141
all 142
v n5
s 144
+ 145 3
s 110
* 147 5
s 148
= 146 149
imp 150 9
all 151
imp 152 9
* 3 149
+ 154 144
= 13 155
imp 156 9
all 157
imp 158 9
imp 159 9
imp 153 160
imp 161 9
imp 162 9
imp 143 163
imp 164 9
imp 165 9
imp 22 166
imp 167 9
imp 168 9
all 169
imp 170 9
imp 171 9
all 172
imp 173 9
v n16
= 24 175
imp 176 9
all 177
imp 178 9
imp 179 68
all 180
all 181
v n14
s 183
* 184 5
s 185
= 73 186
imp 187 9
all 188
imp 189 9
* 3 186
+ 191 39
= 13 192
imp 193 9
all 194
imp 195 9
imp 196 9
imp 190 197
imp 198 9
imp 199 9
imp 182 200
imp 201 9
imp 202 9
imp 22 203
imp 204 9
imp 205 9
all 206
imp 207 9
imp 208 9
all 209
imp 210 9
= 24 104
imp 212 9
all 213
imp 214 9
imp 215 68
all 216
all 217
s 32
+ 219 3
v n6
s 221
* 222 5
s 223
= 220 224
imp 225 9
all 226
imp 227 9
* 3 224
+ 229 32
= 13 230
imp 231 9
all 232
imp 233 9
imp 234 9
imp 228 235
imp 236 9
imp 237 9
imp 218 238
imp 239 9
imp 240 9
imp 22 241
imp 242 9
imp 243 9
all 244
imp 245 9
imp 246 9
all 247
imp 248 9
* 5 3
* 250 144
= 251 13
imp 252 9
imp 249 253
imp 254 9
imp 255 9
imp 211 256
imp 257 9
imp 258 9
imp 174 259
imp 260 9
imp 261 9
imp 136 262
imp 263 9
imp 264 9
all 265
imp 266 9
imp 267 9
all 268
imp 269 9
imp 270 9
all 271
imp 272 9
imp 273 9
all 274
imp 275 9
imp 134 276
imp 277 9
imp 129 278
imp 279 9
imp 280 9
imp 123 281
imp 282 9
imp 283 9
all 284
imp 285 9
= 13 250
imp 287 9
imp 286 288
imp 289 9
imp 290 9
imp 102 291
imp 292 9
imp 293 9
all 294
imp 295 9
imp 296 9
all 297
imp 298 9
= 3 13
imp 299 300
all 301
v n10
= 24 303
imp 304 9
all 305
imp 306 9
imp 307 68
all 308
all 309
s 104
* 311 5
s 312
= 73 313
imp 314 9
all 315
imp 316 9
* 3 313
+ 318 39
= 13 319
imp 320 9
all 321
imp 322 9
imp 323 9
imp 317 324
imp 325 9
imp 326 9
imp 310 327
imp 328 9
imp 329 9
imp 22 330
imp 331 9
imp 332 9
all 333
imp 334 9
imp 335 9
all 336
imp 337 9
+ 105 110
= 103 339
imp 340 9
all 341
imp 342 9
+ 111 221
= 103 344
imp 343 345
+ 339 3
= 347 1
imp 348 9
all 349
imp 350 9
imp 351 119
imp 352 9
imp 346 353
imp 354 9
= 31 110
imp 356 9
all 357
imp 358 9
imp 359 128
+ 110 3
= 361 5
imp 362 9
all 363
imp 364 9
+ 303 32
= 366 39
v n15
= 24 368
imp 369 9
all 370
imp 371 9
imp 372 68
all 373
all 374
v n13
s 376
* 377 5
s 378
= 73 379
imp 380 9
all 381
imp 382 9
* 3 379
+ 384 39
= 13 385
imp 386 9
all 387
imp 388 9
imp 389 9
imp 383 390
imp 391 9
imp 392 9
imp 375 393
imp 394 9
imp 395 9
imp 22 396
imp 397 9
imp 398 9
all 399
imp 400 9
imp 401 9
all 402
imp 403 9
imp 404 256
imp 405 9
imp 406 9
imp 174 407
imp 408 9
imp 409 9
imp 367 410
imp 411 9
imp 412 9
all 413
imp 414 9
imp 415 9
all 416
imp 417 9
imp 418 9
all 419
imp 420 9
imp 421 9
all 422
imp 423 9
imp 365 424
imp 425 9
imp 360 426
imp 427 9
imp 428 9
imp 355 429
imp 430 9
imp 431 9
all 432
imp 433 9
imp 434 288
imp 435 9
imp 436 9
imp 338 437
imp 438 9
imp 439 9
all 440
imp 441 9
imp 442 9
all 443
imp 444 9
= 3 5
imp 445 446
all 447
+ 25 303
= 24 449
imp 450 9
all 451
imp 452 9
imp 453 68
all 454
all 455
s 105
* 457 5
s 458
= 73 459
imp 460 9
all 461
imp 462 9
* 3 459
+ 464 39
= 13 465
imp 466 9
all 467
imp 468 9
imp 469 9
imp 463 470
imp 471 9
imp 472 9
imp 456 473
imp 474 9
imp 475 9
imp 22 476
imp 477 9
imp 478 9
all 479
imp 480 9
imp 481 9
all 482
imp 483 9
+ 74 111
= 103 485
imp 486 9
all 487
imp 488 9
+ 110 221
+ 104 490
= 103 491
imp 489 492
+ 485 3
= 494 1
imp 495 9
all 496
imp 497 9
imp 498 119
imp 499 9
imp 493 500
imp 501 9
= 31 111
imp 503 9
all 504
imp 505 9
imp 506 128
+ 111 3
= 508 5
imp 509 9
all 510
imp 511 9
+ 449 32
= 513 39
+ 175 368
= 24 515
imp 516 9
all 517
imp 518 9
imp 519 68
all 520
all 521
+ 183 376
s 523
* 524 5
s 525
= 73 526
imp 527 9
all 528
imp 529 9
* 3 526
+ 531 39
= 13 532
imp 533 9
all 534
imp 535 9
imp 536 9
imp 530 537
imp 538 9
imp 539 9
imp 522 540
imp 541 9
imp 542 9
imp 22 543
imp 544 9
imp 545 9
all 546
imp 547 9
imp 548 9
all 549
imp 550 9
imp 551 256
imp 552 9
imp 553 9
imp 174 554
imp 555 9
imp 556 9
imp 514 557
imp 558 9
imp 559 9
all 560
imp 561 9
imp 562 9
all 563
imp 564 9
imp 565 9
all 566
imp 567 9
imp 568 9
all 569
imp 570 9
imp 512 571
imp 572 9
imp 507 573
imp 574 9
imp 575 9
imp 502 576
imp 577 9
imp 578 9
all 579
imp 580 9
imp 581 288
imp 582 9
imp 583 9
imp 484 584
imp 585 9
imp 586 9
all 587
imp 588 9
imp 589 9
all 590
imp 591 9
* 13 5
= 3 593
imp 592 594
all 595
imp 448 596
imp 302 597
all 598
all 599
all 600
all 601
all 602"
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
= 8 0
imp 216 191
all 217
all 218
* 17 193
* 5 193
= 220 221
imp 222 37
imp 117 223
all 224
all 225
all 226
all 223
all 228
all 229
s 51
+ 231 1
* 51 5
s 233
= 232 234
imp 235 89
all 236
imp 237 89
* 1 234
+ 239 51
= 17 240
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 169 0
imp 248 89
all 249
imp 250 89
* 168 112
s 252
= 7 253
imp 254 89
all 255
imp 256 89
* 1 253
+ 258 5
= 127 259
imp 260 89
all 261
imp 262 89
imp 263 89
imp 257 264
imp 265 89
* 168 5
s 267
+ 268 1
s 168
* 270 112
s 271
= 269 272
imp 273 89
all 274
imp 275 89
* 1 272
+ 277 267
= 127 278
imp 279 89
all 280
imp 281 89
imp 282 89
imp 276 283
imp 284 89
imp 266 285
imp 251 286
all 287
all 288
imp 247 89
imp 289 290
imp 291 89
imp 292 89
imp 247 293
imp 294 89
imp 295 89
all 296
imp 297 89
imp 298 89
all 299
imp 300 89
+ 51 1
= 302 6
imp 303 89
all 304
imp 305 89
all 306
= 302 17
imp 308 89
all 309
imp 310 89
= 302 5
imp 312 89
all 313
imp 314 89
= 302 69
imp 316 89
all 317
imp 318 89
imp 315 319
imp 311 320
all 321
all 322
* 112 1
= 324 17
imp 325 89
all 326
imp 327 89
= 324 69
imp 329 89
all 330
imp 331 89
imp 328 332
all 333
all 334
all 335
imp 173 108
all 337
all 338
= 25 69
imp 340 89
all 341
imp 342 89
imp 315 343
all 344
all 345
= 8 112
imp 347 89
all 348
imp 349 89
= 59 17
imp 351 89
all 352
imp 353 89
imp 350 354
imp 315 355
all 356
imp 121 89
imp 357 358
imp 359 89
imp 360 89
imp 315 361
imp 362 89
imp 363 89
all 364
imp 365 89
all 366
all 367
s 112
= 7 369
imp 370 89
all 371
imp 372 89
* 369 1
+ 374 5
= 375 17
imp 376 89
all 377
imp 378 89
imp 379 89
imp 373 380
imp 381 89
imp 382 89
all 383
imp 384 89
all 385
all 386
* 253 1
+ 388 5
= 389 127
imp 390 89
all 391
imp 392 89
imp 393 89
imp 257 394
imp 395 89
imp 396 266
all 397
all 398
all 399
all 400
imp 266 89
all 402
imp 403 89
all 404
all 405
all 406
imp 315 197
all 408
* 5 5
* 5 410
s 411
= 58 412
imp 413 89
all 414
imp 415 89
imp 315 416
all 417
* 112 17
* 419 59
* 148 70
= 420 421
all 422
all 423
all 424
all 425
= 302 127
imp 427 89
all 428
imp 429 89
= 8 127
imp 431 89
all 432
imp 433 89
v n5
= 59 435
imp 436 89
all 437
imp 438 89
imp 434 439
imp 315 440
all 441
= 25 112
imp 443 89
all 444
imp 445 89
= 7 17
imp 447 89
all 448
imp 449 89
* 168 435
s 451
* 452 5
* 369 435
s 454
* 455 1
s 456
= 453 457
imp 458 89
all 459
imp 460 89
imp 461 89
all 462
imp 463 89
imp 450 464
imp 446 465
imp 442 466
imp 430 467
all 468
all 469
all 470
all 471
s 70
* 5 473
+ 474 1
* 17 475
s 476
s 69
* 478 473
= 477 479
all 480
all 481
all 482
= 59 112
imp 484 89
all 485
imp 486 89
imp 204 487
imp 315 488
all 489
= 7 112
imp 491 89
all 492
imp 493 89
* 6 127
s 495
* 496 1
* 369 127
s 498
* 499 17
s 500
= 497 501
imp 502 89
all 503
imp 504 89
imp 494 505
all 506
imp 507 89
all 508
imp 509 89
imp 490 510
imp 311 511
all 512
all 513
s 374
+ 419 5
* 515 516
+ 17 517
* 1 516
+ 519 17
* 520 369
+ 521 5
= 518 522
all 523
all 524
all 525
all 526
= 169 499
imp 528 89
all 529
imp 530 89
* 1 499
+ 532 17
= 435 533
imp 534 89
all 535
imp 536 89
imp 537 89
imp 531 538
imp 539 89
* 499 1
= 541 5
imp 542 89
all 543
imp 544 89
+ 435 5
= 546 533
imp 547 89
all 548
imp 549 89
imp 550 89
imp 531 551
imp 552 89
imp 545 553
imp 540 554
all 555
all 556
all 557
all 558
all 559
= 302 112
imp 561 89
all 562
imp 563 89
= 59 127
imp 565 89
all 566
imp 567 89
imp 350 568
imp 315 569
all 570
= 5 533
imp 572 89
all 573
imp 574 89
imp 575 89
imp 531 576
imp 577 89
= 169 435
imp 579 89
all 580
imp 581 89
v n6
* 168 583
s 584
= 7 585
imp 586 89
all 587
imp 588 89
v n7
* 1 585
+ 591 5
= 590 592
imp 593 89
all 594
imp 595 89
imp 596 89
imp 589 597
imp 598 89
= 112 592
imp 600 89
all 601
imp 602 89
imp 603 89
imp 589 604
imp 605 89
imp 599 606
imp 582 607
all 608
all 609
imp 610 89
imp 578 611
imp 612 89
imp 613 89
all 614
imp 615 89
imp 350 616
imp 571 617
imp 564 618
all 619
all 620
all 621
all 622
imp 266 434
all 624
all 625
all 626
all 627
imp 200 450
all 629
all 630
s 127
+ 632 1
s 435
= 633 634
imp 635 89
all 636
imp 637 89
* 632 5
+ 639 112
= 640 435
* 632 1
+ 642 17
= 643 435
imp 644 204
imp 641 645
imp 638 646
all 647
all 648
all 649
all 650
all 651
all 652
= 169 369
imp 654 89
all 655
imp 656 89
+ 374 17
= 658 127
imp 659 89
all 660
imp 661 89
imp 662 89
imp 657 663
imp 664 89
= 375 127
imp 666 89
all 667
imp 668 89
imp 669 89
imp 373 670
imp 671 89
imp 672 104
imp 665 673
all 674
all 675
all 676
all 677
imp 266 396
all 679
all 680
all 681
all 682
= 7 499
imp 684 89
all 685
imp 686 89
+ 532 5
= 435 688
imp 689 89
all 690
imp 691 89
imp 692 89
imp 687 693
imp 694 89
imp 695 104
imp 540 696
all 697
all 698
all 699
all 700
all 701
= 128 5
imp 703 89
all 704
imp 705 89
* 168 127
s 707
= 7 708
imp 709 89
all 710
imp 711 89
* 1 708
+ 713 5
= 112 714
imp 715 89
all 716
imp 717 89
imp 718 89
imp 712 719
imp 720 89
imp 599 721
imp 582 722
all 723
all 724
imp 725 89
all 726
imp 727 89
imp 706 728
imp 357 729
imp 315 730
all 731
all 732
all 733
all 734
+ 369 1
s 639
= 736 737
imp 738 89
all 739
imp 740 89
* 1 737
+ 742 112
= 17 743
imp 744 89
all 745
imp 746 89
imp 747 89
imp 741 748
imp 749 89
= 169 583
imp 751 89
all 752
imp 753 89
* 168 590
s 755
= 7 756
imp 757 89
all 758
imp 759 89
v n8
* 1 756
+ 762 5
= 761 763
imp 764 89
all 765
imp 766 89
imp 767 89
imp 760 768
imp 769 89
imp 770 266
imp 754 771
all 772
all 773
imp 774 89
imp 750 775
imp 776 89
imp 777 89
all 778
imp 779 89
imp 780 89
all 781
imp 782 89
all 783
all 784
all 785
all 786
* 168 761
s 788
= 7 789
imp 790 89
all 791
imp 792 89
v n9
* 1 789
+ 795 5
= 794 796
imp 797 89
all 798
imp 799 89
imp 800 89
imp 793 801
imp 802 89
imp 803 599
imp 582 804
all 805
all 806
= 169 112
imp 808 89
all 809
imp 810 89
= 435 714
imp 812 89
all 813
imp 814 89
imp 815 89
imp 712 816
imp 817 89
imp 818 599
imp 811 819
imp 807 820
all 821
all 822
all 823
all 824
all 825
all 826
all 827
imp 754 286
all 829
all 830
imp 750 89
imp 831 832
imp 833 89
imp 834 89
imp 247 835
imp 836 89
imp 837 89
all 838
imp 839 89
imp 840 89
all 841
imp 842 89
s 583
= 169 844
imp 845 89
all 846
imp 847 89
imp 848 286
all 849
all 850
* 632 112
s 852
+ 853 1
s 632
* 855 5
s 856
= 854 857
imp 858 89
all 859
imp 860 89
* 1 857
+ 862 852
= 17 863
imp 864 89
all 865
imp 866 89
imp 867 89
imp 861 868
imp 869 89
imp 870 89
imp 851 871
imp 872 89
imp 873 89
imp 247 874
imp 875 89
imp 876 89
all 877
imp 878 89
imp 879 89
all 880
imp 881 89
imp 843 882
all 883
all 884
imp 843 89
all 886
imp 887 89
all 888
imp 446 201
imp 117 191
imp 891 89
imp 890 892
imp 893 89
imp 894 89
all 895
imp 896 89
all 897
all 898
= 0 0
imp 186 900
+ 127 112
= 902 435
v n10
= 169 904
imp 905 89
all 906
imp 907 89
imp 908 286
all 909
all 910
+ 634 1
s 761
* 913 5
s 914
= 912 915
imp 916 89
all 917
imp 918 89
* 1 915
+ 920 435
= 17 921
imp 922 89
all 923
imp 924 89
imp 925 89
imp 919 926
imp 927 89
imp 928 89
imp 911 929
imp 930 89
imp 931 89
imp 247 932
imp 933 89
imp 934 89
all 935
imp 936 89
imp 937 89
all 938
imp 939 89
= 169 794
imp 941 89
all 942
imp 943 89
imp 944 286
all 945
all 946
s 590
* 948 5
s 949
= 633 950
imp 951 89
all 952
imp 953 89
* 1 950
+ 955 127
= 17 956
imp 957 89
all 958
imp 959 89
imp 960 89
imp 954 961
imp 962 89
imp 963 89
imp 947 964
imp 965 89
imp 966 89
imp 247 967
imp 968 89
imp 969 89
all 970
imp 971 89
imp 972 89
all 973
imp 974 89
= 169 761
imp 976 89
all 977
imp 978 89
imp 979 286
all 980
all 981
* 844 5
s 983
= 736 984
imp 985 89
all 986
imp 987 89
* 1 984
+ 989 112
= 17 990
imp 991 89
all 992
imp 993 89
imp 994 89
imp 988 995
imp 996 89
imp 997 89
imp 982 998
imp 999 89
imp 1000 89
imp 247 1001
imp 1002 89
imp 1003 89
all 1004
imp 1005 89
imp 1006 89
all 1007
imp 1008 89
* 59 0
= 1010 17
imp 1011 89
imp 1009 1012
imp 1013 89
imp 1014 89
imp 975 1015
imp 1016 89
imp 1017 89
imp 940 1018
imp 1019 89
imp 1020 89
imp 903 1021
imp 1022 89
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
all 1027
imp 1028 89
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
all 1033
imp 1034 89
imp 204 1035
imp 1036 89
imp 901 1037
imp 1038 89
imp 186 1039
all 1040
all 1041
+ 435 112
= 1043 583
v n11
= 169 1045
imp 1046 89
all 1047
imp 1048 89
imp 1049 286
all 1050
all 1051
s 794
* 1053 5
s 1054
= 912 1055
imp 1056 89
all 1057
imp 1058 89
* 1 1055
+ 1060 435
= 17 1061
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
imp 1059 1066
imp 1067 89
imp 1068 89
imp 1052 1069
imp 1070 89
imp 1071 89
imp 247 1072
imp 1073 89
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
= 633 915
imp 1081 89
all 1082
imp 1083 89
+ 920 127
= 17 1085
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
imp 1084 1090
imp 1091 89
imp 1092 89
imp 911 1093
imp 1094 89
imp 1095 89
imp 247 1096
imp 1097 89
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
all 1102
imp 1103 89
* 59 127
= 1105 17
+ 948 1
= 1107 583
imp 1108 89
all 1109
imp 1110 89
= 127 0
imp 1111 1112
+ 583 1
= 1114 590
imp 1115 89
all 1116
imp 1117 89
+ 794 112
= 1119 904
v n15
= 169 1121
imp 1122 89
all 1123
imp 1124 89
imp 1125 286
all 1126
all 1127
v n13
s 1129
* 1130 5
s 1131
= 912 1132
imp 1133 89
all 1134
imp 1135 89
* 1 1132
+ 1137 435
= 17 1138
imp 1139 89
all 1140
imp 1141 89
imp 1142 89
imp 1136 1143
imp 1144 89
imp 1145 89
imp 1128 1146
imp 1147 89
imp 1148 89
imp 247 1149
imp 1150 89
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
all 1155
imp 1156 89
v n14
= 169 1158
imp 1159 89
all 1160
imp 1161 89
imp 1162 286
all 1163
all 1164
v n12
s 1166
* 1167 5
s 1168
= 633 1169
imp 1170 89
all 1171
imp 1172 89
* 1 1169
+ 1174 127
= 17 1175
imp 1176 89
all 1177
imp 1178 89
imp 1179 89
imp 1173 1180
imp 1181 89
imp 1182 89
imp 1165 1183
imp 1184 89
imp 1185 89
imp 247 1186
imp 1187 89
imp 1188 89
all 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
* 59 761
= 1195 17
imp 1196 89
imp 1009 1197
imp 1198 89
imp 1199 89
imp 1194 1200
imp 1201 89
imp 1202 89
imp 1157 1203
imp 1204 89
imp 1205 89
imp 1120 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
imp 1214 89
all 1215
imp 1216 89
imp 1217 89
all 1218
imp 1219 89
imp 1118 1220
imp 1221 89
imp 1113 1222
imp 1223 89
imp 1106 1224
imp 1009 1225
imp 1104 1226
imp 1080 1227
imp 1044 1228
all 1229
all 1230
all 1231
all 1232
all 1233
all 1234
all 1235
= 7 0
imp 1237 89
all 1238
imp 1239 89
= 51 0
imp 1240 1241
+ 0 112
= 1243 127
= 912 950
imp 1245 89
all 1246
imp 1247 89
+ 955 435
= 17 1249
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
imp 1248 1254
imp 1255 89
imp 1256 89
imp 947 1257
imp 1258 89
imp 1259 89
imp 247 1260
imp 1261 89
imp 1262 89
all 1263
imp 1264 89
imp 1265 89
all 1266
imp 1267 89
= 633 234
imp 1269 89
all 1270
imp 1271 89
+ 239 127
= 17 1273
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
imp 1272 1278
imp 1279 89
imp 1280 89
imp 289 1281
imp 1282 89
imp 1283 89
imp 247 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
* 59 51
= 1293 17
imp 1294 89
imp 1009 1295
imp 1296 89
imp 1297 89
imp 1292 1298
imp 1299 89
imp 1300 89
imp 1268 1301
imp 1302 89
imp 1303 89
imp 1244 1304
imp 1305 89
imp 1306 89
all 1307
imp 1308 89
imp 1309 89
all 1310
imp 1311 89
imp 1312 89
all 1313
imp 1314 89
imp 1315 89
all 1316
imp 1317 89
imp 97 1318
imp 1319 89
imp 1242 1320
imp 1321 89
all 1322
imp 186 89
imp 1324 204
all 1325
all 1326
= 736 234
imp 1328 89
all 1329
imp 1330 89
+ 239 112
= 17 1332
imp 1333 89
all 1334
imp 1335 89
imp 1336 89
imp 1331 1337
imp 1338 89
imp 1339 89
imp 289 1340
imp 1341 89
imp 1342 89
imp 247 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
all 1349
imp 1350 89
= 1 51
imp 1351 1352
all 1353
= 736 857
imp 1355 89
all 1356
imp 1357 89
+ 862 112
= 17 1359
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
imp 1358 1364
imp 1365 89
imp 1366 89
imp 851 1367
imp 1368 89
imp 1369 89
imp 247 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
= 169 590
imp 1379 89
all 1380
imp 1381 89
imp 1382 286
all 1383
all 1384
* 634 5
s 1386
= 736 1387
imp 1388 89
all 1389
imp 1390 89
* 1 1387
+ 1392 112
= 17 1393
imp 1394 89
all 1395
imp 1396 89
imp 1397 89
imp 1391 1398
imp 1399 89
imp 1400 89
imp 1385 1401
imp 1402 89
imp 1403 89
imp 247 1404
imp 1405 89
imp 1406 89
all 1407
imp 1408 89
imp 1409 89
all 1410
imp 1411 89
* 168 1
= 5 1413
imp 1414 89
imp 1412 1415
imp 1416 89
imp 1417 89
all 1418
imp 1419 89
imp 1378 1420
all 1421
all 1422
= 633 1387
imp 1424 89
all 1425
imp 1426 89
+ 1392 127
= 17 1428
imp 1429 89
all 1430
imp 1431 89
imp 1432 89
imp 1427 1433
imp 1434 89
imp 1435 89
imp 1385 1436
imp 1437 89
imp 1438 89
imp 247 1439
imp 1440 89
imp 1441 89
all 1442
imp 1443 89
imp 1444 89
all 1445
imp 1446 89
imp 1412 104
imp 1447 1448
all 1449
all 1450
all 1451
imp 1009 1106
imp 1104 1453
imp 1080 1454
imp 1044 1455
imp 1224 1456
all 1457
all 1458
all 1459
all 1460
all 1461
all 1462
all 1463
+ 369 17
= 1465 127
= 912 127
imp 1467 89
all 1468
imp 1469 89
= 5 0
imp 1470 1471
= 128 435
imp 1473 89
all 1474
imp 1475 89
+ 590 112
= 1477 761
= 169 1129
imp 1479 89
all 1480
imp 1481 89
imp 1482 286
all 1483
all 1484
s 1045
* 1486 5
s 1487
= 912 1488
imp 1489 89
all 1490
imp 1491 89
* 1 1488
+ 1493 435
= 17 1494
imp 1495 89
all 1496
imp 1497 89
imp 1498 89
imp 1492 1499
imp 1500 89
imp 1501 89
imp 1485 1502
imp 1503 89
imp 1504 89
imp 247 1505
imp 1506 89
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
all 1511
imp 1512 89
= 169 1166
imp 1514 89
all 1515
imp 1516 89
imp 1517 286
all 1518
all 1519
s 904
* 1521 5
s 1522
= 633 1523
imp 1524 89
all 1525
imp 1526 89
* 1 1523
+ 1528 127
= 17 1529
imp 1530 89
all 1531
imp 1532 89
imp 1533 89
imp 1527 1534
imp 1535 89
imp 1536 89
imp 1520 1537
imp 1538 89
imp 1539 89
imp 247 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
* 59 435
= 1549 17
imp 1550 89
imp 1009 1551
imp 1552 89
imp 1553 89
imp 1548 1554
imp 1555 89
imp 1556 89
imp 1513 1557
imp 1558 89
imp 1559 89
imp 1478 1560
imp 1561 89
imp 1562 89
all 1563
imp 1564 89
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
all 1569
imp 1570 89
imp 1571 89
all 1572
imp 1573 89
imp 1476 1574
imp 1575 89
imp 1472 1576
imp 1577 89
= 912 632
imp 1579 89
all 1580
imp 1581 89
imp 1582 191
= 633 435
imp 1584 89
all 1585
imp 1586 89
+ 948 112
= 1588 761
= 169 1167
imp 1590 89
all 1591
imp 1592 89
imp 1593 286
all 1594
all 1595
s 1521
* 1597 5
s 1598
= 633 1599
imp 1600 89
all 1601
imp 1602 89
* 1 1599
+ 1604 127
= 17 1605
imp 1606 89
all 1607
imp 1608 89
imp 1609 89
imp 1603 1610
imp 1611 89
imp 1612 89
imp 1596 1613
imp 1614 89
imp 1615 89
imp 247 1616
imp 1617 89
imp 1618 89
all 1619
imp 1620 89
imp 1621 89
all 1622
imp 1623 89
imp 1106 89
imp 1009 1625
imp 1626 89
imp 1627 89
imp 1624 1628
imp 1629 89
imp 1630 89
imp 1513 1631
imp 1632 89
imp 1633 89
imp 1589 1634
imp 1635 89
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
all 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
all 1646
imp 1647 89
imp 1587 1648
imp 1649 89
imp 1583 1650
imp 1651 89
s 634
+ 1653 1
= 1654 632
imp 1655 89
all 1656
imp 1657 89
imp 1658 216
= 1588 913
= 169 1130
imp 1661 89
all 1662
imp 1663 89
imp 1664 286
all 1665
all 1666
s 1486
* 1668 5
s 1669
= 912 1670
imp 1671 89
all 1672
imp 1673 89
* 1 1670
+ 1675 435
= 17 1676
imp 1677 89
all 1678
imp 1679 89
imp 1680 89
imp 1674 1681
imp 1682 89
imp 1683 89
imp 1667 1684
imp 1685 89
imp 1686 89
imp 247 1687
imp 1688 89
imp 1689 89
all 1690
imp 1691 89
imp 1692 89
all 1693
imp 1694 89
+ 435 127
* 59 1696
= 1697 17
imp 1698 89
imp 1009 1699
imp 1700 89
imp 1701 89
imp 1624 1702
imp 1703 89
imp 1704 89
imp 1695 1705
imp 1706 89
imp 1707 89
imp 1660 1708
imp 1709 89
imp 1710 89
all 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
all 1717
imp 1718 89
imp 1719 89
all 1720
imp 1721 89
imp 638 1722
imp 1723 89
imp 1659 1724
imp 1725 89
imp 1652 1726
imp 1578 1727
imp 1466 1728
all 1729
all 1730
all 1731
all 1732
all 1733
imp 843 315
all 1735
all 1736
= 736 17
imp 1738 89
all 1739
imp 1740 89
imp 1741 191
imp 1104 1628
imp 1743 89
imp 1744 89
imp 1080 1745
imp 1746 89
imp 1747 89
imp 1044 1748
imp 1749 89
imp 1750 89
all 1751
imp 1752 89
imp 1753 89
all 1754
imp 1755 89
imp 1756 89
all 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
imp 446 1762
imp 1763 89
imp 1742 1764
imp 1765 89
imp 1766 191
imp 1741 1767
all 1768
all 1769
all 1770
= 633 112
imp 1772 89
all 1773
imp 1774 89
imp 1775 1471
= 113 127
imp 1777 89
all 1778
imp 1779 89
+ 583 112
= 1781 590
= 912 1523
imp 1783 89
all 1784
imp 1785 89
+ 1528 435
= 17 1787
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
imp 1786 1792
imp 1793 89
imp 1794 89
imp 1520 1795
imp 1796 89
imp 1797 89
imp 247 1798
imp 1799 89
imp 1800 89
all 1801
imp 1802 89
imp 1803 89
all 1804
imp 1805 89
= 633 1055
imp 1807 89
all 1808
imp 1809 89
+ 1060 127
= 17 1811
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
imp 1810 1816
imp 1817 89
imp 1818 89
imp 1052 1819
imp 1820 89
imp 1821 89
imp 247 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
imp 1830 1554
imp 1831 89
imp 1832 89
imp 1806 1833
imp 1834 89
imp 1835 89
imp 1782 1836
imp 1837 89
imp 1838 89
all 1839
imp 1840 89
imp 1841 89
all 1842
imp 1843 89
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
all 1848
imp 1849 89
imp 1780 1850
imp 1851 89
imp 1776 1852
imp 1853 89
imp 1775 191
imp 1830 1628
imp 1856 89
imp 1857 89
imp 1806 1858
imp 1859 89
imp 1860 89
imp 1782 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
imp 1780 1875
imp 1876 89
imp 1855 1877
imp 1878 89
imp 1879 104
imp 1854 1880
all 1881
all 1882
all 1883
all 1884
imp 180 1241
= 902 127
imp 975 1298
imp 1888 89
imp 1889 89
imp 1268 1890
imp 1891 89
imp 1892 89
imp 1887 1893
imp 1894 89
imp 1895 89
all 1896
imp 1897 89
imp 1898 89
all 1899
imp 1900 89
imp 1901 89
all 1902
imp 1903 89
imp 1904 89
all 1905
imp 1906 89
imp 92 1907
imp 1908 89
imp 1886 1909
imp 1910 89
all 1911
= 633 369
imp 1913 89
all 1914
imp 1915 89
imp 1916 191
= 736 127
imp 1918 89
all 1919
imp 1920 89
+ 844 112
= 1922 590
= 169 1486
imp 1924 89
all 1925
imp 1926 89
imp 1927 286
all 1928
all 1929
s 1053
* 1931 5
s 1932
= 633 1933
imp 1934 89
all 1935
imp 1936 89
* 1 1933
+ 1938 127
= 17 1939
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
imp 1937 1944
imp 1945 89
imp 1946 89
imp 1930 1947
imp 1948 89
imp 1949 89
imp 247 1950
imp 1951 89
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
imp 1958 1628
imp 1959 89
imp 1960 89
imp 1806 1961
imp 1962 89
imp 1963 89
imp 1923 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
all 1973
imp 1974 89
imp 1975 89
all 1976
imp 1977 89
imp 1921 1978
imp 1979 89
imp 1917 1980
imp 1981 89
+ 855 1
= 1983 369
imp 1984 89
all 1985
imp 1986 89
imp 1987 216
= 736 632
imp 1989 89
all 1990
imp 1991 89
= 1922 948
= 912 1599
imp 1994 89
all 1995
imp 1996 89
+ 1604 435
= 17 1998
imp 1999 89
all 2000
imp 2001 89
imp 2002 89
imp 1997 2003
imp 2004 89
imp 2005 89
imp 1596 2006
imp 2007 89
imp 2008 89
imp 247 2009
imp 2010 89
imp 2011 89
all 2012
imp 2013 89
imp 2014 89
all 2015
imp 2016 89
imp 1958 1702
imp 2018 89
imp 2019 89
imp 2017 2020
imp 2021 89
imp 2022 89
imp 1993 2023
imp 2024 89
imp 2025 89
all 2026
imp 2027 89
imp 2028 89
all 2029
imp 2030 89
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
all 2035
imp 2036 89
imp 1992 2037
imp 2038 89
imp 1988 2039
imp 2040 89
imp 1982 2041
imp 1854 2042
all 2043
all 2044
all 2045
all 2046
imp 1766 89
all 2048
imp 2049 89
all 2050
all 2051
= 302 902
imp 2053 89
all 2054
imp 2055 89
+ 112 17
= 302 2057
imp 2056 2058
+ 902 1
= 2060 51
imp 2061 89
all 2062
imp 2063 89
imp 2064 191
imp 2065 89
imp 2059 2066
imp 2067 89
imp 494 1471
= 1781 127
imp 1268 1833
imp 2071 89
imp 2072 89
imp 2070 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
imp 121 2087
imp 2088 89
imp 2069 2089
imp 2090 89
imp 2091 89
imp 2068 2092
imp 2093 89
imp 2094 89
all 2095
imp 2096 89
imp 2097 89
all 2098
imp 2099 89
all 2100
all 2101
= 633 984
imp 2103 89
all 2104
imp 2105 89
+ 989 127
= 17 2107
imp 2108 89
all 2109
imp 2110 89
imp 2111 89
imp 2106 2112
imp 2113 89
imp 2114 89
imp 982 2115
imp 2116 89
imp 2117 89
imp 247 2118
imp 2119 89
imp 2120 89
all 2121
imp 2122 89
imp 2123 89
all 2124
imp 2125 89
+ 583 435
= 302 2127
imp 2128 89
all 2129
imp 2130 89
= 302 1696
imp 2131 2132
+ 2127 1
= 2134 51
imp 2135 89
all 2136
imp 2137 89
imp 2138 191
imp 2139 89
imp 2133 2140
imp 2141 89
= 7 435
imp 2143 89
all 2144
imp 2145 89
imp 2146 1471
+ 435 1
= 2148 5
imp 2149 89
all 2150
imp 2151 89
+ 761 112
= 2153 127
= 633 1488
imp 2155 89
all 2156
imp 2157 89
+ 1493 127
= 17 2159
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
imp 2158 2164
imp 2165 89
imp 2166 89
imp 1485 2167
imp 2168 89
imp 2169 89
imp 247 2170
imp 2171 89
imp 2172 89
all 2173
imp 2174 89
imp 2175 89
all 2176
imp 2177 89
imp 2178 1554
imp 2179 89
imp 2180 89
imp 1268 2181
imp 2182 89
imp 2183 89
imp 2154 2184
imp 2185 89
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
imp 2195 89
all 2196
imp 2197 89
imp 2152 2198
imp 2199 89
imp 2147 2200
imp 2201 89
imp 2202 89
imp 2142 2203
imp 2204 89
imp 2205 89
all 2206
imp 2207 89
= 17 59
imp 2209 89
imp 2208 2210
imp 2211 89
imp 2212 89
imp 2126 2213
imp 2214 89
imp 2215 89
all 2216
imp 2217 89
imp 2218 89
all 2219
imp 2220 89
imp 2221 89
all 2222
imp 2223 89
all 2224
all 2225
imp 1111 191
imp 1194 1628
imp 2228 89
imp 2229 89
imp 1157 2230
imp 2231 89
imp 2232 89
imp 1120 2233
imp 2234 89
imp 2235 89
all 2236
imp 2237 89
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 1118 2247
imp 2248 89
imp 2227 2249
imp 2250 89
= 127 59
imp 2252 89
imp 2251 2253
imp 2254 89
imp 2255 89
imp 1104 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
imp 1470 191
imp 1548 1628
imp 2266 89
imp 2267 89
imp 1513 2268
imp 2269 89
imp 2270 89
imp 1478 2271
imp 2272 89
imp 2273 89
all 2274
imp 2275 89
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 1476 2285
imp 2286 89
imp 2265 2287
imp 2288 89
imp 2289 2209
imp 2126 2290
imp 2264 2291
all 2292
all 2293
all 2294
all 2295
all 2296
= 633 0
imp 2298 89
all 2299
imp 2300 89
imp 2301 191
= 2 127
imp 2303 89
all 2304
imp 2305 89
= 1243 590
imp 1292 1628
imp 2308 89
imp 2309 89
imp 1806 2310
imp 2311 89
imp 2312 89
imp 2307 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
all 2322
imp 2323 89
imp 2324 89
all 2325
imp 2326 89
imp 2306 2327
imp 2328 89
imp 2302 2329
imp 2330 89
imp 2331 2210
imp 2332 89
imp 2333 89
imp 1292 2334
imp 2335 89
imp 2336 89
all 2337
imp 2338 89
imp 2339 89
all 2340
imp 2341 89
imp 2342 1352
all 2343
all 2344
= 18 112
imp 1780 2346
imp 132 1471
imp 2348 89
imp 2347 2349
imp 2350 89
imp 1780 443
imp 132 191
imp 2353 89
imp 2352 2354
imp 2355 89
imp 2356 104
imp 2351 2357
all 2358
all 2359
all 2360
all 2361
imp 2132 89
all 2363
imp 2364 89
imp 2365 2053
+ 1696 1
= 2367 51
imp 2368 89
all 2369
imp 2370 89
imp 2371 191
imp 2372 89
imp 2366 2373
imp 2374 89
= 7 127
imp 2376 89
all 2377
imp 2378 89
= 17 0
imp 2379 2380
= 1477 127
* 59 583
= 2383 17
imp 2384 89
imp 1009 2385
imp 2386 89
imp 2387 89
imp 1548 2388
imp 2389 89
imp 2390 89
imp 1268 2391
imp 2392 89
imp 2393 89
imp 2382 2394
imp 2395 89
imp 2396 89
all 2397
imp 2398 89
imp 2399 89
all 2400
imp 2401 89
imp 2402 89
all 2403
imp 2404 89
imp 2405 89
all 2406
imp 2407 89
imp 706 2408
imp 2409 89
imp 2381 2410
imp 2411 89
imp 2412 89
imp 2375 2413
imp 2414 89
imp 2415 89
all 2416
imp 2417 89
imp 2068 2091
imp 2418 2419
all 2420
all 2421
all 2422
all 2423
imp 2379 1471
imp 1268 1557
imp 2426 89
imp 2427 89
imp 2382 2428
imp 2429 89
imp 2430 89
all 2431
imp 2432 89
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
all 2440
imp 2441 89
imp 706 2442
imp 2443 89
imp 2425 2444
imp 2445 89
imp 2446 89
imp 2375 2447
imp 2448 89
imp 2449 89
all 2450
imp 2451 89
imp 2452 104
imp 2418 2453
all 2454
all 2455
all 2456
all 2457
+ 761 590
= 302 2459
imp 2460 89
all 2461
imp 2462 89
+ 590 583
= 302 2464
imp 2463 2465
+ 2459 1
= 2467 51
imp 2468 89
all 2469
imp 2470 89
imp 2471 191
imp 2472 89
imp 2466 2473
imp 2474 89
= 7 590
imp 2476 89
all 2477
imp 2478 89
imp 2479 1471
+ 590 1
= 2481 5
imp 2482 89
all 2483
imp 2484 89
+ 904 112
= 2486 127
= 633 1132
imp 2488 89
all 2489
imp 2490 89
+ 1137 127
= 17 2492
imp 2493 89
all 2494
imp 2495 89
imp 2496 89
imp 2491 2497
imp 2498 89
imp 2499 89
imp 1128 2500
imp 2501 89
imp 2502 89
imp 247 2503
imp 2504 89
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
all 2509
imp 2510 89
imp 2511 1554
imp 2512 89
imp 2513 89
imp 1268 2514
imp 2515 89
imp 2516 89
imp 2487 2517
imp 2518 89
imp 2519 89
all 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
imp 2528 89
all 2529
imp 2530 89
imp 2485 2531
imp 2532 89
imp 2480 2533
imp 2534 89
imp 2535 89
imp 2475 2536
imp 2537 89
imp 2538 89
all 2539
imp 2540 89
imp 2541 2253
imp 2542 89
imp 2543 89
imp 1104 2544
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
imp 2549 89
all 2550
imp 2551 89
imp 2208 2209
imp 2126 2553
imp 2552 2554
all 2555
all 2556
all 2557
all 2558
all 2559
imp 2465 89
all 2561
imp 2562 89
imp 2563 2128
+ 2464 1
= 2565 51
imp 2566 89
all 2567
imp 2568 89
imp 2569 191
imp 2570 89
imp 2564 2571
imp 2572 89
= 7 583
imp 2574 89
all 2575
imp 2576 89
imp 2577 1471
= 1114 5
imp 2579 89
all 2580
imp 2581 89
= 1119 127
imp 1194 1554
imp 2584 89
imp 2585 89
imp 1268 2586
imp 2587 89
imp 2588 89
imp 2583 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
imp 2600 89
all 2601
imp 2602 89
imp 2582 2603
imp 2604 89
imp 2578 2605
imp 2606 89
imp 2607 89
imp 2573 2608
imp 2609 89
imp 2610 89
all 2611
imp 2612 89
= 112 59
imp 2614 89
imp 2613 2615
imp 2616 89
imp 2617 89
imp 975 2618
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
imp 2623 89
all 2624
imp 2625 89
= 736 435
imp 2627 89
all 2628
imp 2629 89
imp 2630 191
= 2148 112
imp 2632 89
all 2633
imp 2634 89
= 2153 583
imp 2178 1628
imp 2637 89
imp 2638 89
imp 1080 2639
imp 2640 89
imp 2641 89
imp 2636 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
imp 2647 89
all 2648
imp 2649 89
imp 2650 89
all 2651
imp 2652 89
imp 2653 89
all 2654
imp 2655 89
imp 2635 2656
imp 2657 89
imp 2631 2658
imp 2659 89
imp 2660 2615
imp 2661 89
imp 2662 89
imp 975 2663
imp 2664 89
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
all 2669
imp 2670 89
imp 2068 2671
imp 2626 2672
all 2673
all 2674
all 2675
all 2676
+ 435 0
= 302 2678
imp 2679 89
all 2680
imp 2681 89
+ 127 0
= 302 2683
imp 2682 2684
+ 2678 1
= 2686 51
imp 2687 89
all 2688
imp 2689 89
imp 2690 191
imp 2691 89
imp 2685 2692
imp 2693 89
imp 1240 1471
imp 1292 1554
imp 2696 89
imp 2697 89
imp 1268 2698
imp 2699 89
imp 2700 89
imp 1244 2701
imp 2702 89
imp 2703 89
all 2704
imp 2705 89
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
all 2710
imp 2711 89
imp 2712 89
all 2713
imp 2714 89
imp 97 2715
imp 2716 89
imp 2695 2717
imp 2718 89
imp 2719 89
imp 2694 2720
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
imp 2725 2210
imp 2726 89
imp 2727 89
imp 1292 2728
imp 2729 89
imp 2730 89
all 2731
imp 2732 89
imp 2733 89
all 2734
imp 2735 89
imp 2736 1352
all 2737
all 2738
imp 2613 2210
imp 2740 89
imp 2741 89
imp 975 2742
imp 2743 89
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
all 2748
imp 2749 89
imp 2750 104
imp 2626 2751
all 2752
all 2753
all 2754
all 2755
imp 1987 191
imp 2017 1961
imp 2758 89
imp 2759 89
imp 1993 2760
imp 2761 89
imp 2762 89
all 2763
imp 2764 89
imp 2765 89
all 2766
imp 2767 89
imp 2768 89
all 2769
imp 2770 89
imp 2771 89
all 2772
imp 2773 89
imp 1992 2774
imp 2775 89
imp 2757 2776
imp 2777 89
* 369 5
* 1 168
= 2779 2780
imp 2778 2781
imp 1854 2782
all 2783
all 2784
all 2785
all 2786
+ 127 51
s 2788
+ 2789 1
+ 112 51
= 2790 2791
imp 2792 89
all 2793
imp 2794 89
imp 2795 191
+ 2791 1
= 2797 2788
imp 2798 89
all 2799
imp 2800 89
+ 583 51
+ 2802 112
+ 590 51
= 2803 2804
+ 1166 51
= 169 2806
imp 2807 89
all 2808
imp 2809 89
imp 2810 286
all 2811
all 2812
+ 904 51
s 2814
* 2815 5
s 2816
= 912 2817
imp 2818 89
all 2819
imp 2820 89
* 1 2817
+ 2822 435
= 17 2823
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
imp 2821 2828
imp 2829 89
imp 2830 89
imp 2813 2831
imp 2832 89
imp 2833 89
imp 247 2834
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
imp 2839 89
all 2840
imp 2841 89
+ 1045 51
= 169 2843
imp 2844 89
all 2845
imp 2846 89
imp 2847 286
all 2848
all 2849
+ 794 51
s 2851
* 2852 5
s 2853
= 633 2854
imp 2855 89
all 2856
imp 2857 89
* 1 2854
+ 2859 127
= 17 2860
imp 2861 89
all 2862
imp 2863 89
imp 2864 89
imp 2858 2865
imp 2866 89
imp 2867 89
imp 2850 2868
imp 2869 89
imp 2870 89
imp 247 2871
imp 2872 89
imp 2873 89
all 2874
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
imp 2879 1628
imp 2880 89
imp 2881 89
imp 2842 2882
imp 2883 89
imp 2884 89
imp 2805 2885
imp 2886 89
imp 2887 89
all 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
imp 2896 89
all 2897
imp 2898 89
imp 2801 2899
imp 2900 89
imp 2796 2901
imp 2902 89
* 2791 5
+ 17 51
* 1 2905
= 2904 2906
imp 2903 2907
imp 1854 2908
all 2909
all 2910
all 2911
all 2912
= 169 2851
imp 2914 89
all 2915
imp 2916 89
imp 2917 286
all 2918
all 2919
s 2804
* 2921 5
s 2922
= 633 2923
imp 2924 89
all 2925
imp 2926 89
* 1 2923
+ 2928 127
= 17 2929
imp 2930 89
all 2931
imp 2932 89
imp 2933 89
imp 2927 2934
imp 2935 89
imp 2936 89
imp 2920 2937
imp 2938 89
imp 2939 89
imp 247 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
s 2802
+ 2949 1
+ 435 51
= 2950 2951
imp 2952 89
all 2953
imp 2954 89
imp 2955 191
+ 2951 1
= 2957 2802
imp 2958 89
all 2959
imp 2960 89
+ 761 51
+ 2962 112
= 2963 2851
+ 1158 51
= 169 2965
imp 2966 89
all 2967
imp 2968 89
imp 2969 286
all 2970
all 2971
s 2806
* 2973 5
s 2974
= 912 2975
imp 2976 89
all 2977
imp 2978 89
* 1 2975
+ 2980 435
= 17 2981
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
imp 2979 2986
imp 2987 89
imp 2988 89
imp 2972 2989
imp 2990 89
imp 2991 89
imp 247 2992
imp 2993 89
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
all 2998
imp 2999 89
+ 1129 51
= 169 3001
imp 3002 89
all 3003
imp 3004 89
imp 3005 286
all 3006
all 3007
s 2843
* 3009 5
s 3010
= 633 3011
imp 3012 89
all 3013
imp 3014 89
* 1 3011
+ 3016 127
= 17 3017
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
imp 3015 3022
imp 3023 89
imp 3024 89
imp 3008 3025
imp 3026 89
imp 3027 89
imp 247 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
all 3034
imp 3035 89
imp 3036 1628
imp 3037 89
imp 3038 89
imp 3000 3039
imp 3040 89
imp 3041 89
imp 2964 3042
imp 3043 89
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
all 3051
imp 3052 89
imp 3053 89
all 3054
imp 3055 89
imp 2961 3056
imp 3057 89
imp 2956 3058
imp 3059 89
imp 3060 2615
imp 3061 89
imp 3062 89
imp 2948 3063
imp 3064 89
imp 3065 89
all 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
+ 844 1
= 3072 435
imp 3073 89
all 3074
imp 3075 89
imp 3076 191
= 2148 583
imp 3078 89
all 3079
imp 3080 89
= 2153 794
= 912 1169
imp 3083 89
all 3084
imp 3085 89
+ 1174 435
= 17 3087
imp 3088 89
all 3089
imp 3090 89
imp 3091 89
imp 3086 3092
imp 3093 89
imp 3094 89
imp 1165 3095
imp 3096 89
imp 3097 89
imp 247 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
imp 3103 89
all 3104
imp 3105 89
imp 3106 2639
imp 3107 89
imp 3108 89
imp 3082 3109
imp 3110 89
imp 3111 89
all 3112
imp 3113 89
imp 3114 89
all 3115
imp 3116 89
imp 3117 89
all 3118
imp 3119 89
imp 3120 89
all 3121
imp 3122 89
imp 3081 3123
imp 3124 89
imp 3077 3125
imp 3126 89
imp 3127 2210
imp 3128 89
imp 3129 89
imp 975 3130
imp 3131 89
imp 3132 89
all 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
* 2791 1
= 5 3139
imp 3138 3140
imp 3071 3141
all 3142
all 3143
all 3144
all 3145
imp 201 894
all 3147
all 3148
all 3149
imp 2289 2210
imp 3151 89
imp 3152 89
imp 2126 3153
imp 3154 89
imp 3155 89
all 3156
imp 3157 89
imp 3158 89
all 3159
imp 3160 89
imp 3161 191
imp 1741 3162
all 3163
all 3164
all 3165
= 169 1053
imp 3167 89
all 3168
imp 3169 89
imp 3170 286
all 3171
all 3172
s 948
* 3174 5
s 3175
= 633 3176
imp 3177 89
all 3178
imp 3179 89
* 1 3176
+ 3181 127
= 17 3182
imp 3183 89
all 3184
imp 3185 89
imp 3186 89
imp 3180 3187
imp 3188 89
imp 3189 89
imp 3173 3190
imp 3191 89
imp 3192 89
imp 247 3193
imp 3194 89
imp 3195 89
all 3196
imp 3197 89
imp 3198 89
all 3199
imp 3200 89
+ 590 844
= 302 3202
imp 3203 89
all 3204
imp 3205 89
+ 583 634
= 302 3207
imp 3206 3208
+ 3202 1
= 3210 51
imp 3211 89
all 3212
imp 3213 89
imp 3214 191
imp 3215 89
imp 3209 3216
imp 3217 89
= 7 844
imp 3219 89
all 3220
imp 3221 89
imp 3222 1471
= 3072 5
imp 3224 89
all 3225
imp 3226 89
+ 1053 112
= 3228 127
s 1158
= 169 3230
imp 3231 89
all 3232
imp 3233 89
imp 3234 286
all 3235
all 3236
s 1167
* 3238 5
s 3239
= 633 3240
imp 3241 89
all 3242
imp 3243 89
* 1 3240
+ 3245 127
= 17 3246
imp 3247 89
all 3248
imp 3249 89
imp 3250 89
imp 3244 3251
imp 3252 89
imp 3253 89
imp 3237 3254
imp 3255 89
imp 3256 89
imp 247 3257
imp 3258 89
imp 3259 89
all 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
imp 3265 1554
imp 3266 89
imp 3267 89
imp 1268 3268
imp 3269 89
imp 3270 89
imp 3229 3271
imp 3272 89
imp 3273 89
all 3274
imp 3275 89
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
imp 3282 89
all 3283
imp 3284 89
imp 3227 3285
imp 3286 89
imp 3223 3287
imp 3288 89
imp 3289 89
imp 3218 3290
imp 3291 89
imp 3292 89
all 3293
imp 3294 89
imp 3295 2615
imp 3296 89
imp 3297 89
imp 3201 3298
imp 3299 89
imp 3300 89
all 3301
imp 3302 89
imp 3303 89
all 3304
imp 3305 89
* 2057 1
= 5 3307
imp 2750 3308
imp 3306 3309
all 3310
all 3311
all 3312
all 3313
+ 794 761
+ 3315 583
= 302 3316
imp 3317 89
all 3318
imp 3319 89
+ 2459 435
= 302 3321
imp 3320 3322
+ 3316 1
= 3324 51
imp 3325 89
all 3326
imp 3327 89
imp 3328 191
imp 3329 89
imp 3323 3330
imp 3331 89
imp 3332 2608
imp 3333 89
imp 3334 89
all 3335
imp 3336 89
imp 3337 2615
imp 3338 89
imp 3339 89
imp 975 3340
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
imp 3345 89
all 3346
imp 3347 89
+ 1045 794
= 169 3349
imp 3350 89
all 3351
imp 3352 89
imp 3353 286
all 3354
all 3355
+ 794 590
s 3357
* 3358 5
s 3359
= 633 3360
imp 3361 89
all 3362
imp 3363 89
* 1 3360
+ 3365 127
= 17 3366
imp 3367 89
all 3368
imp 3369 89
imp 3370 89
imp 3364 3371
imp 3372 89
imp 3373 89
imp 3356 3374
imp 3375 89
imp 3376 89
imp 247 3377
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
+ 761 583
+ 794 3386
= 302 3387
imp 3388 89
all 3389
imp 3390 89
+ 590 435
+ 761 3392
= 302 3393
imp 3391 3394
+ 3387 1
= 3396 51
imp 3397 89
all 3398
imp 3399 89
imp 3400 191
imp 3401 89
imp 3395 3402
imp 3403 89
= 7 3386
imp 3405 89
all 3406
imp 3407 89
imp 3408 1471
+ 3386 1
= 3410 5
imp 3411 89
all 3412
imp 3413 89
+ 3349 112
= 3415 127
v n16
+ 3417 1158
= 169 3418
imp 3419 89
all 3420
imp 3421 89
imp 3422 286
all 3423
all 3424
+ 1158 1166
s 3426
* 3427 5
s 3428
= 633 3429
imp 3430 89
all 3431
imp 3432 89
* 1 3429
+ 3434 127
= 17 3435
imp 3436 89
all 3437
imp 3438 89
imp 3439 89
imp 3433 3440
imp 3441 89
imp 3442 89
imp 3425 3443
imp 3444 89
imp 3445 89
imp 247 3446
imp 3447 89
imp 3448 89
all 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
imp 3454 1554
imp 3455 89
imp 3456 89
imp 1268 3457
imp 3458 89
imp 3459 89
imp 3416 3460
imp 3461 89
imp 3462 89
all 3463
imp 3464 89
imp 3465 89
all 3466
imp 3467 89
imp 3468 89
all 3469
imp 3470 89
imp 3471 89
all 3472
imp 3473 89
imp 3414 3474
imp 3475 89
imp 3409 3476
imp 3477 89
imp 3478 89
imp 3404 3479
imp 3480 89
imp 3481 89
all 3482
imp 3483 89
imp 3484 2210
imp 3485 89
imp 3486 89
imp 3385 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
all 3493
imp 3494 89
= 148 1
imp 3495 3496
imp 3348 3497
all 3498
all 3499
all 3500
imp 2221 3501
all 3502
all 3503
all 3504
+ 904 794
= 302 3506
imp 3507 89
all 3508
imp 3509 89
= 302 3315
imp 3510 3511
+ 3506 1
= 3513 51
imp 3514 89
all 3515
imp 3516 89
imp 3517 191
imp 3518 89
imp 3512 3519
imp 3520 89
= 7 794
imp 3522 89
all 3523
imp 3524 89
imp 3525 1471
+ 794 1
= 3527 5
imp 3528 89
all 3529
imp 3530 89
+ 1166 112
= 3532 127
v n17
= 169 3534
imp 3535 89
all 3536
imp 3537 89
imp 3538 286
all 3539
all 3540
s 1121
* 3542 5
s 3543
= 633 3544
imp 3545 89
all 3546
imp 3547 89
* 1 3544
+ 3549 127
= 17 3550
imp 3551 89
all 3552
imp 3553 89
imp 3554 89
imp 3548 3555
imp 3556 89
imp 3557 89
imp 3541 3558
imp 3559 89
imp 3560 89
imp 247 3561
imp 3562 89
imp 3563 89
all 3564
imp 3565 89
imp 3566 89
all 3567
imp 3568 89
imp 3569 1554
imp 3570 89
imp 3571 89
imp 1268 3572
imp 3573 89
imp 3574 89
imp 3533 3575
imp 3576 89
imp 3577 89
all 3578
imp 3579 89
imp 3580 89
all 3581
imp 3582 89
imp 3583 89
all 3584
imp 3585 89
imp 3586 89
all 3587
imp 3588 89
imp 3531 3589
imp 3590 89
imp 3526 3591
imp 3592 89
imp 3593 89
imp 3521 3594
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
imp 3599 2210
imp 3600 89
imp 3601 89
imp 1548 3602
imp 3603 89
imp 3604 89
all 3605
imp 3606 89
imp 3607 89
all 3608
imp 3609 89
imp 3610 89
all 3611
+ 1045 435
= 302 3613
imp 3614 89
all 3615
imp 3616 89
+ 904 127
= 302 3618
imp 3617 3619
+ 3613 1
= 3621 51
imp 3622 89
all 3623
imp 3624 89
imp 3625 191
imp 3626 89
imp 3620 3627
imp 3628 89
imp 3629 2203
imp 3630 89
imp 3631 89
all 3632
imp 3633 89
imp 3634 2210
imp 3635 89
imp 3636 89
imp 2126 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
all 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
hyp
spec 2225 435 3649
spec 3648 127 3650
= 5 419
+ 1045 904
+ 3653 794
= 302 3654
imp 3655 89
all 3656
imp 3657 89
+ 3506 761
= 302 3659
imp 3658 3660
+ 3654 1
= 3662 51
imp 3663 89
all 3664
imp 3665 89
imp 3666 191
imp 3667 89
imp 3661 3668
imp 3669 89
imp 3670 3594
imp 3671 89
imp 3672 89
all 3673
imp 3674 89
imp 3675 2210
imp 3676 89
imp 3677 89
imp 1548 3678
imp 3679 89
imp 3680 89
all 3681
imp 3682 89
imp 3683 89
all 3684
imp 3685 89
imp 3686 89
all 3687
+ 1166 1045
+ 3689 435
= 302 3690
imp 3691 89
all 3692
imp 3693 89
+ 3653 127
= 302 3695
imp 3694 3696
+ 3690 1
= 3698 51
imp 3699 89
all 3700
imp 3701 89
imp 3702 191
imp 3703 89
imp 3697 3704
imp 3705 89
imp 3706 2203
imp 3707 89
imp 3708 89
all 3709
imp 3710 89
imp 3711 2210
imp 3712 89
imp 3713 89
imp 2126 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
all 3720
imp 3721 89
imp 3722 89
all 3723
imp 3724 89
spec 2225 2127 3649
spec 3725 127 3726
* 127 112
= 17 3728
= 112 1
* 435 127
= 64 3731
= 1 17
= 302 3653
imp 3734 89
all 3735
imp 3736 89
imp 3737 3507
+ 3653 1
= 3739 51
imp 3740 89
all 3741
imp 3742 89
imp 3743 191
imp 3744 89
imp 3738 3745
imp 3746 89
= 7 904
imp 3748 89
all 3749
imp 3750 89
imp 3751 1471
+ 904 1
= 3753 5
imp 3754 89
all 3755
imp 3756 89
+ 1129 112
= 3758 127
v n18
= 169 3760
imp 3761 89
all 3762
imp 3763 89
imp 3764 286
all 3765
all 3766
s 3417
* 3768 5
s 3769
= 633 3770
imp 3771 89
all 3772
imp 3773 89
* 1 3770
+ 3775 127
= 17 3776
imp 3777 89
all 3778
imp 3779 89
imp 3780 89
imp 3774 3781
imp 3782 89
imp 3783 89
imp 3767 3784
imp 3785 89
imp 3786 89
imp 247 3787
imp 3788 89
imp 3789 89
all 3790
imp 3791 89
imp 3792 89
all 3793
imp 3794 89
imp 3795 1554
imp 3796 89
imp 3797 89
imp 1268 3798
imp 3799 89
imp 3800 89
imp 3759 3801
imp 3802 89
imp 3803 89
all 3804
imp 3805 89
imp 3806 89
all 3807
imp 3808 89
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
all 3813
imp 3814 89
imp 3757 3815
imp 3816 89
imp 3752 3817
imp 3818 89
imp 3819 89
imp 3747 3820
imp 3821 89
imp 3822 89
all 3823
imp 3824 89
imp 3825 2615
imp 3826 89
imp 3827 89
imp 2178 3828
imp 3829 89
imp 3830 89
all 3831
imp 3832 89
imp 3833 89
all 3834
imp 3835 89
= 302 3689
imp 3837 89
all 3838
imp 3839 89
imp 3840 3734
+ 3689 1
= 3842 51
imp 3843 89
all 3844
imp 3845 89
imp 3846 191
imp 3847 89
imp 3841 3848
imp 3849 89
= 7 1045
imp 3851 89
all 3852
imp 3853 89
imp 3854 1471
+ 1045 1
= 3856 5
imp 3857 89
all 3858
imp 3859 89
+ 1158 112
= 3861 127
v n19
= 169 3863
imp 3864 89
all 3865
imp 3866 89
imp 3867 286
all 3868
all 3869
s 3534
* 3871 5
s 3872
= 633 3873
imp 3874 89
all 3875
imp 3876 89
* 1 3873
+ 3878 127
= 17 3879
imp 3880 89
all 3881
imp 3882 89
imp 3883 89
imp 3877 3884
imp 3885 89
imp 3886 89
imp 3870 3887
imp 3888 89
imp 3889 89
imp 247 3890
imp 3891 89
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
imp 3898 1554
imp 3899 89
imp 3900 89
imp 1268 3901
imp 3902 89
imp 3903 89
imp 3862 3904
imp 3905 89
imp 3906 89
all 3907
imp 3908 89
imp 3909 89
all 3910
imp 3911 89
imp 3912 89
all 3913
imp 3914 89
imp 3915 89
all 3916
imp 3917 89
imp 3860 3918
imp 3919 89
imp 3855 3920
imp 3921 89
imp 3922 89
imp 3850 3923
imp 3924 89
imp 3925 89
all 3926
imp 3927 89
imp 3928 2210
imp 3929 89
imp 3930 89
imp 1194 3931
imp 3932 89
imp 3933 89
all 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
= 1 435
imp 3939 3940
spec 3941 5 3649
mp 3836 3942 3649
refl 5
law 3944
subst 3733 5 127 3943 3945
* 435 1
= 3947 3731
= 1 5
+ 3689 904
= 302 3950
imp 3951 89
all 3952
imp 3953 89
imp 3954 3655
+ 3950 1
= 3956 51
imp 3957 89
all 3958
imp 3959 89
imp 3960 191
imp 3961 89
imp 3955 3962
imp 3963 89
imp 3964 3820
imp 3965 89
imp 3966 89
all 3967
imp 3968 89
imp 3969 2210
imp 3970 89
imp 3971 89
imp 2178 3972
imp 3973 89
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
all 3978
imp 3979 89
= 1 127
imp 3980 3981
spec 3982 1 3649
mp 3686 3983 3649
refl 1
law 3985
subst 3949 1 112 3984 3986
refl 3728
law 3988
subst 3948 112 1 3987 3989
subst 3732 127 5 3946 3990
= 1 69
+ 1129 1166
= 169 3993
imp 3994 89
all 3995
imp 3996 89
imp 3997 286
all 3998
all 3999
s 3653
* 4001 5
s 4002
= 633 4003
imp 4004 89
all 4005
imp 4006 89
* 1 4003
+ 4008 127
= 17 4009
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
imp 4007 4014
imp 4015 89
imp 4016 89
imp 4000 4017
imp 4018 89
imp 4019 89
imp 247 4020
imp 4021 89
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
+ 1045 3506
= 302 4029
imp 4030 89
all 4031
imp 4032 89
+ 904 3315
= 302 4034
imp 4033 4035
+ 4029 1
= 4037 51
imp 4038 89
all 4039
imp 4040 89
imp 4041 191
imp 4042 89
imp 4036 4043
imp 4044 89
= 7 3506
imp 4046 89
all 4047
imp 4048 89
imp 4049 1471
= 3513 5
imp 4051 89
all 4052
imp 4053 89
+ 3993 112
= 4055 127
+ 3760 3534
= 169 4057
imp 4058 89
all 4059
imp 4060 89
imp 4061 286
all 4062
all 4063
+ 3417 1121
s 4065
* 4066 5
s 4067
= 633 4068
imp 4069 89
all 4070
imp 4071 89
* 1 4068
+ 4073 127
= 17 4074
imp 4075 89
all 4076
imp 4077 89
imp 4078 89
imp 4072 4079
imp 4080 89
imp 4081 89
imp 4064 4082
imp 4083 89
imp 4084 89
imp 247 4085
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
imp 4090 89
all 4091
imp 4092 89
imp 4093 1554
imp 4094 89
imp 4095 89
imp 1268 4096
imp 4097 89
imp 4098 89
imp 4056 4099
imp 4100 89
imp 4101 89
all 4102
imp 4103 89
imp 4104 89
all 4105
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
imp 4110 89
all 4111
imp 4112 89
imp 4054 4113
imp 4114 89
imp 4050 4115
imp 4116 89
imp 4117 89
imp 4045 4118
imp 4119 89
imp 4120 89
all 4121
imp 4122 89
imp 4123 2253
imp 4124 89
imp 4125 89
imp 4028 4126
imp 4127 89
imp 4128 89
all 4129
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
imp 3969 2615
imp 4135 89
imp 4136 89
imp 2178 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
imp 4142 89
all 4143
imp 4144 89
+ 1158 1129
= 169 4146
imp 4147 89
all 4148
imp 4149 89
imp 4150 286
all 4151
all 4152
s 3689
* 4154 5
s 4155
= 633 4156
imp 4157 89
all 4158
imp 4159 89
* 1 4156
+ 4161 127
= 17 4162
imp 4163 89
all 4164
imp 4165 89
imp 4166 89
imp 4160 4167
imp 4168 89
imp 4169 89
imp 4153 4170
imp 4171 89
imp 4172 89
imp 247 4173
imp 4174 89
imp 4175 89
all 4176
imp 4177 89
imp 4178 89
all 4179
imp 4180 89
+ 1166 3653
= 302 4182
imp 4183 89
all 4184
imp 4185 89
imp 4186 4030
+ 4182 1
= 4188 51
imp 4189 89
all 4190
imp 4191 89
imp 4192 191
imp 4193 89
imp 4187 4194
imp 4195 89
= 7 3653
imp 4197 89
all 4198
imp 4199 89
imp 4200 1471
= 3739 5
imp 4202 89
all 4203
imp 4204 89
+ 4146 112
= 4206 127
+ 3863 3760
= 169 4208
imp 4209 89
all 4210
imp 4211 89
imp 4212 286
all 4213
all 4214
+ 3534 3417
s 4216
* 4217 5
s 4218
= 633 4219
imp 4220 89
all 4221
imp 4222 89
* 1 4219
+ 4224 127
= 17 4225
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
imp 4223 4230
imp 4231 89
imp 4232 89
imp 4215 4233
imp 4234 89
imp 4235 89
imp 247 4236
imp 4237 89
imp 4238 89
all 4239
imp 4240 89
imp 4241 89
all 4242
imp 4243 89
imp 4244 1554
imp 4245 89
imp 4246 89
imp 1268 4247
imp 4248 89
imp 4249 89
imp 4207 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
imp 4255 89
all 4256
imp 4257 89
imp 4258 89
all 4259
imp 4260 89
imp 4261 89
all 4262
imp 4263 89
imp 4205 4264
imp 4265 89
imp 4201 4266
imp 4267 89
imp 4268 89
imp 4196 4269
imp 4270 89
imp 4271 89
all 4272
imp 4273 89
imp 4274 2210
imp 4275 89
imp 4276 89
imp 4181 4277
imp 4278 89
imp 4279 89
all 4280
imp 4281 89
imp 4282 89
all 4283
imp 4284 89
= 69 1
imp 4285 4286
imp 4145 4287
+ 3993 1045
= 302 4289
imp 4290 89
all 4291
imp 4292 89
imp 4293 3951
+ 4289 1
= 4295 51
imp 4296 89
all 4297
imp 4298 89
imp 4299 191
imp 4300 89
imp 4294 4301
imp 4302 89
imp 4303 3923
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
imp 4308 2615
imp 4309 89
imp 4310 89
imp 1194 4311
imp 4312 89
imp 4313 89
all 4314
imp 4315 89
imp 4316 89
all 4317
imp 4318 89
+ 1121 1158
= 169 4320
imp 4321 89
all 4322
imp 4323 89
imp 4324 286
all 4325
all 4326
s 3993
* 4328 5
s 4329
= 633 4330
imp 4331 89
all 4332
imp 4333 89
* 1 4330
+ 4335 127
= 17 4336
imp 4337 89
all 4338
imp 4339 89
imp 4340 89
imp 4334 4341
imp 4342 89
imp 4343 89
imp 4327 4344
imp 4345 89
imp 4346 89
imp 247 4347
imp 4348 89
imp 4349 89
all 4350
imp 4351 89
imp 4352 89
all 4353
imp 4354 89
+ 1129 3689
= 302 4356
imp 4357 89
all 4358
imp 4359 89
imp 4360 4183
+ 4356 1
= 4362 51
imp 4363 89
all 4364
imp 4365 89
imp 4366 191
imp 4367 89
imp 4361 4368
imp 4369 89
= 7 3689
imp 4371 89
all 4372
imp 4373 89
imp 4374 1471
= 3842 5
imp 4376 89
all 4377
imp 4378 89
+ 4320 112
= 4380 127
v n20
+ 4382 3863
= 169 4383
imp 4384 89
all 4385
imp 4386 89
imp 4387 286
all 4388
all 4389
s 4057
* 4391 5
s 4392
= 633 4393
imp 4394 89
all 4395
imp 4396 89
* 1 4393
+ 4398 127
= 17 4399
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
imp 4397 4404
imp 4405 89
imp 4406 89
imp 4390 4407
imp 4408 89
imp 4409 89
imp 247 4410
imp 4411 89
imp 4412 89
all 4413
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
imp 4418 1554
imp 4419 89
imp 4420 89
imp 1268 4421
imp 4422 89
imp 4423 89
imp 4381 4424
imp 4425 89
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
imp 4432 89
all 4433
imp 4434 89
imp 4435 89
all 4436
imp 4437 89
imp 4379 4438
imp 4439 89
imp 4375 4440
imp 4441 89
imp 4442 89
imp 4370 4443
imp 4444 89
imp 4445 89
all 4446
imp 4447 89
imp 4448 2210
imp 4449 89
imp 4450 89
imp 4355 4451
imp 4452 89
imp 4453 89
all 4454
imp 4455 89
imp 4456 89
all 4457
imp 4458 89
imp 4459 3496
imp 4319 4460
all 4461
+ 4146 583
= 302 4463
imp 4464 89
all 4465
imp 4466 89
+ 3993 435
= 302 4468
imp 4467 4469
+ 4463 1
= 4471 51
imp 4472 89
all 4473
imp 4474 89
imp 4475 191
imp 4476 89
imp 4470 4477
imp 4478 89
imp 4479 2608
imp 4480 89
imp 4481 89
all 4482
imp 4483 89
imp 4484 2615
imp 4485 89
imp 4486 89
imp 975 4487
imp 4488 89
imp 4489 89
all 4490
imp 4491 89
imp 4492 89
all 4493
imp 4494 89
+ 3417 794
= 169 4496
imp 4497 89
all 4498
imp 4499 89
imp 4500 286
all 4501
all 4502
+ 1158 590
s 4504
* 4505 5
s 4506
= 633 4507
imp 4508 89
all 4509
imp 4510 89
* 1 4507
+ 4512 127
= 17 4513
imp 4514 89
all 4515
imp 4516 89
imp 4517 89
imp 4511 4518
imp 4519 89
imp 4520 89
imp 4503 4521
imp 4522 89
imp 4523 89
imp 247 4524
imp 4525 89
imp 4526 89
all 4527
imp 4528 89
imp 4529 89
all 4530
imp 4531 89
+ 1129 583
+ 1158 4533
= 302 4534
imp 4535 89
all 4536
imp 4537 89
+ 1166 435
+ 1129 4539
= 302 4540
imp 4538 4541
+ 4534 1
= 4543 51
imp 4544 89
all 4545
imp 4546 89
imp 4547 191
imp 4548 89
imp 4542 4549
imp 4550 89
= 7 4533
imp 4552 89
all 4553
imp 4554 89
imp 4555 1471
+ 4533 1
= 4557 5
imp 4558 89
all 4559
imp 4560 89
+ 4496 112
= 4562 127
v n21
+ 4564 1158
= 169 4565
imp 4566 89
all 4567
imp 4568 89
imp 4569 286
all 4570
all 4571
+ 3863 1166
s 4573
* 4574 5
s 4575
= 633 4576
imp 4577 89
all 4578
imp 4579 89
* 1 4576
+ 4581 127
= 17 4582
imp 4583 89
all 4584
imp 4585 89
imp 4586 89
imp 4580 4587
imp 4588 89
imp 4589 89
imp 4572 4590
imp 4591 89
imp 4592 89
imp 247 4593
imp 4594 89
imp 4595 89
all 4596
imp 4597 89
imp 4598 89
all 4599
imp 4600 89
imp 4601 1554
imp 4602 89
imp 4603 89
imp 1268 4604
imp 4605 89
imp 4606 89
imp 4563 4607
imp 4608 89
imp 4609 89
all 4610
imp 4611 89
imp 4612 89
all 4613
imp 4614 89
imp 4615 89
all 4616
imp 4617 89
imp 4618 89
all 4619
imp 4620 89
imp 4561 4621
imp 4622 89
imp 4556 4623
imp 4624 89
imp 4625 89
imp 4551 4626
imp 4627 89
imp 4628 89
all 4629
imp 4630 89
imp 4631 2210
imp 4632 89
imp 4633 89
imp 4532 4634
imp 4635 89
imp 4636 89
all 4637
imp 4638 89
imp 4639 89
all 4640
imp 4641 89
* 127 5
= 4643 1
imp 4642 4644
imp 4495 4645
all 4646
all 4647
+ 4320 583
= 302 4649
imp 4650 89
all 4651
imp 4652 89
+ 4146 435
= 302 4654
imp 4653 4655
+ 4649 1
= 4657 51
imp 4658 89
all 4659
imp 4660 89
imp 4661 191
imp 4662 89
imp 4656 4663
imp 4664 89
imp 4665 2608
imp 4666 89
imp 4667 89
all 4668
imp 4669 89
imp 4670 2615
imp 4671 89
imp 4672 89
imp 975 4673
imp 4674 89
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
all 4679
imp 4680 89
+ 3534 794
= 169 4682
imp 4683 89
all 4684
imp 4685 89
imp 4686 286
all 4687
all 4688
+ 1121 590
s 4690
* 4691 5
s 4692
= 633 4693
imp 4694 89
all 4695
imp 4696 89
* 1 4693
+ 4698 127
= 17 4699
imp 4700 89
all 4701
imp 4702 89
imp 4703 89
imp 4697 4704
imp 4705 89
imp 4706 89
imp 4689 4707
imp 4708 89
imp 4709 89
imp 247 4710
imp 4711 89
imp 4712 89
all 4713
imp 4714 89
imp 4715 89
all 4716
imp 4717 89
+ 1158 583
+ 1121 4719
= 302 4720
imp 4721 89
all 4722
imp 4723 89
+ 1129 435
+ 1158 4725
= 302 4726
imp 4724 4727
+ 4720 1
= 4729 51
imp 4730 89
all 4731
imp 4732 89
imp 4733 191
imp 4734 89
imp 4728 4735
imp 4736 89
= 7 4719
imp 4738 89
all 4739
imp 4740 89
imp 4741 1471
+ 4719 1
= 4743 5
imp 4744 89
all 4745
imp 4746 89
+ 4682 112
= 4748 127
v n22
+ 4750 1158
= 169 4751
imp 4752 89
all 4753
imp 4754 89
imp 4755 286
all 4756
all 4757
+ 4382 1166
s 4759
* 4760 5
s 4761
= 633 4762
imp 4763 89
all 4764
imp 4765 89
* 1 4762
+ 4767 127
= 17 4768
imp 4769 89
all 4770
imp 4771 89
imp 4772 89
imp 4766 4773
imp 4774 89
imp 4775 89
imp 4758 4776
imp 4777 89
imp 4778 89
imp 247 4779
imp 4780 89
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
imp 4787 1554
imp 4788 89
imp 4789 89
imp 1268 4790
imp 4791 89
imp 4792 89
imp 4749 4793
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
all 4799
imp 4800 89
imp 4801 89
all 4802
imp 4803 89
imp 4804 89
all 4805
imp 4806 89
imp 4747 4807
imp 4808 89
imp 4742 4809
imp 4810 89
imp 4811 89
imp 4737 4812
imp 4813 89
imp 4814 89
all 4815
imp 4816 89
imp 4817 2210
imp 4818 89
imp 4819 89
imp 4718 4820
imp 4821 89
imp 4822 89
all 4823
imp 4824 89
imp 4825 89
all 4826
imp 4827 89
imp 4828 3496
imp 4681 4829
all 4830
all 4831
all 4832
imp 3939 4833
= 302 4725
imp 4835 89
all 4836
imp 4837 89
+ 1166 127
= 302 4839
imp 4838 4840
+ 4725 1
= 4842 51
imp 4843 89
all 4844
imp 4845 89
imp 4846 191
imp 4847 89
imp 4841 4848
imp 4849 89
imp 4850 2203
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 4855 2210
imp 4856 89
imp 4857 89
imp 2126 4858
imp 4859 89
imp 4860 89
all 4861
imp 4862 89
imp 4863 89
all 4864
imp 4865 89
+ 3417 761
+ 4867 583
= 302 4868
imp 4869 89
all 4870
imp 4871 89
+ 4690 435
= 302 4873
imp 4872 4874
+ 4868 1
= 4876 51
imp 4877 89
all 4878
imp 4879 89
imp 4880 191
imp 4881 89
imp 4875 4882
imp 4883 89
imp 4884 2608
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
imp 4889 2615
imp 4890 89
imp 4891 89
imp 975 4892
imp 4893 89
imp 4894 89
all 4895
imp 4896 89
imp 4897 89
all 4898
imp 4899 89
+ 3417 3386
= 302 4901
imp 4902 89
all 4903
imp 4904 89
+ 1121 3392
= 302 4906
imp 4905 4907
+ 4901 1
= 4909 51
imp 4910 89
all 4911
imp 4912 89
imp 4913 191
imp 4914 89
imp 4908 4915
imp 4916 89
imp 4917 3479
imp 4918 89
imp 4919 89
all 4920
imp 4921 89
imp 4922 2210
imp 4923 89
imp 4924 89
imp 3385 4925
imp 4926 89
imp 4927 89
all 4928
imp 4929 89
imp 4930 89
all 4931
imp 4932 89
imp 4933 3496
imp 4900 4934
all 4935
all 4936
all 4937
imp 4866 4938
all 4939
spec 3504 590 3649
spec 4940 583 4941
spec 4834 5 4942
mp 3836 4943 3649
spec 4648 435 4944
spec 4462 1 4945
spec 4288 17 4946
mp 3686 4947 3649
mp 4134 4948 3649
refl 59
law 4950
subst 3992 59 17 4949 4951
subst 3730 59 3728 3991 4952
mp 3729 3649 4953
intro 4954
gen 4955
mp 3688 3727 4956
intro 4957
dne 4958
mp 3652 3649 4959
intro 4960
gen 4961
mp 3612 3651 4962
intro 4963
dne 4964
intro 4965
gen 4966
intro 4967
intro 4968
gen 4969
gen 4970
gen 4971
gen 4972
gen 4973
intro 4974
+ 3315 844
= 302 4976
imp 4977 89
all 4978
imp 4979 89
+ 2459 634
= 302 4981
imp 4980 4982
+ 4976 1
= 4984 51
imp 4985 89
all 4986
imp 4987 89
imp 4988 191
imp 4989 89
imp 4983 4990
imp 4991 89
imp 4992 3290
imp 4993 89
imp 4994 89
all 4995
imp 4996 89
imp 4997 2615
imp 4998 89
imp 4999 89
imp 3201 5000
imp 5001 89
imp 5002 89
all 5003
imp 5004 89
imp 5005 89
all 5006
imp 5007 89
+ 1045 1053
= 169 5009
imp 5010 89
all 5011
imp 5012 89
imp 5013 286
all 5014
all 5015
+ 794 948
s 5017
* 5018 5
s 5019
= 633 5020
imp 5021 89
all 5022
imp 5023 89
* 1 5020
+ 5025 127
= 17 5026
imp 5027 89
all 5028
imp 5029 89
imp 5030 89
imp 5024 5031
imp 5032 89
imp 5033 89
imp 5016 5034
imp 5035 89
imp 5036 89
imp 247 5037
imp 5038 89
imp 5039 89
all 5040
imp 5041 89
imp 5042 89
all 5043
imp 5044 89
+ 761 844
+ 794 5046
= 302 5047
imp 5048 89
all 5049
imp 5050 89
+ 590 634
+ 761 5052
= 302 5053
imp 5051 5054
+ 5047 1
= 5056 51
imp 5057 89
all 5058
imp 5059 89
imp 5060 191
imp 5061 89
imp 5055 5062
imp 5063 89
= 7 5046
imp 5065 89
all 5066
imp 5067 89
imp 5068 1471
+ 5046 1
= 5070 5
imp 5071 89
all 5072
imp 5073 89
+ 5009 112
= 5075 127
+ 3417 3230
= 169 5077
imp 5078 89
all 5079
imp 5080 89
imp 5081 286
all 5082
all 5083
+ 1158 1167
s 5085
* 5086 5
s 5087
= 633 5088
imp 5089 89
all 5090
imp 5091 89
* 1 5088
+ 5093 127
= 17 5094
imp 5095 89
all 5096
imp 5097 89
imp 5098 89
imp 5092 5099
imp 5100 89
imp 5101 89
imp 5084 5102
imp 5103 89
imp 5104 89
imp 247 5105
imp 5106 89
imp 5107 89
all 5108
imp 5109 89
imp 5110 89
all 5111
imp 5112 89
imp 5113 1554
imp 5114 89
imp 5115 89
imp 1268 5116
imp 5117 89
imp 5118 89
imp 5076 5119
imp 5120 89
imp 5121 89
all 5122
imp 5123 89
imp 5124 89
all 5125
imp 5126 89
imp 5127 89
all 5128
imp 5129 89
imp 5130 89
all 5131
imp 5132 89
imp 5074 5133
imp 5134 89
imp 5069 5135
imp 5136 89
imp 5137 89
imp 5064 5138
imp 5139 89
imp 5140 89
all 5141
imp 5142 89
imp 5143 2210
imp 5144 89
imp 5145 89
imp 5045 5146
imp 5147 89
imp 5148 89
all 5149
imp 5150 89
imp 5151 89
all 5152
imp 5153 89
imp 5154 3496
imp 5008 5155
all 5156
all 5157
imp 3500 5158
all 5159
+ 2459 0
= 302 5161
imp 5162 89
all 5163
imp 5164 89
+ 2464 0
= 302 5166
imp 5165 5167
+ 5161 1
= 5169 51
imp 5170 89
all 5171
imp 5172 89
imp 5173 191
imp 5174 89
imp 5168 5175
imp 5176 89
imp 5177 2720
imp 5178 89
imp 5179 89
all 5180
imp 5181 89
imp 5182 2615
imp 5183 89
imp 5184 89
imp 1292 5185
imp 5186 89
imp 5187 89
all 5188
imp 5189 89
imp 5190 89
all 5191
imp 5192 89
+ 904 0
= 169 5194
imp 5195 89
all 5196
imp 5197 89
imp 5198 286
all 5199
all 5200
+ 761 0
s 5202
* 5203 5
s 5204
= 633 5205
imp 5206 89
all 5207
imp 5208 89
* 1 5205
+ 5210 127
= 17 5211
imp 5212 89
all 5213
imp 5214 89
imp 5215 89
imp 5209 5216
imp 5217 89
imp 5218 89
imp 5201 5219
imp 5220 89
imp 5221 89
imp 247 5222
imp 5223 89
imp 5224 89
all 5225
imp 5226 89
imp 5227 89
all 5228
imp 5229 89
+ 590 0
+ 761 5231
= 302 5232
imp 5233 89
all 5234
imp 5235 89
+ 583 0
+ 590 5237
= 302 5238
imp 5236 5239
+ 5232 1
= 5241 51
imp 5242 89
all 5243
imp 5244 89
imp 5245 191
imp 5246 89
imp 5240 5247
imp 5248 89
= 7 5231
imp 5250 89
all 5251
imp 5252 89
imp 5253 1471
+ 5231 1
= 5255 5
imp 5256 89
all 5257
imp 5258 89
+ 5194 112
= 5260 127
+ 1121 0
= 169 5262
imp 5263 89
all 5264
imp 5265 89
imp 5266 286
all 5267
all 5268
+ 1129 0
s 5270
* 5271 5
s 5272
= 633 5273
imp 5274 89
all 5275
imp 5276 89
* 1 5273
+ 5278 127
= 17 5279
imp 5280 89
all 5281
imp 5282 89
imp 5283 89
imp 5277 5284
imp 5285 89
imp 5286 89
imp 5269 5287
imp 5288 89
imp 5289 89
imp 247 5290
imp 5291 89
imp 5292 89
all 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
imp 5298 1554
imp 5299 89
imp 5300 89
imp 1268 5301
imp 5302 89
imp 5303 89
imp 5261 5304
imp 5305 89
imp 5306 89
all 5307
imp 5308 89
imp 5309 89
all 5310
imp 5311 89
imp 5312 89
all 5313
imp 5314 89
imp 5315 89
all 5316
imp 5317 89
imp 5259 5318
imp 5319 89
imp 5254 5320
imp 5321 89
imp 5322 89
imp 5249 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
imp 5328 2210
imp 5329 89
imp 5330 89
imp 5230 5331
imp 5332 89
imp 5333 89
all 5334
imp 5335 89
imp 5336 89
all 5337
imp 5338 89
imp 5339 4286
imp 5193 5340
all 5341
all 5342
ind 3500
= 419 1
imp 2541 2210
imp 5346 89
imp 5347 89
imp 1104 5348
imp 5349 89
imp 5350 89
all 5351
imp 5352 89
imp 5353 89
all 5354
imp 5355 89
imp 3511 89
all 5357
imp 5358 89
imp 5359 2460
+ 3315 1
= 5361 51
imp 5362 89
all 5363
imp 5364 89
imp 5365 191
imp 5366 89
imp 5360 5367
imp 5368 89
= 7 761
imp 5370 89
all 5371
imp 5372 89
imp 5373 1471
+ 761 1
= 5375 5
imp 5376 89
all 5377
imp 5378 89
+ 1045 112
= 5380 127
= 169 3417
imp 5382 89
all 5383
imp 5384 89
imp 5385 286
all 5386
all 5387
* 3230 5
s 5389
= 633 5390
imp 5391 89
all 5392
imp 5393 89
* 1 5390
+ 5395 127
= 17 5396
imp 5397 89
all 5398
imp 5399 89
imp 5400 89
imp 5394 5401
imp 5402 89
imp 5403 89
imp 5388 5404
imp 5405 89
imp 5406 89
imp 247 5407
imp 5408 89
imp 5409 89
all 5410
imp 5411 89
imp 5412 89
all 5413
imp 5414 89
imp 5415 1554
imp 5416 89
imp 5417 89
imp 1268 5418
imp 5419 89
imp 5420 89
imp 5381 5421
imp 5422 89
imp 5423 89
all 5424
imp 5425 89
imp 5426 89
all 5427
imp 5428 89
imp 5429 89
all 5430
imp 5431 89
imp 5432 89
all 5433
imp 5434 89
imp 5379 5435
imp 5436 89
imp 5374 5437
imp 5438 89
imp 5439 89
imp 5369 5440
imp 5441 89
imp 5442 89
all 5443
imp 5444 89
= 435 59
imp 5446 89
imp 5445 5447
imp 5448 89
imp 5449 89
imp 1830 5450
imp 5451 89
imp 5452 89
all 5453
imp 5454 89
imp 5455 89
all 5456
imp 5457 89
imp 5445 2210
imp 5459 89
imp 5460 89
imp 1830 5461
imp 5462 89
imp 5463 89
all 5464
imp 5465 89
imp 5466 89
all 5467
imp 5468 89
imp 5469 3730
imp 5458 5470
imp 3599 2615
imp 5472 89
imp 5473 89
imp 1548 5474
imp 5475 89
imp 5476 89
all 5477
imp 5478 89
imp 5479 89
all 5480
imp 5481 89
imp 3610 104
imp 5482 5483
all 5484
+ 1045 583
= 302 5486
imp 5487 89
all 5488
imp 5489 89
+ 904 435
= 302 5491
imp 5490 5492
+ 5486 1
= 5494 51
imp 5495 89
all 5496
imp 5497 89
imp 5498 191
imp 5499 89
imp 5493 5500
imp 5501 89
imp 5502 2608
imp 5503 89
imp 5504 89
all 5505
imp 5506 89
imp 5507 2615
imp 5508 89
imp 5509 89
imp 975 5510
imp 5511 89
imp 5512 89
all 5513
imp 5514 89
imp 5515 89
all 5516
imp 5517 89
imp 5507 2210
imp 5519 89
imp 5520 89
imp 975 5521
imp 5522 89
imp 5523 89
all 5524
imp 5525 89
imp 5526 89
all 5527
imp 5528 89
imp 5529 104
imp 5518 5530
all 5531
all 5532
spec 2755 127 3649
spec 5533 112 5534
spec 5485 17 5535
spec 5471 1 5536
mp 2552 5537 3649
+ 794 127
= 302 5539
imp 5540 89
all 5541
imp 5542 89
= 302 2153
imp 5543 5544
+ 5539 1
= 5546 51
imp 5547 89
all 5548
imp 5549 89
imp 5550 191
imp 5551 89
imp 5545 5552
imp 5553 89
imp 5554 2447
imp 5555 89
imp 5556 89
all 5557
imp 5558 89
imp 5559 2615
imp 5560 89
imp 5561 89
imp 1447 5562
imp 5563 89
imp 5564 89
all 5565
imp 5566 89
imp 5567 89
all 5568
imp 5569 89
+ 112 0
add0 112
law 5572
subst 5570 5571 112 5573 3649
mp 5356 5538 5574
= 324 112
+ 3315 0
= 302 5577
imp 5578 89
all 5579
imp 5580 89
imp 5581 5162
+ 5577 1
= 5583 51
imp 5584 89
all 5585
imp 5586 89
imp 5587 191
imp 5588 89
imp 5582 5589
imp 5590 89
imp 5591 2720
imp 5592 89
imp 5593 89
all 5594
imp 5595 89
imp 5596 2210
imp 5597 89
imp 5598 89
imp 1292 5599
imp 5600 89
imp 5601 89
all 5602
imp 5603 89
imp 5604 89
all 5605
imp 5606 89
imp 5607 1352
spec 2738 902 3649
spec 5608 5 5609
mp 5193 5610 3649
subst 3733 5 51 5611 3945
spec 53 17 3649
subst 5576 51 5 5612 5613
subst 5345 17 1 5575 5614
intro 5615
intro 5616
gen 5617
gen 5618
mp 5343 5344 5619
+ 3506 590
= 302 5621
imp 5622 89
all 5623
imp 5624 89
imp 5625 3317
+ 5621 1
= 5627 51
imp 5628 89
all 5629
imp 5630 89
imp 5631 191
imp 5632 89
imp 5626 5633
imp 5634 89
imp 5635 2536
imp 5636 89
imp 5637 89
all 5638
imp 5639 89
imp 5640 2210
imp 5641 89
imp 5642 89
imp 1104 5643
imp 5644 89
imp 5645 89
all 5646
imp 5647 89
imp 5648 89
all 5649
imp 5650 89
imp 5651 89
all 5652
+ 3653 435
= 302 5654
imp 5655 89
all 5656
imp 5657 89
+ 3506 127
= 302 5659
imp 5658 5660
+ 5654 1
= 5662 51
imp 5663 89
all 5664
imp 5665 89
imp 5666 191
imp 5667 89
imp 5661 5668
imp 5669 89
imp 5670 2203
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
imp 5675 2210
imp 5676 89
imp 5677 89
imp 2126 5678
imp 5679 89
imp 5680 89
all 5681
imp 5682 89
imp 5683 89
all 5684
imp 5685 89
imp 5686 89
all 5687
imp 5688 89
spec 2225 1696 3649
spec 5689 17 5690
= 146 5
+ 1129 1045
= 169 5693
imp 5694 89
all 5695
imp 5696 89
imp 5697 286
all 5698
all 5699
s 3349
* 5701 5
s 5702
= 633 5703
imp 5704 89
all 5705
imp 5706 89
* 1 5703
+ 5708 127
= 17 5709
imp 5710 89
all 5711
imp 5712 89
imp 5713 89
imp 5707 5714
imp 5715 89
imp 5716 89
imp 5700 5717
imp 5718 89
imp 5719 89
imp 247 5720
imp 5721 89
imp 5722 89
all 5723
imp 5724 89
imp 5725 89
all 5726
imp 5727 89
+ 904 761
+ 1045 5729
= 302 5730
imp 5731 89
all 5732
imp 5733 89
+ 904 3357
= 302 5735
imp 5734 5736
+ 5730 1
= 5738 51
imp 5739 89
all 5740
imp 5741 89
imp 5742 191
imp 5743 89
imp 5737 5744
imp 5745 89
= 7 5729
imp 5747 89
all 5748
imp 5749 89
imp 5750 1471
+ 5729 1
= 5752 5
imp 5753 89
all 5754
imp 5755 89
+ 5693 112
= 5757 127
+ 3760 3417
= 169 5759
imp 5760 89
all 5761
imp 5762 89
imp 5763 286
all 5764
all 5765
s 3418
* 5767 5
s 5768
= 633 5769
imp 5770 89
all 5771
imp 5772 89
* 1 5769
+ 5774 127
= 17 5775
imp 5776 89
all 5777
imp 5778 89
imp 5779 89
imp 5773 5780
imp 5781 89
imp 5782 89
imp 5766 5783
imp 5784 89
imp 5785 89
imp 247 5786
imp 5787 89
imp 5788 89
all 5789
imp 5790 89
imp 5791 89
all 5792
imp 5793 89
imp 5794 1554
imp 5795 89
imp 5796 89
imp 1268 5797
imp 5798 89
imp 5799 89
imp 5758 5800
imp 5801 89
imp 5802 89
all 5803
imp 5804 89
imp 5805 89
all 5806
imp 5807 89
imp 5808 89
all 5809
imp 5810 89
imp 5811 89
all 5812
imp 5813 89
imp 5756 5814
imp 5815 89
imp 5751 5816
imp 5817 89
imp 5818 89
imp 5746 5819
imp 5820 89
imp 5821 89
all 5822
imp 5823 89
imp 5824 2210
imp 5825 89
imp 5826 89
imp 5728 5827
imp 5828 89
imp 5829 89
all 5830
imp 5831 89
imp 5832 89
all 5833
imp 5834 89
imp 5835 89
all 5836
= 302 4539
imp 5838 89
all 5839
imp 5840 89
+ 1045 127
= 302 5842
imp 5841 5843
+ 4539 1
= 5845 51
imp 5846 89
all 5847
imp 5848 89
imp 5849 191
imp 5850 89
imp 5844 5851
imp 5852 89
imp 5853 2203
imp 5854 89
imp 5855 89
all 5856
imp 5857 89
imp 5858 2210
imp 5859 89
imp 5860 89
imp 2126 5861
imp 5862 89
imp 5863 89
all 5864
imp 5865 89
imp 5866 89
all 5867
imp 5868 89
imp 5869 89
all 5870
imp 5871 89
spec 2225 583 3649
spec 5872 1043 5873
* 435 112
= 5875 17
* 583 127
= 5877 1
+ 583 127
+ 590 5879
* 435 5
* 5880 5881
* 583 17
* 3393 5883
= 5884 1
* 5880 1
= 1 112
s 5693
= 169 5888
imp 5889 89
all 5890
imp 5891 89
imp 5892 286
all 5893
all 5894
s 5701
* 5896 5
s 5897
= 633 5898
imp 5899 89
all 5900
imp 5901 89
* 1 5898
+ 5903 127
= 17 5904
imp 5905 89
all 5906
imp 5907 89
imp 5908 89
imp 5902 5909
imp 5910 89
imp 5911 89
imp 5895 5912
imp 5913 89
imp 5914 89
imp 247 5915
imp 5916 89
imp 5917 89
all 5918
imp 5919 89
imp 5920 89
all 5921
imp 5922 89
s 5729
+ 1045 5924
= 302 5925
imp 5926 89
all 5927
imp 5928 89
+ 904 3358
= 302 5930
imp 5929 5931
+ 5925 1
= 5933 51
imp 5934 89
all 5935
imp 5936 89
imp 5937 191
imp 5938 89
imp 5932 5939
imp 5940 89
= 7 5924
imp 5942 89
all 5943
imp 5944 89
imp 5945 1471
+ 5924 1
= 5947 5
imp 5948 89
all 5949
imp 5950 89
+ 5888 112
= 5952 127
s 5759
= 169 5954
imp 5955 89
all 5956
imp 5957 89
imp 5958 286
all 5959
all 5960
s 5767
* 5962 5
s 5963
= 633 5964
imp 5965 89
all 5966
imp 5967 89
* 1 5964
+ 5969 127
= 17 5970
imp 5971 89
all 5972
imp 5973 89
imp 5974 89
imp 5968 5975
imp 5976 89
imp 5977 89
imp 5961 5978
imp 5979 89
imp 5980 89
imp 247 5981
imp 5982 89
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
all 5987
imp 5988 89
imp 5989 1554
imp 5990 89
imp 5991 89
imp 1268 5992
imp 5993 89
imp 5994 89
imp 5953 5995
imp 5996 89
imp 5997 89
all 5998
imp 5999 89
imp 6000 89
all 6001
imp 6002 89
imp 6003 89
all 6004
imp 6005 89
imp 6006 89
all 6007
imp 6008 89
imp 5951 6009
imp 6010 89
imp 5946 6011
imp 6012 89
imp 6013 89
imp 5941 6014
imp 6015 89
imp 6016 89
all 6017
imp 6018 89
imp 6019 2253
imp 6020 89
imp 6021 89
imp 5923 6022
imp 6023 89
imp 6024 89
all 6025
imp 6026 89
imp 6027 89
all 6028
imp 6029 89
= 169 3427
imp 6031 89
all 6032
imp 6033 89
imp 6034 286
all 6035
all 6036
+ 1166 904
s 6038
s 6039
* 6040 5
s 6041
= 633 6042
imp 6043 89
all 6044
imp 6045 89
* 1 6042
+ 6047 127
= 17 6048
imp 6049 89
all 6050
imp 6051 89
imp 6052 89
imp 6046 6053
imp 6054 89
imp 6055 89
imp 6037 6056
imp 6057 89
imp 6058 89
imp 247 6059
imp 6060 89
imp 6061 89
all 6062
imp 6063 89
imp 6064 89
all 6065
imp 6066 89
+ 1166 5701
= 302 6068
imp 6069 89
all 6070
imp 6071 89
imp 6072 5926
+ 6068 1
= 6074 51
imp 6075 89
all 6076
imp 6077 89
imp 6078 191
imp 6079 89
imp 6073 6080
imp 6081 89
= 7 5701
imp 6083 89
all 6084
imp 6085 89
imp 6086 1471
+ 5701 1
= 6088 5
imp 6089 89
all 6090
imp 6091 89
+ 3427 112
= 6093 127
+ 3863 3534
s 6095
= 169 6096
imp 6097 89
all 6098
imp 6099 89
imp 6100 286
all 6101
all 6102
+ 3534 1121
s 6104
s 6105
* 6106 5
s 6107
= 633 6108
imp 6109 89
all 6110
imp 6111 89
* 1 6108
+ 6113 127
= 17 6114
imp 6115 89
all 6116
imp 6117 89
imp 6118 89
imp 6112 6119
imp 6120 89
imp 6121 89
imp 6103 6122
imp 6123 89
imp 6124 89
imp 247 6125
imp 6126 89
imp 6127 89
all 6128
imp 6129 89
imp 6130 89
all 6131
imp 6132 89
imp 6133 1554
imp 6134 89
imp 6135 89
imp 1268 6136
imp 6137 89
imp 6138 89
imp 6094 6139
imp 6140 89
imp 6141 89
all 6142
imp 6143 89
imp 6144 89
all 6145
imp 6146 89
imp 6147 89
all 6148
imp 6149 89
imp 6150 89
all 6151
imp 6152 89
imp 6092 6153
imp 6154 89
imp 6087 6155
imp 6156 89
imp 6157 89
imp 6082 6158
imp 6159 89
imp 6160 89
all 6161
imp 6162 89
imp 6163 5447
imp 6164 89
imp 6165 89
imp 6067 6166
imp 6167 89
imp 6168 89
all 6169
imp 6170 89
imp 6171 89
all 6172
imp 6173 89
= 169 3426
imp 6175 89
all 6176
imp 6177 89
imp 6178 286
all 6179
all 6180
* 6039 5
s 6182
= 633 6183
imp 6184 89
all 6185
imp 6186 89
* 1 6183
+ 6188 127
= 17 6189
imp 6190 89
all 6191
imp 6192 89
imp 6193 89
imp 6187 6194
imp 6195 89
imp 6196 89
imp 6181 6197
imp 6198 89
imp 6199 89
imp 247 6200
imp 6201 89
imp 6202 89
all 6203
imp 6204 89
imp 6205 89
all 6206
imp 6207 89
+ 1166 3349
= 302 6209
imp 6210 89
all 6211
imp 6212 89
imp 6213 5731
+ 6209 1
= 6215 51
imp 6216 89
all 6217
imp 6218 89
imp 6219 191
imp 6220 89
imp 6214 6221
imp 6222 89
= 7 3349
imp 6224 89
all 6225
imp 6226 89
imp 6227 1471
+ 3349 1
= 6229 5
imp 6230 89
all 6231
imp 6232 89
+ 3426 112
= 6234 127
= 169 6095
imp 6236 89
all 6237
imp 6238 89
imp 6239 286
all 6240
all 6241
* 6105 5
s 6243
= 633 6244
imp 6245 89
all 6246
imp 6247 89
* 1 6244
+ 6249 127
= 17 6250
imp 6251 89
all 6252
imp 6253 89
imp 6254 89
imp 6248 6255
imp 6256 89
imp 6257 89
imp 6242 6258
imp 6259 89
imp 6260 89
imp 247 6261
imp 6262 89
imp 6263 89
all 6264
imp 6265 89
imp 6266 89
all 6267
imp 6268 89
imp 6269 1554
imp 6270 89
imp 6271 89
imp 1268 6272
imp 6273 89
imp 6274 89
imp 6235 6275
imp 6276 89
imp 6277 89
all 6278
imp 6279 89
imp 6280 89
all 6281
imp 6282 89
imp 6283 89
all 6284
imp 6285 89
imp 6286 89
all 6287
imp 6288 89
imp 6233 6289
imp 6290 89
imp 6228 6291
imp 6292 89
imp 6293 89
imp 6223 6294
imp 6295 89
imp 6296 89
all 6297
imp 6298 89
imp 6299 2210
imp 6300 89
imp 6301 89
imp 6208 6302
imp 6303 89
imp 6304 89
all 6305
imp 6306 89
imp 6307 89
all 6308
imp 6309 89
* 3393 1
= 112 6311
imp 6310 6312
imp 6174 6313
+ 1121 1129
s 6315
= 169 6316
imp 6317 89
all 6318
imp 6319 89
imp 6320 286
all 6321
all 6322
s 5888
* 6324 5
s 6325
= 633 6326
imp 6327 89
all 6328
imp 6329 89
* 1 6326
+ 6331 127
= 17 6332
imp 6333 89
all 6334
imp 6335 89
imp 6336 89
imp 6330 6337
imp 6338 89
imp 6339 89
imp 6323 6340
imp 6341 89
imp 6342 89
imp 247 6343
imp 6344 89
imp 6345 89
all 6346
imp 6347 89
imp 6348 89
all 6349
imp 6350 89
+ 1129 6039
= 302 6352
imp 6353 89
all 6354
imp 6355 89
imp 6356 6069
+ 6352 1
= 6358 51
imp 6359 89
all 6360
imp 6361 89
imp 6362 191
imp 6363 89
imp 6357 6364
imp 6365 89
= 7 6039
imp 6367 89
all 6368
imp 6369 89
imp 6370 1471
+ 6039 1
= 6372 5
imp 6373 89
all 6374
imp 6375 89
+ 6316 112
= 6377 127
+ 4382 3760
s 6379
= 169 6380
imp 6381 89
all 6382
imp 6383 89
imp 6384 286
all 6385
all 6386
s 5954
* 6388 5
s 6389
= 633 6390
imp 6391 89
all 6392
imp 6393 89
* 1 6390
+ 6395 127
= 17 6396
imp 6397 89
all 6398
imp 6399 89
imp 6400 89
imp 6394 6401
imp 6402 89
imp 6403 89
imp 6387 6404
imp 6405 89
imp 6406 89
imp 247 6407
imp 6408 89
imp 6409 89
all 6410
imp 6411 89
imp 6412 89
all 6413
imp 6414 89
imp 6415 1554
imp 6416 89
imp 6417 89
imp 1268 6418
imp 6419 89
imp 6420 89
imp 6378 6421
imp 6422 89
imp 6423 89
all 6424
imp 6425 89
imp 6426 89
all 6427
imp 6428 89
imp 6429 89
all 6430
imp 6431 89
imp 6432 89
all 6433
imp 6434 89
imp 6376 6435
imp 6436 89
imp 6371 6437
imp 6438 89
imp 6439 89
imp 6366 6440
imp 6441 89
imp 6442 89
all 6443
imp 6444 89
imp 6445 2615
imp 6446 89
imp 6447 89
imp 6351 6448
imp 6449 89
imp 6450 89
all 6451
imp 6452 89
imp 6453 89
all 6454
imp 6455 89
= 169 6315
imp 6457 89
all 6458
imp 6459 89
imp 6460 286
all 6461
all 6462
* 5888 5
s 6464
= 633 6465
imp 6466 89
all 6467
imp 6468 89
* 1 6465
+ 6470 127
= 17 6471
imp 6472 89
all 6473
imp 6474 89
imp 6475 89
imp 6469 6476
imp 6477 89
imp 6478 89
imp 6463 6479
imp 6480 89
imp 6481 89
imp 247 6482
imp 6483 89
imp 6484 89
all 6485
imp 6486 89
imp 6487 89
all 6488
imp 6489 89
+ 1129 6038
= 302 6491
imp 6492 89
all 6493
imp 6494 89
imp 6495 6210
+ 6491 1
= 6497 51
imp 6498 89
all 6499
imp 6500 89
imp 6501 191
imp 6502 89
imp 6496 6503
imp 6504 89
= 7 6038
imp 6506 89
all 6507
imp 6508 89
imp 6509 1471
+ 6038 1
= 6511 5
imp 6512 89
all 6513
imp 6514 89
+ 6315 112
= 6516 127
= 169 6379
imp 6518 89
all 6519
imp 6520 89
imp 6521 286
all 6522
all 6523
* 5954 5
s 6525
= 633 6526
imp 6527 89
all 6528
imp 6529 89
* 1 6526
+ 6531 127
= 17 6532
imp 6533 89
all 6534
imp 6535 89
imp 6536 89
imp 6530 6537
imp 6538 89
imp 6539 89
imp 6524 6540
imp 6541 89
imp 6542 89
imp 247 6543
imp 6544 89
imp 6545 89
all 6546
imp 6547 89
imp 6548 89
all 6549
imp 6550 89
imp 6551 1554
imp 6552 89
imp 6553 89
imp 1268 6554
imp 6555 89
imp 6556 89
imp 6517 6557
imp 6558 89
imp 6559 89
all 6560
imp 6561 89
imp 6562 89
all 6563
imp 6564 89
imp 6565 89
all 6566
imp 6567 89
imp 6568 89
all 6569
imp 6570 89
imp 6515 6571
imp 6572 89
imp 6510 6573
imp 6574 89
imp 6575 89
imp 6505 6576
imp 6577 89
imp 6578 89
all 6579
imp 6580 89
imp 6581 2210
imp 6582 89
imp 6583 89
imp 6490 6584
imp 6585 89
imp 6586 89
all 6587
imp 6588 89
imp 6589 89
all 6590
imp 6591 89
* 3387 1
= 5 6593
imp 6592 6594
imp 6456 6595
all 6596
+ 1158 844
= 302 6598
imp 6599 89
all 6600
imp 6601 89
+ 1129 634
= 302 6603
imp 6602 6604
+ 6598 1
= 6606 51
imp 6607 89
all 6608
imp 6609 89
imp 6610 191
imp 6611 89
imp 6605 6612
imp 6613 89
imp 6614 3290
imp 6615 89
imp 6616 89
all 6617
imp 6618 89
imp 6619 2615
imp 6620 89
imp 6621 89
imp 3201 6622
imp 6623 89
imp 6624 89
all 6625
imp 6626 89
imp 6627 89
all 6628
imp 6629 89
= 302 4719
imp 6631 89
all 6632
imp 6633 89
imp 6634 4835
= 4743 51
imp 6636 89
all 6637
imp 6638 89
imp 6639 191
imp 6640 89
imp 6635 6641
imp 6642 89
imp 6643 2608
imp 6644 89
imp 6645 89
all 6646
imp 6647 89
imp 6648 2210
imp 6649 89
imp 6650 89
imp 975 6651
imp 6652 89
imp 6653 89
all 6654
imp 6655 89
imp 6656 89
all 6657
imp 6658 89
+ 904 17
* 6660 1
= 5 6661
imp 6659 6662
imp 6630 6663
all 6664
all 6665
spec 3313 590 3649
spec 6666 5879 6667
spec 6597 17 6668
spec 6314 1 6669
imp 4840 89
all 6671
imp 6672 89
= 302 5380
imp 6673 6674
+ 4839 1
= 6676 51
imp 6677 89
all 6678
imp 6679 89
imp 6680 191
imp 6681 89
imp 6675 6682
imp 6683 89
imp 6684 2447
imp 6685 89
imp 6686 89
all 6687
imp 6688 89
imp 6689 5447
imp 6690 89
imp 6691 89
imp 1447 6692
imp 6693 89
imp 6694 89
all 6695
imp 6696 89
imp 6697 89
all 6698
imp 6699 89
+ 583 632
s 5879
= 5052 1
+ 127 583
+ 51 6704
s 3392
= 1 6706
= 6706 1
+ 6704 51
+ 435 590
+ 6710 51
= 6711 1
+ 51 583
+ 127 6713
+ 435 302
+ 51 2148
= 6715 6716
+ 583 8
+ 5 1114
= 6718 6719
all 6720
spec 34 127 3649
spec 6721 51 6722
spec 6717 583 6723
+ 127 2802
+ 435 2804
= 6726 2148
+ 1 590
= 2481 6728
spec 15 583 3649
spec 6729 51 6730
refl 6725
law 6732
subst 6727 2802 6713 6731 6733
+ 6710 1
+ 435 2481
= 6735 6736
+ 583 5
+ 6738 1
= 6739 6718
all 6740
spec 23 127 3649
spec 6741 583 6742
spec 6737 51 6743
subst 6712 6725 6714 6734 6744
subst 6712 6714 6705 6724 6745
s 6704
= 1 6711
+ 6704 0
s 6749
+ 6710 0
s 6751
= 6752 193
add0 6704
law 6754
refl 6750
law 6756
subst 6753 6749 6704 6755 6757
addS 6704 0
law 6759
subst 6712 6750 6747 6758 6760
refl 6709
law 6762
subst 6748 6709 6747 6761 6763
= 6706 193
spec 6729 127 6730
refl 6702
law 6767
subst 6765 5879 6704 6766 6768
subst 6708 6747 6709 6764 6769
subst 6708 6709 6705 6746 6770
subst 6707 6702 6705 6771 6768
+ 51 127
+ 583 6773
+ 51 435
+ 590 6775
= 6776 1
+ 51 5879
+ 51 3392
= 6779 302
refl 6778
law 6781
subst 6780 5879 6704 6766 6782
+ 590 302
+ 51 2481
= 6784 6785
+ 761 8
+ 5 5375
= 6787 6788
all 6789
spec 34 583 3649
spec 6790 51 6791
spec 6786 127 6792
subst 6777 6778 6705 6783 6793
= 5052 2481
= 634 1
+ 1 435
= 2148 6797
spec 15 127 3649
spec 6798 51 6799
= 1 2951
= 2951 1
s 2683
s 2678
= 6804 193
add0 127
law 6806
refl 6803
law 6808
subst 6805 2683 127 6807 6809
addS 127 0
law 6811
subst 6802 6803 632 6810 6812
refl 2788
law 6814
subst 6801 2788 632 6813 6815
subst 6796 2788 6773 6800 6816
refl 6701
law 6818
subst 6795 632 6773 6817 6819
subst 6703 6774 6705 6794 6820
subst 6703 6705 6702 6772 6821
subst 6700 6701 6702 6822 3649
mp 6030 6670 6823
mp 5835 6824 3649
refl 17
law 6826
subst 5887 17 5886 6825 6827
* 3393 5
= 6311 6829
= 1 5883
+ 3653 761
= 302 6832
imp 6833 89
all 6834
imp 6835 89
imp 6836 5622
+ 6832 1
= 6838 51
imp 6839 89
all 6840
imp 6841 89
imp 6842 191
imp 6843 89
imp 6837 6844
imp 6845 89
imp 6846 5440
imp 6847 89
imp 6848 89
all 6849
imp 6850 89
imp 6851 2615
imp 6852 89
imp 6853 89
imp 1830 6854
imp 6855 89
imp 6856 89
all 6857
imp 6858 89
imp 6859 89
all 6860
imp 6861 89
+ 3689 794
= 302 6863
imp 6864 89
all 6865
imp 6866 89
imp 6867 6833
+ 6863 1
= 6869 51
imp 6870 89
all 6871
imp 6872 89
imp 6873 191
imp 6874 89
imp 6868 6875
imp 6876 89
imp 6877 3594
imp 6878 89
imp 6879 89
all 6880
imp 6881 89
imp 6882 2253
imp 6883 89
imp 6884 89
imp 1548 6885
imp 6886 89
imp 6887 89
all 6888
imp 6889 89
imp 6890 89
all 6891
imp 6892 89
= 5883 1
imp 6310 6894
imp 6893 6895
+ 3993 904
= 302 6897
imp 6898 89
all 6899
imp 6900 89
imp 6901 6864
+ 6897 1
= 6903 51
imp 6904 89
all 6905
imp 6906 89
imp 6907 191
imp 6908 89
imp 6902 6909
imp 6910 89
imp 6911 3820
imp 6912 89
imp 6913 89
all 6914
imp 6915 89
imp 6916 2615
imp 6917 89
imp 6918 89
imp 2178 6919
imp 6920 89
imp 6921 89
all 6922
imp 6923 89
imp 6924 89
all 6925
imp 6926 89
* 590 5
= 6928 1
imp 6592 6929
imp 6927 6930
all 6931
spec 6932 5 3649
spec 6896 1 6933
mp 6862 6934 3649
mp 5835 6935 3649
refl 5881
law 6937
subst 6831 5881 1 6936 6938
refl 5886
law 6940
subst 6830 1 5881 6939 6941
subst 5885 5886 17 6828 6942
* 583 1
= 6944 5884
+ 2464 127
* 6946 5
+ 3653 913
= 302 6948
imp 6949 89
all 6950
imp 6951 89
+ 3506 948
= 302 6953
imp 6952 6954
+ 6948 1
= 6956 51
imp 6957 89
all 6958
imp 6959 89
imp 6960 191
imp 6961 89
imp 6955 6962
imp 6963 89
= 7 913
imp 6965 89
all 6966
imp 6967 89
imp 6968 1471
+ 913 1
= 6970 5
imp 6971 89
all 6972
imp 6973 89
+ 1486 112
= 6975 127
= 169 3768
imp 6977 89
all 6978
imp 6979 89
imp 6980 286
all 6981
all 6982
s 3230
* 6984 5
s 6985
= 633 6986
imp 6987 89
all 6988
imp 6989 89
* 1 6986
+ 6991 127
= 17 6992
imp 6993 89
all 6994
imp 6995 89
imp 6996 89
imp 6990 6997
imp 6998 89
imp 6999 89
imp 6983 7000
imp 7001 89
imp 7002 89
imp 247 7003
imp 7004 89
imp 7005 89
all 7006
imp 7007 89
imp 7008 89
all 7009
imp 7010 89
imp 7011 1554
imp 7012 89
imp 7013 89
imp 1268 7014
imp 7015 89
imp 7016 89
imp 6976 7017
imp 7018 89
imp 7019 89
all 7020
imp 7021 89
imp 7022 89
all 7023
imp 7024 89
imp 7025 89
all 7026
imp 7027 89
imp 7028 89
all 7029
imp 7030 89
imp 6974 7031
imp 7032 89
imp 6969 7033
imp 7034 89
imp 7035 89
imp 6964 7036
imp 7037 89
imp 7038 89
all 7039
imp 7040 89
imp 7041 5447
imp 7042 89
imp 7043 89
imp 1958 7044
imp 7045 89
imp 7046 89
all 7047
imp 7048 89
imp 7049 89
all 7050
imp 7051 89
+ 3689 1053
= 302 7053
imp 7054 89
all 7055
imp 7056 89
imp 7057 6949
+ 7053 1
= 7059 51
imp 7060 89
all 7061
imp 7062 89
imp 7063 191
imp 7064 89
imp 7058 7065
imp 7066 89
= 7 1053
imp 7068 89
all 7069
imp 7070 89
imp 7071 1471
+ 1053 1
= 7073 5
imp 7074 89
all 7075
imp 7076 89
+ 1167 112
= 7078 127
= 169 3871
imp 7080 89
all 7081
imp 7082 89
imp 7083 286
all 7084
all 7085
s 3542
* 7087 5
s 7088
= 633 7089
imp 7090 89
all 7091
imp 7092 89
* 1 7089
+ 7094 127
= 17 7095
imp 7096 89
all 7097
imp 7098 89
imp 7099 89
imp 7093 7100
imp 7101 89
imp 7102 89
imp 7086 7103
imp 7104 89
imp 7105 89
imp 247 7106
imp 7107 89
imp 7108 89
all 7109
imp 7110 89
imp 7111 89
all 7112
imp 7113 89
imp 7114 1554
imp 7115 89
imp 7116 89
imp 1268 7117
imp 7118 89
imp 7119 89
imp 7079 7120
imp 7121 89
imp 7122 89
all 7123
imp 7124 89
imp 7125 89
all 7126
imp 7127 89
imp 7128 89
all 7129
imp 7130 89
imp 7131 89
all 7132
imp 7133 89
imp 7077 7134
imp 7135 89
imp 7072 7136
imp 7137 89
imp 7138 89
imp 7067 7139
imp 7140 89
imp 7141 89
all 7142
imp 7143 89
= 583 59
imp 7145 89
imp 7144 7146
imp 7147 89
imp 7148 89
imp 1624 7149
imp 7150 89
imp 7151 89
all 7152
imp 7153 89
imp 7154 89
all 7155
imp 7156 89
imp 6882 2210
imp 7158 89
imp 7159 89
imp 1548 7160
imp 7161 89
imp 7162 89
all 7163
imp 7164 89
imp 7165 89
all 7166
imp 7167 89
* 3321 1
= 127 7169
imp 7168 7170
imp 7157 7171
= 633 1670
imp 7173 89
all 7174
imp 7175 89
+ 1675 127
= 17 7177
imp 7178 89
all 7179
imp 7180 89
imp 7181 89
imp 7176 7182
imp 7183 89
imp 7184 89
imp 1667 7185
imp 7186 89
imp 7187 89
imp 247 7188
imp 7189 89
imp 7190 89
all 7191
imp 7192 89
imp 7193 89
all 7194
imp 7195 89
+ 3993 1521
= 302 7197
imp 7198 89
all 7199
imp 7200 89
imp 7201 7054
+ 7197 1
= 7203 51
imp 7204 89
all 7205
imp 7206 89
imp 7207 191
imp 7208 89
imp 7202 7209
imp 7210 89
= 7 1521
imp 7212 89
all 7213
imp 7214 89
imp 7215 1471
+ 1521 1
= 7217 5
imp 7218 89
all 7219
imp 7220 89
+ 1130 112
= 7222 127
s 3760
= 169 7224
imp 7225 89
all 7226
imp 7227 89
imp 7228 286
all 7229
all 7230
s 3768
* 7232 5
s 7233
= 633 7234
imp 7235 89
all 7236
imp 7237 89
* 1 7234
+ 7239 127
= 17 7240
imp 7241 89
all 7242
imp 7243 89
imp 7244 89
imp 7238 7245
imp 7246 89
imp 7247 89
imp 7231 7248
imp 7249 89
imp 7250 89
imp 247 7251
imp 7252 89
imp 7253 89
all 7254
imp 7255 89
imp 7256 89
all 7257
imp 7258 89
imp 7259 1554
imp 7260 89
imp 7261 89
imp 1268 7262
imp 7263 89
imp 7264 89
imp 7223 7265
imp 7266 89
imp 7267 89
all 7268
imp 7269 89
imp 7270 89
all 7271
imp 7272 89
imp 7273 89
all 7274
imp 7275 89
imp 7276 89
all 7277
imp 7278 89
imp 7221 7279
imp 7280 89
imp 7216 7281
imp 7282 89
imp 7283 89
imp 7211 7284
imp 7285 89
imp 7286 89
all 7287
imp 7288 89
imp 7289 2615
imp 7290 89
imp 7291 89
imp 7196 7292
imp 7293 89
imp 7294 89
all 7295
imp 7296 89
imp 7297 89
all 7298
imp 7299 89
imp 6916 2210
imp 7301 89
imp 7302 89
imp 2178 7303
imp 7304 89
imp 7305 89
all 7306
imp 7307 89
imp 7308 89
all 7309
imp 7310 89
* 3316 1
= 5 7312
imp 7311 7313
imp 7300 7314
all 7315
+ 4146 844
= 302 7317
imp 7318 89
all 7319
imp 7320 89
+ 3993 634
= 302 7322
imp 7321 7323
+ 7317 1
= 7325 51
imp 7326 89
all 7327
imp 7328 89
imp 7329 191
imp 7330 89
imp 7324 7331
imp 7332 89
imp 7333 3290
imp 7334 89
imp 7335 89
all 7336
imp 7337 89
imp 7338 2615
imp 7339 89
imp 7340 89
imp 3201 7341
imp 7342 89
imp 7343 89
all 7344
imp 7345 89
imp 7346 89
all 7347
imp 7348 89
imp 4484 2210
imp 7350 89
imp 7351 89
imp 975 7352
imp 7353 89
imp 7354 89
all 7355
imp 7356 89
imp 7357 89
all 7358
imp 7359 89
+ 3506 17
* 7361 1
= 5 7362
imp 7360 7363
imp 7349 7364
all 7365
all 7366
spec 3313 2464 3649
spec 7367 127 7368
spec 7316 112 7369
spec 7172 5 7370
mp 7052 7371 3649
mp 6862 7372 3649
refl 112
law 7374
subst 3981 112 6947 7373 7375
* 3321 17
* 583 7377
= 7378 1
* 127 435
* 5 7380
* 435 583
* 5 7382
* 435 590
* 5 7384
+ 7383 7385
+ 7381 7386
= 1 5884
+ 583 590
+ 127 7389
* 5 435
* 7390 7391
+ 590 761
+ 435 7393
* 17 583
* 7394 7395
= 7396 1
* 127 7391
* 7389 7391
+ 7398 7399
* 435 7395
* 7393 7395
+ 7401 7402
= 7403 1
+ 7381 7399
* 17 7382
+ 7406 7402
+ 7406 1
= 7407 7408
= 7402 1
* 583 7391
* 590 7391
+ 7411 7412
* 590 7395
* 761 7395
+ 7414 7415
= 7416 1
+ 7383 7412
* 583 590
* 17 7419
+ 7420 7415
+ 7420 1
= 7421 7422
= 7415 1
* 590 435
* 5 7425
* 761 583
* 17 7427
= 7428 70
* 761 1
* 1 761
= 7430 7431
spec 66 590 3649
spec 7432 435 7433
refl 7426
law 7435
subst 7429 7425 7384 7434 7436
* 5 590
* 7438 435
* 17 761
* 7440 1
* 17 7430
= 7441 7442
* 148 1
* 112 59
= 7444 7445
all 7446
spec 86 5 3649
spec 7447 590 7448
spec 7443 435 7449
* 6928 435
* 761 17
* 7452 583
* 1 583
= 7453 7454
spec 7432 5 7433
refl 7451
law 7457
subst 7455 6928 7438 7456 7458
= 1 7453
* 7452 1
* 761 70
= 7461 7462
* 794 5
* 7464 1
* 794 59
= 7465 7466
all 7467
spec 86 590 3649
spec 7468 5 7469
spec 7463 435 7470
subst 7460 7451 7412 7471 7458
subst 7424 7451 7439 7459 7472
subst 7424 7439 7426 7450 7473
subst 7424 7426 7385 7437 7474
refl 7418
law 7476
subst 7423 7412 7385 7475 7477
+ 1 7415
= 7416 7479
= 7414 1
* 583 435
* 5 7482
* 590 583
* 17 7484
= 7485 70
* 590 1
* 1 590
= 7487 7488
spec 66 583 3649
spec 7489 435 7490
refl 7483
law 7492
subst 7486 7482 7382 7491 7493
* 5 583
* 7495 435
* 17 590
* 7497 1
* 17 7487
= 7498 7499
spec 7447 583 7448
spec 7500 435 7501
* 583 5
* 7503 435
* 590 17
* 7505 583
= 7506 7454
spec 7489 5 7490
refl 7504
law 7509
subst 7507 7503 7495 7508 7510
= 1 7506
* 7505 1
* 590 70
= 7513 7514
* 761 5
* 7516 1
* 761 59
= 7517 7518
all 7519
spec 86 583 3649
spec 7520 5 7521
spec 7515 435 7522
subst 7512 7504 7411 7523 7510
subst 7481 7504 7496 7511 7524
subst 7481 7496 7483 7502 7525
subst 7481 7483 7383 7494 7526
refl 7413
law 7528
subst 7480 7411 7383 7527 7529
subst 7417 7418 7386 7478 7530
* 7393 1
+ 7487 7430
= 7532 7533
+ 761 5
* 7535 1
+ 7430 59
= 7536 7537
all 7538
spec 80 583 3649
spec 7539 590 7540
spec 7534 7391 7541
subst 7410 7413 7386 7531 7542
refl 7405
law 7544
subst 7409 7399 7386 7543 7545
+ 1 7402
= 7403 7547
= 7401 1
* 5 127
* 7550 435
* 17 435
* 7552 1
* 17 3947
= 7553 7554
spec 7447 127 7448
spec 7555 435 7556
* 4643 435
* 435 17
* 7559 583
= 7560 7454
* 1 435
= 3947 7562
spec 66 127 3649
spec 7563 5 7564
refl 7558
law 7566
subst 7561 4643 7550 7565 7567
= 1 7560
* 7559 1
* 435 70
= 7570 7571
* 7503 1
* 583 59
= 7573 7574
all 7575
spec 86 127 3649
spec 7576 5 7577
spec 7572 435 7578
subst 7569 7558 7398 7579 7567
subst 7549 7558 7551 7568 7580
subst 7549 7551 7381 7557 7581
refl 7400
law 7583
subst 7548 7398 7381 7582 7584
subst 7404 7405 7387 7546 7585
* 7394 1
+ 3947 7532
= 7587 7588
* 6738 1
+ 6944 59
= 7590 7591
all 7592
spec 80 127 3649
spec 7593 7389 7594
spec 7589 7391 7595
subst 7397 7400 7387 7586 7596
* 7390 5881
* 7394 5883
= 7599 7587
= 6944 7454
spec 66 435 3649
spec 7601 5 7602
refl 7598
law 7604
subst 7600 5881 7391 7603 7605
* 1 5883
= 5884 7607
= 3393 1
+ 590 6704
+ 761 6710
= 7611 1
+ 127 2464
+ 435 2459
= 7614 2148
+ 1 761
= 5375 7616
spec 15 590 3649
spec 7617 583 7618
refl 7613
law 7620
subst 7615 2464 7389 7619 7621
+ 761 2148
+ 435 5375
= 7623 7624
+ 794 8
+ 5 3527
= 7626 7627
all 7628
spec 34 590 3649
spec 7629 127 7630
spec 7625 583 7631
subst 7612 7613 7390 7622 7632
= 3393 5375
refl 5880
law 7635
subst 7634 5879 6704 6766 7636
subst 7609 7610 7390 7633 7637
refl 5882
law 7639
subst 7608 5880 7390 7638 7640
subst 5885 7598 7392 7606 7641
subst 5885 7392 7387 7597 7642
subst 7388 5882 7387 7643 7640
+ 7495 7438
+ 7550 7645
* 435 7646
+ 7497 7440
+ 7552 7648
* 583 7649
= 7650 1
* 435 7550
* 435 7645
+ 7652 7653
* 583 7552
* 583 7648
+ 7655 7656
= 7657 1
+ 7381 7653
+ 7406 7656
= 7660 7408
= 7656 1
* 435 7495
* 435 7438
+ 7663 7664
* 583 7497
* 583 7440
+ 7666 7667
= 7668 1
+ 7383 7664
+ 7420 7667
= 7671 7422
= 7667 1
* 7391 590
* 7395 1
* 17 6944
= 7675 7676
spec 7447 435 7448
spec 7677 590 7678
* 5881 590
* 5883 761
= 7681 7431
refl 7680
law 7683
subst 7682 5881 7391 7603 7684
= 1 7681
* 5883 1
* 583 70
= 7687 7688
* 6928 1
* 590 59
= 7690 7691
all 7692
spec 86 435 3649
spec 7693 5 7694
spec 7689 590 7695
subst 7686 7680 7664 7696 7684
subst 7673 7680 7674 7685 7697
subst 7673 7674 7385 7679 7698
refl 7670
law 7700
subst 7672 7664 7385 7699 7701
+ 1 7667
= 7668 7703
= 7666 1
* 7391 583
spec 7677 583 7678
* 5881 583
* 5883 590
= 7709 7488
refl 7708
law 7711
subst 7710 5881 7391 7603 7712
= 1 7709
spec 7689 583 7695
subst 7714 7708 7663 7715 7712
subst 7705 7708 7706 7713 7716
subst 7705 7706 7383 7707 7717
refl 7665
law 7719
subst 7704 7663 7383 7718 7720
subst 7669 7670 7386 7702 7721
+ 7497 1
* 583 7723
+ 7666 6944
= 7724 7725
* 590 8
+ 6928 7487
= 7727 7728
all 7729
spec 74 435 3649
spec 7730 7495 7731
spec 7726 7438 7732
subst 7662 7665 7386 7722 7733
refl 7659
law 7735
subst 7661 7653 7386 7734 7736
+ 1 7656
= 7657 7738
= 7655 1
* 5 3731
* 17 7482
= 7742 70
spec 7601 127 7602
refl 7741
law 7745
subst 7743 3731 7380 7744 7746
* 7391 127
spec 7677 127 7678
* 5881 127
* 5883 435
= 7751 7562
refl 7750
law 7753
subst 7752 5881 7391 7603 7754
= 1 7751
spec 7689 127 7695
subst 7756 7750 7652 7757 7754
subst 7740 7750 7748 7755 7758
subst 7740 7748 7741 7749 7759
subst 7740 7741 7381 7747 7760
refl 7654
law 7762
subst 7739 7652 7381 7761 7763
subst 7658 7659 7387 7737 7764
+ 7552 1
* 583 7766
+ 7655 6944
= 7767 7768
spec 7730 7550 7731
spec 7769 7645 7770
subst 7651 7654 7387 7765 7771
= 7378 6944
= 7377 1
* 7390 5
* 7394 17
= 7776 1
* 7389 5
+ 4643 7778
* 7393 17
+ 7559 7780
= 7781 1
+ 7550 7778
+ 7552 7780
= 7784 7766
= 7780 1
+ 7503 6928
+ 7505 7452
= 7788 1
+ 7495 6928
+ 7497 7452
= 7791 7723
refl 7790
law 7793
subst 7792 6928 7438 7456 7794
+ 1 7452
= 7788 7796
refl 7787
law 7798
subst 7797 7503 7495 7508 7799
subst 7789 7790 7645 7795 7800
spec 7534 5 7541
subst 7786 7787 7645 7801 7802
refl 7783
law 7804
subst 7785 7778 7645 7803 7805
+ 1 7780
= 7781 7807
refl 7779
law 7809
subst 7808 4643 7550 7565 7810
subst 7782 7783 7646 7806 7811
spec 7589 5 7595
subst 7777 7779 7646 7812 7813
* 1 17
= 7377 7815
= 3321 1
+ 7389 127
+ 7393 435
= 7819 1
+ 127 590
+ 583 7821
+ 590 2148
= 7823 6736
spec 6790 127 6791
spec 7824 590 7825
+ 590 127
+ 583 7827
+ 761 435
+ 590 7829
= 7830 2481
spec 7617 127 7618
refl 7828
law 7833
subst 7831 7827 7821 7832 7834
+ 7393 1
+ 590 5375
= 7836 7837
+ 7535 1
= 7839 6787
all 7840
spec 23 583 3649
spec 7841 590 7842
spec 7838 127 7843
subst 7820 7828 7822 7835 7844
subst 7820 7822 7390 7826 7845
= 3321 6797
refl 6946
law 7848
subst 7847 2464 7389 7619 7849
subst 7817 7818 7390 7846 7850
refl 6947
law 7852
subst 7816 6946 7390 7851 7853
subst 7774 7775 7646 7814 7854
* 435 6947
refl 7856
law 7857
subst 7773 6947 7646 7855 7858
subst 7379 7647 7387 7772 7859
subst 7379 7387 5882 7644 7860
subst 6945 6947 112 7376 7861
subst 5878 5882 17 6943 7862
mp 5876 3649 7863
intro 7864
gen 7865
mp 5837 5874 7866
intro 7867
dne 7868
mp 5692 3649 7869
intro 7870
gen 7871
mp 5653 5691 7872
intro 7873
dne 7874
intro 7875
intro 7876
gen 7877
gen 7878
intro 7879
gen 7880
mp 5160 5620 7881
intro 7882
gen 7883
gen 7884
gen 7885
mp 3505 4975 7886
intro 7887
= 2057 0
imp 7889 89
= 902 193
imp 7891 89
all 7892
spec 198 2057 3649
mp 7890 7894 3649
* 902 5
= 17 7896
+ 1 51
* 7898 5
* 1696 17
= 1 7900
+ 5 51
* 7902 17
= 7815 7903
= 1 1696
refl 902
law 7906
subst 7905 902 193 3649 7907
* 6 17
= 7909 1
+ 64 5
= 1 7903
= 7903 1
* 302 5
+ 51 5
* 7915 17
= 7916 1
+ 5 64
= 25 42
spec 15 5 3649
spec 7919 64 7920
+ 233 64
* 51 17
* 5 17
+ 7923 7924
+ 1 7924
= 7925 7926
spec 56 5 3649
refl 7922
law 7929
subst 7927 233 5 7928 7930
* 7915 1
+ 55 59
= 7932 7933
all 7934
spec 80 51 3649
spec 7935 1 7936
spec 7934 5 7937
subst 7917 7922 7918 7931 7938
subst 7917 7918 7911 7921 7939
= 7903 7815
spec 15 1 3649
spec 14 51 7942
refl 7899
law 7944
subst 7941 7898 302 7943 7945
subst 7913 7914 7911 7940 7946
subst 7912 7899 7911 7947 7945
= 7909 7815
= 6 1
= 1 7902
= 7902 1
+ 1 0
s 7953
+ 5 0
s 7955
= 7956 193
add0 1
law 7958
refl 7954
law 7960
subst 7957 7953 1 7959 7961
addS 1 0
law 7963
subst 7952 7954 193 7962 7964
refl 7898
law 7966
subst 7951 7898 193 7965 7967
subst 7950 7898 302 7943 7968
* 193 5
refl 7970
law 7971
subst 7949 193 302 7969 7972
subst 7910 7914 7911 7940 7973
subst 7910 7911 7899 7948 7974
subst 7904 193 902 7908 7975
refl 7896
law 7977
subst 7901 7896 7899 7976 7978
= 736 583
imp 7980 89
all 7981
imp 7982 89
imp 7983 191
= 1114 112
imp 7985 89
all 7986
imp 7987 89
= 1119 583
imp 1080 2230
imp 7990 89
imp 7991 89
imp 7989 7992
imp 7993 89
imp 7994 89
all 7995
imp 7996 89
imp 7997 89
all 7998
imp 7999 89
imp 8000 89
all 8001
imp 8002 89
imp 8003 89
all 8004
imp 8005 89
imp 7988 8006
imp 8007 89
imp 7984 8008
imp 8009 89
imp 8010 2615
imp 8011 89
imp 8012 89
imp 1104 8013
imp 8014 89
imp 8015 89
all 8016
imp 8017 89
imp 8018 89
all 8019
imp 8020 89
= 169 2814
imp 8022 89
all 8023
imp 8024 89
imp 8025 286
all 8026
all 8027
s 2962
* 8029 5
s 8030
= 633 8031
imp 8032 89
all 8033
imp 8034 89
* 1 8031
+ 8036 127
= 17 8037
imp 8038 89
all 8039
imp 8040 89
imp 8041 89
imp 8035 8042
imp 8043 89
imp 8044 89
imp 8028 8045
imp 8046 89
imp 8047 89
imp 247 8048
imp 8049 89
imp 8050 89
all 8051
imp 8052 89
imp 8053 89
all 8054
imp 8055 89
s 2791
+ 8057 1
= 8058 2802
imp 8059 89
all 8060
imp 8061 89
imp 8062 191
+ 2802 1
= 8064 2791
imp 8065 89
all 8066
imp 8067 89
+ 2851 112
= 8069 2802
= 912 2854
imp 8071 89
all 8072
imp 8073 89
+ 2859 435
= 17 8075
imp 8076 89
all 8077
imp 8078 89
imp 8079 89
imp 8074 8080
imp 8081 89
imp 8082 89
imp 2850 8083
imp 8084 89
imp 8085 89
imp 247 8086
imp 8087 89
imp 8088 89
all 8089
imp 8090 89
imp 8091 89
all 8092
imp 8093 89
= 633 2975
imp 8095 89
all 8096
imp 8097 89
+ 2980 127
= 17 8099
imp 8100 89
all 8101
imp 8102 89
imp 8103 89
imp 8098 8104
imp 8105 89
imp 8106 89
imp 2972 8107
imp 8108 89
imp 8109 89
imp 247 8110
imp 8111 89
imp 8112 89
all 8113
imp 8114 89
imp 8115 89
all 8116
imp 8117 89
imp 8118 1628
imp 8119 89
imp 8120 89
imp 8094 8121
imp 8122 89
imp 8123 89
imp 8070 8124
imp 8125 89
imp 8126 89
all 8127
imp 8128 89
imp 8129 89
all 8130
imp 8131 89
imp 8132 89
all 8133
imp 8134 89
imp 8135 89
all 8136
imp 8137 89
imp 8068 8138
imp 8139 89
imp 8063 8140
imp 8141 89
imp 8142 2253
imp 8143 89
imp 8144 89
imp 8056 8145
imp 8146 89
imp 8147 89
all 8148
imp 8149 89
imp 8150 89
all 8151
imp 8152 89
= 2790 2804
imp 8154 89
all 8155
imp 8156 89
imp 8157 191
+ 2804 1
= 8159 2788
imp 8160 89
all 8161
imp 8162 89
+ 2814 112
= 8164 2804
+ 1121 51
= 169 8166
imp 8167 89
all 8168
imp 8169 89
imp 8170 286
all 8171
all 8172
s 3001
* 8174 5
s 8175
= 633 8176
imp 8177 89
all 8178
imp 8179 89
* 1 8176
+ 8181 127
= 17 8182
imp 8183 89
all 8184
imp 8185 89
imp 8186 89
imp 8180 8187
imp 8188 89
imp 8189 89
imp 8173 8190
imp 8191 89
imp 8192 89
imp 247 8193
imp 8194 89
imp 8195 89
all 8196
imp 8197 89
imp 8198 89
all 8199
imp 8200 89
imp 8201 1628
imp 8202 89
imp 8203 89
imp 2842 8204
imp 8205 89
imp 8206 89
imp 8165 8207
imp 8208 89
imp 8209 89
all 8210
imp 8211 89
imp 8212 89
all 8213
imp 8214 89
imp 8215 89
all 8216
imp 8217 89
imp 8218 89
all 8219
imp 8220 89
imp 8163 8221
imp 8222 89
imp 8158 8223
imp 8224 89
imp 8225 5447
imp 8226 89
imp 8227 89
imp 2879 8228
imp 8229 89
imp 8230 89
all 8231
imp 8232 89
imp 8233 89
all 8234
imp 8235 89
= 633 590
imp 8237 89
all 8238
imp 8239 89
imp 8240 191
= 2481 127
imp 8242 89
all 8243
imp 8244 89
= 2486 590
imp 2511 1628
imp 8247 89
imp 8248 89
imp 1806 8249
imp 8250 89
imp 8251 89
imp 8246 8252
imp 8253 89
imp 8254 89
all 8255
imp 8256 89
imp 8257 89
all 8258
imp 8259 89
imp 8260 89
all 8261
imp 8262 89
imp 8263 89
all 8264
imp 8265 89
imp 8245 8266
imp 8267 89
imp 8241 8268
imp 8269 89
imp 8270 2210
imp 8271 89
imp 8272 89
imp 1830 8273
imp 8274 89
imp 8275 89
all 8276
imp 8277 89
imp 8278 89
all 8279
imp 8280 89
* 7902 1
= 112 8282
imp 8281 8283
imp 8236 8284
= 633 2817
imp 8286 89
all 8287
imp 8288 89
+ 2822 127
= 17 8290
imp 8291 89
all 8292
imp 8293 89
imp 8294 89
imp 8289 8295
imp 8296 89
imp 8297 89
imp 2813 8298
imp 8299 89
imp 8300 89
imp 247 8301
imp 8302 89
imp 8303 89
all 8304
imp 8305 89
imp 8306 89
all 8307
imp 8308 89
s 2951
+ 8310 1
= 8311 2962
imp 8312 89
all 8313
imp 8314 89
imp 8315 191
+ 2962 1
= 8317 2951
imp 8318 89
all 8319
imp 8320 89
+ 2843 112
= 8322 2962
= 912 3011
imp 8324 89
all 8325
imp 8326 89
+ 3016 435
= 17 8328
imp 8329 89
all 8330
imp 8331 89
imp 8332 89
imp 8327 8333
imp 8334 89
imp 8335 89
imp 3008 8336
imp 8337 89
imp 8338 89
imp 247 8339
imp 8340 89
imp 8341 89
all 8342
imp 8343 89
imp 8344 89
all 8345
imp 8346 89
+ 3417 51
= 169 8348
imp 8349 89
all 8350
imp 8351 89
imp 8352 286
all 8353
all 8354
s 2965
* 8356 5
s 8357
= 633 8358
imp 8359 89
all 8360
imp 8361 89
* 1 8358
+ 8363 127
= 17 8364
imp 8365 89
all 8366
imp 8367 89
imp 8368 89
imp 8362 8369
imp 8370 89
imp 8371 89
imp 8355 8372
imp 8373 89
imp 8374 89
imp 247 8375
imp 8376 89
imp 8377 89
all 8378
imp 8379 89
imp 8380 89
all 8381
imp 8382 89
imp 8383 1628
imp 8384 89
imp 8385 89
imp 8347 8386
imp 8387 89
imp 8388 89
imp 8323 8389
imp 8390 89
imp 8391 89
all 8392
imp 8393 89
imp 8394 89
all 8395
imp 8396 89
imp 8397 89
all 8398
imp 8399 89
imp 8400 89
all 8401
imp 8402 89
imp 8321 8403
imp 8404 89
imp 8316 8405
imp 8406 89
imp 8407 2615
imp 8408 89
imp 8409 89
imp 8309 8410
imp 8411 89
imp 8412 89
all 8413
imp 8414 89
imp 8415 89
all 8416
imp 8417 89
= 912 761
imp 8419 89
all 8420
imp 8421 89
imp 8422 191
= 5375 435
imp 8424 89
all 8425
imp 8426 89
= 5380 761
imp 5415 1628
imp 8429 89
imp 8430 89
imp 1513 8431
imp 8432 89
imp 8433 89
imp 8428 8434
imp 8435 89
imp 8436 89
all 8437
imp 8438 89
imp 8439 89
all 8440
imp 8441 89
imp 8442 89
all 8443
imp 8444 89
imp 8445 89
all 8446
imp 8447 89
imp 8427 8448
imp 8449 89
imp 8423 8450
imp 8451 89
imp 8452 2210
imp 8453 89
imp 8454 89
imp 1548 8455
imp 8456 89
imp 8457 89
all 8458
imp 8459 89
imp 8460 89
all 8461
imp 8462 89
* 2905 1
= 5 8464
imp 8463 8465
imp 8418 8466
all 8467
spec 3145 1 3649
spec 3144 112 8469
spec 8468 17 8470
spec 8285 5 8471
= 736 2804
imp 8473 89
all 8474
imp 8475 89
imp 8476 191
= 8159 112
imp 8478 89
all 8479
imp 8480 89
= 8164 583
imp 1080 8204
imp 8483 89
imp 8484 89
imp 8482 8485
imp 8486 89
imp 8487 89
all 8488
imp 8489 89
imp 8490 89
all 8491
imp 8492 89
imp 8493 89
all 8494
imp 8495 89
imp 8496 89
all 8497
imp 8498 89
imp 8481 8499
imp 8500 89
imp 8477 8501
imp 8502 89
imp 8503 5447
imp 8504 89
imp 8505 89
imp 2879 8506
imp 8507 89
imp 8508 89
all 8509
imp 8510 89
imp 8511 89
all 8512
imp 8513 89
subst 7951 7898 302 7943 7967
subst 7950 302 7898 8515 7969
subst 7951 193 902 7908 8516
s 2459
+ 8518 1
= 8519 112
imp 8520 89
all 8521
imp 8522 89
imp 8523 191
= 113 2459
imp 8525 89
all 8526
imp 8527 89
= 1781 3653
= 169 4065
imp 8530 89
all 8531
imp 8532 89
imp 8533 286
all 8534
all 8535
s 4146
* 8537 5
s 8538
= 912 8539
imp 8540 89
all 8541
imp 8542 89
* 1 8539
+ 8544 435
= 17 8545
imp 8546 89
all 8547
imp 8548 89
imp 8549 89
imp 8543 8550
imp 8551 89
imp 8552 89
imp 8536 8553
imp 8554 89
imp 8555 89
imp 247 8556
imp 8557 89
imp 8558 89
all 8559
imp 8560 89
imp 8561 89
all 8562
imp 8563 89
imp 8564 1858
imp 8565 89
imp 8566 89
imp 8529 8567
imp 8568 89
imp 8569 89
all 8570
imp 8571 89
imp 8572 89
all 8573
imp 8574 89
imp 8575 89
all 8576
imp 8577 89
imp 8578 89
all 8579
imp 8580 89
imp 8528 8581
imp 8582 89
imp 8524 8583
imp 8584 89
imp 8585 5447
imp 8586 89
imp 8587 89
imp 1447 8588
imp 8589 89
imp 8590 89
all 8591
imp 8592 89
imp 8593 89
all 8594
imp 8595 89
= 632 1
+ 51 112
= 1 2788
+ 1 127
= 128 8600
spec 15 112 3649
spec 8601 51 8602
refl 2791
law 8604
subst 8599 2791 8598 8603 8605
= 2788 1
s 5571
= 6803 193
refl 8608
law 8610
subst 8609 5571 112 5573 8611
addS 112 0
law 8613
subst 8607 8608 369 8612 8614
subst 8599 2791 369 8615 8605
subst 8597 2791 8598 8603 8616
subst 8597 8598 2791 8606 8617
+ 435 632
= 302 8619
imp 8620 89
all 8621
imp 8622 89
+ 51 902
+ 127 369
= 8624 8625
imp 8623 8626
+ 8619 1
= 8628 51
imp 8629 89
all 8630
imp 8631 89
= 902 0
imp 8632 8633
imp 8634 89
imp 8627 8635
imp 8636 89
= 169 1521
imp 8638 89
all 8639
imp 8640 89
imp 8641 286
all 8642
all 8643
s 913
* 8645 5
s 8646
= 633 8647
imp 8648 89
all 8649
imp 8650 89
* 1 8647
+ 8652 127
= 17 8653
imp 8654 89
all 8655
imp 8656 89
imp 8657 89
imp 8651 8658
imp 8659 89
imp 8660 89
imp 8644 8661
imp 8662 89
imp 8663 89
imp 247 8664
imp 8665 89
imp 8666 89
all 8667
imp 8668 89
imp 8669 89
all 8670
imp 8671 89
+ 761 948
= 302 8673
imp 8674 89
all 8675
imp 8676 89
imp 8677 3203
+ 8673 1
= 8679 51
imp 8680 89
all 8681
imp 8682 89
imp 8683 191
imp 8684 89
imp 8678 8685
imp 8686 89
= 7 948
imp 8688 89
all 8689
imp 8690 89
imp 8691 1471
= 1107 5
imp 8693 89
all 8694
imp 8695 89
+ 1521 112
= 8697 127
= 169 3542
imp 8699 89
all 8700
imp 8701 89
imp 8702 286
all 8703
all 8704
s 1130
* 8706 5
s 8707
= 633 8708
imp 8709 89
all 8710
imp 8711 89
* 1 8708
+ 8713 127
= 17 8714
imp 8715 89
all 8716
imp 8717 89
imp 8718 89
imp 8712 8719
imp 8720 89
imp 8721 89
imp 8705 8722
imp 8723 89
imp 8724 89
imp 247 8725
imp 8726 89
imp 8727 89
all 8728
imp 8729 89
imp 8730 89
all 8731
imp 8732 89
imp 8733 1554
imp 8734 89
imp 8735 89
imp 1268 8736
imp 8737 89
imp 8738 89
imp 8698 8739
imp 8740 89
imp 8741 89
all 8742
imp 8743 89
imp 8744 89
all 8745
imp 8746 89
imp 8747 89
all 8748
imp 8749 89
imp 8750 89
all 8751
imp 8752 89
imp 8696 8753
imp 8754 89
imp 8692 8755
imp 8756 89
imp 8757 89
imp 8687 8758
imp 8759 89
imp 8760 89
all 8761
imp 8762 89
imp 8763 2253
imp 8764 89
imp 8765 89
imp 8672 8766
imp 8767 89
imp 8768 89
all 8769
imp 8770 89
imp 8771 89
all 8772
imp 8773 89
+ 794 913
= 302 8775
imp 8776 89
all 8777
imp 8778 89
imp 8779 8674
+ 8775 1
= 8781 51
imp 8782 89
all 8783
imp 8784 89
imp 8785 191
imp 8786 89
imp 8780 8787
imp 8788 89
imp 8789 7036
imp 8790 89
imp 8791 89
all 8792
imp 8793 89
imp 8794 5447
imp 8795 89
imp 8796 89
imp 1958 8797
imp 8798 89
imp 8799 89
all 8800
imp 8801 89
imp 8802 89
all 8803
imp 8804 89
imp 3208 89
all 8806
imp 8807 89
imp 8808 8620
+ 3207 1
= 8810 51
imp 8811 89
all 8812
imp 8813 89
imp 8814 191
imp 8815 89
imp 8809 8816
imp 8817 89
= 736 948
imp 8819 89
all 8820
imp 8821 89
imp 8822 191
= 1107 112
imp 8824 89
all 8825
imp 8826 89
= 8697 583
imp 8733 1628
imp 8829 89
imp 8830 89
imp 1080 8831
imp 8832 89
imp 8833 89
imp 8828 8834
imp 8835 89
imp 8836 89
all 8837
imp 8838 89
imp 8839 89
all 8840
imp 8841 89
imp 8842 89
all 8843
imp 8844 89
imp 8845 89
all 8846
imp 8847 89
imp 8827 8848
imp 8849 89
imp 8823 8850
imp 8851 89
imp 8852 5447
imp 8853 89
imp 8854 89
imp 1958 8855
imp 8856 89
imp 8857 89
all 8858
imp 8859 89
imp 8860 89
all 8861
imp 8862 89
imp 8818 8863
imp 8805 8864
+ 904 1053
= 302 8866
imp 8867 89
all 8868
imp 8869 89
imp 8870 8776
+ 8866 1
= 8872 51
imp 8873 89
all 8874
imp 8875 89
imp 8876 191
imp 8877 89
imp 8871 8878
imp 8879 89
imp 8880 7139
imp 8881 89
imp 8882 89
all 8883
imp 8884 89
imp 8885 2615
imp 8886 89
imp 8887 89
imp 1624 8888
imp 8889 89
imp 8890 89
all 8891
imp 8892 89
imp 8893 89
all 8894
imp 8895 89
= 736 913
imp 8897 89
all 8898
imp 8899 89
imp 8900 191
= 6970 112
imp 8902 89
all 8903
imp 8904 89
= 6975 583
imp 7011 1628
imp 8907 89
imp 8908 89
imp 1080 8909
imp 8910 89
imp 8911 89
imp 8906 8912
imp 8913 89
imp 8914 89
all 8915
imp 8916 89
imp 8917 89
all 8918
imp 8919 89
imp 8920 89
all 8921
imp 8922 89
imp 8923 89
all 8924
imp 8925 89
imp 8905 8926
imp 8927 89
imp 8901 8928
imp 8929 89
imp 8930 2615
imp 8931 89
imp 8932 89
imp 1624 8933
imp 8934 89
imp 8935 89
all 8936
imp 8937 89
imp 8938 89
all 8939
imp 8940 89
imp 3218 8941
imp 8896 8942
all 8943
imp 5544 89
all 8945
imp 8946 89
+ 590 17
= 302 8948
imp 8947 8949
+ 2153 1
= 8951 51
imp 8952 89
all 8953
imp 8954 89
imp 8955 191
imp 8956 89
imp 8950 8957
imp 8958 89
imp 8959 2671
imp 5518 8960
all 8961
all 8962
spec 2676 127 3649
spec 8963 369 8964
spec 8944 17 8965
spec 8865 902 8966
mp 8774 8967 3649
imp 8620 8818
= 8 3207
= 25 3202
imp 8971 89
all 8972
imp 8973 89
imp 8974 8970
= 3210 17
imp 8976 89
all 8977
imp 8978 89
imp 8979 191
imp 8980 89
imp 8975 8981
imp 8982 89
imp 8970 8983
all 8984
spec 3149 8625 3649
spec 8985 51 8986
spec 8969 902 8987
+ 51 1696
= 8989 1
+ 112 127
+ 51 8991
= 1 8619
= 8619 1
+ 127 8598
+ 435 6773
= 8996 1
= 8989 302
spec 6798 112 6799
refl 8624
law 9000
subst 8998 902 8991 8999 9001
spec 6717 112 6723
subst 8997 8624 8992 9002 9003
= 8619 2148
refl 8625
law 9006
subst 9005 369 8598 8617 9007
subst 8994 8995 8992 9004 9008
subst 8993 8625 8992 9009 9007
subst 8990 8992 8625 9010 9002
mp 8626 8988 9011
mp 8637 8968 9012
subst 8596 369 2791 8618 9013
subst 8514 902 7898 8517 9014
mp 8153 8472 9015
imp 2541 2615
imp 9017 89
imp 9018 89
imp 1104 9019
imp 9020 89
imp 9021 89
all 9022
imp 9023 89
imp 9024 89
all 9025
imp 9026 89
imp 5445 2253
imp 9028 89
imp 9029 89
imp 1830 9030
imp 9031 89
imp 9032 89
all 9033
imp 9034 89
imp 9035 89
all 9036
imp 9037 89
= 736 590
imp 9039 89
all 9040
imp 9041 89
imp 9042 191
= 2481 112
imp 9044 89
all 9045
imp 9046 89
= 2486 583
imp 1080 8249
imp 9049 89
imp 9050 89
imp 9048 9051
imp 9052 89
imp 9053 89
all 9054
imp 9055 89
imp 9056 89
all 9057
imp 9058 89
imp 9059 89
all 9060
imp 9061 89
imp 9062 89
all 9063
imp 9064 89
imp 9047 9065
imp 9066 89
imp 9043 9067
imp 9068 89
imp 9069 2253
imp 9070 89
imp 9071 89
imp 1830 9072
imp 9073 89
imp 9074 89
all 9075
imp 9076 89
imp 9077 89
all 9078
imp 9079 89
imp 2142 9080
imp 9038 9081
= 736 761
imp 9083 89
all 9084
imp 9085 89
imp 9086 191
= 5375 112
imp 9088 89
all 9089
imp 9090 89
= 5380 583
imp 1080 8431
imp 9093 89
imp 9094 89
imp 9092 9095
imp 9096 89
imp 9097 89
all 9098
imp 9099 89
imp 9100 89
all 9101
imp 9102 89
imp 9103 89
all 9104
imp 9105 89
imp 9106 89
all 9107
imp 9108 89
imp 9091 9109
imp 9110 89
imp 9087 9111
imp 9112 89
imp 9113 2615
imp 9114 89
imp 9115 89
imp 1548 9116
imp 9117 89
imp 9118 89
all 9119
imp 9120 89
imp 9121 89
all 9122
imp 9123 89
imp 2573 9124
imp 5482 9125
all 9126
spec 8963 112 8964
spec 9127 5 9128
spec 9082 1 9129
mp 9027 9130 3649
imp 2132 2142
= 8 2127
= 25 2464
imp 9134 89
all 9135
imp 9136 89
imp 9137 9133
= 2565 17
imp 9139 89
all 9140
imp 9141 89
imp 9142 191
imp 9143 89
imp 9138 9144
imp 9145 89
imp 9133 9146
all 9147
spec 3149 902 3649
spec 9148 51 9149
spec 9132 1 9150
= 7915 1
subst 7905 902 7898 8517 7907
subst 9152 7898 902 9153 8515
mp 2053 9151 9154
mp 2375 9131 9155
mp 8021 9016 9156
subst 3730 7899 7896 7979 9157
mp 7897 3649 9158
intro 9159
gen 9160
mp 7893 7895 9161
intro 9162
dne 9163
mp 3308 3649 9164
intro 9165
= 17 1
= 1 7896
= 64 0
= 1 902
refl 2057
law 9171
subst 9170 2057 0 3649 9172
spec 49 1 3649
subst 9169 0 2057 9173 9174
refl 3307
law 9176
subst 9168 3307 0 9175 9177
s 2127
+ 9179 1
= 9180 634
imp 9181 89
all 9182
imp 9183 89
imp 9184 191
= 912 2127
imp 9186 89
all 9187
imp 9188 89
+ 913 112
= 9190 3315
= 912 4156
imp 9192 89
all 9193
imp 9194 89
+ 4161 435
= 17 9196
imp 9197 89
all 9198
imp 9199 89
imp 9200 89
imp 9195 9201
imp 9202 89
imp 9203 89
imp 4153 9204
imp 9205 89
imp 9206 89
imp 247 9207
imp 9208 89
imp 9209 89
all 9210
imp 9211 89
imp 9212 89
all 9213
imp 9214 89
imp 7196 1628
imp 9216 89
imp 9217 89
imp 9215 9218
imp 9219 89
imp 9220 89
imp 9191 9221
imp 9222 89
imp 9223 89
all 9224
imp 9225 89
imp 9226 89
all 9227
imp 9228 89
imp 9229 89
all 9230
imp 9231 89
imp 9232 89
all 9233
imp 9234 89
imp 9189 9235
imp 9236 89
imp 9185 9237
imp 9238 89
imp 9239 2615
imp 9240 89
imp 9241 89
imp 3201 9242
imp 9243 89
imp 9244 89
all 9245
imp 9246 89
imp 9247 89
all 9248
imp 9249 89
s 902
+ 9251 1
= 9252 369
imp 9253 89
all 9254
imp 9255 89
s 1696
+ 9257 1
= 9258 632
imp 9259 89
all 9260
imp 9261 89
s 2464
+ 9263 1
= 9264 844
imp 9265 89
all 9266
imp 9267 89
imp 9268 191
= 3072 2464
imp 9270 89
all 9271
imp 9272 89
= 3228 3506
= 912 4330
imp 9275 89
all 9276
imp 9277 89
+ 4335 435
= 17 9279
imp 9280 89
all 9281
imp 9282 89
imp 9283 89
imp 9278 9284
imp 9285 89
imp 9286 89
imp 4327 9287
imp 9288 89
imp 9289 89
imp 247 9290
imp 9291 89
imp 9292 89
all 9293
imp 9294 89
imp 9295 89
all 9296
imp 9297 89
imp 3265 1628
imp 9299 89
imp 9300 89
imp 9298 9301
imp 9302 89
imp 9303 89
imp 9274 9304
imp 9305 89
imp 9306 89
all 9307
imp 9308 89
imp 9309 89
all 9310
imp 9311 89
imp 9312 89
all 9313
imp 9314 89
imp 9315 89
all 9316
imp 9317 89
imp 9273 9318
imp 9319 89
imp 9269 9320
imp 9321 89
imp 9322 2210
imp 9323 89
imp 9324 89
imp 8672 9325
imp 9326 89
imp 9327 89
all 9328
imp 9329 89
imp 9330 89
all 9331
imp 9332 89
imp 9333 191
imp 9262 9334
= 9180 17
imp 9336 89
all 9337
imp 9338 89
= 8519 127
imp 9340 89
all 9341
imp 9342 89
imp 9343 191
= 128 2459
imp 9345 89
all 9346
imp 9347 89
= 1477 3653
imp 8564 2268
imp 9350 89
imp 9351 89
imp 9349 9352
imp 9353 89
imp 9354 89
all 9355
imp 9356 89
imp 9357 89
all 9358
imp 9359 89
imp 9360 89
all 9361
imp 9362 89
imp 9363 89
all 9364
imp 9365 89
imp 9348 9366
imp 9367 89
imp 9344 9368
imp 9369 89
imp 9370 2210
imp 9371 89
imp 9372 89
imp 2126 9373
imp 9374 89
imp 9375 89
all 9376
imp 9377 89
imp 9378 89
all 9379
imp 9380 89
imp 9381 191
imp 9339 9382
all 9383
spec 3165 2057 3649
spec 9384 168 9385
spec 9335 5 9386
= 7 632
imp 9388 89
all 9389
imp 9390 89
spec 306 17 3649
subst 9391 0 2057 9173 9392
mp 9256 9387 9393
= 302 8625
imp 9395 89
all 9396
imp 9397 89
+ 51 2057
+ 112 168
= 9399 9400
imp 9398 9401
+ 8625 1
= 9403 51
imp 9404 89
all 9405
imp 9406 89
imp 9407 7889
imp 9408 89
imp 9402 9409
imp 9410 89
imp 8623 9395
imp 8632 191
imp 9413 89
imp 9412 9414
imp 9415 89
= 736 844
imp 9417 89
all 9418
imp 9419 89
imp 9420 191
= 3072 112
imp 9422 89
all 9423
imp 9424 89
= 3228 583
imp 1080 9301
imp 9427 89
imp 9428 89
imp 9426 9429
imp 9430 89
imp 9431 89
all 9432
imp 9433 89
imp 9434 89
all 9435
imp 9436 89
imp 9437 89
all 9438
imp 9439 89
imp 9440 89
all 9441
imp 9442 89
imp 9425 9443
imp 9444 89
imp 9421 9445
imp 9446 89
imp 9447 2253
imp 9448 89
imp 9449 89
imp 8672 9450
imp 9451 89
imp 9452 89
all 9453
imp 9454 89
imp 9455 89
all 9456
imp 9457 89
imp 9416 9458
imp 8774 9459
imp 8794 2615
imp 9461 89
imp 9462 89
imp 1958 9463
imp 9464 89
imp 9465 89
all 9466
imp 9467 89
imp 9468 89
all 9469
imp 9470 89
imp 8852 2615
imp 9472 89
imp 9473 89
imp 1958 9474
imp 9475 89
imp 9476 89
all 9477
imp 9478 89
imp 9479 89
all 9480
imp 9481 89
imp 8818 9482
imp 9471 9483
all 9484
+ 904 583
= 302 9486
imp 9487 89
all 9488
imp 9489 89
+ 794 435
= 302 9491
imp 9490 9492
+ 9486 1
= 9494 51
imp 9495 89
all 9496
imp 9497 89
imp 9498 191
imp 9499 89
imp 9493 9500
imp 9501 89
imp 9502 2608
imp 9503 89
imp 9504 89
all 9505
imp 9506 89
imp 9507 2615
imp 9508 89
imp 9509 89
imp 975 9510
imp 9511 89
imp 9512 89
all 9513
imp 9514 89
imp 9515 89
all 9516
imp 9517 89
= 302 1477
imp 9519 89
all 9520
imp 9521 89
+ 583 17
= 302 9523
imp 9522 9524
+ 1477 1
= 9526 51
imp 9527 89
all 9528
imp 9529 89
imp 9530 191
imp 9531 89
imp 9525 9532
imp 9533 89
imp 9534 2671
imp 9518 9535
all 9536
all 9537
spec 2676 112 3649
spec 9538 168 9539
spec 9485 5 9540
spec 9460 2057 9541
mp 3306 9542 3649
imp 9395 9416
= 8 8619
= 25 3207
imp 9546 89
all 9547
imp 9548 89
imp 9549 9545
= 8810 17
imp 9551 89
all 9552
imp 9553 89
imp 9554 191
imp 9555 89
imp 9550 9556
imp 9557 89
imp 9545 9558
all 9559
spec 3149 9400 3649
spec 9560 51 9561
spec 9544 2057 9562
= 8624 1
+ 17 112
+ 51 9565
= 1 8625
= 8625 1
+ 51 17
+ 112 9569
= 8995 1
= 8624 302
spec 8601 17 8602
refl 9399
law 9574
subst 9572 2057 9565 9573 9575
+ 127 302
+ 51 128
= 9577 9578
+ 435 8
+ 5 2148
= 9580 9581
all 9582
spec 34 112 3649
spec 9583 51 9584
spec 9579 17 9585
subst 9571 9399 9566 9576 9586
= 8625 128
= 369 1
+ 1 112
= 113 9590
spec 15 17 3649
spec 9591 51 9592
= 1 2791
= 2791 1
+ 17 0
s 9596
= 8608 193
add0 17
law 9599
refl 9597
law 9601
subst 9598 9596 17 9600 9602
addS 17 0
law 9604
subst 9595 9597 168 9603 9605
refl 2905
law 9607
subst 9594 2905 168 9606 9608
subst 9589 2905 9569 9593 9609
refl 9400
law 9611
subst 9588 168 9569 9610 9612
subst 9568 9570 9566 9587 9613
subst 9567 9400 9566 9614 9612
subst 9564 9566 9400 9615 9576
mp 9401 9563 9616
mp 9411 9543 9617
mp 9250 9394 9618
subst 9167 0 3307 9178 9619
mp 3308 3649 9620
intro 9621
mp 7890 9166 9622
intro 9623
dne 9624
intro 9625
intro 9626
gen 9627
gen 9628
gen 9629
gen 9630
mp 3314 7888 9631
intro 9632
imp 1412 89
all 9634
spec 888 5 3649
* 1 0
mul0 1
law 9638
imp 1775 900
imp 1830 1015
imp 9641 89
imp 9642 89
imp 1806 9643
imp 9644 89
imp 9645 89
imp 1782 9646
imp 9647 89
imp 9648 89
all 9649
imp 9650 89
imp 9651 89
all 9652
imp 9653 89
imp 9654 89
all 9655
imp 9656 89
imp 9657 89
all 9658
imp 9659 89
imp 1780 9660
imp 9661 89
imp 9640 9662
imp 9663 89
imp 3127 2615
imp 9665 89
imp 9666 89
imp 975 9667
imp 9668 89
imp 9669 89
all 9670
imp 9671 89
imp 9672 89
all 9673
imp 9674 89
= 6970 590
imp 9676 89
all 9677
imp 9678 89
imp 9679 191
= 2481 761
imp 9681 89
all 9682
imp 9683 89
= 2486 1045
= 912 5390
imp 9686 89
all 9687
imp 9688 89
+ 5395 435
= 17 9690
imp 9691 89
all 9692
imp 9693 89
imp 9694 89
imp 9689 9695
imp 9696 89
imp 9697 89
imp 5388 9698
imp 9699 89
imp 9700 89
imp 247 9701
imp 9702 89
imp 9703 89
all 9704
imp 9705 89
imp 9706 89
all 9707
imp 9708 89
imp 9709 8249
imp 9710 89
imp 9711 89
imp 9685 9712
imp 9713 89
imp 9714 89
all 9715
imp 9716 89
imp 9717 89
all 9718
imp 9719 89
imp 9720 89
all 9721
imp 9722 89
imp 9723 89
all 9724
imp 9725 89
imp 9684 9726
imp 9727 89
imp 9680 9728
imp 9729 89
imp 9730 5447
imp 9731 89
imp 9732 89
imp 1830 9733
imp 9734 89
imp 9735 89
all 9736
imp 9737 89
imp 9738 89
all 9739
imp 9740 89
imp 3127 2614
imp 975 9742
imp 9741 9743
all 9744
= 7073 761
imp 9746 89
all 9747
imp 9748 89
imp 9749 191
= 5375 794
imp 9751 89
all 9752
imp 9753 89
= 5380 1166
= 912 3544
imp 9756 89
all 9757
imp 9758 89
+ 3549 435
= 17 9760
imp 9761 89
all 9762
imp 9763 89
imp 9764 89
imp 9759 9765
imp 9766 89
imp 9767 89
imp 3541 9768
imp 9769 89
imp 9770 89
imp 247 9771
imp 9772 89
imp 9773 89
all 9774
imp 9775 89
imp 9776 89
all 9777
imp 9778 89
imp 9779 8431
imp 9780 89
imp 9781 89
imp 9755 9782
imp 9783 89
imp 9784 89
all 9785
imp 9786 89
imp 9787 89
all 9788
imp 9789 89
imp 9790 89
all 9791
imp 9792 89
imp 9793 89
all 9794
imp 9795 89
imp 9754 9796
imp 9797 89
imp 9750 9798
imp 9799 89
imp 9800 2253
imp 9801 89
imp 9802 89
imp 1548 9803
imp 9804 89
imp 9805 89
all 9806
imp 9807 89
imp 9808 89
all 9809
imp 9810 89
imp 2251 2209
imp 1104 9812
imp 9811 9813
all 9814
all 9815
= 7217 583
imp 9817 89
all 9818
imp 9819 89
imp 9820 191
= 1114 904
imp 9822 89
all 9823
imp 9824 89
= 1119 1129
= 912 3770
imp 9827 89
all 9828
imp 9829 89
+ 3775 435
= 17 9831
imp 9832 89
all 9833
imp 9834 89
imp 9835 89
imp 9830 9836
imp 9837 89
imp 9838 89
imp 3767 9839
imp 9840 89
imp 9841 89
imp 247 9842
imp 9843 89
imp 9844 89
all 9845
imp 9846 89
imp 9847 89
all 9848
imp 9849 89
imp 9850 2230
imp 9851 89
imp 9852 89
imp 9826 9853
imp 9854 89
imp 9855 89
all 9856
imp 9857 89
imp 9858 89
all 9859
imp 9860 89
imp 9861 89
all 9862
imp 9863 89
imp 9864 89
all 9865
imp 9866 89
imp 9825 9867
imp 9868 89
imp 9821 9869
imp 9870 89
imp 9871 2253
imp 9872 89
imp 9873 89
imp 1104 9874
imp 9875 89
imp 9876 89
all 9877
imp 9878 89
imp 9879 89
all 9880
imp 9881 89
= 6970 127
imp 9883 89
all 9884
imp 9885 89
imp 9886 191
= 128 761
imp 9888 89
all 9889
imp 9890 89
= 1477 1045
imp 9709 2268
imp 9893 89
imp 9894 89
imp 9892 9895
imp 9896 89
imp 9897 89
all 9898
imp 9899 89
imp 9900 89
all 9901
imp 9902 89
imp 9903 89
all 9904
imp 9905 89
imp 9906 89
all 9907
imp 9908 89
imp 9891 9909
imp 9910 89
imp 9887 9911
imp 9912 89
imp 9913 2209
imp 2126 9914
imp 9882 9915
all 9916
all 9917
all 9918
spec 2296 112 3649
spec 9919 17 9920
spec 9816 5 9921
spec 9745 1 9922
spec 2292 0 9923
mp 9675 9924 3649
mp 1412 9925 3649
= 912 5
imp 9927 89
all 9928
imp 9929 89
imp 9930 900
= 8 435
imp 9932 89
all 9933
imp 9934 89
= 902 761
imp 1513 1018
imp 9937 89
imp 9938 89
imp 9936 9939
imp 9940 89
imp 9941 89
all 9942
imp 9943 89
imp 9944 89
all 9945
imp 9946 89
imp 9947 89
all 9948
imp 9949 89
imp 9950 89
all 9951
imp 9952 89
imp 9935 9953
imp 9954 89
imp 9931 9955
imp 9956 89
imp 9930 9957
spec 1041 112 3649
spec 9958 17 9959
mp 1775 9960 3649
mp 9664 9926 9961
subst 9167 9637 0 9639 9962
mp 1471 3649 9963
intro 9964
gen 9965
mp 9635 9636 9966
intro 9967
dne 9968
intro 9969
intro 9970
gen 9971
gen 9972
gen 9973
mp 3166 9633 9974
intro 9975
imp 2356 89
all 9977
= 25 435
imp 9979 89
all 9980
imp 9981 89
imp 9982 431
= 2148 17
imp 9984 89
all 9985
imp 9986 89
imp 9987 191
imp 9988 89
imp 9983 9989
imp 9990 89
imp 9991 89
all 9992
imp 9993 89
spec 898 17 3649
spec 9994 5 9995
imp 1476 1777
= 2148 127
imp 9998 89
all 9999
imp 10000 89
imp 10001 191
imp 10002 89
imp 9997 10003
imp 10004 89
= 25 18
= 13 42
= 5 17
imp 10007 10008
spec 46 1 3649
spec 45 5 10010
spec 10009 17 10011
= 135 1
= 1 2057
refl 18
law 10015
subst 10014 18 112 3649 10016
mp 2352 3649 3649
intro 10018
intro 10019
mp 2355 3649 10020
intro 10021
dne 10022
spec 1778 5 3649
mp 2346 10024 3649
intro 10025
mp 1780 10023 10026
subst 10013 112 18 10017 10027
mp 10006 10012 10028
subst 10005 1 5 10029 3649
mp 2351 3649 10030
intro 10031
gen 10032
mp 9978 9996 10033
intro 10034
dne 10035
intro 10036
gen 10037
gen 10038
gen 10039
mp 3150 9976 10040
intro 10041
imp 1009 89
all 10043
spec 888 17 3649
* 2788 5
= 17 10046
imp 3127 89
all 10048
= 1107 17
imp 10050 89
all 10051
imp 10052 89
imp 10053 191
= 25 590
imp 10055 89
all 10056
imp 10057 89
= 1043 904
imp 1157 1745
imp 10060 89
imp 10061 89
imp 10059 10062
imp 10063 89
imp 10064 89
all 10065
imp 10066 89
imp 10067 89
all 10068
imp 10069 89
imp 10070 89
all 10071
imp 10072 89
imp 10073 89
all 10074
imp 10075 89
imp 10058 10076
imp 10077 89
imp 10054 10078
imp 10079 89
imp 10080 89
all 10081
imp 10082 89
spec 2051 127 3649
spec 10083 112 10084
* 2951 17
= 112 10086
+ 2921 1
= 10088 2802
imp 10089 89
all 10090
imp 10091 89
imp 10092 191
= 8064 2804
imp 10094 89
all 10095
imp 10096 89
= 8069 2814
= 912 8176
imp 10099 89
all 10100
imp 10101 89
+ 8181 435
= 17 10103
imp 10104 89
all 10105
imp 10106 89
imp 10107 89
imp 10102 10108
imp 10109 89
imp 10110 89
imp 8173 10111
imp 10112 89
imp 10113 89
imp 247 10114
imp 10115 89
imp 10116 89
all 10117
imp 10118 89
imp 10119 89
all 10120
imp 10121 89
imp 10122 8121
imp 10123 89
imp 10124 89
imp 10098 10125
imp 10126 89
imp 10127 89
all 10128
imp 10129 89
imp 10130 89
all 10131
imp 10132 89
imp 10133 89
all 10134
imp 10135 89
imp 10136 89
all 10137
imp 10138 89
imp 10097 10139
imp 10140 89
imp 10093 10141
imp 10142 89
imp 10143 89
all 10144
+ 8029 1
= 10146 17
imp 10147 89
all 10148
imp 10149 89
imp 10150 191
= 25 2962
imp 10152 89
all 10153
imp 10154 89
= 1043 2843
= 912 8358
imp 10157 89
all 10158
imp 10159 89
+ 8363 435
= 17 10161
imp 10162 89
all 10163
imp 10164 89
imp 10165 89
imp 10160 10166
imp 10167 89
imp 10168 89
imp 8355 10169
imp 10170 89
imp 10171 89
imp 247 10172
imp 10173 89
imp 10174 89
all 10175
imp 10176 89
imp 10177 89
all 10178
imp 10179 89
imp 10180 1745
imp 10181 89
imp 10182 89
imp 10156 10183
imp 10184 89
imp 10185 89
all 10186
imp 10187 89
imp 10188 89
all 10189
imp 10190 89
imp 10191 89
all 10192
imp 10193 89
imp 10194 89
all 10195
imp 10196 89
imp 10155 10197
imp 10198 89
imp 10151 10199
imp 10200 89
imp 10201 89
all 10202
imp 10203 89
spec 2051 2951 3649
spec 10204 2788 10205
* 2802 112
= 127 10207
= 435 1
* 634 17
* 10210 1
* 844 112
* 10212 5
= 10213 1
* 1 634
* 17 10215
* 5 844
* 112 10217
= 10218 1
* 5 2802
* 17 10220
* 2804 127
= 1 10222
* 2804 1
* 17 2804
* 112 10225
= 10224 10226
imp 1111 1471
imp 1157 2586
imp 10229 89
imp 10230 89
imp 1120 10231
imp 10232 89
imp 10233 89
all 10234
imp 10235 89
imp 10236 89
all 10237
imp 10238 89
imp 10239 89
all 10240
imp 10241 89
imp 10242 89
all 10243
imp 10244 89
imp 1118 10245
imp 10246 89
imp 10228 10247
imp 10248 89
imp 9800 5447
imp 10250 89
imp 10251 89
imp 1548 10252
imp 10253 89
imp 10254 89
all 10255
imp 10256 89
imp 10257 89
all 10258
imp 10259 89
= 7217 794
imp 10261 89
all 10262
imp 10263 89
imp 10264 191
= 3527 904
imp 10266 89
all 10267
imp 10268 89
= 3532 1129
imp 3569 1628
imp 10271 89
imp 10272 89
imp 9850 10273
imp 10274 89
imp 10275 89
imp 10270 10276
imp 10277 89
imp 10278 89
all 10279
imp 10280 89
imp 10281 89
all 10282
imp 10283 89
imp 10284 89
all 10285
imp 10286 89
imp 10287 89
all 10288
imp 10289 89
imp 10269 10290
imp 10291 89
imp 10265 10292
imp 10293 89
imp 10294 7146
imp 10295 89
imp 10296 89
imp 2178 10297
imp 10298 89
imp 10299 89
all 10300
imp 10301 89
imp 10302 89
all 10303
imp 10304 89
= 3072 1055
imp 10306 89
all 10307
imp 10308 89
+ 1060 583
= 17 10310
imp 10311 89
all 10312
imp 10313 89
imp 10314 89
imp 10309 10315
imp 10316 89
imp 10317 89
imp 1052 10318
imp 10319 89
imp 10320 89
imp 247 10321
imp 10322 89
imp 10323 89
all 10324
imp 10325 89
imp 10326 89
all 10327
imp 10328 89
= 127 324
imp 9730 10330
imp 10329 10331
imp 10305 10332
+ 1486 1
= 10334 904
imp 10335 89
all 10336
imp 10337 89
imp 10338 191
= 3753 1045
imp 10340 89
all 10341
imp 10342 89
= 3758 1158
= 912 3873
imp 10345 89
all 10346
imp 10347 89
+ 3878 435
= 17 10349
imp 10350 89
all 10351
imp 10352 89
imp 10353 89
imp 10348 10354
imp 10355 89
imp 10356 89
imp 3870 10357
imp 10358 89
imp 10359 89
imp 247 10360
imp 10361 89
imp 10362 89
all 10363
imp 10364 89
imp 10365 89
all 10366
imp 10367 89
imp 3795 1628
imp 10369 89
imp 10370 89
imp 10368 10371
imp 10372 89
imp 10373 89
imp 10344 10374
imp 10375 89
imp 10376 89
all 10377
imp 10378 89
imp 10379 89
all 10380
imp 10381 89
imp 10382 89
all 10383
imp 10384 89
imp 10385 89
all 10386
imp 10387 89
imp 10343 10388
imp 10389 89
imp 10339 10390
imp 10391 89
= 590 59
imp 10393 89
imp 10392 10394
imp 10395 89
imp 10396 89
imp 1194 10397
imp 10398 89
imp 10399 89
all 10400
imp 10401 89
imp 10402 89
all 10403
imp 10404 89
imp 9800 5446
imp 1548 10406
imp 10405 10407
all 10408
+ 1167 1
= 10410 1045
imp 10411 89
all 10412
imp 10413 89
imp 10414 191
= 3856 1166
imp 10416 89
all 10417
imp 10418 89
= 3861 1121
= 169 4382
imp 10421 89
all 10422
imp 10423 89
imp 10424 286
all 10425
all 10426
* 7224 5
s 10428
= 912 10429
imp 10430 89
all 10431
imp 10432 89
* 1 10429
+ 10434 435
= 17 10435
imp 10436 89
all 10437
imp 10438 89
imp 10439 89
imp 10433 10440
imp 10441 89
imp 10442 89
imp 10427 10443
imp 10444 89
imp 10445 89
imp 247 10446
imp 10447 89
imp 10448 89
all 10449
imp 10450 89
imp 10451 89
all 10452
imp 10453 89
imp 3898 1628
imp 10455 89
imp 10456 89
imp 10454 10457
imp 10458 89
imp 10459 89
imp 10420 10460
imp 10461 89
imp 10462 89
all 10463
imp 10464 89
imp 10465 89
all 10466
imp 10467 89
imp 10468 89
all 10469
imp 10470 89
imp 10471 89
all 10472
imp 10473 89
imp 10419 10474
imp 10475 89
imp 10415 10476
imp 10477 89
imp 10478 2253
imp 10479 89
imp 10480 89
imp 2511 10481
imp 10482 89
imp 10483 89
all 10484
imp 10485 89
imp 10486 89
all 10487
imp 10488 89
imp 10294 2209
imp 2178 10490
imp 10489 10491
all 10492
all 10493
+ 1130 1
= 10495 583
imp 10496 89
all 10497
imp 10498 89
imp 10499 191
= 1114 1129
imp 10501 89
all 10502
imp 10503 89
= 1119 3417
= 169 4564
imp 10506 89
all 10507
imp 10508 89
imp 10509 286
all 10510
all 10511
s 3863
* 10513 5
s 10514
= 912 10515
imp 10516 89
all 10517
imp 10518 89
* 1 10515
+ 10520 435
= 17 10521
imp 10522 89
all 10523
imp 10524 89
imp 10525 89
imp 10519 10526
imp 10527 89
imp 10528 89
imp 10512 10529
imp 10530 89
imp 10531 89
imp 247 10532
imp 10533 89
imp 10534 89
all 10535
imp 10536 89
imp 10537 89
all 10538
imp 10539 89
imp 10540 2230
imp 10541 89
imp 10542 89
imp 10505 10543
imp 10544 89
imp 10545 89
all 10546
imp 10547 89
imp 10548 89
all 10549
imp 10550 89
imp 10551 89
all 10552
imp 10553 89
imp 10554 89
all 10555
imp 10556 89
imp 10504 10557
imp 10558 89
imp 10500 10559
imp 10560 89
imp 10561 2253
imp 10562 89
imp 10563 89
imp 1104 10564
imp 10565 89
imp 10566 89
all 10567
imp 10568 89
imp 10569 89
all 10570
imp 10571 89
= 10334 127
imp 10573 89
all 10574
imp 10575 89
imp 10576 191
= 128 1045
imp 10578 89
all 10579
imp 10580 89
= 1477 1158
imp 10368 2268
imp 10583 89
imp 10584 89
imp 10582 10585
imp 10586 89
imp 10587 89
all 10588
imp 10589 89
imp 10590 89
all 10591
imp 10592 89
imp 10593 89
all 10594
imp 10595 89
imp 10596 89
all 10597
imp 10598 89
imp 10581 10599
imp 10600 89
imp 10577 10601
imp 10602 89
imp 10603 2209
imp 2126 10604
imp 10572 10605
all 10606
all 10607
all 10608
spec 2296 583 3649
spec 10609 435 10610
spec 10494 112 10611
spec 10409 17 10612
spec 10333 5 10613
mp 10260 10614 3649
mp 940 10615 3649
mp 10249 10616 3649
subst 3981 112 69 10617 7375
* 2804 419
= 10619 1
* 5 7395
+ 7924 10621
= 1 10226
= 10226 1
+ 5 7495
* 17 10625
+ 17 7497
* 112 10627
= 10628 1
* 17 7495
+ 69 10630
* 112 7497
+ 419 10632
= 10633 1
+ 7924 10630
* 17 112
+ 10636 10632
+ 10636 1
= 10637 10638
= 10632 1
* 7924 583
* 10636 1
* 17 324
= 10642 10643
spec 7447 17 7448
spec 10644 583 10645
* 69 583
* 419 590
= 10648 7488
* 1 112
= 324 10650
spec 66 17 3649
spec 10651 5 10652
refl 10647
law 10654
subst 10649 69 7924 10653 10655
= 1 10648
* 419 1
* 112 70
= 10658 10659
* 4643 1
* 127 59
= 10661 10662
all 10663
spec 86 17 3649
spec 10664 5 10665
spec 10660 583 10666
subst 10657 10647 10630 10667 10655
subst 10640 10647 10641 10656 10668
subst 10640 10641 10621 10646 10669
refl 10635
law 10671
subst 10639 10630 10621 10670 10672
+ 1 10632
= 10633 10674
refl 10631
law 10676
subst 10675 69 7924 10653 10677
subst 10634 10635 10622 10673 10678
* 112 25
+ 419 324
= 10680 10681
* 127 8
* 127 1
+ 4643 10684
= 10683 10685
all 10686
spec 74 17 3649
spec 10687 5 10688
spec 10682 7495 10689
subst 10629 10631 10622 10679 10690
= 10226 324
= 10225 1
* 5 6713
+ 51 590
* 17 10695
= 10696 1
* 5 51
+ 10698 7495
* 17 51
+ 10700 7497
+ 1 7497
= 10701 10702
spec 53 5 3649
refl 10699
law 10705
subst 10703 10698 5 10704 10706
* 17 302
+ 10700 70
= 10708 10709
* 112 8
+ 148 324
= 10711 10712
all 10713
spec 74 5 3649
spec 10714 51 10715
spec 10710 583 10716
subst 10697 10699 10625 10707 10717
= 10225 70
refl 10220
law 10720
subst 10719 2802 6713 6731 10721
subst 10693 10694 10625 10718 10722
refl 10221
law 10724
subst 10692 10220 10625 10723 10725
subst 10624 10626 10622 10691 10726
subst 10623 10221 10622 10727 10725
* 6713 7924
* 10695 10636
= 10730 1
* 51 7924
* 583 7924
+ 10732 10733
* 51 10636
* 590 10636
+ 10735 10736
= 10737 1
+ 7924 10733
+ 10636 10736
= 10740 10638
= 10736 1
* 5 5883
* 590 112
* 17 10744
= 10745 70
spec 7489 17 7490
refl 10743
law 10748
subst 10746 5883 7395 10747 10749
* 7495 17
spec 7500 17 7501
* 7503 17
* 7505 112
= 10754 10650
refl 10753
law 10756
subst 10755 7503 7495 7508 10757
= 1 10754
spec 7515 17 7522
subst 10759 10753 10733 10760 10757
subst 10742 10753 10751 10758 10761
subst 10742 10751 10743 10752 10762
subst 10742 10743 10621 10750 10763
refl 10739
law 10765
subst 10741 10733 10621 10764 10766
+ 1 10736
= 10737 10768
spec 56 7924 3649
refl 10734
law 10771
subst 10769 10732 7924 10770 10772
subst 10738 10739 10622 10767 10773
* 10695 1
+ 55 7487
= 10775 10776
spec 7935 583 7936
spec 10777 7924 10778
subst 10731 10734 10622 10774 10779
* 6713 69
* 10695 419
= 10782 10775
refl 10781
law 10784
subst 10783 69 7924 10653 10785
* 1 419
= 10619 10787
* 2802 69
refl 10789
law 10790
subst 10788 2802 6713 6731 10791
subst 10620 10781 10729 10786 10792
subst 10620 10729 10622 10780 10793
subst 10620 10622 10221 10728 10794
subst 10227 69 112 10618 10795
refl 10207
law 10797
subst 10223 10207 10221 10796 10798
= 10218 324
= 10217 1
* 1 2951
= 10220 1
* 2802 5
* 2804 17
= 10805 1
= 1 10225
subst 10807 10220 10625 10723 10721
* 6713 5
* 10695 17
= 10810 1
+ 233 7503
+ 7923 7505
= 10813 1
+ 5 7503
+ 17 7505
= 10816 25
refl 10815
law 10818
subst 10817 7503 7495 7508 10819
+ 1 7505
= 10813 10821
refl 10812
law 10823
subst 10822 233 5 7928 10824
subst 10814 10815 10625 10820 10825
spec 10777 5 10778
subst 10811 10812 10625 10826 10827
= 10805 7815
refl 10804
law 10830
subst 10829 2802 6713 6731 10831
subst 10806 10809 10625 10828 10832
subst 10806 10625 10220 10808 10833
= 1 10805
imp 9679 2380
imp 2511 2388
imp 10837 89
imp 10838 89
imp 9709 10839
imp 10840 89
imp 10841 89
imp 9685 10842
imp 10843 89
imp 10844 89
all 10845
imp 10846 89
imp 10847 89
all 10848
imp 10849 89
imp 10850 89
all 10851
imp 10852 89
imp 10853 89
all 10854
imp 10855 89
imp 9684 10856
imp 10857 89
imp 10836 10858
imp 10859 89
= 10146 2804
imp 10861 89
all 10862
imp 10863 89
imp 10864 191
= 8159 2962
imp 10866 89
all 10867
imp 10868 89
= 8164 2843
imp 10180 8204
imp 10871 89
imp 10872 89
imp 10870 10873
imp 10874 89
imp 10875 89
all 10876
imp 10877 89
imp 10878 89
all 10879
imp 10880 89
imp 10881 89
all 10882
imp 10883 89
imp 10884 89
all 10885
imp 10886 89
imp 10869 10887
imp 10888 89
imp 10865 10889
imp 10890 89
* 1 2802
= 10805 10892
imp 10891 10893
imp 10860 10894
imp 9749 1471
imp 9779 5418
imp 10897 89
imp 10898 89
imp 9755 10899
imp 10900 89
imp 10901 89
all 10902
imp 10903 89
imp 10904 89
all 10905
imp 10906 89
imp 10907 89
all 10908
imp 10909 89
imp 10910 89
all 10911
imp 10912 89
imp 9754 10913
imp 10914 89
imp 10896 10915
imp 10916 89
+ 2852 1
= 10918 2962
imp 10919 89
all 10920
imp 10921 89
imp 10922 191
= 8317 2851
imp 10924 89
all 10925
imp 10926 89
= 8322 2806
+ 3534 51
= 169 10929
imp 10930 89
all 10931
imp 10932 89
imp 10933 286
all 10934
all 10935
s 8166
* 10937 5
s 10938
= 912 10939
imp 10940 89
all 10941
imp 10942 89
* 1 10939
+ 10944 435
= 17 10945
imp 10946 89
all 10947
imp 10948 89
imp 10949 89
imp 10943 10950
imp 10951 89
imp 10952 89
imp 10936 10953
imp 10954 89
imp 10955 89
imp 247 10956
imp 10957 89
imp 10958 89
all 10959
imp 10960 89
imp 10961 89
all 10962
imp 10963 89
imp 10964 8386
imp 10965 89
imp 10966 89
imp 10928 10967
imp 10968 89
imp 10969 89
all 10970
imp 10971 89
imp 10972 89
all 10973
imp 10974 89
imp 10975 89
all 10976
imp 10977 89
imp 10978 89
all 10979
imp 10980 89
imp 10927 10981
imp 10982 89
imp 10923 10983
imp 10984 89
* 2962 5
* 1 2804
= 10986 10987
imp 10985 10988
imp 10917 10989
all 10990
= 7217 112
imp 10992 89
all 10993
imp 10994 89
imp 10995 1471
= 113 904
imp 10997 89
all 10998
imp 10999 89
= 1781 1129
imp 9850 1833
imp 11002 89
imp 11003 89
imp 11001 11004
imp 11005 89
imp 11006 89
all 11007
imp 11008 89
imp 11009 89
all 11010
imp 11011 89
imp 11012 89
all 11013
imp 11014 89
imp 11015 89
all 11016
imp 11017 89
imp 11000 11018
imp 11019 89
imp 10996 11020
imp 11021 89
+ 2815 1
= 11023 2791
imp 11024 89
all 11025
imp 11026 89
imp 11027 191
= 2797 2814
imp 11029 89
all 11030
imp 11031 89
= 2803 3001
+ 3760 51
= 169 11034
imp 11035 89
all 11036
imp 11037 89
imp 11038 286
all 11039
all 11040
s 8348
* 11042 5
s 11043
= 912 11044
imp 11045 89
all 11046
imp 11047 89
* 1 11044
+ 11049 435
= 17 11050
imp 11051 89
all 11052
imp 11053 89
imp 11054 89
imp 11048 11055
imp 11056 89
imp 11057 89
imp 11041 11058
imp 11059 89
imp 11060 89
imp 247 11061
imp 11062 89
imp 11063 89
all 11064
imp 11065 89
imp 11066 89
all 11067
imp 11068 89
imp 11069 2882
imp 11070 89
imp 11071 89
imp 11033 11072
imp 11073 89
imp 11074 89
all 11075
imp 11076 89
imp 11077 89
all 11078
imp 11079 89
imp 11080 89
all 11081
imp 11082 89
imp 11083 89
all 11084
imp 11085 89
imp 11032 11086
imp 11087 89
imp 11028 11088
imp 11089 89
* 2851 5
= 11091 2906
imp 11090 11092
imp 11022 11093
all 11094
all 11095
spec 2912 583 3649
spec 11096 435 11097
spec 10991 5 11098
spec 10895 1 11099
mp 10249 11100 3649
mp 10143 11101 3649
subst 10835 10804 10802 11102 10831
subst 10803 10804 10220 10834 11103
+ 1 7562
= 1 10220
* 1 6775
= 10694 1
+ 52 7562
+ 1 7495
= 10699 11110
spec 53 1 3649
refl 11109
law 11113
subst 11111 52 1 11112 11114
* 5 302
+ 10698 59
= 11116 11117
spec 74 1 3649
spec 73 51 11119
spec 11118 435 11120
subst 11108 11109 11105 11115 11121
= 10220 59
+ 1 583
= 1114 11124
spec 15 435 3649
spec 11125 51 11126
refl 10802
law 11128
subst 11123 2951 6775 11127 11129
subst 10803 11107 11105 11122 11130
subst 11106 10802 11105 11131 11129
= 10217 59
= 844 1
= 1 2802
= 2802 1
s 5237
= 11137 193
add0 435
law 11139
refl 6804
law 11141
subst 11138 2678 435 11140 11142
addS 435 0
law 11144
subst 11136 6804 634 11143 11145
refl 2951
law 11147
subst 11135 2951 634 11146 11148
subst 11134 2951 6775 11127 11149
refl 10215
law 11151
subst 11133 634 6775 11150 11152
subst 10801 11107 11105 11122 11153
subst 10801 11105 10802 11132 11154
subst 10801 10802 10220 11104 11155
refl 10216
law 11157
subst 10800 10215 10220 11156 11158
subst 10219 10221 10207 10799 11159
* 1 7552
+ 7815 11161
= 1 10218
* 17 11105
* 112 10625
= 11165 1
* 17 7562
+ 70 11167
* 112 7495
+ 148 11169
= 11170 1
+ 7815 11167
* 5 112
+ 11173 11169
+ 11173 1
= 11174 11175
= 11169 1
* 7815 435
* 11173 1
* 5 324
= 11179 11180
spec 86 1 3649
spec 85 17 11182
spec 11181 435 11183
* 70 435
* 148 583
= 11186 7454
spec 10651 1 10652
refl 11185
law 11189
subst 11187 70 7815 11188 11190
= 1 11186
spec 10664 1 10665
spec 7446 435 11193
subst 11192 11185 11167 11194 11190
subst 11177 11185 11178 11191 11195
subst 11177 11178 11161 11184 11196
refl 11172
law 11198
subst 11176 11167 11161 11197 11199
+ 1 11169
= 11170 11201
refl 11168
law 11203
subst 11202 70 7815 11188 11204
subst 11171 11172 11162 11200 11205
spec 10687 1 10688
spec 10713 7562 11207
subst 11166 11168 11162 11206 11208
subst 10800 10215 11105 11154 11158
subst 10219 11164 11162 11209 11210
subst 11163 10216 11162 11211 11158
+ 17 7552
* 11213 1
* 112 583
+ 112 11215
* 11216 5
= 11217 1
+ 70 7553
* 11215 5
+ 148 11220
= 11221 1
+ 7815 7553
+ 11173 11220
= 11224 11175
= 11220 1
* 112 7503
= 11227 324
spec 7601 1 7602
refl 7554
law 11230
subst 11228 3947 7562 11229 11231
* 11215 1
* 112 6944
= 11233 11234
spec 10664 435 10665
spec 11235 1 11236
subst 11226 7554 11167 11232 11237
subst 11226 11167 11161 11197 11238
refl 11223
law 11240
subst 11225 7553 11161 11239 11241
+ 1 11220
= 11221 11243
refl 11219
law 11245
subst 11244 70 7815 11188 11246
subst 11222 11223 11162 11242 11247
* 11216 1
+ 324 11233
= 11249 11250
+ 127 5
* 11252 1
+ 10684 59
= 11253 11254
all 11255
spec 80 17 3649
spec 11256 7552 11257
spec 11251 1 11258
subst 11218 11219 11162 11248 11259
= 10213 64
= 10212 1
* 6775 17
* 6713 112
= 11264 1
+ 7923 7559
* 51 112
* 583 112
+ 11267 11268
= 11269 1
+ 17 7559
+ 112 11268
= 11272 113
spec 7601 17 7602
refl 11271
law 11275
subst 11273 7559 7552 11274 11276
+ 1 11268
= 11269 11278
spec 56 17 3649
refl 11266
law 11281
subst 11279 7923 17 11280 11282
subst 11270 11271 11213 11277 11283
* 6713 1
+ 55 6944
= 11285 11286
spec 7935 435 7936
spec 11287 17 11288
subst 11265 11266 11213 11284 11289
= 10212 10650
refl 10210
law 11292
subst 11291 634 6775 11150 11293
subst 11262 11263 11213 11290 11294
refl 10211
law 11296
subst 11261 10210 11213 11295 11297
subst 10214 11214 11162 11260 11298
subst 10214 11162 10216 11212 11299
subst 10214 10216 10207 11160 11300
* 913 435
s 11302
+ 11303 1
= 11304 8031
imp 11305 89
all 11306
imp 11307 89
+ 8036 11302
= 17 11309
imp 11310 89
all 11311
imp 11312 89
imp 11313 89
imp 11308 11314
imp 11315 89
imp 11316 89
imp 8028 11317
imp 11318 89
imp 11319 89
imp 247 11320
imp 11321 89
imp 11322 89
all 11323
imp 11324 89
imp 11325 89
all 11326
imp 11327 89
imp 10985 7146
imp 11329 89
imp 11330 89
imp 8309 11331
imp 11332 89
imp 11333 89
all 11334
imp 11335 89
imp 11336 89
all 11337
imp 11338 89
= 11023 2851
imp 11340 89
all 11341
imp 11342 89
imp 11343 191
+ 2851 1
= 11345 2814
imp 11346 89
all 11347
imp 11348 89
+ 2806 112
= 11350 3001
= 633 10939
imp 11352 89
all 11353
imp 11354 89
+ 10944 127
= 17 11356
imp 11357 89
all 11358
imp 11359 89
imp 11360 89
imp 11355 11361
imp 11362 89
imp 11363 89
imp 10936 11364
imp 11365 89
imp 11366 89
imp 247 11367
imp 11368 89
imp 11369 89
all 11370
imp 11371 89
imp 11372 89
all 11373
imp 11374 89
imp 11375 1628
imp 11376 89
imp 11377 89
imp 11069 11378
imp 11379 89
imp 11380 89
imp 11351 11381
imp 11382 89
imp 11383 89
all 11384
imp 11385 89
imp 11386 89
all 11387
imp 11388 89
imp 11389 89
all 11390
imp 11391 89
imp 11392 89
all 11393
imp 11394 89
imp 11349 11395
imp 11396 89
imp 11344 11397
imp 11398 89
imp 11399 10394
imp 11400 89
imp 11401 89
imp 3036 11402
imp 11403 89
imp 11404 89
all 11405
imp 11406 89
imp 11407 89
all 11408
imp 11409 89
* 1053 583
s 11411
+ 11412 1
= 11413 2854
imp 11414 89
all 11415
imp 11416 89
+ 2859 11411
= 17 11418
imp 11419 89
all 11420
imp 11421 89
imp 11422 89
imp 11417 11423
imp 11424 89
imp 11425 89
imp 2850 11426
imp 11427 89
imp 11428 89
imp 247 11429
imp 11430 89
imp 11431 89
all 11432
imp 11433 89
imp 11434 89
all 11435
imp 11436 89
* 10212 1
= 435 11438
imp 10891 11439
imp 11437 11440
imp 11410 11441
+ 3009 1
= 11443 2814
imp 11444 89
all 11445
imp 11446 89
imp 11447 191
+ 2814 1
= 11449 2843
imp 11450 89
all 11451
imp 11452 89
+ 3001 112
= 11454 2965
+ 3863 51
= 169 11456
imp 11457 89
all 11458
imp 11459 89
imp 11460 286
all 11461
all 11462
s 10929
* 11464 5
s 11465
= 912 11466
imp 11467 89
all 11468
imp 11469 89
* 1 11466
+ 11471 435
= 17 11472
imp 11473 89
all 11474
imp 11475 89
imp 11476 89
imp 11470 11477
imp 11478 89
imp 11479 89
imp 11463 11480
imp 11481 89
imp 11482 89
imp 247 11483
imp 11484 89
imp 11485 89
all 11486
imp 11487 89
imp 11488 89
all 11489
imp 11490 89
= 633 11044
imp 11492 89
all 11493
imp 11494 89
+ 11049 127
= 17 11496
imp 11497 89
all 11498
imp 11499 89
imp 11500 89
imp 11495 11501
imp 11502 89
imp 11503 89
imp 11041 11504
imp 11505 89
imp 11506 89
imp 247 11507
imp 11508 89
imp 11509 89
all 11510
imp 11511 89
imp 11512 89
all 11513
imp 11514 89
imp 11515 1628
imp 11516 89
imp 11517 89
imp 11491 11518
imp 11519 89
imp 11520 89
imp 11455 11521
imp 11522 89
imp 11523 89
all 11524
imp 11525 89
imp 11526 89
all 11527
imp 11528 89
imp 11529 89
all 11530
imp 11531 89
imp 11532 89
all 11533
imp 11534 89
imp 11453 11535
imp 11536 89
imp 11448 11537
imp 11538 89
= 761 59
imp 11540 89
imp 11539 11541
imp 11542 89
imp 11543 89
imp 8118 11544
imp 11545 89
imp 11546 89
all 11547
imp 11548 89
imp 11549 89
all 11550
imp 11551 89
imp 10985 7145
imp 8309 11553
imp 11552 11554
all 11555
+ 2973 1
= 11557 2843
imp 11558 89
all 11559
imp 11560 89
imp 11561 191
+ 2843 1
= 11563 2806
imp 11564 89
all 11565
imp 11566 89
+ 2965 112
= 11568 8166
+ 4382 51
= 169 11570
imp 11571 89
all 11572
imp 11573 89
imp 11574 286
all 11575
all 11576
s 11034
* 11578 5
s 11579
= 912 11580
imp 11581 89
all 11582
imp 11583 89
* 1 11580
+ 11585 435
= 17 11586
imp 11587 89
all 11588
imp 11589 89
imp 11590 89
imp 11584 11591
imp 11592 89
imp 11593 89
imp 11577 11594
imp 11595 89
imp 11596 89
imp 247 11597
imp 11598 89
imp 11599 89
all 11600
imp 11601 89
imp 11602 89
all 11603
imp 11604 89
= 633 11466
imp 11606 89
all 11607
imp 11608 89
+ 11471 127
= 17 11610
imp 11611 89
all 11612
imp 11613 89
imp 11614 89
imp 11609 11615
imp 11616 89
imp 11617 89
imp 11463 11618
imp 11619 89
imp 11620 89
imp 247 11621
imp 11622 89
imp 11623 89
all 11624
imp 11625 89
imp 11626 89
all 11627
imp 11628 89
imp 11629 1628
imp 11630 89
imp 11631 89
imp 11605 11632
imp 11633 89
imp 11634 89
imp 11569 11635
imp 11636 89
imp 11637 89
all 11638
imp 11639 89
imp 11640 89
all 11641
imp 11642 89
imp 11643 89
all 11644
imp 11645 89
imp 11646 89
all 11647
imp 11648 89
imp 11567 11649
imp 11650 89
imp 11562 11651
imp 11652 89
imp 11653 2253
imp 11654 89
imp 11655 89
imp 8201 11656
imp 11657 89
imp 11658 89
all 11659
imp 11660 89
imp 11661 89
all 11662
imp 11663 89
imp 11399 2209
imp 3036 11665
imp 11664 11666
all 11667
all 11668
+ 8174 1
= 11670 583
imp 11671 89
all 11672
imp 11673 89
imp 11674 191
= 1114 3001
imp 11676 89
all 11677
imp 11678 89
= 1119 8348
+ 4564 51
= 169 11681
imp 11682 89
all 11683
imp 11684 89
imp 11685 286
all 11686
all 11687
s 11456
* 11689 5
s 11690
= 912 11691
imp 11692 89
all 11693
imp 11694 89
* 1 11691
+ 11696 435
= 17 11697
imp 11698 89
all 11699
imp 11700 89
imp 11701 89
imp 11695 11702
imp 11703 89
imp 11704 89
imp 11688 11705
imp 11706 89
imp 11707 89
imp 247 11708
imp 11709 89
imp 11710 89
all 11711
imp 11712 89
imp 11713 89
all 11714
imp 11715 89
imp 11716 2230
imp 11717 89
imp 11718 89
imp 11680 11719
imp 11720 89
imp 11721 89
all 11722
imp 11723 89
imp 11724 89
all 11725
imp 11726 89
imp 11727 89
all 11728
imp 11729 89
imp 11730 89
all 11731
imp 11732 89
imp 11679 11733
imp 11734 89
imp 11675 11735
imp 11736 89
imp 11737 2253
imp 11738 89
imp 11739 89
imp 1104 11740
imp 11741 89
imp 11742 89
all 11743
imp 11744 89
imp 11745 89
all 11746
imp 11747 89
= 11443 127
imp 11749 89
all 11750
imp 11751 89
imp 11752 191
= 128 2843
imp 11754 89
all 11755
imp 11756 89
= 1477 2965
imp 11491 2268
imp 11759 89
imp 11760 89
imp 11758 11761
imp 11762 89
imp 11763 89
all 11764
imp 11765 89
imp 11766 89
all 11767
imp 11768 89
imp 11769 89
all 11770
imp 11771 89
imp 11772 89
all 11773
imp 11774 89
imp 11757 11775
imp 11776 89
imp 11753 11777
imp 11778 89
imp 11779 2209
imp 2126 11780
imp 11748 11781
all 11782
all 11783
all 11784
spec 2296 2802 3649
spec 11785 2951 11786
spec 11669 127 11787
spec 11556 10210 11788
spec 11442 1 11789
mp 11339 11790 3649
imp 582 286
all 11792
all 11793
s 2779
= 11413 11795
imp 11796 89
all 11797
imp 11798 89
* 1 11795
+ 11800 11411
= 17 11801
imp 11802 89
all 11803
imp 11804 89
imp 11805 89
imp 11799 11806
imp 11807 89
imp 11808 89
imp 11794 11809
imp 11810 89
imp 11811 89
imp 247 11812
imp 11813 89
imp 11814 89
all 11815
imp 11816 89
imp 11817 89
all 11818
imp 11819 89
subst 11135 2951 6775 11127 11148
subst 11134 6775 2951 11821 11150
= 736 1055
imp 11823 89
all 11824
imp 11825 89
+ 1060 112
= 17 11827
imp 11828 89
all 11829
imp 11830 89
imp 11831 89
imp 11826 11832
imp 11833 89
imp 11834 89
imp 1052 11835
imp 11836 89
imp 11837 89
imp 247 11838
imp 11839 89
imp 11840 89
all 11841
imp 11842 89
imp 11843 89
all 11844
imp 11845 89
* 1053 112
s 11847
+ 11848 1
= 11849 1933
imp 11850 89
all 11851
imp 11852 89
+ 1938 11847
= 17 11854
imp 11855 89
all 11856
imp 11857 89
imp 11858 89
imp 11853 11859
imp 11860 89
imp 11861 89
imp 1930 11862
imp 11863 89
imp 11864 89
imp 247 11865
imp 11866 89
imp 11867 89
all 11868
imp 11869 89
imp 11870 89
all 11871
imp 11872 89
imp 11846 11873
spec 884 435 3649
spec 11874 17 11875
mp 940 11876 3649
subst 11820 634 2951 11822 11877
mp 11328 11791 11878
mp 10143 11879 3649
subst 10209 10211 10207 11301 11880
mp 10208 3649 11881
intro 11882
gen 11883
mp 10145 10206 11884
intro 11885
dne 11886
mp 10087 3649 11887
intro 11888
gen 11889
mp 10049 10085 11890
intro 11891
dne 11892
mp 10047 3649 11893
intro 11894
gen 11895
mp 10044 10045 11896
intro 11897
dne 11898
intro 11899
intro 11900
gen 11901
gen 11902
gen 11903
gen 11904
mp 3146 10042 11905
intro 11906
* 2788 17
= 11908 1
* 632 17
= 11910 1
* 5 369
= 11912 1
+ 1 7815
* 5 2791
= 1 11915
= 11915 1
* 1 9569
* 5 8598
= 11919 1
+ 52 7815
+ 10698 11173
+ 1 11173
= 11922 11923
refl 11921
law 11925
subst 11924 52 1 11112 11926
spec 11118 17 11120
subst 11920 11921 11914 11927 11928
= 11915 59
refl 2906
law 11931
subst 11930 2905 9569 9593 11932
subst 11917 11918 11914 11929 11933
subst 11916 2906 11914 11934 11932
= 11912 59
refl 2780
law 11937
subst 11936 168 9569 9610 11938
subst 11913 11918 11914 11929 11939
subst 11913 11914 2906 11935 11940
imp 1470 2380
imp 1513 2391
imp 11943 89
imp 11944 89
imp 1478 11945
imp 11946 89
imp 11947 89
all 11948
imp 11949 89
imp 11950 89
all 11951
imp 11952 89
imp 11953 89
all 11954
imp 11955 89
imp 11956 89
all 11957
imp 11958 89
imp 1476 11959
imp 11960 89
imp 11942 11961
imp 11962 89
imp 1658 191
imp 1695 1631
imp 11965 89
imp 11966 89
imp 1660 11967
imp 11968 89
imp 11969 89
all 11970
imp 11971 89
imp 11972 89
all 11973
imp 11974 89
imp 11975 89
all 11976
imp 11977 89
imp 11978 89
all 11979
imp 11980 89
imp 638 11981
imp 11982 89
imp 11964 11983
imp 11984 89
* 1 369
= 11910 11986
imp 11985 11987
imp 11963 11988
imp 3076 1471
imp 3106 2181
imp 11991 89
imp 11992 89
imp 3082 11993
imp 11994 89
imp 11995 89
all 11996
imp 11997 89
imp 11998 89
all 11999
imp 12000 89
imp 12001 89
all 12002
imp 12003 89
imp 12004 89
all 12005
imp 12006 89
imp 3081 12007
imp 12008 89
imp 11990 12009
imp 12010 89
s 844
+ 12012 1
= 12013 634
imp 12014 89
all 12015
imp 12016 89
imp 12017 191
= 912 844
imp 12019 89
all 12020
imp 12021 89
= 9190 1053
= 912 3240
imp 12024 89
all 12025
imp 12026 89
+ 3245 435
= 17 12028
imp 12029 89
all 12030
imp 12031 89
imp 12032 89
imp 12027 12033
imp 12034 89
imp 12035 89
imp 3237 12036
imp 12037 89
imp 12038 89
imp 247 12039
imp 12040 89
imp 12041 89
all 12042
imp 12043 89
imp 12044 89
all 12045
imp 12046 89
imp 12047 9218
imp 12048 89
imp 12049 89
imp 12023 12050
imp 12051 89
imp 12052 89
all 12053
imp 12054 89
imp 12055 89
all 12056
imp 12057 89
imp 12058 89
all 12059
imp 12060 89
imp 12061 89
all 12062
imp 12063 89
imp 12022 12064
imp 12065 89
imp 12018 12066
imp 12067 89
* 1 632
= 1386 12069
imp 12068 12070
imp 12011 12071
all 12072
imp 8827 1471
= 113 590
imp 12075 89
all 12076
imp 12077 89
= 1781 904
imp 1157 1833
imp 12080 89
imp 12081 89
imp 12079 12082
imp 12083 89
imp 12084 89
all 12085
imp 12086 89
imp 12087 89
all 12088
imp 12089 89
imp 12090 89
all 12091
imp 12092 89
imp 12093 89
all 12094
imp 12095 89
imp 12078 12096
imp 12097 89
imp 12074 12098
imp 12099 89
+ 3174 1
= 12101 369
imp 12102 89
all 12103
imp 12104 89
imp 12105 191
= 1922 1521
= 912 8708
imp 12108 89
all 12109
imp 12110 89
+ 8713 435
= 17 12112
imp 12113 89
all 12114
imp 12115 89
imp 12116 89
imp 12111 12117
imp 12118 89
imp 12119 89
imp 8705 12120
imp 12121 89
imp 12122 89
imp 247 12123
imp 12124 89
imp 12125 89
all 12126
imp 12127 89
imp 12128 89
all 12129
imp 12130 89
imp 12131 1961
imp 12132 89
imp 12133 89
imp 12107 12134
imp 12135 89
imp 12136 89
all 12137
imp 12138 89
imp 12139 89
all 12140
imp 12141 89
imp 12142 89
all 12143
imp 12144 89
imp 12145 89
all 12146
imp 12147 89
imp 8822 12148
imp 12149 89
imp 12106 12150
imp 12151 89
= 983 2780
imp 12152 12153
imp 12100 12154
all 12155
all 12156
spec 2786 112 3649
spec 12157 17 12158
spec 12073 5 12159
spec 11989 1 12160
mp 1854 12161 3649
= 1654 5
imp 12163 89
all 12164
imp 12165 89
imp 12166 1471
= 8 634
imp 12168 89
all 12169
imp 12170 89
= 902 913
imp 975 1554
imp 12173 89
imp 12174 89
imp 1695 12175
imp 12176 89
imp 12177 89
imp 12172 12178
imp 12179 89
imp 12180 89
all 12181
imp 12182 89
imp 12183 89
all 12184
imp 12185 89
imp 12186 89
all 12187
imp 12188 89
imp 12189 89
all 12190
imp 12191 89
imp 12171 12192
imp 12193 89
imp 12167 12194
imp 12195 89
= 1 369
refl 168
law 12198
subst 12197 168 9569 9610 12199
subst 9595 9569 168 12200 9593
= 7 2788
imp 12202 89
all 12203
imp 12204 89
imp 12205 1471
+ 2788 1
= 12207 5
imp 12208 89
all 12209
imp 12210 89
+ 2804 112
= 12212 127
imp 8309 1554
imp 12214 89
imp 12215 89
imp 1268 12216
imp 12217 89
imp 12218 89
imp 12213 12219
imp 12220 89
imp 12221 89
all 12222
imp 12223 89
imp 12224 89
all 12225
imp 12226 89
imp 12227 89
all 12228
imp 12229 89
imp 12230 89
all 12231
imp 12232 89
imp 12211 12233
imp 12234 89
imp 12206 12235
imp 12236 89
= 1 632
refl 369
law 12239
subst 12238 369 8598 8617 12240
subst 8607 8598 369 12241 8603
subst 12237 2791 369 12242 3649
subst 12196 2905 168 12201 12243
mp 2778 12162 12244
subst 11911 2780 2906 11941 12245
+ 5 11173
= 1 11910
* 8598 5
* 6773 17
= 12250 1
+ 233 148
+ 7923 146
= 12253 1
+ 5 148
+ 17 146
= 12256 25
* 1 127
= 10684 12258
spec 66 112 3649
spec 12259 5 12260
refl 12255
law 12262
subst 12257 148 11173 12261 12263
+ 1 146
= 12253 12265
refl 12252
law 12267
subst 12266 233 5 7928 12268
subst 12254 12255 12247 12264 12269
* 6773 1
+ 55 10684
= 12271 12272
spec 7935 112 7936
spec 12273 5 12274
subst 12251 12252 12247 12270 12275
= 11910 7815
refl 2779
law 12278
subst 12277 369 8598 8617 12279
subst 11911 12249 12247 12276 12280
subst 12248 2779 12247 12281 12279
= 11908 7815
refl 2904
law 12284
subst 12283 2791 8598 8603 12285
subst 11909 12249 12247 12276 12286
subst 11909 12247 2779 12282 12287
subst 11909 2779 2906 12246 12288
intro 12289
intro 12290
gen 12291
gen 12292
gen 12293
gen 12294
mp 2913 11907 12295
intro 12296
imp 1775 89
imp 9930 89
imp 12299 9935
spec 1326 112 3649
spec 12300 17 12301
mp 12298 12302 3649
= 11910 11912
= 736 915
imp 12305 89
all 12306
imp 12307 89
+ 920 112
= 17 12309
imp 12310 89
all 12311
imp 12312 89
imp 12313 89
imp 12308 12314
imp 12315 89
imp 12316 89
imp 911 12317
imp 12318 89
imp 12319 89
imp 247 12320
imp 12321 89
imp 12322 89
all 12323
imp 12324 89
imp 12325 89
all 12326
imp 12327 89
imp 12328 89
all 12329
spec 888 127 3649
* 634 112
* 17 632
= 12332 12333
* 844 127
* 112 634
= 12335 12336
* 948 435
* 127 844
= 12338 12339
= 69 193
imp 12341 89
all 12342
= 59 0
imp 12344 89
spec 198 59 3649
= 0 59
= 0 1
imp 12348 89
imp 315 12349
spec 189 0 3649
spec 12350 59 12351
= 302 148
imp 12353 89
all 12354
imp 12355 89
imp 315 12356
imp 564 12357
spec 322 5 3649
spec 12358 1 12359
= 736 1523
imp 12361 89
all 12362
imp 12363 89
+ 1528 112
= 17 12365
imp 12366 89
all 12367
imp 12368 89
imp 12369 89
imp 12364 12370
imp 12371 89
imp 12372 89
imp 1520 12373
imp 12374 89
imp 12375 89
imp 247 12376
imp 12377 89
imp 12378 89
all 12379
imp 12380 89
imp 12381 89
all 12382
imp 12383 89
imp 12384 315
spec 1736 583 3649
spec 12385 5 12386
mp 1830 12387 3649
mp 311 12360 12388
= 736 950
imp 12390 89
all 12391
imp 12392 89
+ 955 112
= 17 12394
imp 12395 89
all 12396
imp 12397 89
imp 12398 89
imp 12393 12399
imp 12400 89
imp 12401 89
imp 947 12402
imp 12403 89
imp 12404 89
imp 247 12405
imp 12406 89
imp 12407 89
all 12408
imp 12409 89
imp 12410 89
all 12411
imp 12412 89
imp 12413 315
spec 1736 112 3649
spec 12414 1 12415
mp 1009 12416 3649
mp 315 12389 12417
mp 319 12352 12418
subst 3992 59 0 3649 4951
mp 12347 12419 12420
intro 12421
mp 12345 12346 12422
* 913 583
* 435 948
= 12424 12425
* 12424 193
* 12425 193
= 12427 12428
* 1053 590
* 12430 193
* 583 913
* 12432 193
= 12431 12433
= 12430 12432
imp 12434 12435
* 1521 761
* 12437 193
= 12438 221
= 12437 5
imp 12439 12440
all 12441
spec 229 12424 3649
spec 12442 12425 12443
spec 12436 1 12444
* 12430 1
* 12432 1
= 12446 12447
* 12430 419
= 12449 1
* 913 10647
* 12425 69
* 1053 10648
= 12453 1
* 913 112
* 1053 127
= 12456 1
* 948 17
* 12458 5
* 12459 435
* 12455 17
* 12461 583
= 12462 1
* 5 7552
* 17 7384
* 5 12465
+ 12464 12466
* 12432 419
= 1 12468
= 12468 1
+ 435 7384
* 12471 7924
* 583 761
+ 583 12473
* 12474 10636
= 12475 1
* 435 7924
* 7384 7924
+ 12477 12478
* 583 10636
* 12473 10636
+ 12480 12481
= 12482 1
+ 12464 12478
* 17 11215
+ 12485 12481
+ 12485 1
= 12486 12487
= 12481 1
* 5 7497
* 435 12490
* 112 761
* 17 12492
* 583 12493
= 12494 1
* 435 7497
* 5 12496
* 583 12492
* 17 12498
= 12499 70
= 12498 1
* 7552 590
spec 11235 590 11236
* 7559 590
* 11268 761
= 12505 7431
refl 12504
law 12507
subst 12506 7559 7552 11274 12508
= 1 12505
* 11268 1
* 583 324
= 12511 12512
spec 7693 17 7694
spec 12513 590 12514
subst 12510 12504 12496 12515 12508
subst 12501 12504 12502 12509 12516
subst 12501 12502 12465 12503 12517
refl 12497
law 12519
subst 12500 12496 12465 12518 12520
* 7391 7497
spec 7677 7497 7678
* 5881 7497
* 5883 12492
* 1 12492
= 12525 12526
refl 12524
law 12528
subst 12527 5881 7391 7603 12529
= 1 12525
spec 7689 7497 7695
subst 12531 12524 12491 12532 12529
subst 12495 12524 12522 12530 12533
subst 12495 12522 12497 12523 12534
subst 12495 12497 12466 12521 12535
* 590 7924
* 435 12537
* 761 10636
* 583 12539
= 12540 6944
= 12539 1
* 5 7505
* 761 112
* 17 12544
= 12545 70
spec 7432 17 7433
refl 12543
law 12548
subst 12546 7505 7497 12547 12549
* 7438 17
spec 7443 17 7449
* 6928 17
* 7452 112
= 12554 10650
refl 12553
law 12556
subst 12555 6928 7438 7456 12557
= 1 12554
spec 7463 17 7470
subst 12559 12553 12537 12560 12557
subst 12542 12553 12551 12558 12561
subst 12542 12551 12543 12552 12562
subst 12542 12543 12490 12550 12563
refl 12538
law 12565
subst 12541 12537 12490 12564 12566
* 12473 1
* 583 7430
= 12568 12569
spec 7693 590 7694
spec 12570 7924 12571
subst 12489 12538 12491 12567 12572
subst 12489 12491 12466 12536 12573
refl 12484
law 12575
subst 12488 12478 12466 12574 12576
+ 1 12481
= 12482 12578
= 12480 1
* 5 7559
* 17 11268
= 12582 70
refl 12581
law 12584
subst 12583 7559 7552 11274 12585
* 7391 17
spec 7677 17 7678
* 5881 17
* 5883 112
= 12590 10650
refl 12589
law 12592
subst 12591 5881 7391 7603 12593
= 1 12590
spec 7689 17 7695
subst 12595 12589 12477 12596 12593
subst 12580 12589 12587 12594 12597
subst 12580 12587 12581 12588 12598
subst 12580 12581 12464 12586 12599
refl 12479
law 12601
subst 12579 12477 12464 12600 12602
subst 12483 12484 12467 12577 12603
* 12474 1
+ 6944 12568
= 12605 12606
+ 590 5
* 12608 1
+ 7487 59
= 12609 12610
all 12611
spec 80 435 3649
spec 12612 7384 12613
spec 12607 7924 12614
subst 12476 12479 12467 12604 12615
* 12471 69
* 12474 419
= 12618 12605
refl 12617
law 12620
subst 12619 69 7924 10653 12621
= 12468 10787
= 12432 1
* 435 10695
+ 51 761
* 583 12626
= 12627 1
* 435 51
+ 12629 7384
* 583 51
+ 12631 12473
+ 1 12473
= 12632 12633
spec 53 435 3649
refl 12630
law 12636
subst 12634 12629 435 12635 12637
* 583 302
+ 12631 6944
= 12639 12640
spec 7730 51 7731
spec 12641 590 12642
subst 12628 12630 12471 12638 12643
= 12432 6944
= 913 1
spec 7617 51 7618
= 1 2962
= 2962 1
s 5231
= 5203 193
add0 590
law 12652
refl 12650
law 12654
subst 12651 5231 590 12653 12655
addS 590 0
law 12657
subst 12649 12650 948 12656 12658
refl 2804
law 12660
subst 12648 2804 948 12659 12661
subst 12646 2804 10695 12647 12662
refl 12425
law 12664
subst 12645 948 10695 12663 12665
subst 12624 12625 12471 12644 12666
refl 12452
law 12668
subst 12623 12425 12471 12667 12669
subst 12470 12617 12472 12622 12670
subst 12470 12472 12467 12616 12671
subst 12469 12452 12467 12672 12669
+ 7924 12490
* 12674 435
+ 10636 12493
* 12676 583
= 12677 1
* 7924 435
* 12490 435
+ 12679 12680
* 10636 583
* 12493 583
+ 12682 12683
= 12684 1
+ 12464 12680
+ 12485 12683
= 12687 12487
= 12683 1
* 7497 435
* 5 12690
* 12492 583
* 17 12692
= 12693 70
= 12692 1
* 17 7425
* 112 7427
= 12697 324
refl 12696
law 12699
subst 12698 7425 7384 7434 12700
* 12492 1
* 112 7430
= 12702 12703
spec 10664 590 10665
spec 12704 435 12705
subst 12695 12696 12465 12701 12706
refl 12691
law 12708
subst 12694 12690 12465 12707 12709
* 12493 1
* 17 12702
= 12711 12712
spec 7447 7497 7448
spec 12713 435 12714
subst 12689 12691 12466 12710 12715
refl 12686
law 12717
subst 12688 12680 12466 12716 12718
+ 1 12683
= 12684 12720
spec 10644 435 10645
refl 12681
law 12723
subst 12721 12679 12464 12722 12724
subst 12685 12686 12467 12719 12725
* 12676 1
+ 10642 12711
= 12727 12728
* 112 127
+ 12730 5
* 12731 1
* 12730 1
+ 12733 59
= 12732 12734
all 12735
spec 80 7924 3649
spec 12736 12490 12737
spec 12729 435 12738
subst 12678 12681 12467 12726 12739
= 12462 7454
= 12461 1
* 10627 5
+ 112 12492
* 12744 17
= 12745 1
* 7497 5
+ 69 12747
* 12492 17
+ 419 12749
= 12750 1
+ 7924 12747
+ 10636 12749
= 12753 10638
= 12749 1
* 17 7438
* 112 7440
= 12757 1
* 7924 590
spec 10644 590 10645
* 69 590
* 419 761
= 12762 7431
refl 12761
law 12764
subst 12763 69 7924 10653 12765
= 1 12762
spec 10660 590 10666
subst 12767 12761 12756 12768 12765
subst 12758 12761 12759 12766 12769
subst 12758 12759 12490 12760 12770
* 17 6928
* 112 7452
= 12773 324
refl 12772
law 12775
subst 12774 6928 7438 7456 12776
spec 12704 5 12705
subst 12755 12772 12756 12777 12778
subst 12755 12756 12490 12771 12779
refl 12752
law 12781
subst 12754 12747 12490 12780 12782
+ 1 12749
= 12750 12784
refl 12748
law 12786
subst 12785 69 7924 10653 12787
subst 12751 12752 12674 12783 12788
* 12744 1
+ 324 12702
= 12790 12791
spec 11256 7497 11257
spec 12792 5 12793
subst 12746 12748 12674 12789 12794
= 12461 7815
= 12455 1
* 12626 112
= 12798 1
+ 11267 12544
= 12800 1
+ 112 12544
= 12802 113
refl 10816
law 12804
subst 12803 7505 7497 12547 12805
+ 1 12544
= 12800 12807
refl 10813
law 12809
subst 12808 7923 17 11280 12810
subst 12801 10816 10627 12806 12811
* 12626 1
+ 55 7430
= 12813 12814
spec 7935 590 7936
spec 12815 17 12816
subst 12799 10813 10627 12812 12817
= 12455 10650
refl 12458
law 12820
subst 12819 948 10695 12663 12821
subst 12797 10810 10627 12818 12822
refl 12459
law 12824
subst 12796 12458 10627 12823 12825
subst 12742 12743 12674 12795 12826
refl 12460
law 12828
subst 12741 12459 12674 12827 12829
subst 12463 12675 12467 12740 12830
subst 12463 12467 12452 12673 12831
= 1 12462
* 1521 435
s 12834
+ 12835 1
= 12836 1599
imp 12837 89
all 12838
imp 12839 89
+ 1604 12834
= 17 12841
imp 12842 89
all 12843
imp 12844 89
imp 12845 89
imp 12840 12846
imp 12847 89
imp 12848 89
imp 1596 12849
imp 12850 89
imp 12851 89
imp 247 12852
imp 12853 89
imp 12854 89
all 12855
imp 12856 89
imp 12857 89
all 12858
imp 12859 89
* 1486 583
s 12861
+ 12862 1
= 12863 1670
imp 12864 89
all 12865
imp 12866 89
+ 1675 12861
= 17 12868
imp 12869 89
all 12870
imp 12871 89
imp 12872 89
imp 12867 12873
imp 12874 89
imp 12875 89
imp 1667 12876
imp 12877 89
imp 12878 89
imp 247 12879
imp 12880 89
imp 12881 89
all 12882
imp 12883 89
imp 12884 89
all 12885
imp 12886 89
+ 948 127
= 12888 913
+ 1931 1
= 12890 913
imp 12891 89
all 12892
imp 12893 89
= 435 0
imp 12894 12895
= 6970 1053
imp 12897 89
all 12898
imp 12899 89
= 6975 1167
= 912 7089
imp 12902 89
all 12903
imp 12904 89
+ 7094 435
= 17 12906
imp 12907 89
all 12908
imp 12909 89
imp 12910 89
imp 12905 12911
imp 12912 89
imp 12913 89
imp 7086 12914
imp 12915 89
imp 12916 89
imp 247 12917
imp 12918 89
imp 12919 89
all 12920
imp 12921 89
imp 12922 89
all 12923
imp 12924 89
* 59 794
= 12926 17
imp 12927 89
imp 1009 12928
imp 12929 89
imp 12930 89
imp 7011 12931
imp 12932 89
imp 12933 89
imp 12925 12934
imp 12935 89
imp 12936 89
imp 12901 12937
imp 12938 89
imp 12939 89
all 12940
imp 12941 89
imp 12942 89
all 12943
imp 12944 89
imp 12945 89
all 12946
imp 12947 89
imp 12948 89
all 12949
imp 12950 89
imp 12900 12951
imp 12952 89
imp 12896 12953
imp 12954 89
+ 1597 1
= 12956 1053
imp 12957 89
all 12958
imp 12959 89
= 583 0
imp 12960 12961
= 7073 1521
imp 12963 89
all 12964
imp 12965 89
= 7078 1130
= 912 7234
imp 12968 89
all 12969
imp 12970 89
+ 7239 435
= 17 12972
imp 12973 89
all 12974
imp 12975 89
imp 12976 89
imp 12971 12977
imp 12978 89
imp 12979 89
imp 7231 12980
imp 12981 89
imp 12982 89
imp 247 12983
imp 12984 89
imp 12985 89
all 12986
imp 12987 89
imp 12988 89
all 12989
imp 12990 89
* 59 904
= 12992 17
imp 12993 89
imp 1009 12994
imp 12995 89
imp 12996 89
imp 7114 12997
imp 12998 89
imp 12999 89
imp 12991 13000
imp 13001 89
imp 13002 89
imp 12967 13003
imp 13004 89
imp 13005 89
all 13006
imp 13007 89
imp 13008 89
all 13009
imp 13010 89
imp 13011 89
all 13012
imp 13013 89
imp 13014 89
all 13015
imp 13016 89
imp 12966 13017
imp 13018 89
imp 12962 13019
imp 13020 89
+ 913 435
= 13022 1053
* 1167 590
s 13024
+ 13025 1
= 13026 3240
imp 13027 89
all 13028
imp 13029 89
+ 3245 13024
= 17 13031
imp 13032 89
all 13033
imp 13034 89
imp 13035 89
imp 13030 13036
imp 13037 89
imp 13038 89
imp 3237 13039
imp 13040 89
imp 13041 89
imp 247 13042
imp 13043 89
imp 13044 89
all 13045
imp 13046 89
imp 13047 89
all 13048
imp 13049 89
* 12455 1
* 13051 583
= 13052 12456
imp 12328 13053
imp 12887 13054
imp 13050 13055
imp 13023 13056
imp 13021 13057
+ 1668 1
= 13059 1521
imp 13060 89
all 13061
imp 13062 89
= 590 0
imp 13063 13064
= 7217 1486
imp 13066 89
all 13067
imp 13068 89
= 7222 3230
= 169 10513
imp 13071 89
all 13072
imp 13073 89
imp 13074 286
all 13075
all 13076
s 3871
* 13078 5
s 13079
= 912 13080
imp 13081 89
all 13082
imp 13083 89
* 1 13080
+ 13085 435
= 17 13086
imp 13087 89
all 13088
imp 13089 89
imp 13090 89
imp 13084 13091
imp 13092 89
imp 13093 89
imp 13077 13094
imp 13095 89
imp 13096 89
imp 247 13097
imp 13098 89
imp 13099 89
all 13100
imp 13101 89
imp 13102 89
all 13103
imp 13104 89
* 59 1045
= 13106 17
imp 13107 89
imp 1009 13108
imp 13109 89
imp 13110 89
imp 7259 13111
imp 13112 89
imp 13113 89
imp 13105 13114
imp 13115 89
imp 13116 89
imp 13070 13117
imp 13118 89
imp 13119 89
all 13120
imp 13121 89
imp 13122 89
all 13123
imp 13124 89
imp 13125 89
all 13126
imp 13127 89
imp 13128 89
all 13129
imp 13130 89
imp 13069 13131
imp 13132 89
imp 13065 13133
imp 13134 89
+ 1053 583
= 13136 1521
* 1130 761
s 13138
+ 13139 1
= 13140 8708
imp 13141 89
all 13142
imp 13143 89
+ 8713 13138
= 17 13145
imp 13146 89
all 13147
imp 13148 89
imp 13149 89
imp 13144 13150
imp 13151 89
imp 13152 89
imp 8705 13153
imp 13154 89
imp 13155 89
imp 247 13156
imp 13157 89
imp 13158 89
all 13159
imp 13160 89
imp 13161 89
all 13162
imp 13163 89
* 59 590
= 13165 12834
imp 11846 13166
imp 3265 13167
imp 13164 13168
imp 13137 13169
imp 13135 13170
all 13171
+ 3238 1
= 13173 1486
imp 13174 89
all 13175
imp 13176 89
= 761 0
imp 13177 13178
= 10334 1167
imp 13180 89
all 13181
imp 13182 89
+ 3230 112
= 13184 3542
s 4382
= 169 13186
imp 13187 89
all 13188
imp 13189 89
imp 13190 286
all 13191
all 13192
s 7224
* 13194 5
s 13195
= 912 13196
imp 13197 89
all 13198
imp 13199 89
* 1 13196
+ 13201 435
= 17 13202
imp 13203 89
all 13204
imp 13205 89
imp 13206 89
imp 13200 13207
imp 13208 89
imp 13209 89
imp 13193 13210
imp 13211 89
imp 13212 89
imp 247 13213
imp 13214 89
imp 13215 89
all 13216
imp 13217 89
imp 13218 89
all 13219
imp 13220 89
= 633 13080
imp 13222 89
all 13223
imp 13224 89
+ 13085 127
= 17 13226
imp 13227 89
all 13228
imp 13229 89
imp 13230 89
imp 13225 13231
imp 13232 89
imp 13233 89
imp 13077 13234
imp 13235 89
imp 13236 89
imp 247 13237
imp 13238 89
imp 13239 89
all 13240
imp 13241 89
imp 13242 89
all 13243
imp 13244 89
* 59 1166
= 13246 17
imp 13247 89
imp 1009 13248
imp 13249 89
imp 13250 89
imp 13245 13251
imp 13252 89
imp 13253 89
imp 13221 13254
imp 13255 89
imp 13256 89
imp 13185 13257
imp 13258 89
imp 13259 89
all 13260
imp 13261 89
imp 13262 89
all 13263
imp 13264 89
imp 13265 89
all 13266
imp 13267 89
imp 13268 89
all 13269
imp 13270 89
imp 13183 13271
imp 13272 89
imp 13179 13273
imp 13274 89
+ 1521 590
= 13276 1486
= 912 6986
imp 13278 89
all 13279
imp 13280 89
+ 6991 435
= 17 13282
imp 13283 89
all 13284
imp 13285 89
imp 13286 89
imp 13281 13287
imp 13288 89
imp 13289 89
imp 6983 13290
imp 13291 89
imp 13292 89
imp 247 13293
imp 13294 89
imp 13295 89
all 13296
imp 13297 89
imp 13298 89
all 13299
imp 13300 89
imp 12384 1196
imp 8733 13302
imp 13301 13303
imp 13277 13304
imp 13275 13305
all 13306
all 13307
+ 8706 1
= 13309 1167
imp 13310 89
all 13311
imp 13312 89
= 794 0
imp 13313 13314
= 10410 1130
imp 13316 89
all 13317
imp 13318 89
+ 3542 112
= 13320 3768
s 4564
= 169 13322
imp 13323 89
all 13324
imp 13325 89
imp 13326 286
all 13327
all 13328
s 10513
* 13330 5
s 13331
= 912 13332
imp 13333 89
all 13334
imp 13335 89
* 1 13332
+ 13337 435
= 17 13338
imp 13339 89
all 13340
imp 13341 89
imp 13342 89
imp 13336 13343
imp 13344 89
imp 13345 89
imp 13329 13346
imp 13347 89
imp 13348 89
imp 247 13349
imp 13350 89
imp 13351 89
all 13352
imp 13353 89
imp 13354 89
all 13355
imp 13356 89
= 633 13196
imp 13358 89
all 13359
imp 13360 89
+ 13201 127
= 17 13362
imp 13363 89
all 13364
imp 13365 89
imp 13366 89
imp 13361 13367
imp 13368 89
imp 13369 89
imp 13193 13370
imp 13371 89
imp 13372 89
imp 247 13373
imp 13374 89
imp 13375 89
all 13376
imp 13377 89
imp 13378 89
all 13379
imp 13380 89
* 59 1129
= 13382 17
imp 13383 89
imp 1009 13384
imp 13385 89
imp 13386 89
imp 13381 13387
imp 13388 89
imp 13389 89
imp 13357 13390
imp 13391 89
imp 13392 89
imp 13321 13393
imp 13394 89
imp 13395 89
all 13396
imp 13397 89
imp 13398 89
all 13399
imp 13400 89
imp 13401 89
all 13402
imp 13403 89
imp 13404 89
all 13405
imp 13406 89
imp 13319 13407
imp 13408 89
imp 13315 13409
imp 13410 89
imp 1009 12927
imp 7011 13412
imp 12925 13413
imp 12901 13414
imp 13411 13415
all 13416
all 13417
all 13418
+ 6984 1
= 13420 1130
imp 13421 89
all 13422
imp 13423 89
imp 13424 1112
= 10495 3230
imp 13426 89
all 13427
imp 13428 89
+ 3768 112
= 13430 3871
s 4750
= 169 13432
imp 13433 89
all 13434
imp 13435 89
imp 13436 286
all 13437
all 13438
s 13186
* 13440 5
s 13441
= 912 13442
imp 13443 89
all 13444
imp 13445 89
* 1 13442
+ 13447 435
= 17 13448
imp 13449 89
all 13450
imp 13451 89
imp 13452 89
imp 13446 13453
imp 13454 89
imp 13455 89
imp 13439 13456
imp 13457 89
imp 13458 89
imp 247 13459
imp 13460 89
imp 13461 89
all 13462
imp 13463 89
imp 13464 89
all 13465
imp 13466 89
= 633 13332
imp 13468 89
all 13469
imp 13470 89
+ 13337 127
= 17 13472
imp 13473 89
all 13474
imp 13475 89
imp 13476 89
imp 13471 13477
imp 13478 89
imp 13479 89
imp 13329 13480
imp 13481 89
imp 13482 89
imp 247 13483
imp 13484 89
imp 13485 89
all 13486
imp 13487 89
imp 13488 89
all 13489
imp 13490 89
imp 13491 1200
imp 13492 89
imp 13493 89
imp 13467 13494
imp 13495 89
imp 13496 89
imp 13431 13497
imp 13498 89
imp 13499 89
all 13500
imp 13501 89
imp 13502 89
all 13503
imp 13504 89
imp 13505 89
all 13506
imp 13507 89
imp 13508 89
all 13509
imp 13510 89
imp 13429 13511
imp 13512 89
imp 13425 13513
imp 13514 89
imp 7114 1453
imp 12991 13516
imp 12967 13517
imp 13515 13518
all 13519
all 13520
all 13521
all 13522
+ 7087 1
= 13524 583
imp 13525 89
all 13526
imp 13527 89
imp 13528 1112
= 1114 3542
imp 13530 89
all 13531
imp 13532 89
= 1119 7224
v n23
s 13535
= 169 13536
imp 13537 89
all 13538
imp 13539 89
imp 13540 286
all 13541
all 13542
s 13322
* 13544 5
s 13545
= 912 13546
imp 13547 89
all 13548
imp 13549 89
* 1 13546
+ 13551 435
= 17 13552
imp 13553 89
all 13554
imp 13555 89
imp 13556 89
imp 13550 13557
imp 13558 89
imp 13559 89
imp 13543 13560
imp 13561 89
imp 13562 89
imp 247 13563
imp 13564 89
imp 13565 89
all 13566
imp 13567 89
imp 13568 89
all 13569
imp 13570 89
imp 13571 1203
imp 13572 89
imp 13573 89
imp 13534 13574
imp 13575 89
imp 13576 89
all 13577
imp 13578 89
imp 13579 89
all 13580
imp 13581 89
imp 13582 89
all 13583
imp 13584 89
imp 13585 89
all 13586
imp 13587 89
imp 13533 13588
imp 13589 89
imp 13529 13590
imp 13591 89
= 1043 3230
imp 13105 1454
imp 13593 13594
imp 13592 13595
all 13596
all 13597
all 13598
all 13599
all 13600
spec 1463 913 3649
spec 13601 948 13602
spec 13523 435 13603
spec 13419 127 13604
spec 13308 12455 13605
spec 13172 12458 13606
spec 13058 5 13607
mp 12955 13608 3649
= 13022 1
s 7827
s 7829
= 13612 193
refl 13611
law 13614
subst 13613 7827 761 3649 13615
+ 51 7821
= 1 13612
= 13612 1
+ 7821 51
+ 435 761
+ 13621 51
= 13622 1
+ 127 10695
spec 6717 590 6723
+ 127 2804
+ 435 2962
= 13627 2148
refl 13626
law 13629
subst 13628 2804 10695 12647 13630
+ 13621 1
= 13632 7624
spec 6741 590 6742
spec 13633 51 13634
subst 13623 13626 13624 13631 13635
subst 13623 13624 13617 13625 13636
s 7821
= 1 13622
+ 7821 0
s 13640
+ 13621 0
s 13642
= 13643 193
add0 7821
law 13645
refl 13641
law 13647
subst 13644 13640 7821 13646 13648
addS 7821 0
law 13650
subst 13623 13641 13638 13649 13651
refl 13620
law 13653
subst 13639 13620 13638 13652 13654
subst 13613 7827 7821 7832 13615
subst 13619 13638 13620 13655 13656
subst 13619 13620 13617 13637 13657
subst 13618 13611 13617 13658 13615
+ 10695 127
+ 12626 435
= 13661 1
+ 51 7827
+ 51 7829
= 13664 302
refl 13663
law 13666
subst 13665 7827 7821 7832 13667
+ 12626 1
+ 51 5375
= 13669 13670
+ 7915 1
+ 51 8
= 13672 13673
all 13674
spec 23 51 3649
spec 13675 590 13676
spec 13671 127 13677
subst 13662 13663 13617 13668 13678
= 13022 6797
refl 12888
law 13681
subst 13680 948 10695 12663 13682
subst 13610 13660 13617 13679 13683
subst 13610 13617 13611 13659 13684
subst 13610 13611 913 13616 13685
mp 12889 13609 13686
= 3072 1488
imp 13688 89
all 13689
imp 13690 89
+ 1493 583
= 17 13692
imp 13693 89
all 13694
imp 13695 89
imp 13696 89
imp 13691 13697
imp 13698 89
imp 13699 89
imp 1485 13700
imp 13701 89
imp 13702 89
imp 247 13703
imp 13704 89
imp 13705 89
all 13706
imp 13707 89
imp 13708 89
all 13709
imp 13710 89
= 736 1169
imp 13712 89
all 13713
imp 13714 89
+ 1174 112
= 17 13716
imp 13717 89
all 13718
imp 13719 89
imp 13720 89
imp 13715 13721
imp 13722 89
imp 13723 89
imp 1165 13724
imp 13725 89
imp 13726 89
imp 247 13727
imp 13728 89
imp 13729 89
all 13730
imp 13731 89
imp 13732 89
all 13733
imp 13734 89
* 1167 112
s 13736
+ 13737 1
= 13738 3240
imp 13739 89
all 13740
imp 13741 89
+ 3245 13736
= 17 13743
imp 13744 89
all 13745
imp 13746 89
imp 13747 89
imp 13742 13748
imp 13749 89
imp 13750 89
imp 3237 13751
imp 13752 89
imp 13753 89
imp 247 13754
imp 13755 89
imp 13756 89
all 13757
imp 13758 89
imp 13759 89
all 13760
imp 13761 89
imp 13735 13762
spec 884 761 3649
spec 13763 112 13764
mp 13711 13765 3649
mp 12887 13687 13766
= 736 1488
imp 13768 89
all 13769
imp 13770 89
+ 1493 112
= 17 13772
imp 13773 89
all 13774
imp 13775 89
imp 13776 89
imp 13771 13777
imp 13778 89
imp 13779 89
imp 1485 13780
imp 13781 89
imp 13782 89
imp 247 13783
imp 13784 89
imp 13785 89
all 13786
imp 13787 89
imp 13788 89
all 13789
imp 13790 89
* 1486 112
s 13792
+ 13793 1
= 13794 1670
imp 13795 89
all 13796
imp 13797 89
+ 1675 13792
= 17 13799
imp 13800 89
all 13801
imp 13802 89
imp 13803 89
imp 13798 13804
imp 13805 89
imp 13806 89
imp 1667 13807
imp 13808 89
imp 13809 89
imp 247 13810
imp 13811 89
imp 13812 89
all 13813
imp 13814 89
imp 13815 89
all 13816
imp 13817 89
imp 13791 13818
spec 884 590 3649
spec 13819 17 13820
mp 1806 13821 3649
mp 12860 13767 13822
mp 975 13823 3649
subst 12833 12460 12455 13824 12829
subst 12457 12460 12452 12832 13825
* 1053 1
= 12453 13827
= 7827 761
imp 9749 12961
imp 5415 12997
imp 13831 89
imp 13832 89
imp 9779 13833
imp 13834 89
imp 13835 89
imp 9755 13836
imp 13837 89
imp 13838 89
all 13839
imp 13840 89
imp 13841 89
all 13842
imp 13843 89
imp 13844 89
all 13845
imp 13846 89
imp 13847 89
all 13848
imp 13849 89
imp 9754 13850
imp 13851 89
imp 13830 13852
imp 13853 89
imp 10264 13064
imp 3569 13111
imp 13856 89
imp 13857 89
imp 9850 13858
imp 13859 89
imp 13860 89
imp 10270 13861
imp 13862 89
imp 13863 89
all 13864
imp 13865 89
imp 13866 89
all 13867
imp 13868 89
imp 13869 89
all 13870
imp 13871 89
imp 13872 89
all 13873
imp 13874 89
imp 10269 13875
imp 13876 89
imp 13855 13877
imp 13878 89
= 7829 794
= 1107 1169
imp 13881 89
all 13882
imp 13883 89
+ 1174 590
= 17 13885
imp 13886 89
all 13887
imp 13888 89
imp 13889 89
imp 13884 13890
imp 13891 89
imp 13892 89
imp 1165 13893
imp 13894 89
imp 13895 89
imp 247 13896
imp 13897 89
imp 13898 89
all 13899
imp 13900 89
imp 13901 89
all 13902
imp 13903 89
* 324 590
= 13905 127
imp 12328 13906
imp 13711 13907
imp 13904 13908
imp 13880 13909
imp 13879 13910
imp 10338 13178
imp 3795 13251
imp 13913 89
imp 13914 89
imp 10368 13915
imp 13916 89
imp 13917 89
imp 10344 13918
imp 13919 89
imp 13920 89
all 13921
imp 13922 89
imp 13923 89
all 13924
imp 13925 89
imp 13926 89
all 13927
imp 13928 89
imp 13929 89
all 13930
imp 13931 89
imp 10343 13932
imp 13933 89
imp 13912 13934
imp 13935 89
+ 794 583
= 13937 904
= 6970 1132
imp 13939 89
all 13940
imp 13941 89
+ 1137 761
= 17 13943
imp 13944 89
all 13945
imp 13946 89
imp 13947 89
imp 13942 13948
imp 13949 89
imp 13950 89
imp 1128 13951
imp 13952 89
imp 13953 89
imp 247 13954
imp 13955 89
imp 13956 89
all 13957
imp 13958 89
imp 13959 89
all 13960
imp 13961 89
= 1195 435
imp 11846 13963
imp 1194 13964
imp 13962 13965
imp 13938 13966
imp 13936 13967
all 13968
imp 10414 13314
imp 3898 13387
imp 13971 89
imp 13972 89
imp 10454 13973
imp 13974 89
imp 13975 89
imp 10420 13976
imp 13977 89
imp 13978 89
all 13979
imp 13980 89
imp 13981 89
all 13982
imp 13983 89
imp 13984 89
all 13985
imp 13986 89
imp 13987 89
all 13988
imp 13989 89
imp 10419 13990
imp 13991 89
imp 13970 13992
imp 13993 89
+ 904 590
= 13995 1045
imp 12384 12927
imp 2511 13997
imp 9709 13998
imp 13996 13999
imp 13994 14000
all 14001
all 14002
= 10495 1166
imp 14004 89
all 14005
imp 14006 89
= 904 0
imp 14007 14008
+ 1166 1
= 14010 1129
imp 14011 89
all 14012
imp 14013 89
+ 1121 112
= 14015 3417
= 633 10429
imp 14017 89
all 14018
imp 14019 89
+ 10434 127
= 17 14021
imp 14022 89
all 14023
imp 14024 89
imp 14025 89
imp 14020 14026
imp 14027 89
imp 14028 89
imp 10427 14029
imp 14030 89
imp 14031 89
imp 247 14032
imp 14033 89
imp 14034 89
all 14035
imp 14036 89
imp 14037 89
all 14038
imp 14039 89
* 59 1158
= 14041 17
imp 14042 89
imp 1009 14043
imp 14044 89
imp 14045 89
imp 14040 14046
imp 14047 89
imp 14048 89
imp 10540 14049
imp 14050 89
imp 14051 89
imp 14016 14052
imp 14053 89
imp 14054 89
all 14055
imp 14056 89
imp 14057 89
all 14058
imp 14059 89
imp 14060 89
all 14061
imp 14062 89
imp 14063 89
all 14064
imp 14065 89
imp 14014 14066
imp 14067 89
imp 14009 14068
imp 14069 89
imp 1009 12993
imp 5415 14071
imp 9779 14072
imp 9755 14073
imp 14070 14074
all 14075
all 14076
all 14077
+ 3230 1
= 14079 1129
imp 14080 89
all 14081
imp 14082 89
imp 14083 1112
+ 1129 1
= 14085 1158
imp 14086 89
all 14087
imp 14088 89
+ 3417 112
= 14090 3534
= 169 4750
imp 14092 89
all 14093
imp 14094 89
imp 14095 286
all 14096
all 14097
* 13186 5
s 14099
= 912 14100
imp 14101 89
all 14102
imp 14103 89
* 1 14100
+ 14105 435
= 17 14106
imp 14107 89
all 14108
imp 14109 89
imp 14110 89
imp 14104 14111
imp 14112 89
imp 14113 89
imp 14098 14114
imp 14115 89
imp 14116 89
imp 247 14117
imp 14118 89
imp 14119 89
all 14120
imp 14121 89
imp 14122 89
all 14123
imp 14124 89
= 633 10515
imp 14126 89
all 14127
imp 14128 89
+ 10520 127
= 17 14130
imp 14131 89
all 14132
imp 14133 89
imp 14134 89
imp 14129 14135
imp 14136 89
imp 14137 89
imp 10512 14138
imp 14139 89
imp 14140 89
imp 247 14141
imp 14142 89
imp 14143 89
all 14144
imp 14145 89
imp 14146 89
all 14147
imp 14148 89
imp 14149 1200
imp 14150 89
imp 14151 89
imp 14125 14152
imp 14153 89
imp 14154 89
imp 14091 14155
imp 14156 89
imp 14157 89
all 14158
imp 14159 89
imp 14160 89
all 14161
imp 14162 89
imp 14163 89
all 14164
imp 14165 89
imp 14166 89
all 14167
imp 14168 89
imp 14089 14169
imp 14170 89
imp 14084 14171
imp 14172 89
imp 3569 1453
imp 9850 14174
imp 10270 14175
imp 14173 14176
all 14177
all 14178
all 14179
all 14180
+ 3542 1
= 14182 583
imp 14183 89
all 14184
imp 14185 89
imp 14186 1112
= 1114 1121
imp 14188 89
all 14189
imp 14190 89
= 1119 3760
= 169 13535
imp 14193 89
all 14194
imp 14195 89
imp 14196 286
all 14197
all 14198
* 13322 5
s 14200
= 912 14201
imp 14202 89
all 14203
imp 14204 89
* 1 14201
+ 14206 435
= 17 14207
imp 14208 89
all 14209
imp 14210 89
imp 14211 89
imp 14205 14212
imp 14213 89
imp 14214 89
imp 14199 14215
imp 14216 89
imp 14217 89
imp 247 14218
imp 14219 89
imp 14220 89
all 14221
imp 14222 89
imp 14223 89
all 14224
imp 14225 89
imp 14226 1203
imp 14227 89
imp 14228 89
imp 14192 14229
imp 14230 89
imp 14231 89
all 14232
imp 14233 89
imp 14234 89
all 14235
imp 14236 89
imp 14237 89
all 14238
imp 14239 89
imp 14240 89
all 14241
imp 14242 89
imp 14191 14243
imp 14244 89
imp 14187 14245
imp 14246 89
= 1043 1158
imp 10368 1454
imp 14248 14249
imp 14247 14250
all 14251
all 14252
all 14253
all 14254
all 14255
spec 1463 761 3649
spec 14256 590 14257
spec 14181 583 14258
spec 14078 127 14259
spec 14003 112 14260
spec 13969 17 14261
spec 13911 5 14262
mp 13854 14263 3649
mp 13829 14264 3649
mp 13711 14265 3649
mp 1806 14266 3649
mp 975 14267 3649
refl 12451
law 14269
subst 13828 10647 112 14268 14270
subst 12454 12455 12452 13826 14271
* 17 12473
* 5 14273
+ 10621 14274
= 1 12453
* 12626 10621
+ 51 794
* 112 590
* 17 14279
* 14278 14280
= 14281 1
* 51 10621
* 761 10621
+ 14283 14284
* 51 14280
* 794 14280
+ 14286 14287
= 14288 1
+ 10621 14284
+ 14280 14287
+ 14280 1
= 14291 14292
= 14287 1
* 5 7415
* 794 14279
* 17 14296
= 14297 70
= 14296 1
* 794 590
* 112 14300
= 14301 324
* 794 1
* 1 794
= 14303 14304
spec 66 761 3649
spec 14305 583 14306
refl 7428
law 14308
subst 14302 7427 12473 14307 14309
* 7440 583
* 112 794
* 14312 1
* 112 14303
= 14313 14314
spec 10664 761 10665
spec 14315 583 14316
* 794 112
* 14318 590
= 14319 7488
spec 14305 17 14306
refl 7453
law 14322
subst 14320 7452 7440 14321 14323
= 1 14319
* 14318 1
* 794 324
= 14326 14327
* 904 5
* 14329 1
* 904 59
= 14330 14331
all 14332
spec 86 761 3649
spec 14333 17 14334
spec 14328 583 14335
subst 14325 7453 7415 14336 14323
subst 14299 7453 14311 14324 14337
subst 14299 14311 7428 14317 14338
subst 14299 7428 14273 14310 14339
refl 14295
law 14341
subst 14298 7415 14273 14340 14342
* 5 761
* 14344 7395
* 17 794
* 14346 1
* 17 14303
= 14347 14348
spec 7447 761 7448
spec 14349 7395 14350
* 7516 7395
* 794 17
* 14353 14279
* 1 14279
= 14354 14355
spec 14305 5 14306
refl 14352
law 14358
subst 14356 7516 14344 14357 14359
= 1 14354
* 14353 1
* 794 70
= 14362 14363
spec 14333 5 14334
spec 14364 7395 14365
subst 14361 14352 14284 14366 14359
subst 14294 14352 14345 14360 14367
subst 14294 14345 14295 14351 14368
subst 14294 14295 14274 14343 14369
refl 14290
law 14371
subst 14293 14284 14274 14370 14372
+ 1 14287
= 14288 14374
spec 56 10621 3649
refl 14285
law 14377
subst 14375 14283 10621 14376 14378
subst 14289 14290 14275 14373 14379
* 14278 1
+ 55 14303
= 14381 14382
spec 7935 761 7936
spec 14383 10621 14384
subst 14282 14285 14275 14380 14385
* 12626 10647
* 14278 10648
= 14388 14381
= 10648 1
subst 14390 10641 10621 10646 10656
refl 14387
law 14392
subst 14389 10647 10621 14391 14393
* 1 10648
= 12453 14395
= 1053 1
+ 1 794
= 3527 14398
spec 15 761 3649
spec 14399 51 14400
= 1 2851
= 2851 1
+ 794 0
s 14404
= 14405 193
add0 761
law 14407
refl 5203
law 14409
subst 14406 5202 761 14408 14410
addS 761 0
law 14412
subst 14403 5203 913 14411 14413
refl 2962
law 14415
subst 14402 2962 913 14414 14416
subst 14397 2962 12626 14401 14417
subst 14396 913 12626 14418 14270
subst 12454 14387 14277 14394 14419
subst 12454 14277 14275 14386 14420
subst 14276 12451 14275 14421 14270
* 12474 7924
* 590 794
+ 590 14424
* 14425 10636
= 14426 1
* 12473 7924
+ 10733 14428
* 14424 10636
+ 10736 14430
= 14431 1
+ 10621 14428
+ 14280 14430
= 14434 14292
= 14430 1
* 5 7440
* 583 14437
* 17 14312
* 590 14439
= 14440 1
* 5 7667
* 590 14312
* 17 14443
= 14444 70
= 14443 1
* 7395 761
* 14279 1
* 112 7487
= 14448 14449
spec 10664 583 10665
spec 14450 761 14451
* 10744 794
= 14453 14304
refl 7681
law 14455
subst 14454 5883 7395 10747 14456
= 1 14453
* 10744 1
* 590 324
= 14459 14460
spec 7520 17 7521
spec 14461 761 14462
subst 14458 7681 7667 14463 14456
subst 14446 7681 14447 14457 14464
subst 14446 14447 14273 14452 14465
refl 14442
law 14467
subst 14445 7667 14273 14466 14468
* 7495 7440
spec 7500 7440 7501
* 7503 7440
* 7505 14312
* 1 14312
= 14473 14474
refl 14472
law 14476
subst 14475 7503 7495 7508 14477
= 1 14473
spec 7515 7440 7522
subst 14479 14472 14438 14480 14477
subst 14441 14472 14470 14478 14481
subst 14441 14470 14442 14471 14482
subst 14441 14442 14274 14469 14483
* 761 7924
* 583 14485
* 794 10636
* 590 14487
= 14488 7487
= 14487 1
* 5 7452
* 17 14318
= 14492 70
refl 14491
law 14494
subst 14493 7452 7440 14321 14495
* 14344 17
spec 14349 17 14350
* 7516 17
* 14353 112
= 14500 10650
refl 14499
law 14502
subst 14501 7516 14344 14357 14503
= 1 14500
spec 14364 17 14365
subst 14505 14499 14485 14506 14503
subst 14490 14499 14497 14504 14507
subst 14490 14497 14491 14498 14508
subst 14490 14491 14437 14496 14509
refl 14486
law 14511
subst 14489 14485 14437 14510 14512
* 14424 1
* 590 14303
= 14514 14515
spec 7520 761 7521
spec 14516 7924 14517
subst 14436 14486 14438 14513 14518
subst 14436 14438 14274 14484 14519
refl 14433
law 14521
subst 14435 14428 14274 14520 14522
+ 1 14430
= 14431 14524
refl 14429
law 14526
subst 14525 10733 10621 10764 14527
subst 14432 14433 14275 14523 14528
* 14425 1
+ 7487 14514
= 14530 14531
spec 7539 12473 7540
spec 14532 7924 14533
subst 14427 14429 14275 14529 14534
* 12474 69
* 14425 419
= 14537 14530
refl 14536
law 14539
subst 14538 69 7924 10653 14540
= 12449 10787
= 12430 1
* 12626 583
* 14278 590
= 14545 1
* 51 583
+ 14547 7427
* 51 590
+ 14549 14300
= 14550 1
+ 583 7427
+ 590 14300
= 14553 2481
refl 14552
law 14555
subst 14554 7427 12473 14307 14556
+ 1 14300
= 14550 14558
spec 56 583 3649
refl 14548
law 14561
subst 14559 14547 583 14560 14562
subst 14551 14552 12474 14557 14563
spec 14383 583 14384
subst 14546 14548 12474 14564 14565
= 12430 7488
refl 12424
law 14568
subst 14567 913 12626 14418 14569
subst 14543 14544 12474 14566 14570
* 12424 69
refl 14572
law 14573
subst 14542 12424 12474 14571 14574
subst 12450 14536 14423 14541 14575
subst 12450 14423 14275 14535 14576
subst 12450 14275 12451 14422 14577
subst 12450 12451 12452 14272 14578
subst 12448 69 193 3649 14579
mp 12429 12445 14580
mp 12426 3649 14581
intro 14582
gen 14583
mp 12343 12423 14584
intro 14585
dne 14586
mp 12340 3649 14587
intro 14588
gen 14589
mp 10044 10045 14590
intro 14591
dne 14592
mp 12337 3649 14593
intro 14594
gen 14595
mp 12330 12331 14596
intro 14597
dne 14598
mp 12334 3649 14599
intro 14600
gen 14601
mp 12330 12331 14602
intro 14603
dne 14604
mp 12304 3649 14605
intro 14606
gen 14607
mp 1779 12303 14608
intro 14609
dne 14610
mp 2781 3649 14611
intro 14612
= 642 11912
imp 2289 191
imp 1470 14615
= 3072 17
imp 14617 89
all 14618
imp 14619 89
imp 14620 191
= 25 583
imp 14622 89
all 14623
imp 14624 89
= 1043 794
imp 3106 1745
imp 14627 89
imp 14628 89
imp 14626 14629
imp 14630 89
imp 14631 89
all 14632
imp 14633 89
imp 14634 89
all 14635
imp 14636 89
imp 14637 89
all 14638
imp 14639 89
imp 14640 89
all 14641
imp 14642 89
imp 14625 14643
imp 14644 89
imp 14621 14645
imp 14646 89
imp 14647 191
imp 14620 14648
all 14649
spec 1770 112 3649
spec 14650 17 14651
spec 14616 5 14652
mp 1775 14653 3649
mp 1854 14654 3649
subst 3733 5 0 14655 3945
* 632 0
= 14657 11986
imp 11985 191
imp 1658 14659
= 12013 17
imp 14661 89
all 14662
imp 14663 89
imp 14664 191
= 25 844
imp 14666 89
all 14667
imp 14668 89
= 1043 1053
imp 12047 1745
imp 14671 89
imp 14672 89
imp 14670 14673
imp 14674 89
imp 14675 89
all 14676
imp 14677 89
imp 14678 89
all 14679
imp 14680 89
imp 14681 89
all 14682
imp 14683 89
imp 14684 89
all 14685
imp 14686 89
imp 14669 14687
imp 14688 89
imp 14665 14689
imp 14690 89
imp 14691 191
imp 14664 14692
all 14693
spec 1770 369 3649
spec 14694 168 14695
spec 14660 1 14696
= 1654 6
imp 14698 89
all 14699
imp 14700 89
imp 9930 14701
spec 175 369 3649
spec 14702 17 14703
mp 1775 14704 3649
mp 1987 14697 14705
mp 2778 14706 3649
subst 3949 1 0 14707 3986
= 14657 1
* 0 168
* 0 369
= 1 14711
= 14711 1
* 0 9569
spec 49 9569 3649
= 14711 48
refl 14710
law 14717
subst 14716 168 9569 9610 14718
subst 14713 14714 0 14715 14719
subst 14712 14710 0 14720 14718
* 8598 0
mul0 8598
law 14723
= 14657 9637
* 369 0
refl 14726
law 14727
subst 14725 369 8598 8617 14728
subst 14709 14722 0 14724 14729
subst 14709 0 14710 14721 14730
subst 14658 0 1 14708 14731
subst 14614 0 5 14656 14732
mp 2781 3649 14733
intro 14734
mp 12298 14613 14735
intro 14736
dne 14737
intro 14738
intro 14739
gen 14740
gen 14741
gen 14742
gen 14743
mp 2787 12297 14744
intro 14745
imp 2613 89
all 14747
imp 8959 2092
imp 14749 89
imp 14750 89
all 14751
imp 14752 89
imp 14753 89
all 14754
imp 14755 89
spec 2101 127 3649
spec 14756 112 14757
= 112 17
= 127 1
imp 3599 5447
imp 14761 89
imp 14762 89
imp 1548 14763
imp 14764 89
imp 14765 89
all 14766
imp 14767 89
imp 14768 89
all 14769
imp 14770 89
= 112 70
imp 2541 14772
imp 940 14773
imp 14771 14774
imp 3825 7146
imp 14776 89
imp 14777 89
imp 2178 14778
imp 14779 89
imp 14780 89
all 14781
imp 14782 89
imp 14783 89
all 14784
imp 14785 89
imp 5445 2252
imp 1830 14787
imp 14786 14788
all 14789
imp 3928 2253
imp 14791 89
imp 14792 89
imp 1194 14793
imp 14794 89
imp 14795 89
all 14796
imp 14797 89
imp 14798 89
all 14799
imp 14800 89
imp 3599 2209
imp 1548 14802
imp 14801 14803
all 14804
all 14805
+ 1129 590
= 302 14807
imp 14808 89
all 14809
imp 14810 89
+ 1166 583
= 302 14812
imp 14811 14813
+ 14807 1
= 14815 51
imp 14816 89
all 14817
imp 14818 89
imp 14819 191
imp 14820 89
imp 14814 14821
imp 14822 89
imp 14823 2536
imp 14824 89
imp 14825 89
all 14826
imp 14827 89
imp 14828 2253
imp 14829 89
imp 14830 89
imp 1104 14831
imp 14832 89
imp 14833 89
all 14834
imp 14835 89
imp 14836 89
all 14837
imp 14838 89
imp 3634 2209
imp 2126 14840
imp 14839 14841
all 14842
all 14843
all 14844
spec 2559 435 3649
spec 14845 127 14846
spec 14806 17 14847
spec 14790 5 14848
spec 14775 1 14849
mp 9038 14850 3649
mp 975 14851 3649
mp 2613 14852 3649
subst 5887 17 59 14853 6827
imp 3599 7146
imp 14855 89
imp 14856 89
imp 1548 14857
imp 14858 89
imp 14859 89
all 14860
imp 14861 89
imp 14862 89
all 14863
imp 14864 89
= 127 70
imp 2541 14866
imp 940 14867
imp 14865 14868
imp 3825 10394
imp 14870 89
imp 14871 89
imp 2178 14872
imp 14873 89
imp 14874 89
all 14875
imp 14876 89
imp 14877 89
all 14878
imp 14879 89
imp 5445 5446
imp 1830 14881
imp 14880 14882
all 14883
spec 14806 112 14847
spec 14884 5 14885
spec 14869 1 14886
mp 5458 14887 3649
mp 975 14888 3649
mp 2613 14889 3649
subst 14760 59 17 14854 14890
mp 14759 3649 14891
intro 14892
gen 14893
mp 14748 14758 14894
intro 14895
dne 14896
mp 37 3649 14897
intro 14898
gen 14899
mp 10044 10045 14900
intro 14901
dne 14902
intro 14903
intro 14904
gen 14905
gen 14906
gen 14907
gen 14908
mp 2756 14746 14909
intro 14910
imp 564 308
= 113 51
imp 14913 89
all 14914
imp 14915 89
imp 14916 191
imp 14917 89
imp 14912 14918
imp 14919 89
imp 14920 89
all 14921
= 25 127
imp 14923 89
all 14924
imp 14925 89
imp 14926 347
= 128 17
imp 14928 89
all 14929
imp 14930 89
imp 14931 191
imp 14932 89
imp 14927 14933
imp 14934 89
imp 14935 89
all 14936
imp 14937 89
spec 898 5 3649
spec 14938 51 14939
= 5 51
= 736 0
imp 14942 89
all 14943
imp 14944 89
imp 14945 191
= 2 112
imp 14947 89
all 14948
imp 14949 89
= 1243 583
imp 1080 2310
imp 14952 89
imp 14953 89
imp 14951 14954
imp 14955 89
imp 14956 89
all 14957
imp 14958 89
imp 14959 89
all 14960
imp 14961 89
imp 14962 89
all 14963
imp 14964 89
imp 14965 89
all 14966
imp 14967 89
imp 14950 14968
imp 14969 89
imp 14946 14970
imp 14971 89
imp 14972 2615
imp 14973 89
imp 14974 89
imp 1292 14975
imp 14976 89
imp 14977 89
all 14978
imp 14979 89
imp 14980 89
all 14981
imp 14982 89
spec 2344 1 3649
spec 2343 5 14984
= 302 5571
imp 14986 89
all 14987
imp 14988 89
= 302 9596
imp 14989 14990
+ 5571 1
= 14992 51
imp 14993 89
all 14994
imp 14995 89
imp 14996 191
imp 14997 89
imp 14991 14998
imp 14999 89
= 302 5237
imp 15001 89
all 15002
imp 15003 89
imp 15004 2679
+ 5237 1
= 15006 51
imp 15007 89
all 15008
imp 15009 89
imp 15010 191
imp 15011 89
imp 15005 15012
imp 15013 89
imp 15014 2720
imp 15015 89
imp 15016 89
all 15017
imp 15018 89
imp 15019 2615
imp 15020 89
imp 15021 89
imp 1292 15022
imp 15023 89
imp 15024 89
all 15025
imp 15026 89
imp 15027 89
all 15028
imp 15029 89
= 302 5231
imp 15031 89
all 15032
imp 15033 89
imp 15034 15001
= 5255 51
imp 15036 89
all 15037
imp 15038 89
imp 15039 191
imp 15040 89
imp 15035 15041
imp 15042 89
imp 15043 2720
imp 15044 89
imp 15045 89
all 15046
imp 15047 89
imp 15048 2253
imp 15049 89
imp 15050 89
imp 1292 15051
imp 15052 89
imp 15053 89
all 15054
imp 15055 89
imp 15056 89
all 15057
imp 15058 89
imp 2684 89
all 15060
imp 15061 89
imp 15062 14986
+ 2683 1
= 15064 51
imp 15065 89
all 15066
imp 15067 89
imp 15068 191
imp 15069 89
imp 15063 15070
imp 15071 89
imp 14972 2253
imp 15073 89
imp 15074 89
imp 1292 15075
imp 15076 89
imp 15077 89
all 15078
imp 15079 89
imp 15080 89
all 15081
imp 15082 89
imp 15072 15083
imp 15059 15084
= 302 5202
imp 15086 89
all 15087
imp 15088 89
imp 15089 15031
+ 5202 1
= 15091 51
imp 15092 89
all 15093
imp 15094 89
imp 15095 191
imp 15096 89
imp 15090 15097
imp 15098 89
imp 15099 2720
imp 15100 89
imp 15101 89
all 15102
imp 15103 89
imp 15104 2615
imp 15105 89
imp 15106 89
imp 1292 15107
imp 15108 89
imp 15109 89
all 15110
imp 15111 89
imp 15112 89
all 15113
imp 15114 89
imp 2694 14983
imp 15115 15116
all 15117
= 302 13937
imp 15119 89
all 15120
imp 15121 89
= 302 7829
imp 15122 15123
+ 13937 1
= 15125 51
imp 15126 89
all 15127
imp 15128 89
imp 15129 191
imp 15130 89
imp 15124 15131
imp 15132 89
imp 15133 2608
imp 15134 89
imp 15135 89
all 15136
imp 15137 89
imp 15138 2615
imp 15139 89
imp 15140 89
imp 975 15141
imp 15142 89
imp 15143 89
all 15144
imp 15145 89
imp 15146 89
all 15147
imp 15148 89
= 302 1781
imp 15150 89
all 15151
imp 15152 89
+ 435 17
= 302 15154
imp 15153 15155
+ 1781 1
= 15157 51
imp 15158 89
all 15159
imp 15160 89
imp 15161 191
imp 15162 89
imp 15156 15163
imp 15164 89
imp 15165 2671
imp 15149 15166
all 15167
all 15168
spec 2676 17 3649
spec 15169 0 15170
spec 15118 5 15171
spec 15085 1 15172
mp 15030 15173 3649
imp 315 9152
= 8 51
imp 15176 89
all 15177
imp 15178 89
imp 15179 1471
imp 15180 89
imp 15175 15181
imp 15182 89
= 1 5571
refl 9596
law 15185
subst 15184 9596 17 9600 15186
subst 15183 17 9596 15187 3649
mp 15000 15174 15188
mp 14983 14985 15189
mp 14941 3649 15190
intro 15191
gen 15192
mp 14922 14940 15193
intro 15194
dne 15195
intro 15196
gen 15197
gen 15198
mp 2739 14911 15199
intro 15200
= 633 583
imp 15202 89
all 15203
imp 15204 89
imp 15205 191
= 1114 127
imp 15207 89
all 15208
imp 15209 89
= 1119 590
imp 1806 2230
imp 15212 89
imp 15213 89
imp 15211 15214
imp 15215 89
imp 15216 89
all 15217
imp 15218 89
imp 15219 89
all 15220
imp 15221 89
imp 15222 89
all 15223
imp 15224 89
imp 15225 89
all 15226
imp 15227 89
imp 15210 15228
imp 15229 89
imp 15206 15230
imp 15231 89
imp 15232 2253
imp 15233 89
imp 15234 89
imp 1104 15235
imp 15236 89
imp 15237 89
all 15238
imp 15239 89
imp 15240 89
all 15241
imp 15242 89
= 912 590
imp 15244 89
all 15245
imp 15246 89
imp 15247 191
= 2481 435
imp 15249 89
all 15250
imp 15251 89
= 2486 761
imp 1513 8249
imp 15254 89
imp 15255 89
imp 15253 15256
imp 15257 89
imp 15258 89
all 15259
imp 15260 89
imp 15261 89
all 15262
imp 15263 89
imp 15264 89
all 15265
imp 15266 89
imp 15267 89
all 15268
imp 15269 89
imp 15252 15270
imp 15271 89
imp 15248 15272
imp 15273 89
imp 15274 5447
imp 15275 89
imp 15276 89
imp 1830 15277
imp 15278 89
imp 15279 89
all 15280
imp 15281 89
imp 15282 89
all 15283
imp 15284 89
imp 14866 89
imp 15232 15286
imp 15287 89
imp 15288 89
imp 940 15289
imp 15290 89
imp 15291 89
all 15292
imp 15293 89
spec 15283 5 3649
spec 15292 1 3649
mp 975 3649 3649
= 9569 1696
imp 2131 15298
imp 2138 2380
imp 15300 89
imp 15299 15301
imp 15302 89
imp 2479 2380
imp 1268 10839
imp 15305 89
imp 15306 89
imp 2487 15307
imp 15308 89
imp 15309 89
all 15310
imp 15311 89
imp 15312 89
all 15313
imp 15314 89
imp 15315 89
all 15316
imp 15317 89
imp 15318 89
all 15319
imp 15320 89
imp 2485 15321
imp 15322 89
imp 15304 15323
imp 15324 89
imp 15325 89
imp 2475 15326
imp 15327 89
imp 15328 89
all 15329
imp 15330 89
imp 2573 2607
imp 15331 15332
imp 5373 2380
imp 5415 2388
imp 15335 89
imp 15336 89
imp 1268 15337
imp 15338 89
imp 15339 89
imp 5381 15340
imp 15341 89
imp 15342 89
all 15343
imp 15344 89
imp 15345 89
all 15346
imp 15347 89
imp 15348 89
all 15349
imp 15350 89
imp 15351 89
all 15352
imp 15353 89
imp 5379 15354
imp 15355 89
imp 15334 15356
imp 15357 89
imp 15358 89
imp 5369 15359
imp 15360 89
imp 15361 89
all 15362
imp 15363 89
imp 2475 2535
imp 15364 15365
all 15366
imp 3619 89
all 15368
imp 15369 89
= 302 1119
imp 15370 15371
+ 3618 1
= 15373 51
imp 15374 89
all 15375
imp 15376 89
imp 15377 191
imp 15378 89
imp 15372 15379
imp 15380 89
imp 15381 2413
imp 15382 89
imp 15383 89
all 15384
imp 15385 89
imp 15371 89
all 15387
imp 15388 89
+ 761 17
= 302 15390
imp 15389 15391
+ 1119 1
= 15393 51
imp 15394 89
all 15395
imp 15396 89
imp 15397 191
imp 15398 89
imp 15392 15399
imp 15400 89
imp 15401 2091
imp 15386 15402
all 15403
all 15404
spec 2423 435 3649
spec 15405 127 15406
spec 15367 1 15407
spec 15333 17 15408
mp 2613 15409 3649
mp 15303 15410 3649
mp 2660 3649 15411
mp 2614 15412 14890
intro 15413
mp 2662 15297 15414
intro 15415
mp 2665 15296 15416
intro 15417
mp 15294 15295 15418
intro 15419
mp 15285 3649 15420
intro 15421
gen 15422
mp 14748 14758 15423
intro 15424
dne 15425
mp 15243 3649 15426
intro 15427
gen 15428
mp 10044 10045 15429
intro 15430
dne 15431
intro 15432
intro 15433
gen 15434
gen 15435
gen 15436
gen 15437
mp 2677 15201 15438
intro 15439
= 112 69
= 127 419
= 64 3728
= 3072 915
imp 15444 89
all 15445
imp 15446 89
+ 920 583
= 17 15448
imp 15449 89
all 15450
imp 15451 89
imp 15452 89
imp 15447 15453
imp 15454 89
imp 15455 89
imp 911 15456
imp 15457 89
imp 15458 89
imp 247 15459
imp 15460 89
imp 15461 89
all 15462
imp 15463 89
imp 15464 89
all 15465
imp 15466 89
imp 11846 9167
imp 1080 15468
imp 12384 104
imp 1548 15470
all 15471
spec 1451 435 3649
spec 15472 5 15473
spec 15469 112 15474
mp 1104 15475 3649
mp 15467 15476 3649
subst 3733 5 112 15477 3945
= 10684 3728
= 112 0
imp 2479 15480
= 13165 17
imp 15482 89
imp 1009 15483
imp 15484 89
imp 15485 89
imp 2511 15486
imp 15487 89
imp 15488 89
imp 1268 15489
imp 15490 89
imp 15491 89
imp 2487 15492
imp 15493 89
imp 15494 89
all 15495
imp 15496 89
imp 15497 89
all 15498
imp 15499 89
imp 15500 89
all 15501
imp 15502 89
imp 15503 89
all 15504
imp 15505 89
imp 2485 15506
imp 15507 89
imp 15481 15508
imp 15509 89
imp 15510 89
imp 2475 15511
imp 15512 89
imp 15513 89
all 15514
imp 15515 89
imp 5445 104
imp 15364 15517
imp 3525 2380
imp 3569 2388
imp 15520 89
imp 15521 89
imp 1268 15522
imp 15523 89
imp 15524 89
imp 3533 15525
imp 15526 89
imp 15527 89
all 15528
imp 15529 89
imp 15530 89
all 15531
imp 15532 89
imp 15533 89
all 15534
imp 15535 89
imp 15536 89
all 15537
imp 15538 89
imp 3531 15539
imp 15540 89
imp 15519 15541
imp 15542 89
imp 15543 89
imp 3521 15544
imp 15545 89
imp 15546 89
all 15547
imp 15548 89
imp 3599 104
imp 15549 15550
all 15551
imp 5843 89
all 15553
imp 15554 89
= 302 2486
imp 15555 15556
+ 5842 1
= 15558 51
imp 15559 89
all 15560
imp 15561 89
imp 15562 191
imp 15563 89
imp 15557 15564
imp 15565 89
imp 15566 2413
imp 15567 89
imp 15568 89
all 15569
imp 15570 89
imp 15566 2447
imp 15572 89
imp 15573 89
all 15574
imp 15575 89
imp 15576 104
imp 15571 15577
all 15578
all 15579
spec 2457 583 3649
spec 15580 435 15581
spec 15552 1 15582
spec 15518 17 15583
mp 2541 15584 3649
mp 15516 15585 3649
subst 3949 1 17 15586 3986
refl 419
law 15588
subst 15479 17 1 15587 15589
subst 15443 112 5 15478 15590
subst 10209 59 419 15591 3649
intro 15592
mp 2252 3649 3649
intro 15594
intro 15595
mp 2542 3649 15596
intro 15597
dne 15598
mp 2252 15593 15599
intro 15600
mp 2541 3649 3649
intro 15602
intro 15603
mp 2542 3649 15604
intro 15605
dne 15606
mp 2541 15601 15607
intro 15608
mp 2543 3649 3649
intro 15610
intro 15611
mp 2545 3649 15612
intro 15613
dne 15614
mp 2543 15609 15615
intro 15616
mp 1104 3649 3649
intro 15618
intro 15619
mp 2545 3649 15620
intro 15621
dne 15622
mp 1104 15617 15623
intro 15624
mp 2546 15625 3649
mp 15442 3649 15626
intro 15627
gen 15628
mp 2548 3649 15629
intro 15630
dne 15631
mp 15441 3649 15632
intro 15633
gen 15634
mp 2551 3649 15635
intro 15636
dne 15637
intro 15638
intro 15639
intro 15640
gen 15641
gen 15642
gen 15643
gen 15644
gen 15645
mp 2560 15440 15646
intro 15647
imp 582 15480
= 2153 435
imp 2178 15486
imp 15651 89
imp 15652 89
imp 940 15653
imp 15654 89
imp 15655 89
imp 15650 15656
imp 15657 89
imp 15658 89
all 15659
imp 15660 89
imp 15661 89
all 15662
imp 15663 89
imp 15664 89
all 15665
imp 15666 89
imp 15667 89
all 15668
imp 15669 89
imp 9987 15670
imp 15671 89
imp 15649 15672
imp 15673 89
imp 582 191
imp 940 2639
imp 15676 89
imp 15677 89
imp 15650 15678
imp 15679 89
imp 15680 89
all 15681
imp 15682 89
imp 15683 89
all 15684
imp 15685 89
imp 15686 89
all 15687
imp 15688 89
imp 15689 89
all 15690
imp 15691 89
imp 9987 15692
imp 15693 89
imp 15675 15694
imp 15695 89
imp 15696 3730
imp 15674 15697
imp 7983 1471
imp 1080 2586
imp 15700 89
imp 15701 89
imp 7989 15702
imp 15703 89
imp 15704 89
all 15705
imp 15706 89
imp 15707 89
all 15708
imp 15709 89
imp 15710 89
all 15711
imp 15712 89
imp 15713 89
all 15714
imp 15715 89
imp 7988 15716
imp 15717 89
imp 15699 15718
imp 15719 89
imp 8010 104
imp 15720 15721
all 15722
spec 1884 1 3649
spec 1883 112 15724
spec 15723 17 15725
spec 15698 5 15726
mp 2412 15727 3649
imp 2146 2380
imp 2178 2388
imp 15730 89
imp 15731 89
imp 1268 15732
imp 15733 89
imp 15734 89
imp 2154 15735
imp 15736 89
imp 15737 89
all 15738
imp 15739 89
imp 15740 89
all 15741
imp 15742 89
imp 15743 89
all 15744
imp 15745 89
imp 15746 89
all 15747
imp 15748 89
imp 2152 15749
imp 15750 89
imp 15729 15751
imp 15752 89
imp 15753 89
imp 2142 15754
imp 15755 89
imp 15756 89
all 15757
imp 15758 89
imp 2577 15480
imp 1194 15486
imp 15761 89
imp 15762 89
imp 1268 15763
imp 15764 89
imp 15765 89
imp 2583 15766
imp 15767 89
imp 15768 89
all 15769
imp 15770 89
imp 15771 89
all 15772
imp 15773 89
imp 15774 89
all 15775
imp 15776 89
imp 15777 89
all 15778
imp 15779 89
imp 2582 15780
imp 15781 89
imp 15760 15782
imp 15783 89
imp 15784 89
imp 2573 15785
imp 15786 89
imp 15787 89
all 15788
imp 15789 89
imp 2142 15753
imp 15790 15791
all 15333
imp 5554 2413
imp 15794 89
imp 15795 89
all 15796
imp 15797 89
imp 8959 2091
imp 15798 15799
all 15800
all 15801
spec 2423 127 3649
spec 15802 112 15803
spec 15793 5 15804
spec 15792 1 15805
mp 15759 15806 3649
mp 2375 15807 3649
mp 2446 15728 15808
intro 15809
mp 2412 3649 3649
intro 15811
intro 15812
mp 2414 3649 15813
intro 15814
dne 15815
mp 2412 15810 15816
intro 15817
mp 2375 3649 3649
intro 15819
intro 15820
mp 2414 3649 15821
intro 15822
dne 15823
mp 2375 15818 15824
intro 15825
mp 2415 15826 3649
mp 37 3649 15827
intro 15828
gen 15829
mp 2417 3649 15830
intro 15831
dne 15832
intro 15833
intro 15834
gen 15835
gen 15836
gen 15837
gen 15838
mp 2458 15648 15839
intro 15840
= 169 127
imp 15842 89
all 15843
imp 15844 89
imp 15845 2380
= 1477 435
imp 940 2391
imp 15848 89
imp 15849 89
imp 15847 15850
imp 15851 89
imp 15852 89
all 15853
imp 15854 89
imp 15855 89
all 15856
imp 15857 89
imp 15858 89
all 15859
imp 15860 89
imp 15861 89
all 15862
imp 15863 89
imp 14931 15864
imp 15865 89
imp 15846 15866
imp 15867 89
imp 2146 15480
imp 1268 15653
imp 15870 89
imp 15871 89
imp 2154 15872
imp 15873 89
imp 15874 89
all 15875
imp 15876 89
imp 15877 89
all 15878
imp 15879 89
imp 15880 89
all 15881
imp 15882 89
imp 15883 89
all 15884
imp 15885 89
imp 2152 15886
imp 15887 89
imp 15869 15888
imp 15889 89
= 7915 902
imp 2365 15891
imp 2371 1471
imp 15893 89
imp 15892 15894
imp 15895 89
= 7915 1696
imp 2131 15897
imp 2138 1471
imp 15899 89
imp 15898 15900
imp 15901 89
imp 2142 104
imp 15902 15903
= 7915 2127
imp 2563 15905
imp 2569 1471
imp 15907 89
imp 15906 15908
imp 15909 89
imp 2573 104
imp 15910 15911
all 15912
= 18 2464
imp 8528 15914
= 2467 112
imp 15916 89
all 15917
imp 15918 89
imp 15919 1471
imp 15920 89
imp 15915 15921
imp 15922 89
imp 8528 9134
imp 15919 191
imp 15925 89
imp 15924 15926
imp 15927 89
imp 15928 104
imp 15923 15929
all 15930
all 15931
spec 2361 902 3649
spec 15932 51 15933
spec 15913 1 15934
spec 15904 5 15935
mp 2375 15936 3649
mp 15896 15937 3649
subst 15890 1 5 15938 3649
intro 15939
mp 2412 15940 15816
intro 15941
mp 2375 15942 15824
intro 15943
mp 2415 15944 3649
mp 15868 3649 15945
intro 15946
gen 15947
mp 2417 3649 15948
intro 15949
dne 15950
intro 15951
intro 15952
gen 15953
gen 15954
gen 15955
gen 15956
mp 2424 15841 15957
intro 15958
imp 132 89
= 18 25
= 9590 13
= 112 5
imp 15962 15963
all 15964
spec 46 5 3649
spec 15965 1 15966
spec 44 17 15967
= 2057 1
= 1 135
imp 2152 89
imp 15971 9935
spec 206 112 3649
spec 15972 17 15973
mp 15960 15974 3649
mp 1780 10023 15975
refl 25
law 15977
subst 15970 25 112 15976 15978
mp 2347 3649 3649
intro 15980
intro 15981
mp 2350 3649 15982
intro 15983
dne 15984
mp 1780 15985 15975
subst 15969 112 25 15979 15986
mp 15961 15968 15987
mp 104 3649 15988
intro 15989
mp 2353 3649 3649
intro 15991
intro 15992
mp 2355 3649 15993
intro 15994
dne 15995
mp 132 15996 3649
subst 3949 1 0 15997 3986
mp 2348 3649 3649
intro 15999
intro 16000
mp 2350 3649 16001
intro 16002
dne 16003
mp 132 16004 3649
subst 9167 0 1 15998 16005
mp 104 3649 16006
intro 16007
mp 15960 15990 16008
intro 16009
dne 16010
intro 16011
intro 16012
gen 16013
gen 16014
gen 16015
gen 16016
mp 2362 15959 16017
intro 16018
* 51 51
spec 56 51 3649
imp 251 1241
= 2 17
imp 16023 89
all 16024
imp 16025 89
= 1243 435
imp 940 1301
imp 16028 89
imp 16029 89
imp 16027 16030
imp 16031 89
imp 16032 89
all 16033
imp 16034 89
imp 16035 89
all 16036
imp 16037 89
imp 16038 89
all 16039
imp 16040 89
imp 16041 89
all 16042
imp 16043 89
imp 16026 16044
imp 16045 89
imp 16022 16046
imp 16047 89
= 912 0
imp 16049 89
all 16050
imp 16051 89
imp 16052 191
= 2 435
imp 16054 89
all 16055
imp 16056 89
= 1243 761
imp 1513 2310
imp 16059 89
imp 16060 89
imp 16058 16061
imp 16062 89
imp 16063 89
all 16064
imp 16065 89
imp 16066 89
all 16067
imp 16068 89
imp 16069 89
all 16070
imp 16071 89
imp 16072 89
all 16073
imp 16074 89
imp 16057 16075
imp 16076 89
imp 16053 16077
imp 16078 89
imp 16079 2615
imp 16080 89
imp 16081 89
imp 1292 16082
imp 16083 89
imp 16084 89
all 16085
imp 16086 89
imp 16087 89
all 16088
imp 16089 89
= 5 55
imp 14972 16091
imp 301 16092
imp 16090 16093
= 3072 0
imp 16095 89
all 16096
imp 16097 89
imp 16098 191
= 2 583
imp 16100 89
all 16101
imp 16102 89
= 1243 794
imp 3106 2310
imp 16105 89
imp 16106 89
imp 16104 16107
imp 16108 89
imp 16109 89
all 16110
imp 16111 89
imp 16112 89
all 16113
imp 16114 89
imp 16115 89
all 16116
imp 16117 89
imp 16118 89
all 16119
imp 16120 89
imp 16103 16121
imp 16122 89
imp 16099 16123
imp 16124 89
imp 16125 2253
imp 16126 89
imp 16127 89
imp 1292 16128
imp 16129 89
imp 16130 89
all 16131
imp 16132 89
imp 16133 89
all 16134
imp 16135 89
imp 2331 2209
imp 1292 16137
imp 16136 16138
all 16139
= 1107 0
imp 16141 89
all 16142
imp 16143 89
imp 16144 191
= 2 590
imp 16146 89
all 16147
imp 16148 89
= 1243 904
imp 1157 2310
imp 16151 89
imp 16152 89
imp 16150 16153
imp 16154 89
imp 16155 89
all 16156
imp 16157 89
imp 16158 89
all 16159
imp 16160 89
imp 16161 89
all 16162
imp 16163 89
imp 16164 89
all 16165
imp 16166 89
imp 16149 16167
imp 16168 89
imp 16145 16169
imp 16170 89
imp 16171 2253
imp 16172 89
imp 16173 89
imp 1292 16174
imp 16175 89
imp 16176 89
all 16177
imp 16178 89
imp 16179 89
all 16180
imp 16181 89
imp 16079 2209
imp 1292 16183
imp 16182 16184
all 16185
all 16186
= 6970 583
imp 16188 89
all 16189
imp 16190 89
imp 16191 191
= 1114 761
imp 16193 89
all 16194
imp 16195 89
= 1119 1045
imp 9709 2230
imp 16198 89
imp 16199 89
imp 16197 16200
imp 16201 89
imp 16202 89
all 16203
imp 16204 89
imp 16205 89
all 16206
imp 16207 89
imp 16208 89
all 16209
imp 16210 89
imp 16211 89
all 16212
imp 16213 89
imp 16196 16214
imp 16215 89
imp 16192 16216
imp 16217 89
imp 16218 2253
imp 16219 89
imp 16220 89
imp 1104 16221
imp 16222 89
imp 16223 89
all 16224
imp 16225 89
imp 16226 89
all 16227
imp 16228 89
= 3072 127
imp 16230 89
all 16231
imp 16232 89
imp 16233 191
= 128 583
imp 16235 89
all 16236
imp 16237 89
= 1477 794
imp 3106 2268
imp 16240 89
imp 16241 89
imp 16239 16242
imp 16243 89
imp 16244 89
all 16245
imp 16246 89
imp 16247 89
all 16248
imp 16249 89
imp 16250 89
all 16251
imp 16252 89
imp 16253 89
all 16254
imp 16255 89
imp 16238 16256
imp 16257 89
imp 16234 16258
imp 16259 89
imp 16260 2209
imp 2126 16261
imp 16229 16262
all 16263
all 16264
all 16265
spec 2296 5 3649
spec 16266 0 16267
spec 16187 1 16268
spec 16140 51 16269
spec 16094 51 16270
mp 2342 16271 3649
mp 301 16272 3649
spec 1322 5 3649
mp 16048 16273 16274
subst 104 16020 51 16021 16275
intro 16276
gen 16277
gen 16278
mp 2345 16019 16279
intro 16280
imp 1111 2380
imp 1194 2388
imp 16283 89
imp 16284 89
imp 1157 16285
imp 16286 89
imp 16287 89
imp 1120 16288
imp 16289 89
imp 16290 89
all 16291
imp 16292 89
imp 16293 89
all 16294
imp 16295 89
imp 16296 89
all 16297
imp 16298 89
imp 16299 89
all 16300
imp 16301 89
imp 1118 16302
imp 16303 89
imp 16282 16304
imp 16305 89
imp 9679 1471
imp 9709 2514
imp 16308 89
imp 16309 89
imp 9685 16310
imp 16311 89
imp 16312 89
all 16313
imp 16314 89
imp 16315 89
all 16316
imp 16317 89
imp 16318 89
all 16319
imp 16320 89
imp 16321 89
all 16322
imp 16323 89
imp 9684 16324
imp 16325 89
imp 16307 16326
imp 16327 89
imp 9730 104
imp 16328 16329
imp 9800 104
imp 10917 16331
all 16332
imp 10995 191
imp 9850 1858
imp 16335 89
imp 16336 89
imp 11001 16337
imp 16338 89
imp 16339 89
all 16340
imp 16341 89
imp 16342 89
all 16343
imp 16344 89
imp 16345 89
all 16346
imp 16347 89
imp 16348 89
all 16349
imp 16350 89
imp 11000 16351
imp 16352 89
imp 16334 16353
imp 16354 89
imp 16355 104
imp 11022 16356
all 16357
all 16358
spec 1884 583 3649
spec 16359 435 16360
spec 16333 1 16361
spec 16330 17 16362
mp 2251 16363 3649
mp 16306 16364 3649
subst 3949 1 17 16365 3986
subst 15479 17 1 16366 15589
subst 15443 112 5 15478 16367
subst 10209 59 419 16368 3649
intro 16369
mp 2254 3649 15596
intro 16371
dne 16372
mp 2252 16370 16373
intro 16374
mp 2251 3649 3649
intro 16376
intro 16377
mp 2254 3649 16378
intro 16379
dne 16380
mp 2251 16375 16381
intro 16382
mp 2255 3649 3649
intro 16384
intro 16385
mp 2257 3649 16386
intro 16387
dne 16388
mp 2255 16383 16389
intro 16390
mp 2257 3649 15620
intro 16392
dne 16393
mp 1104 16391 16394
intro 16395
mp 2258 16396 3649
mp 15442 3649 16397
intro 16398
gen 16399
mp 2260 3649 16400
intro 16401
dne 16402
mp 15441 3649 16403
intro 16404
gen 16405
mp 2263 3649 16406
intro 16407
dne 16408
intro 16409
intro 16410
intro 16411
gen 16412
gen 16413
gen 16414
gen 16415
gen 16416
mp 2297 16281 16417
intro 16418
spec 888 1 3649
imp 2750 89
all 16421
imp 16422 89
imp 2452 89
all 16424
imp 15165 2092
imp 16426 89
imp 16427 89
all 16428
imp 16429 89
imp 16430 89
all 16431
imp 16432 89
spec 2101 17 3649
spec 16433 5 16434
imp 5356 89
all 16436
imp 16437 89
= 419 59
imp 16439 89
imp 2613 16440
imp 16441 89
imp 16442 89
imp 975 16443
imp 16444 89
imp 16445 89
all 16446
imp 16447 89
imp 16448 89
all 16449
imp 16450 89
spec 16436 59 3649
= 912 984
imp 16453 89
all 16454
imp 16455 89
+ 989 435
= 17 16457
imp 16458 89
all 16459
imp 16460 89
imp 16461 89
imp 16456 16462
imp 16463 89
imp 16464 89
imp 982 16465
imp 16466 89
imp 16467 89
imp 247 16468
imp 16469 89
imp 16470 89
all 16471
imp 16472 89
imp 16473 89
all 16474
imp 16475 89
= 69 70
imp 16477 89
imp 2208 16478
imp 16479 89
imp 16480 89
imp 16476 16481
imp 16482 89
imp 16483 89
all 16484
imp 16485 89
spec 16449 5 3649
= 59 59
imp 16488 89
imp 2452 16489
imp 16490 89
imp 16491 89
imp 1447 16492
imp 16493 89
spec 16484 1 3649
mp 1447 3649 3649
mp 2452 3649 3649
mp 16488 16497 4951
intro 16498
mp 16491 16496 16499
intro 16500
mp 16494 16495 16501
intro 16502
mp 16486 16487 16503
intro 16504
mp 16451 16452 16505
intro 16506
mp 16438 3649 16507
intro 16508
gen 16509
mp 16425 16435 16510
intro 16511
dne 16512
mp 16423 3649 16513
intro 16514
gen 16515
mp 887 16420 16516
intro 16517
dne 16518
gen 16519
gen 16520
mp 2226 16419 16521
intro 16522
imp 2058 89
all 16524
imp 16525 89
= 302 18
imp 16526 16527
+ 2057 1
= 16529 51
imp 16530 89
all 16531
imp 16532 89
imp 16533 191
imp 16534 89
imp 16528 16535
imp 16536 89
imp 16537 89
all 16538
= 25 902
imp 16540 89
all 16541
imp 16542 89
= 8 2057
imp 16543 16544
= 2060 17
imp 16546 89
all 16547
imp 16548 89
imp 16549 191
imp 16550 89
imp 16545 16551
imp 16552 89
imp 16553 89
all 16554
imp 16555 89
spec 898 8 3649
spec 16556 51 16557
imp 16425 89
imp 811 191
= 1781 435
imp 940 1858
imp 16562 89
imp 16563 89
imp 16561 16564
imp 16565 89
imp 16566 89
all 16567
imp 16568 89
imp 16569 89
all 16570
imp 16571 89
imp 16572 89
all 16573
imp 16574 89
imp 16575 89
all 16576
imp 16577 89
imp 117 16578
imp 16579 89
imp 16560 16580
imp 16581 89
imp 16582 89
all 16583
spec 2051 1 3649
spec 2050 5 16585
imp 2208 89
all 16587
imp 16588 89
spec 16587 1 3649
= 7915 2057
imp 2056 16591
imp 2064 1471
imp 16593 89
imp 16592 16594
imp 16595 89
imp 16596 16583
imp 16597 89
spec 2450 5 3649
mp 16596 3649 3649
mp 16582 16600 3649
intro 16601
mp 16598 16599 16602
intro 16603
mp 2452 16590 16604
intro 16605
mp 16589 3649 16606
intro 16607
gen 16608
mp 16584 16586 16609
intro 16610
dne 16611
mp 16559 3649 16612
intro 16613
gen 16614
mp 16539 16558 16615
intro 16616
dne 16617
gen 16618
gen 16619
mp 2102 16523 16620
intro 16621
s 369
+ 16623 1
= 16624 17
imp 16625 89
all 16626
imp 16627 89
imp 16628 191
= 25 369
imp 16630 89
all 16631
imp 16632 89
= 1043 844
= 912 1933
imp 16635 89
all 16636
imp 16637 89
+ 1938 435
= 17 16639
imp 16640 89
all 16641
imp 16642 89
imp 16643 89
imp 16638 16644
imp 16645 89
imp 16646 89
imp 1930 16647
imp 16648 89
imp 16649 89
imp 247 16650
imp 16651 89
imp 16652 89
all 16653
imp 16654 89
imp 16655 89
all 16656
imp 16657 89
imp 16658 1745
imp 16659 89
imp 16660 89
imp 16634 16661
imp 16662 89
imp 16663 89
all 16664
imp 16665 89
imp 16666 89
all 16667
imp 16668 89
imp 16669 89
all 16670
imp 16671 89
imp 16672 89
all 16673
imp 16674 89
imp 16633 16675
imp 16676 89
imp 16629 16677
imp 16678 89
imp 16679 89
all 16680
imp 16681 89
all 16682
imp 2051 16683
all 16684
imp 311 191
= 25 0
imp 16687 89
all 16688
imp 16689 89
= 1043 0
= 912 234
imp 16692 89
all 16693
imp 16694 89
+ 239 435
= 17 16696
imp 16697 89
all 16698
imp 16699 89
imp 16700 89
imp 16695 16701
imp 16702 89
imp 16703 89
imp 289 16704
imp 16705 89
imp 16706 89
imp 247 16707
imp 16708 89
imp 16709 89
all 16710
imp 16711 89
imp 16712 89
all 16713
imp 16714 89
imp 16715 1745
imp 16716 89
imp 16717 89
imp 16691 16718
imp 16719 89
imp 16720 89
all 16721
imp 16722 89
imp 16723 89
all 16724
imp 16725 89
imp 16726 89
all 16727
imp 16728 89
imp 16729 89
all 16730
imp 16731 89
imp 16690 16732
imp 16733 89
imp 16686 16734
imp 16735 89
imp 16736 89
all 16737
imp 16738 89
all 16739
ind 2051
imp 315 900
imp 216 89
all 16743
imp 16744 89
imp 16715 1018
imp 16746 89
imp 16747 89
imp 8633 16748
imp 16749 89
imp 16750 89
all 16751
imp 16752 89
imp 16753 89
all 16754
imp 16755 89
imp 16756 89
all 16757
imp 16758 89
imp 16759 89
all 16760
imp 16761 89
imp 16745 16762
imp 16763 89
imp 16742 16764
imp 16765 89
spec 16737 0 3649
imp 315 16766
spec 1041 0 3649
spec 16768 1 16769
imp 12349 315
imp 97 16771
spec 210 0 3649
spec 16772 1 16773
spec 97 1 3649
mp 97 16774 16775
refl 0
law 16777
subst 191 0 1 3649 16778
mp 191 3649 16779
intro 16780
mp 12349 16776 16781
mp 315 16770 16782
mp 16766 16767 16783
intro 16784
mp 16739 3649 16785
intro 16786
imp 315 1241
imp 16715 1890
imp 16789 89
imp 16790 89
imp 8633 16791
imp 16792 89
imp 16793 89
all 16794
imp 16795 89
imp 16796 89
all 16797
imp 16798 89
imp 16799 89
all 16800
imp 16801 89
imp 16802 89
all 16803
imp 16804 89
imp 16745 16805
imp 16806 89
imp 16788 16807
imp 16808 89
spec 16737 51 3649
subst 3949 1 0 3649 3986
spec 1322 0 3649
subst 16809 0 1 16811 16812
mp 16809 16810 16813
intro 16814
mp 16739 3649 16815
intro 16816
mp 192 16787 16817
intro 16818
dne 16819
gen 16820
mp 16740 16741 16821
spec 198 1 3649
mp 192 16823 3649
= 1983 112
imp 16825 89
all 16826
imp 16827 89
imp 16828 191
= 113 632
imp 16830 89
all 16831
imp 16832 89
= 1781 948
imp 2017 1858
imp 16835 89
imp 16836 89
imp 16834 16837
imp 16838 89
imp 16839 89
all 16840
imp 16841 89
imp 16842 89
all 16843
imp 16844 89
imp 16845 89
all 16846
imp 16847 89
imp 16848 89
all 16849
imp 16850 89
imp 16833 16851
imp 16852 89
imp 16829 16853
imp 16854 89
imp 16855 89
all 16856
imp 16857 89
= 633 17
imp 16859 89
all 16860
imp 16861 89
imp 16862 191
= 1043 590
imp 1806 1745
imp 16865 89
imp 16866 89
imp 16864 16867
imp 16868 89
imp 16869 89
all 16870
imp 16871 89
imp 16872 89
all 16873
imp 16874 89
imp 16875 89
all 16876
imp 16877 89
imp 16878 89
all 16879
imp 16880 89
imp 14926 16881
imp 16882 89
imp 16863 16883
imp 16884 89
imp 16885 89
all 16886
= 912 17
imp 16888 89
all 16889
imp 16890 89
imp 16891 191
= 1043 761
imp 1513 1745
imp 16894 89
imp 16895 89
imp 16893 16896
imp 16897 89
imp 16898 89
all 16899
imp 16900 89
imp 16901 89
all 16902
imp 16903 89
imp 16904 89
all 16905
imp 16906 89
imp 16907 89
all 16908
imp 16909 89
imp 9982 16910
imp 16911 89
imp 16892 16912
imp 16913 89
imp 16914 89
all 16915
imp 16916 89
spec 16917 1 3649
= 1654 127
imp 16919 89
all 16920
imp 16921 89
imp 16922 191
= 128 634
imp 16924 89
all 16925
imp 16926 89
= 1477 913
imp 1695 2268
imp 16929 89
imp 16930 89
imp 16928 16931
imp 16932 89
imp 16933 89
all 16934
imp 16935 89
imp 16936 89
all 16937
imp 16938 89
imp 16939 89
all 16940
imp 16941 89
imp 16942 89
all 16943
imp 16944 89
imp 16927 16945
imp 16946 89
imp 16923 16947
imp 16948 89
imp 16949 89
all 16950
imp 16951 89
= 912 369
imp 16953 89
all 16954
imp 16955 89
imp 16956 191
= 1922 761
imp 1513 1961
imp 16959 89
imp 16960 89
imp 16958 16961
imp 16962 89
imp 16963 89
all 16964
imp 16965 89
imp 16966 89
all 16967
imp 16968 89
imp 16969 89
all 16970
imp 16971 89
imp 16972 89
all 16973
imp 16974 89
imp 2630 16975
imp 16976 89
imp 16957 16977
imp 16978 89
imp 16979 89
all 16980
imp 14647 89
all 16982
imp 16983 89
spec 16984 6 3649
= 12013 435
imp 16986 89
all 16987
imp 16988 89
imp 16989 191
= 2148 844
imp 16991 89
all 16992
imp 16993 89
= 2153 1053
imp 12047 2639
imp 16996 89
imp 16997 89
imp 16995 16998
imp 16999 89
imp 17000 89
all 17001
imp 17002 89
imp 17003 89
all 17004
imp 17005 89
imp 17006 89
all 17007
imp 17008 89
imp 17009 89
all 17010
imp 17011 89
imp 16994 17012
imp 17013 89
imp 16990 17014
imp 17015 89
imp 17016 89
all 17017
imp 17018 89
imp 16922 216
imp 1548 1702
imp 17021 89
imp 17022 89
imp 1695 17023
imp 17024 89
imp 17025 89
imp 16928 17026
imp 17027 89
imp 17028 89
all 17029
imp 17030 89
imp 17031 89
all 17032
imp 17033 89
imp 17034 89
all 17035
imp 17036 89
imp 17037 89
all 17038
imp 17039 89
imp 16927 17040
imp 17041 89
imp 17020 17042
imp 17043 89
spec 17017 8 3649
= 12013 5
imp 17046 89
all 17047
imp 17048 89
= 18 0
imp 17049 17050
= 8 844
imp 17052 89
all 17053
imp 17054 89
= 902 1053
* 59 2127
= 17057 17
imp 17058 89
imp 1009 17059
imp 17060 89
imp 17061 89
imp 975 17062
imp 17063 89
imp 17064 89
imp 12047 17065
imp 17066 89
imp 17067 89
imp 17056 17068
imp 17069 89
imp 17070 89
all 17071
imp 17072 89
imp 17073 89
all 17074
imp 17075 89
imp 17076 89
all 17077
imp 17078 89
imp 17079 89
all 17080
imp 17081 89
imp 17055 17082
imp 17083 89
imp 17051 17084
imp 17085 89
subst 3981 112 168 3649 7375
= 912 112
imp 17088 89
all 17089
imp 17090 89
imp 17091 1471
= 113 435
imp 17093 89
all 17094
imp 17095 89
= 1781 761
imp 1513 1833
imp 17098 89
imp 17099 89
imp 17097 17100
imp 17101 89
imp 17102 89
all 17103
imp 17104 89
imp 17105 89
all 17106
imp 17107 89
imp 17108 89
all 17109
imp 17110 89
imp 17111 89
all 17112
imp 17113 89
imp 17096 17114
imp 17115 89
imp 17092 17116
imp 17117 89
imp 16233 2380
imp 3106 2391
imp 17120 89
imp 17121 89
imp 16239 17122
imp 17123 89
imp 17124 89
all 17125
imp 17126 89
imp 17127 89
all 17128
imp 17129 89
imp 17130 89
all 17131
imp 17132 89
imp 17133 89
all 17134
imp 17135 89
imp 16238 17136
imp 17137 89
imp 17119 17138
imp 17139 89
= 3072 632
imp 17141 89
all 17142
imp 17143 89
imp 17144 191
= 1588 794
imp 3106 1631
imp 17147 89
imp 17148 89
imp 17146 17149
imp 17150 89
imp 17151 89
all 17152
imp 17153 89
imp 17154 89
all 17155
imp 17156 89
imp 17157 89
all 17158
imp 17159 89
imp 17160 89
all 17161
imp 17162 89
imp 15205 17163
imp 17164 89
imp 17145 17165
imp 17166 89
= 12013 632
imp 17168 89
all 17169
imp 17170 89
imp 17171 16687
= 633 844
imp 17173 89
all 17174
imp 17175 89
= 1588 1053
* 59 5879
= 17178 17
imp 17179 89
imp 1009 17180
imp 17181 89
imp 17182 89
imp 1624 17183
imp 17184 89
imp 17185 89
imp 12047 17186
imp 17187 89
imp 17188 89
imp 17177 17189
imp 17190 89
imp 17191 89
all 17192
imp 17193 89
imp 17194 89
all 17195
imp 17196 89
imp 17197 89
all 17198
imp 17199 89
imp 17200 89
all 17201
imp 17202 89
imp 17176 17203
imp 17204 89
imp 17172 17205
imp 17206 89
imp 17167 17207
imp 17140 17208
= 1107 435
imp 17210 89
all 17211
imp 17212 89
imp 17213 1471
= 2148 590
imp 17215 89
all 17216
imp 17217 89
= 2153 904
imp 1157 2181
imp 17220 89
imp 17221 89
imp 17219 17222
imp 17223 89
imp 17224 89
all 17225
imp 17226 89
imp 17227 89
all 17228
imp 17229 89
imp 17230 89
all 17231
imp 17232 89
imp 17233 89
all 17234
imp 17235 89
imp 17218 17236
imp 17237 89
imp 17214 17238
imp 17239 89
= 1107 634
imp 17241 89
all 17242
imp 17243 89
imp 17244 191
= 9190 904
imp 1157 9218
imp 17247 89
imp 17248 89
imp 17246 17249
imp 17250 89
imp 17251 89
all 17252
imp 17253 89
imp 17254 89
all 17255
imp 17256 89
imp 17257 89
all 17258
imp 17259 89
imp 17260 89
all 17261
imp 17262 89
imp 15247 17263
imp 17264 89
imp 17245 17265
imp 17266 89
= 12101 634
imp 17268 89
all 17269
imp 17270 89
imp 17271 216
= 912 948
imp 17273 89
all 17274
imp 17275 89
= 9190 1521
imp 7196 1702
imp 17278 89
imp 17279 89
imp 12131 17280
imp 17281 89
imp 17282 89
imp 17277 17283
imp 17284 89
imp 17285 89
all 17286
imp 17287 89
imp 17288 89
all 17289
imp 17290 89
imp 17291 89
all 17292
imp 17293 89
imp 17294 89
all 17295
imp 17296 89
imp 17276 17297
imp 17298 89
imp 17272 17299
imp 17300 89
imp 17267 17301
imp 17240 17302
all 17303
imp 8905 1471
= 113 761
imp 17306 89
all 17307
imp 17308 89
= 1781 1045
imp 9709 1833
imp 17311 89
imp 17312 89
imp 17310 17313
imp 17314 89
imp 17315 89
all 17316
imp 17317 89
imp 17318 89
all 17319
imp 17320 89
imp 17321 89
all 17322
imp 17323 89
imp 17324 89
all 17325
imp 17326 89
imp 17309 17327
imp 17328 89
imp 17305 17329
imp 17330 89
= 6970 369
imp 17332 89
all 17333
imp 17334 89
imp 17335 191
= 1922 1045
imp 9709 1961
imp 17338 89
imp 17339 89
imp 17337 17340
imp 17341 89
imp 17342 89
all 17343
imp 17344 89
imp 17345 89
all 17346
imp 17347 89
imp 17348 89
all 17349
imp 17350 89
imp 17351 89
all 17352
imp 17353 89
imp 9086 17354
imp 17355 89
imp 17336 17356
imp 17357 89
+ 8645 1
= 17359 369
imp 17360 89
all 17361
imp 17362 89
imp 17363 216
= 1922 1486
imp 13301 2020
imp 17366 89
imp 17367 89
imp 17365 17368
imp 17369 89
imp 17370 89
all 17371
imp 17372 89
imp 17373 89
all 17374
imp 17375 89
imp 17376 89
all 17377
imp 17378 89
imp 17379 89
all 17380
imp 17381 89
imp 8900 17382
imp 17383 89
imp 17364 17384
imp 17385 89
imp 17358 17386
imp 17331 17387
all 17388
all 17389
spec 2046 127 3649
spec 17390 17 17391
spec 17304 5 17392
spec 17209 1 17393
mp 17118 17394 3649
mp 16979 17395 3649
subst 17086 168 112 17087 17396
mp 17044 17045 17397
intro 17398
mp 17019 3649 17399
intro 17400
gen 17401
mp 16981 16985 17402
intro 17403
dne 17404
mp 16952 3649 17405
intro 17406
gen 17407
mp 16887 16918 17408
intro 17409
dne 17410
mp 16858 3649 17411
intro 17412
gen 17413
mp 196 16824 17414
intro 17415
dne 17416
mp 16682 3649 17417
intro 17418
+ 270 1
= 17420 5
imp 17421 89
all 17422
imp 17423 89
imp 17424 1241
= 8 168
imp 17426 89
all 17427
imp 17428 89
= 902 634
= 912 8647
imp 17431 89
all 17432
imp 17433 89
+ 8652 435
= 17 17435
imp 17436 89
all 17437
imp 17438 89
imp 17439 89
imp 17434 17440
imp 17441 89
imp 17442 89
imp 8644 17443
imp 17444 89
imp 17445 89
imp 247 17446
imp 17447 89
imp 17448 89
all 17449
imp 17450 89
imp 17451 89
all 17452
imp 17453 89
imp 17454 1890
imp 17455 89
imp 17456 89
imp 17430 17457
imp 17458 89
imp 17459 89
all 17460
imp 17461 89
imp 17462 89
all 17463
imp 17464 89
imp 17465 89
all 17466
imp 17467 89
imp 17468 89
all 17469
imp 17470 89
imp 17429 17471
imp 17472 89
imp 17425 17473
imp 17474 89
spec 16680 51 3649
= 16624 5
imp 17477 89
all 17478
imp 17479 89
imp 17480 1241
= 8 369
imp 17482 89
all 17483
imp 17484 89
= 902 844
imp 16658 1890
imp 17487 89
imp 17488 89
imp 17486 17489
imp 17490 89
imp 17491 89
all 17492
imp 17493 89
imp 17494 89
all 17495
imp 17496 89
imp 17497 89
all 17498
imp 17499 89
imp 17500 89
all 17501
imp 17502 89
imp 17485 17503
imp 17504 89
imp 17481 17505
imp 17506 89
spec 1322 6 3649
subst 17507 0 1 16811 17508
mp 17475 17476 17509
intro 17510
mp 16682 3649 17511
intro 17512
mp 192 17419 17513
intro 17514
dne 17515
gen 17516
intro 17517
gen 17518
mp 16685 16822 17519
mp 2052 16622 17520
intro 17521
imp 14759 89
= 17 112
imp 17524 89
imp 3730 89
= 633 5
imp 17527 89
all 17528
imp 17529 89
imp 17526 17530
imp 706 17531
spec 210 17 3649
spec 17532 112 17533
mp 1780 17534 12303
subst 5887 17 112 3649 6827
mp 14759 3649 17536
intro 17537
mp 17525 17535 17538
imp 1658 17050
imp 1624 17062
imp 17541 89
imp 17542 89
imp 1695 17543
imp 17544 89
imp 17545 89
imp 1660 17546
imp 17547 89
imp 17548 89
all 17549
imp 17550 89
imp 17551 89
all 17552
imp 17553 89
imp 17554 89
all 17555
imp 17556 89
imp 17557 89
all 17558
imp 17559 89
imp 638 17560
imp 17561 89
imp 17540 17562
imp 17563 89
imp 1582 1471
imp 1624 1554
imp 17566 89
imp 17567 89
imp 1513 17568
imp 17569 89
imp 17570 89
imp 1589 17571
imp 17572 89
imp 17573 89
all 17574
imp 17575 89
imp 17576 89
all 17577
imp 17578 89
imp 17579 89
all 17580
imp 17581 89
imp 17582 89
all 17583
imp 17584 89
imp 1587 17585
imp 17586 89
imp 17565 17587
imp 17588 89
+ 632 5
= 17590 435
imp 3076 15480
imp 3106 15653
imp 17593 89
imp 17594 89
imp 3082 17595
imp 17596 89
imp 17597 89
all 17598
imp 17599 89
imp 17600 89
all 17601
imp 17602 89
imp 17603 89
all 17604
imp 17605 89
imp 17606 89
all 17607
imp 17608 89
imp 3081 17609
imp 17610 89
imp 17592 17611
imp 17612 89
= 3072 634
imp 17614 89
all 17615
imp 17616 89
imp 17617 191
= 912 583
imp 17619 89
all 17620
imp 17621 89
= 9190 794
imp 3106 9218
imp 17624 89
imp 17625 89
imp 17623 17626
imp 17627 89
imp 17628 89
all 17629
imp 17630 89
imp 17631 89
all 17632
imp 17633 89
imp 17634 89
all 17635
imp 17636 89
imp 17637 89
all 17638
imp 17639 89
imp 17622 17640
imp 17641 89
imp 17618 17642
imp 17643 89
= 113 0
imp 12017 17645
* 59 7827
= 17647 17
imp 17648 89
imp 1009 17649
imp 17650 89
imp 17651 89
imp 7196 17652
imp 17653 89
imp 17654 89
imp 12047 17655
imp 17656 89
imp 17657 89
imp 12023 17658
imp 17659 89
imp 17660 89
all 17661
imp 17662 89
imp 17663 89
all 17664
imp 17665 89
imp 17666 89
all 17667
imp 17668 89
imp 17669 89
all 17670
imp 17671 89
imp 12022 17672
imp 17673 89
imp 17646 17674
imp 17675 89
imp 17644 17676
imp 17613 17677
imp 17591 17678
+ 634 17
= 17680 583
= 1107 844
imp 17682 89
all 17683
imp 17684 89
imp 17685 191
= 3072 590
imp 17687 89
all 17688
imp 17689 89
= 3228 904
imp 1157 9301
imp 17692 89
imp 17693 89
imp 17691 17694
imp 17695 89
imp 17696 89
all 17697
imp 17698 89
imp 17699 89
all 17700
imp 17701 89
imp 17702 89
all 17703
imp 17704 89
imp 17705 89
all 17706
imp 17707 89
imp 17690 17708
imp 17709 89
imp 17686 17710
imp 17711 89
= 12101 844
imp 17713 89
all 17714
imp 17715 89
imp 17716 216
= 3072 948
imp 17718 89
all 17719
imp 17720 89
= 3228 1521
imp 3265 1702
imp 17723 89
imp 17724 89
imp 12131 17725
imp 17726 89
imp 17727 89
imp 17722 17728
imp 17729 89
imp 17730 89
all 17731
imp 17732 89
imp 17733 89
all 17734
imp 17735 89
imp 17736 89
all 17737
imp 17738 89
imp 17739 89
all 17740
imp 17741 89
imp 17721 17742
imp 17743 89
imp 17717 17744
imp 17745 89
imp 17712 17746
imp 10249 17747
imp 17681 17748
all 17749
+ 844 17
= 17751 590
= 6970 948
imp 17753 89
all 17754
imp 17755 89
imp 17756 191
= 1107 761
imp 17758 89
all 17759
imp 17760 89
= 8697 1045
imp 9709 8831
imp 17763 89
imp 17764 89
imp 17762 17765
imp 17766 89
imp 17767 89
all 17768
imp 17769 89
imp 17770 89
all 17771
imp 17772 89
imp 17773 89
all 17774
imp 17775 89
imp 17776 89
all 17777
imp 17778 89
imp 17761 17779
imp 17780 89
imp 17757 17781
imp 17782 89
= 17359 948
imp 17784 89
all 17785
imp 17786 89
imp 17787 216
= 1107 913
imp 17789 89
all 17790
imp 17791 89
= 8697 1486
imp 8733 1702
imp 17794 89
imp 17795 89
imp 13301 17796
imp 17797 89
imp 17798 89
imp 17793 17799
imp 17800 89
imp 17801 89
all 17802
imp 17803 89
imp 17804 89
all 17805
imp 17806 89
imp 17807 89
all 17808
imp 17809 89
imp 17810 89
all 17811
imp 17812 89
imp 17792 17813
imp 17814 89
imp 17788 17815
imp 17816 89
imp 17783 17817
imp 16328 17818
imp 17752 17819
all 17820
all 17821
= 1465 761
= 7073 127
imp 17824 89
all 17825
imp 17826 89
imp 17827 1471
= 128 794
imp 17829 89
all 17830
imp 17831 89
= 1477 1166
imp 9779 1557
imp 17834 89
imp 17835 89
imp 17833 17836
imp 17837 89
imp 17838 89
all 17839
imp 17840 89
imp 17841 89
all 17842
imp 17843 89
imp 17844 89
all 17845
imp 17846 89
imp 17847 89
all 17848
imp 17849 89
imp 17832 17850
imp 17851 89
imp 17828 17852
imp 17853 89
= 7073 632
imp 17855 89
all 17856
imp 17857 89
imp 17858 191
= 633 794
imp 17860 89
all 17861
imp 17862 89
= 1588 1166
imp 9779 1631
imp 17865 89
imp 17866 89
imp 17864 17867
imp 17868 89
imp 17869 89
all 17870
imp 17871 89
imp 17872 89
all 17873
imp 17874 89
imp 17875 89
all 17876
imp 17877 89
imp 17878 89
all 17879
imp 17880 89
imp 17863 17881
imp 17882 89
imp 17859 17883
imp 17884 89
= 12890 632
imp 17886 89
all 17887
imp 17888 89
imp 17889 216
= 633 1053
imp 17891 89
all 17892
imp 17893 89
= 1588 1167
imp 12925 1705
imp 17896 89
imp 17897 89
imp 17895 17898
imp 17899 89
imp 17900 89
all 17901
imp 17902 89
imp 17903 89
all 17904
imp 17905 89
imp 17906 89
all 17907
imp 17908 89
imp 17909 89
all 17910
imp 17911 89
imp 17894 17912
imp 17913 89
imp 17890 17914
imp 17915 89
imp 17885 17916
imp 17854 17917
imp 17823 17918
all 17919
all 17920
all 17921
spec 1733 127 3649
spec 17922 112 17923
spec 17822 1 17924
spec 17750 17 17925
spec 17679 5 17926
mp 1918 17927 3649
mp 11963 17928 3649
mp 17589 17929 3649
mp 17564 3649 17930
intro 17931
gen 17932
mp 1920 17539 17933
intro 17934
dne 17935
mp 2041 3649 17936
intro 17937
= 1 18
= 13 51
= 736 112
imp 17941 89
all 17942
imp 17943 89
imp 17944 1241
= 113 112
imp 17946 89
all 17947
imp 17948 89
= 1781 583
imp 1830 1298
imp 17951 89
imp 17952 89
imp 1080 17953
imp 17954 89
imp 17955 89
imp 17950 17956
imp 17957 89
imp 17958 89
all 17959
imp 17960 89
imp 17961 89
all 17962
imp 17963 89
imp 17964 89
all 17965
imp 17966 89
imp 17967 89
all 17968
imp 17969 89
imp 17949 17970
imp 17971 89
imp 17945 17972
imp 17973 89
imp 17944 1471
imp 1080 1833
imp 17976 89
imp 17977 89
imp 17950 17978
imp 17979 89
imp 17980 89
all 17981
imp 17982 89
imp 17983 89
all 17984
imp 17985 89
imp 17986 89
all 17987
imp 17988 89
imp 17989 89
all 17990
imp 17991 89
imp 17949 17992
imp 17993 89
imp 17975 17994
imp 17995 89
= 633 127
imp 17997 89
all 17998
imp 17999 89
imp 18000 2380
= 128 127
imp 18002 89
all 18003
imp 18004 89
= 1477 590
imp 1806 2391
imp 18007 89
imp 18008 89
imp 18006 18009
imp 18010 89
imp 18011 89
all 18012
imp 18013 89
imp 18014 89
all 18015
imp 18016 89
imp 18017 89
all 18018
imp 18019 89
imp 18020 89
all 18021
imp 18022 89
imp 18005 18023
imp 18024 89
imp 18001 18025
imp 18026 89
imp 18000 191
imp 1806 2268
imp 18029 89
imp 18030 89
imp 18006 18031
imp 18032 89
imp 18033 89
all 18034
imp 18035 89
imp 18036 89
all 18037
imp 18038 89
imp 18039 89
all 18040
imp 18041 89
imp 18042 89
all 18043
imp 18044 89
imp 18005 18045
imp 18046 89
imp 18028 18047
imp 18048 89
imp 18049 9167
imp 18027 18050
= 912 435
imp 18052 89
all 18053
imp 18054 89
imp 18055 1471
= 2148 435
imp 18057 89
all 18058
imp 18059 89
= 2153 761
imp 1513 2181
imp 18062 89
imp 18063 89
imp 18061 18064
imp 18065 89
imp 18066 89
all 18067
imp 18068 89
imp 18069 89
all 18070
imp 18071 89
imp 18072 89
all 18073
imp 18074 89
imp 18075 89
all 18076
imp 18077 89
imp 18060 18078
imp 18079 89
imp 18056 18080
imp 18081 89
imp 18055 191
imp 1513 2639
imp 18084 89
imp 18085 89
imp 18061 18086
imp 18087 89
imp 18088 89
all 18089
imp 18090 89
imp 18091 89
all 18092
imp 18093 89
imp 18094 89
all 18095
imp 18096 89
imp 18097 89
all 18098
imp 18099 89
imp 18060 18100
imp 18101 89
imp 18083 18102
imp 18103 89
imp 18104 104
imp 18082 18105
all 18106
imp 9425 1471
= 113 583
imp 18109 89
all 18110
imp 18111 89
= 1781 794
imp 3106 1833
imp 18114 89
imp 18115 89
imp 18113 18116
imp 18117 89
imp 18118 89
all 18119
imp 18120 89
imp 18121 89
all 18122
imp 18123 89
imp 18124 89
all 18125
imp 18126 89
imp 18127 89
all 18128
imp 18129 89
imp 18112 18130
imp 18131 89
imp 18108 18132
imp 18133 89
imp 9425 191
imp 3106 1858
imp 18136 89
imp 18137 89
imp 18113 18138
imp 18139 89
imp 18140 89
all 18141
imp 18142 89
imp 18143 89
all 18144
imp 18145 89
imp 18146 89
all 18147
imp 18148 89
imp 18149 89
all 18150
imp 18151 89
imp 18112 18152
imp 18153 89
imp 18135 18154
imp 18155 89
imp 18156 104
imp 18134 18157
all 18158
all 18159
spec 1884 17 3649
spec 18160 17 18161
spec 18107 5 18162
spec 18051 51 18163
subst 2412 112 17 3649 3649
mp 17996 18164 18165
spec 1911 17 3649
mp 17974 18166 18167
subst 3733 5 51 18168 3945
= 302 51
imp 1652 191
imp 1582 18171
spec 14650 168 14651
spec 18172 1 18173
subst 3981 112 17 3649 7375
spec 92 168 3649
subst 9391 17 112 18175 18176
mp 1916 18174 18177
mp 1982 18178 3649
subst 3949 1 0 18179 3986
add0 51
law 18181
subst 18170 0 1 18180 18182
subst 17940 51 5 18169 18183
refl 8
law 18185
subst 17939 8 51 18184 18186
imp 9391 1241
= 1588 127
imp 1624 1298
imp 18190 89
imp 18191 89
imp 1268 18192
imp 18193 89
imp 18194 89
imp 18189 18195
imp 18196 89
imp 18197 89
all 18198
imp 18199 89
imp 18200 89
all 18201
imp 18202 89
imp 18203 89
all 18204
imp 18205 89
imp 18206 89
all 18207
imp 18208 89
imp 17530 18209
imp 18210 89
imp 18188 18211
imp 18212 89
= 369 193
subst 18214 17 112 18175 12199
spec 1911 168 3649
subst 18213 168 369 18215 18216
subst 11985 51 8 18187 18217
mp 2041 3649 18218
intro 18219
mp 17523 17938 18220
intro 18221
dne 18222
mp 2041 3649 18223
intro 18224
= 13 0
= 2 0
= 113 369
imp 18228 89
all 18229
imp 18230 89
imp 706 9930
imp 1470 18232
imp 108 3227
imp 14620 18234
all 18235
spec 125 369 3649
spec 18236 17 18237
spec 18233 168 18238
mp 1775 18239 3649
spec 102 17 3649
mp 18231 18240 18241
mp 1916 18174 18242
mp 1982 18243 3649
subst 3949 1 0 18244 3986
add0 0
law 18246
subst 18227 0 1 18245 18247
subst 18226 0 5 14656 18248
subst 17939 8 0 18249 18186
imp 12166 900
imp 1695 1018
imp 18252 89
imp 18253 89
imp 12172 18254
imp 18255 89
imp 18256 89
all 18257
imp 18258 89
imp 18259 89
all 18260
imp 18261 89
imp 18262 89
all 18263
imp 18264 89
imp 18265 89
all 18266
imp 18267 89
imp 12171 18268
imp 18269 89
imp 18251 18270
imp 18271 89
imp 12166 18272
spec 1041 369 3649
spec 18273 168 18274
mp 1987 18275 14705
subst 11985 0 8 18250 18276
mp 2041 3649 18277
intro 18278
mp 12298 18225 18279
intro 18280
dne 18281
intro 18282
intro 18283
gen 18284
gen 18285
gen 18286
gen 18287
mp 2047 17522 18288
intro 18289
= 169 17
imp 18291 89
all 18292
imp 18293 89
imp 18294 1241
= 25 17
imp 18296 89
all 18297
imp 18298 89
= 1043 435
imp 1104 1298
imp 18301 89
imp 18302 89
imp 940 18303
imp 18304 89
imp 18305 89
imp 18300 18306
imp 18307 89
imp 18308 89
all 18309
imp 18310 89
imp 18311 89
all 18312
imp 18313 89
imp 18314 89
all 18315
imp 18316 89
imp 18317 89
all 18318
imp 18319 89
imp 18299 18320
imp 18321 89
imp 18295 18322
imp 18323 89
* 52 51
= 18325 1
= 7955 5
= 9596 17
= 1293 5
imp 18329 17974
imp 1351 18330
imp 1447 18331
imp 1447 18332
imp 18328 18333
= 5571 112
imp 18000 1241
imp 1548 1298
imp 18337 89
imp 18338 89
imp 1806 18339
imp 18340 89
imp 18341 89
imp 18006 18342
imp 18343 89
imp 18344 89
all 18345
imp 18346 89
imp 18347 89
all 18348
imp 18349 89
imp 18350 89
all 18351
imp 18352 89
imp 18353 89
all 18354
imp 18355 89
imp 18005 18356
imp 18357 89
imp 18336 18358
imp 18359 89
imp 1294 18360
imp 1351 18361
imp 2126 18362
imp 16476 18363
imp 18335 18364
all 18365
= 2683 127
imp 18055 1241
imp 2178 1298
imp 18369 89
imp 18370 89
imp 1513 18371
imp 18372 89
imp 18373 89
imp 18061 18374
imp 18375 89
imp 18376 89
all 18377
imp 18378 89
imp 18379 89
all 18380
imp 18381 89
imp 18382 89
all 18383
imp 18384 89
imp 18385 89
all 18386
imp 18387 89
imp 18060 18388
imp 18389 89
imp 18368 18390
imp 18391 89
imp 1294 18392
imp 1351 18393
imp 975 18394
imp 1268 18395
imp 18367 18396
all 18397
all 18398
= 3072 583
imp 18400 89
all 18401
imp 18402 89
imp 18403 1241
= 1114 583
imp 18405 89
all 18406
imp 18407 89
= 1119 794
imp 1194 1298
imp 18410 89
imp 18411 89
imp 3106 18412
imp 18413 89
imp 18414 89
imp 18409 18415
imp 18416 89
imp 18417 89
all 18418
imp 18419 89
imp 18420 89
all 18421
imp 18422 89
imp 18423 89
all 18424
imp 18425 89
imp 18426 89
all 18427
imp 18428 89
imp 18408 18429
imp 18430 89
imp 18404 18431
imp 18432 89
imp 1294 18433
imp 1009 18434
imp 1104 18435
imp 940 18436
imp 18300 18437
all 18438
all 18439
all 18440
= 1107 590
imp 18442 89
all 18443
imp 18444 89
imp 18445 1112
= 2481 590
imp 18447 89
all 18448
imp 18449 89
= 2486 904
imp 2511 1200
imp 18452 89
imp 18453 89
imp 1157 18454
imp 18455 89
imp 18456 89
imp 18451 18457
imp 18458 89
imp 18459 89
all 18460
imp 18461 89
imp 18462 89
all 18463
imp 18464 89
imp 18465 89
all 18466
imp 18467 89
imp 18468 89
all 18469
imp 18470 89
imp 18450 18471
imp 18472 89
imp 18446 18473
imp 18474 89
imp 1106 18475
imp 1009 18476
imp 1830 18477
imp 1080 18478
imp 17950 18479
all 18480
all 18481
all 18482
all 18483
imp 16191 1112
imp 9709 1203
imp 18486 89
imp 18487 89
imp 16197 18488
imp 18489 89
imp 18490 89
all 18491
imp 18492 89
imp 18493 89
all 18494
imp 18495 89
imp 18496 89
all 18497
imp 18498 89
imp 18499 89
all 18500
imp 18501 89
imp 16196 18502
imp 18503 89
imp 18485 18504
imp 18505 89
imp 1106 18506
imp 1009 18507
imp 1104 18508
imp 1806 18509
imp 16864 18510
all 18511
all 18512
all 18513
all 18514
all 18515
spec 1235 5 3649
spec 18516 5 18517
spec 18484 51 18518
spec 18441 0 18519
spec 18399 1 18520
spec 18366 1 18521
spec 18334 51 18522
add0 5
law 18524
mp 18327 18523 18525
mp 843 18526 3649
mp 843 18527 3649
mp 301 18528 3649
* 10698 51
= 18530 1
= 18530 52
refl 18325
law 18533
subst 18532 52 1 11112 18534
subst 18531 52 1 11112 18535
mp 18326 18529 18536
mp 18324 3649 18537
intro 18538
gen 18539
mp 887 16420 18540
intro 18541
dne 18542
gen 18543
mp 1912 18290 18544
intro 18545
= 127 112
= 435 127
= 583 435
* 583 193
* 435 193
= 18550 18551
* 590 193
= 18553 18550
= 590 583
imp 18554 18555
* 761 193
= 18557 221
= 761 5
imp 18558 18559
all 18560
spec 229 583 3649
spec 18561 435 18562
spec 18556 1 18563
= 7487 6944
* 590 419
= 18566 1
* 435 69
* 69 435
* 419 583
= 18570 1
* 583 419
= 1 18572
= 18572 1
= 18572 6944
refl 18568
law 18576
subst 18575 69 7924 10653 18577
subst 18574 12477 12464 12600 18578
subst 18573 18568 12464 18579 18577
= 18570 7454
refl 18569
law 18582
subst 18581 69 7924 10653 18583
subst 18571 12679 12464 12722 18584
subst 18571 12464 18568 18580 18585
= 1 18570
imp 9749 12895
imp 5415 12931
imp 18589 89
imp 18590 89
imp 9779 18591
imp 18592 89
imp 18593 89
imp 9755 18594
imp 18595 89
imp 18596 89
all 18597
imp 18598 89
imp 18599 89
all 18600
imp 18601 89
imp 18602 89
all 18603
imp 18604 89
imp 18605 89
all 18606
imp 18607 89
imp 9754 18608
imp 18609 89
imp 18588 18610
imp 18611 89
imp 10264 12961
imp 3569 12997
imp 18614 89
imp 18615 89
imp 9850 18616
imp 18617 89
imp 18618 89
imp 10270 18619
imp 18620 89
imp 18621 89
all 18622
imp 18623 89
imp 18624 89
all 18625
imp 18626 89
imp 18627 89
all 18628
imp 18629 89
imp 18630 89
all 18631
imp 18632 89
imp 10269 18633
imp 18634 89
imp 18613 18635
imp 18636 89
* 324 583
= 18638 127
imp 12328 18639
imp 13711 18640
imp 13904 18641
imp 13880 18642
imp 18637 18643
imp 10338 13064
imp 3795 13111
imp 18646 89
imp 18647 89
imp 10368 18648
imp 18649 89
imp 18650 89
imp 10344 18651
imp 18652 89
imp 18653 89
all 18654
imp 18655 89
imp 18656 89
all 18657
imp 18658 89
imp 18659 89
all 18660
imp 18661 89
imp 18662 89
all 18663
imp 18664 89
imp 10343 18665
imp 18666 89
imp 18645 18667
imp 18668 89
= 13165 435
imp 11846 18670
imp 1194 18671
imp 13962 18672
imp 13938 18673
imp 18669 18674
all 18675
imp 10414 13178
imp 3898 13251
imp 18678 89
imp 18679 89
imp 10454 18680
imp 18681 89
imp 18682 89
imp 10420 18683
imp 18684 89
imp 18685 89
all 18686
imp 18687 89
imp 18688 89
all 18689
imp 18690 89
imp 18691 89
all 18692
imp 18693 89
imp 18694 89
all 18695
imp 18696 89
imp 10419 18697
imp 18698 89
imp 18677 18699
imp 18700 89
imp 2511 13302
imp 9709 18702
imp 13996 18703
imp 18701 18704
all 18705
all 18706
imp 14007 13314
imp 14040 13387
imp 18709 89
imp 18710 89
imp 10540 18711
imp 18712 89
imp 18713 89
imp 14016 18714
imp 18715 89
imp 18716 89
all 18717
imp 18718 89
imp 18719 89
all 18720
imp 18721 89
imp 18722 89
all 18723
imp 18724 89
imp 18725 89
all 18726
imp 18727 89
imp 14014 18728
imp 18729 89
imp 18708 18730
imp 18731 89
imp 5415 13412
imp 9779 18733
imp 9755 18734
imp 18732 18735
all 18736
all 18737
all 18738
spec 14181 435 14258
spec 18739 127 18740
spec 18707 112 18741
spec 18676 17 18742
spec 18644 5 18743
mp 18612 18744 3649
mp 13829 18745 3649
mp 13711 18746 3649
mp 1806 18747 3649
mp 975 18748 3649
subst 18587 18569 112 18749 18583
subst 14760 18569 18568 18586 18750
subst 14390 112 18568 18751 14268
subst 10657 10647 10621 14391 10655
= 18566 7487
* 583 69
refl 18755
law 18756
subst 18754 69 7924 10653 18757
subst 18567 10733 10621 10764 18758
subst 18567 10621 10647 18753 18759
subst 18567 10647 18568 18752 18760
subst 18565 69 193 3649 18761
mp 18552 18564 18762
mp 18549 3649 18763
intro 18764
gen 18765
mp 12343 12423 18766
intro 18767
dne 18768
mp 18548 3649 18769
intro 18770
gen 18771
mp 10044 10045 18772
intro 18773
dne 18774
mp 18547 3649 18775
intro 18776
gen 18777
mp 12330 12331 18778
intro 18779
dne 18780
mp 14759 3649 18781
intro 18782
gen 18783
mp 12330 12331 18784
intro 18785
dne 18786
mp 37 3649 18787
intro 18788
gen 18789
mp 1779 12303 18790
intro 18791
dne 18792
mp 104 3649 18793
intro 18794
spec 14616 1 14652
mp 1775 18796 3649
mp 1879 18797 3649
subst 3949 1 0 18798 3986
subst 9167 0 1 18799 14655
mp 104 3649 18800
intro 18801
mp 12298 18795 18802
intro 18803
dne 18804
intro 18805
intro 18806
gen 18807
gen 18808
gen 18809
gen 18810
mp 1885 18546 18811
intro 18812
mp 1742 3649 3649
intro 18814
intro 18815
mp 1765 3649 18816
intro 18817
dne 18818
mp 1741 18819 3649
intro 18820
intro 18821
gen 18822
gen 18823
gen 18824
mp 1771 18813 18825
intro 18826
imp 1378 315
all 18828
imp 1736 18829
all 18830
imp 1351 315
all 18832
ind 1736
spec 1353 1 3649
mp 1351 18835 3649
subst 3949 1 51 18836 3986
spec 306 0 3649
subst 315 51 1 18837 18838
intro 18839
gen 18840
mp 18833 18834 18841
= 169 948
imp 18843 89
all 18844
imp 18845 89
imp 18846 286
all 18847
all 18848
* 1653 5
s 18850
= 736 18851
imp 18852 89
all 18853
imp 18854 89
* 1 18851
+ 18856 112
= 17 18857
imp 18858 89
all 18859
imp 18860 89
imp 18861 89
imp 18855 18862
imp 18863 89
imp 18864 89
imp 18849 18865
imp 18866 89
imp 18867 89
imp 247 18868
imp 18869 89
imp 18870 89
all 18871
imp 18872 89
imp 18873 89
all 18874
imp 18875 89
= 5 374
imp 18877 89
imp 1009 18878
imp 18879 89
imp 18880 89
all 18881
imp 18882 89
imp 18876 18883
spec 1422 5 3649
spec 18884 1 18885
mp 1378 18886 3649
subst 3733 5 1413 3649 3945
= 302 369
imp 18889 89
all 18890
imp 18891 89
= 302 632
imp 18893 89
all 18894
imp 18895 89
= 302 639
imp 18897 89
all 18898
imp 18899 89
imp 315 18900
imp 18896 18901
spec 322 168 3649
spec 18902 1 18903
mp 18892 18904 9392
imp 1009 315
spec 18906 1 3649
mp 1412 18907 3649
mp 315 18905 18908
subst 315 1413 5 18888 18909
intro 18910
mp 1414 3649 3649
intro 18912
intro 18913
mp 1416 3649 18914
intro 18915
dne 18916
mp 1414 18911 18917
intro 18918
mp 1412 3649 3649
intro 18920
intro 18921
mp 1416 3649 18922
intro 18923
dne 18924
mp 1412 18919 18925
intro 18926
mp 1417 18927 3649
mp 311 3649 18928
intro 18929
gen 18930
mp 1419 18887 18931
intro 18932
dne 18933
intro 18934
gen 18935
intro 18936
gen 18937
mp 18831 18842 18938
mp 1737 18827 18939
intro 18940
imp 12017 17050
imp 7196 17062
imp 18943 89
imp 18944 89
imp 12047 18945
imp 18946 89
imp 18947 89
imp 12023 18948
imp 18949 89
imp 18950 89
all 18951
imp 18952 89
imp 18953 89
all 18954
imp 18955 89
imp 18956 89
all 18957
imp 18958 89
imp 18959 89
all 18960
imp 18961 89
imp 12022 18962
imp 18963 89
imp 18942 18964
imp 18965 89
imp 17716 7889
* 59 2464
= 18968 17
imp 18969 89
imp 1009 18970
imp 18971 89
imp 18972 89
imp 3265 18973
imp 18974 89
imp 18975 89
imp 12131 18976
imp 18977 89
imp 18978 89
imp 17722 18979
imp 18980 89
imp 18981 89
all 18982
imp 18983 89
imp 18984 89
all 18985
imp 18986 89
imp 18987 89
all 18988
imp 18989 89
imp 18990 89
all 18991
imp 18992 89
imp 17721 18993
imp 18994 89
imp 18967 18995
imp 18996 89
imp 17787 8633
* 59 2459
= 18999 17
imp 19000 89
imp 1009 19001
imp 19002 89
imp 19003 89
imp 8733 19004
imp 19005 89
imp 19006 89
imp 13301 19007
imp 19008 89
imp 19009 89
imp 17793 19010
imp 19011 89
imp 19012 89
all 19013
imp 19014 89
imp 19015 89
all 19016
imp 19017 89
imp 19018 89
all 19019
imp 19020 89
imp 19021 89
all 19022
imp 19023 89
imp 17792 19024
imp 19025 89
imp 18998 19026
imp 19027 89
* 634 1
* 983 19029
* 19030 902
= 19031 12458
s 12455
+ 19033 1
= 19034 8647
imp 19035 89
all 19036
imp 19037 89
+ 8652 12455
= 17 19039
imp 19040 89
all 19041
imp 19042 89
imp 19043 89
imp 19038 19044
imp 19045 89
imp 19046 89
imp 8644 19047
imp 19048 89
imp 19049 89
imp 247 19050
imp 19051 89
imp 19052 89
all 19053
imp 19054 89
imp 19055 89
all 19056
imp 19057 89
s 12456
+ 19059 1
= 19060 1933
imp 19061 89
all 19062
imp 19063 89
+ 1938 12456
= 17 19065
imp 19066 89
all 19067
imp 19068 89
imp 19069 89
imp 19064 19070
imp 19071 89
imp 19072 89
imp 1930 19073
imp 19074 89
imp 19075 89
imp 247 19076
imp 19077 89
imp 19078 89
all 19079
imp 19080 89
imp 19081 89
all 19082
imp 19083 89
+ 844 634
= 19085 948
+ 948 844
= 19087 913
= 736 1933
imp 19089 89
all 19090
imp 19091 89
+ 1938 112
= 17 19093
imp 19094 89
all 19095
imp 19096 89
imp 19097 89
imp 19092 19098
imp 19099 89
imp 19100 89
imp 1930 19101
imp 19102 89
imp 19103 89
imp 247 19104
imp 19105 89
imp 19106 89
all 19107
imp 19108 89
imp 19109 89
all 19110
imp 19111 89
* 12458 1
* 19113 1696
= 19114 12455
= 1696 0
imp 12894 19116
* 59 3315
= 19118 17
imp 19119 89
imp 1009 19120
imp 19121 89
imp 19122 89
imp 7011 19123
imp 19124 89
imp 19125 89
imp 12925 19126
imp 19127 89
imp 19128 89
imp 12901 19129
imp 19130 89
imp 19131 89
all 19132
imp 19133 89
imp 19134 89
all 19135
imp 19136 89
imp 19137 89
all 19138
imp 19139 89
imp 19140 89
all 19141
imp 19142 89
imp 12900 19143
imp 19144 89
imp 19117 19145
imp 19146 89
imp 19115 19147
imp 19112 19148
imp 12860 19149
imp 12887 19150
imp 19088 19151
+ 913 948
= 19153 1053
= 736 1599
imp 19155 89
all 19156
imp 19157 89
+ 1604 112
= 17 19159
imp 19160 89
all 19161
imp 19162 89
imp 19163 89
imp 19158 19164
imp 19165 89
imp 19166 89
imp 1596 19167
imp 19168 89
imp 19169 89
imp 247 19170
imp 19171 89
imp 19172 89
all 19173
imp 19174 89
imp 19175 89
all 19176
imp 19177 89
= 17057 12456
= 2127 0
imp 12960 19180
* 59 3506
= 19182 17
imp 19183 89
imp 1009 19184
imp 19185 89
imp 19186 89
imp 7114 19187
imp 19188 89
imp 19189 89
imp 12991 19190
imp 19191 89
imp 19192 89
imp 12967 19193
imp 19194 89
imp 19195 89
all 19196
imp 19197 89
imp 19198 89
all 19199
imp 19200 89
imp 19201 89
all 19202
imp 19203 89
imp 19204 89
all 19205
imp 19206 89
imp 12966 19207
imp 19208 89
imp 19181 19209
imp 19210 89
imp 19179 19211
imp 19178 19212
imp 7196 19213
imp 13050 19214
imp 19154 19215
all 19216
+ 1053 913
= 19218 1521
= 736 1670
imp 19220 89
all 19221
imp 19222 89
+ 1675 112
= 17 19224
imp 19225 89
all 19226
imp 19227 89
imp 19228 89
imp 19223 19229
imp 19230 89
imp 19231 89
imp 1667 19232
imp 19233 89
imp 19234 89
imp 247 19235
imp 19236 89
imp 19237 89
all 19238
imp 19239 89
imp 19240 89
all 19241
imp 19242 89
= 2464 0
imp 13063 19244
* 59 3653
= 19246 17
imp 19247 89
imp 1009 19248
imp 19249 89
imp 19250 89
imp 7259 19251
imp 19252 89
imp 19253 89
imp 13105 19254
imp 19255 89
imp 19256 89
imp 13070 19257
imp 19258 89
imp 19259 89
all 19260
imp 19261 89
imp 19262 89
all 19263
imp 19264 89
imp 19265 89
all 19266
imp 19267 89
imp 19268 89
all 19269
imp 19270 89
imp 13069 19271
imp 19272 89
imp 19245 19273
imp 19274 89
imp 18969 19275
imp 19243 19276
imp 3265 19277
imp 12131 19278
imp 19219 19279
all 19280
all 19281
= 2459 0
imp 13177 19283
* 59 3689
= 19285 17
imp 19286 89
imp 1009 19287
imp 19288 89
imp 19289 89
imp 13245 19290
imp 19291 89
imp 19292 89
imp 13221 19293
imp 19294 89
imp 19295 89
imp 13185 19296
imp 19297 89
imp 19298 89
all 19299
imp 19300 89
imp 19301 89
all 19302
imp 19303 89
imp 19304 89
all 19305
imp 19306 89
imp 19307 89
all 19308
imp 19309 89
imp 13183 19310
imp 19311 89
imp 19284 19312
imp 19313 89
imp 19000 19314
imp 1009 19315
imp 8733 19316
imp 13301 19317
imp 17793 19318
all 19319
all 19320
all 19321
imp 13313 1112
imp 13381 1200
imp 19324 89
imp 19325 89
imp 13357 19326
imp 19327 89
imp 19328 89
imp 13321 19329
imp 19330 89
imp 19331 89
all 19332
imp 19333 89
imp 19334 89
all 19335
imp 19336 89
imp 19337 89
all 19338
imp 19339 89
imp 19340 89
all 19341
imp 19342 89
imp 13319 19343
imp 19344 89
imp 19323 19345
imp 19346 89
imp 1106 19347
imp 1009 19348
imp 7011 19349
imp 12925 19350
imp 12901 19351
all 19352
all 19353
all 19354
all 19355
= 1043 1130
= 13420 583
imp 19358 89
all 19359
imp 19360 89
imp 19361 1112
= 1114 3230
imp 19363 89
all 19364
imp 19365 89
= 1119 3871
imp 13467 1203
imp 19368 89
imp 19369 89
imp 19367 19370
imp 19371 89
imp 19372 89
all 19373
imp 19374 89
imp 19375 89
all 19376
imp 19377 89
imp 19378 89
all 19379
imp 19380 89
imp 19381 89
all 19382
imp 19383 89
imp 19366 19384
imp 19385 89
imp 19362 19386
imp 19387 89
imp 1106 19388
imp 1009 19389
imp 1104 19390
imp 12991 19391
imp 19357 19392
all 19393
all 19394
all 19395
all 19396
all 19397
spec 1235 948 3649
spec 19398 844 19399
spec 19356 902 19400
spec 19322 634 19401
spec 19282 12458 19402
spec 19217 983 19403
spec 19152 19029 19404
= 19087 1
+ 844 435
s 19407
+ 948 583
s 19409
= 19410 193
refl 19408
law 19412
subst 19411 19407 590 3649 19413
+ 435 583
+ 51 19415
+ 51 19416
= 1 19410
= 19410 1
+ 19416 51
+ 51 7389
+ 19421 51
= 19422 1
+ 19415 51
+ 51 19424
+ 7389 51
+ 51 19426
= 19427 302
= 19426 1
+ 435 6713
+ 583 302
+ 51 1114
= 19431 19432
+ 590 8
+ 5 2481
= 19434 19435
all 19436
spec 34 435 3649
spec 19437 51 19438
spec 19433 583 19439
+ 435 2802
+ 583 2804
= 19442 1114
refl 19441
law 19444
subst 19443 2802 6713 6731 19445
+ 7389 1
+ 583 2481
= 19447 19448
+ 12608 1
= 19450 19434
all 19451
spec 23 435 3649
spec 19452 583 19453
spec 19449 51 19454
subst 19429 19441 19430 19446 19455
subst 19429 19430 19416 19440 19456
refl 19425
law 19458
subst 19428 19424 19416 19457 19459
+ 19421 1
+ 51 19447
= 19461 19462
spec 13675 19415 13676
spec 19463 51 19464
subst 19423 19425 19417 19460 19465
s 19416
= 1 19422
+ 19416 0
s 19469
+ 19421 0
s 19471
= 19472 193
add0 19416
law 19474
refl 19470
law 19476
subst 19473 19469 19416 19475 19477
addS 19416 0
law 19479
subst 19423 19470 19467 19478 19480
refl 19420
law 19482
subst 19468 19420 19467 19481 19483
= 19409 1
+ 6713 435
+ 10695 583
= 19487 1
+ 51 2127
+ 51 2464
= 19490 302
spec 6729 435 6730
refl 19489
law 19493
subst 19491 2127 19415 19492 19494
+ 10695 1
= 19496 6785
spec 13675 583 13676
spec 19497 435 19498
subst 19488 19489 19416 19495 19499
= 19409 11124
= 948 1
= 1 2804
= 2804 1
= 12650 193
add0 583
law 19506
refl 11137
law 19508
subst 19505 5237 583 19507 19509
addS 583 0
law 19511
subst 19504 11137 844 19510 19512
refl 2802
law 19514
subst 19503 2802 844 19513 19515
subst 19502 2802 6713 6731 19516
refl 19407
law 19518
subst 19501 844 6713 19517 19519
subst 19485 19486 19416 19500 19520
subst 19411 19407 19416 19521 19413
subst 19419 19467 19420 19484 19522
subst 19419 19420 19417 19466 19523
subst 19418 19408 19417 19524 19413
+ 6713 6775
+ 10695 6713
= 19527 1
+ 583 6775
+ 51 19529
+ 590 6713
+ 51 19531
= 19532 302
= 19531 1
spec 6786 435 6792
subst 19534 19489 19416 19495 19535
refl 19530
law 19537
subst 19533 19529 19416 19536 19538
spec 19497 6775 19498
subst 19528 19530 19417 19539 19540
+ 6713 634
+ 10695 844
= 19543 19496
refl 19542
law 19545
subst 19544 634 6775 11150 19546
+ 1 844
= 19087 19548
refl 19085
law 19550
subst 19549 844 6713 19517 19551
subst 19406 19542 19526 19547 19552
subst 19406 19526 19417 19541 19553
subst 19406 19417 19408 19525 19554
subst 19406 19408 948 19414 19555
mp 19086 19405 19556
mp 12860 19557 13822
* 1521 112
s 19559
+ 19560 1
= 19561 1599
imp 19562 89
all 19563
imp 19564 89
+ 1604 19559
= 17 19566
imp 19567 89
all 19568
imp 19569 89
imp 19570 89
imp 19565 19571
imp 19572 89
imp 19573 89
imp 1596 19574
imp 19575 89
imp 19576 89
imp 247 19577
imp 19578 89
imp 19579 89
all 19580
imp 19581 89
imp 19582 89
all 19583
imp 19584 89
imp 12384 19585
spec 884 583 3649
spec 19586 5 19587
mp 1830 19588 3649
mp 19084 19558 19589
spec 11874 1 11875
mp 12328 19591 3649
mp 19058 19590 19592
* 12458 983
* 19594 1696
= 19595 1
* 5 19029
* 19597 127
* 844 19598
* 983 1
* 19600 112
* 634 19601
+ 19599 19602
* 17 983
* 19604 435
* 948 19605
* 12459 127
* 844 19607
+ 19606 19608
= 19609 1
* 844 17
+ 19611 10210
* 948 112
+ 19613 10212
* 193 112
= 19614 19615
= 1 761
= 1 19409
subst 19618 19407 590 3649 19519
refl 590
law 19620
subst 19617 590 19407 19619 19621
= 19614 1
+ 7552 7395
+ 17 19624
+ 17 19625
* 19408 17
* 19410 112
= 1 19628
= 19628 1
* 19417 17
+ 51 19421
* 19632 112
= 19633 1
* 19416 17
+ 7923 19635
* 19421 112
+ 11267 19637
= 19638 1
+ 17 19635
+ 112 19637
= 19641 113
= 19637 1
* 19415 17
+ 7923 19644
* 7389 112
+ 11267 19646
= 19647 1
+ 17 19644
+ 112 19646
= 19650 113
= 19646 1
+ 7559 5883
+ 11268 10744
= 19654 1
+ 7552 5883
+ 11215 10744
+ 11215 1
= 19657 19658
refl 19656
law 19660
subst 19659 5883 7395 10747 19661
+ 1 10744
= 19654 19663
refl 19653
law 19665
subst 19664 7559 7552 11274 19666
subst 19655 19656 19624 19662 19667
* 7389 1
+ 6944 7487
= 19669 19670
spec 12612 583 12613
spec 19671 17 19672
subst 19652 19653 19624 19668 19673
refl 19649
law 19675
subst 19651 19644 19624 19674 19676
+ 1 19646
= 19647 19678
refl 19645
law 19680
subst 19679 7923 17 11280 19681
subst 19648 19649 19625 19677 19682
* 19421 1
+ 55 19669
= 19684 19685
spec 7935 19415 7936
spec 19686 17 19687
subst 19643 19645 19625 19683 19688
refl 19640
law 19690
subst 19642 19635 19625 19689 19691
+ 1 19637
= 19638 19693
refl 19636
law 19695
subst 19694 7923 17 11280 19696
subst 19639 19640 19626 19692 19697
* 19632 1
+ 55 19684
= 19699 19700
spec 7935 19416 7936
spec 19701 17 19702
subst 19634 19636 19626 19698 19703
= 19628 10650
refl 19627
law 19706
subst 19705 19408 19417 19524 19707
subst 19630 19631 19626 19704 19708
subst 19629 19627 19626 19709 19707
+ 17 7395
+ 19711 11213
+ 112 14279
+ 19713 11216
= 19714 1
+ 7395 11213
+ 17 19716
+ 14279 11216
+ 112 19718
= 19719 113
= 19718 1
+ 7395 7552
+ 17 19722
+ 14279 11215
+ 112 19724
= 19725 113
+ 14279 1
+ 1 14279
= 19727 19728
spec 15 7395 3649
spec 19729 7552 19730
refl 19723
law 19732
subst 19726 19722 19624 19731 19733
+ 14279 113
+ 112 19727
= 19735 19736
* 127 761
+ 19738 8
+ 19738 1
+ 5 19740
= 19739 19741
all 19742
spec 34 7395 3649
spec 19743 17 19744
spec 19737 7552 19745
subst 19721 19723 19625 19734 19746
refl 19717
law 19748
subst 19720 19716 19625 19747 19749
+ 19713 1
= 19751 19736
+ 11252 1
+ 127 8
= 19753 19754
all 19755
spec 23 17 3649
spec 19756 7395 19757
spec 19752 11213 19758
subst 19715 19717 19626 19750 19759
+ 19711 10210
+ 19713 10212
= 19762 19751
refl 19761
law 19764
subst 19763 10210 11213 11295 19765
+ 1 10212
= 19614 19767
= 19613 1
* 6713 17
* 10695 112
= 19771 1
+ 7923 5883
+ 11267 10744
= 19774 1
+ 17 5883
+ 112 10744
= 19777 113
refl 19776
law 19779
subst 19778 5883 7395 10747 19780
= 19774 19663
refl 19773
law 19783
subst 19782 7923 17 11280 19784
subst 19775 19776 19711 19781 19785
spec 10777 17 10778
subst 19772 19773 19711 19786 19787
= 19613 10650
refl 19611
law 19790
subst 19789 844 6713 19517 19791
subst 19769 19770 19711 19788 19792
refl 19612
law 19794
subst 19768 19611 19711 19793 19795
subst 19623 19761 19712 19766 19796
subst 19623 19712 19626 19760 19797
subst 19623 19626 19627 19710 19798
subst 19616 19407 590 19622 19799
* 948 1
+ 19801 19608
= 19802 19614
= 1 19605
= 3207 590
imp 9679 1112
imp 9709 18454
imp 19807 89
imp 19808 89
imp 9685 19809
imp 19810 89
imp 19811 89
all 19812
imp 19813 89
imp 19814 89
all 19815
imp 19816 89
imp 19817 89
all 19818
imp 19819 89
imp 19820 89
all 19821
imp 19822 89
imp 9684 19823
imp 19824 89
imp 19806 19825
imp 19826 89
= 3202 761
= 11185 112
imp 19112 19829
imp 1806 19830
imp 13711 19831
imp 19828 19832
imp 18612 19833
= 8673 794
= 2383 127
imp 19178 19836
imp 2178 19837
imp 13904 19838
imp 19835 19839
imp 18637 19840
all 19841
= 8775 904
imp 19243 15482
imp 1194 19844
imp 1157 19845
imp 19843 19846
imp 18669 19847
all 19848
all 19849
imp 1009 1196
imp 2511 19851
imp 9709 19852
imp 9685 19853
imp 18701 19854
all 19855
all 19856
all 19857
imp 14007 1112
imp 14040 1200
imp 19860 89
imp 19861 89
imp 10540 19862
imp 19863 89
imp 19864 89
imp 14016 19865
imp 19866 89
imp 19867 89
all 19868
imp 19869 89
imp 19870 89
all 19871
imp 19872 89
imp 19873 89
all 19874
imp 19875 89
imp 19876 89
all 19877
imp 19878 89
imp 14014 19879
imp 19880 89
imp 19859 19881
imp 19882 89
imp 5415 1453
imp 9779 19884
imp 9755 19885
imp 19883 19886
all 19887
all 19888
all 19889
all 19890
= 14079 583
imp 19892 89
all 19893
imp 19894 89
imp 19895 1112
= 1114 1158
imp 19897 89
all 19898
imp 19899 89
= 1119 3534
imp 14125 1203
imp 19902 89
imp 19903 89
imp 19901 19904
imp 19905 89
imp 19906 89
all 19907
imp 19908 89
imp 19909 89
all 19910
imp 19911 89
imp 19912 89
all 19913
imp 19914 89
imp 19915 89
all 19916
imp 19917 89
imp 19900 19918
imp 19919 89
imp 19896 19920
imp 19921 89
= 1043 1129
imp 9850 1454
imp 19923 19924
imp 19922 19925
all 19926
all 19927
all 19928
all 19929
all 19930
spec 1463 590 3649
spec 19931 583 19932
spec 19891 127 19933
spec 19858 634 19934
spec 19850 17 19935
spec 19842 5 19936
spec 19834 19029 19937
mp 19827 19938 3649
= 3202 1
subst 19618 19407 19416 19521 19519
= 3202 2481
refl 3207
law 19943
subst 19942 634 6775 11150 19944
subst 19940 19529 19416 19536 19945
subst 19940 19416 19407 19941 19946
subst 19940 19407 590 3649 19947
mp 19805 19939 19948
mp 1806 19949 3649
mp 1830 19950 3649
mp 19058 19951 19592
refl 19598
law 19953
subst 19804 19598 17 19952 19954
* 844 1
+ 19613 19956
= 19957 19614
= 1 19607
= 19407 590
imp 17756 15480
imp 8733 15486
imp 19962 89
imp 19963 89
imp 9709 19964
imp 19965 89
imp 19966 89
imp 17762 19967
imp 19968 89
imp 19969 89
all 19970
imp 19971 89
imp 19972 89
all 19973
imp 19974 89
imp 19975 89
all 19976
imp 19977 89
imp 19978 89
all 19979
imp 19980 89
imp 17761 19981
imp 19982 89
imp 19961 19983
imp 19984 89
= 7073 913
imp 19986 89
all 19987
imp 19988 89
imp 19989 1112
= 6970 794
imp 19991 89
all 19992
imp 19993 89
= 6975 1166
imp 7011 1200
imp 19996 89
imp 19997 89
imp 9779 19998
imp 19999 89
imp 20000 89
imp 19995 20001
imp 20002 89
imp 20003 89
all 20004
imp 20005 89
imp 20006 89
all 20007
imp 20008 89
imp 20009 89
all 20010
imp 20011 89
imp 20012 89
all 20013
imp 20014 89
imp 19994 20015
imp 20016 89
imp 19990 20017
imp 20018 89
= 19409 761
* 19113 127
= 20021 112
imp 11846 20022
imp 12860 20023
imp 13711 20024
imp 20020 20025
imp 20019 20026
= 7217 1053
imp 20028 89
all 20029
imp 20030 89
imp 20031 12895
= 7073 904
imp 20033 89
all 20034
imp 20035 89
= 7078 1129
imp 7114 12931
imp 20038 89
imp 20039 89
imp 9850 20040
imp 20041 89
imp 20042 89
imp 20037 20043
imp 20044 89
imp 20045 89
all 20046
imp 20047 89
imp 20048 89
all 20049
imp 20050 89
imp 20051 89
all 20052
imp 20053 89
imp 20054 89
all 20055
imp 20056 89
imp 20036 20057
imp 20058 89
imp 20032 20059
imp 20060 89
+ 913 590
= 20062 794
= 1549 127
imp 12384 20064
imp 7196 20065
imp 13904 20066
imp 20063 20067
imp 20061 20068
all 20069
= 10334 1521
imp 20071 89
all 20072
imp 20073 89
imp 20074 12961
= 7217 1045
imp 20076 89
all 20077
imp 20078 89
= 7222 1158
imp 7259 12997
imp 20081 89
imp 20082 89
imp 10368 20083
imp 20084 89
imp 20085 89
imp 20080 20086
imp 20087 89
imp 20088 89
all 20089
imp 20090 89
imp 20091 89
all 20092
imp 20093 89
imp 20094 89
all 20095
imp 20096 89
imp 20097 89
all 20098
imp 20099 89
imp 20079 20100
imp 20101 89
imp 20075 20102
imp 20103 89
+ 1053 761
= 20105 904
imp 13791 2384
imp 3265 20107
imp 1157 20108
imp 20106 20109
imp 20104 20110
all 20111
all 20112
= 10410 1486
imp 20114 89
all 20115
imp 20116 89
imp 20117 13064
= 10334 1166
imp 20119 89
all 20120
imp 20121 89
= 13184 1121
imp 13245 13111
imp 20124 89
imp 20125 89
imp 10454 20126
imp 20127 89
imp 20128 89
imp 20123 20129
imp 20130 89
imp 20131 89
all 20132
imp 20133 89
imp 20134 89
all 20135
imp 20136 89
imp 20137 89
all 20138
imp 20139 89
imp 20140 89
all 20141
imp 20142 89
imp 20122 20143
imp 20144 89
imp 20118 20145
imp 20146 89
imp 1009 15482
imp 8733 20148
imp 9709 20149
imp 17762 20150
imp 20147 20151
all 20152
all 20153
all 20154
= 10495 1167
imp 20156 89
all 20157
imp 20158 89
imp 20159 1112
= 10410 1129
imp 20161 89
all 20162
imp 20163 89
= 13320 3417
imp 10540 19326
imp 20166 89
imp 20167 89
imp 20165 20168
imp 20169 89
imp 20170 89
all 20171
imp 20172 89
imp 20173 89
all 20174
imp 20175 89
imp 20176 89
all 20177
imp 20178 89
imp 20179 89
all 20180
imp 20181 89
imp 20164 20182
imp 20183 89
imp 20160 20184
imp 20185 89
imp 7011 1453
imp 9779 20187
imp 19995 20188
imp 20186 20189
all 20190
all 20191
all 20192
all 20193
spec 19931 844 19932
spec 20194 112 20195
spec 20155 435 20196
spec 20113 17 20197
spec 20070 983 20198
spec 20027 1 20199
mp 19985 20200 3649
mp 19960 20201 3649
mp 1806 20202 3649
mp 19084 20203 19589
mp 12328 20204 3649
refl 19601
law 20206
subst 19959 19601 17 20205 20207
subst 19958 17 19601 20208 19795
subst 19803 17 19598 19955 20209
subst 19610 19612 12458 19800 20210
* 1 11173
* 112 435
* 5 20213
* 1 20214
* 112 7382
* 5 20216
* 1 20217
* 5 11215
* 1 20219
* 1 7550
* 1 7381
* 127 7382
* 5 20223
* 1 20224
* 127 583
* 5 20226
* 1 20227
+ 20225 20228
+ 20222 20229
+ 20221 20230
+ 20220 20231
+ 20218 20232
+ 20215 20233
+ 20212 20234
= 1 19609
+ 20218 20220
+ 20215 20237
+ 20212 20238
+ 20231 20239
* 5 7406
* 435 7419
* 17 20242
* 5 20243
+ 20244 12466
+ 20241 20245
+ 12464 20246
* 17 127
* 5 20248
* 17 20226
* 5 20250
* 127 7419
* 17 20252
* 5 20253
* 127 590
* 17 20255
* 5 20256
+ 20254 20257
+ 20251 20258
+ 20249 20259
+ 20247 20260
= 20261 1
+ 20220 20230
+ 20218 20263
+ 20215 20264
+ 20212 20265
+ 20221 20266
+ 20257 20246
+ 20254 20268
+ 20251 20269
+ 20249 20270
+ 12464 20271
= 20272 1
+ 20221 20265
+ 20212 20274
+ 12464 20270
+ 20249 20276
+ 20249 1
= 20277 20278
= 20276 1
+ 20221 20264
+ 20215 20281
+ 12464 20269
+ 20251 20283
+ 20251 1
= 20284 20285
= 20283 1
+ 20221 20263
+ 20218 20288
+ 12464 20268
+ 20254 20290
+ 20254 1
= 20291 20292
+ 20257 1
+ 12464 20294
+ 12464 1
+ 20257 20296
= 20295 20297
+ 12485 8
+ 5 12487
= 20299 20300
all 20301
spec 34 20221 3649
spec 20302 20220 20303
spec 20298 20230 20304
refl 20289
law 20306
subst 20293 20288 20232 20305 20307
+ 12464 20292
+ 20254 20296
= 20309 20310
spec 20302 20218 20303
spec 20311 20263 20312
subst 20287 20289 20233 20308 20313
refl 20282
law 20315
subst 20286 20281 20233 20314 20316
+ 12464 20285
+ 20251 20296
= 20318 20319
spec 20302 20215 20303
spec 20320 20264 20321
subst 20280 20282 20234 20317 20322
refl 20275
law 20324
subst 20279 20274 20234 20323 20325
+ 12464 20278
+ 20249 20296
= 20327 20328
spec 20302 20212 20303
spec 20329 20265 20330
subst 20273 20275 20235 20326 20331
+ 20230 20239
+ 20221 20333
+ 20246 20260
+ 12464 20335
= 20336 20296
= 20335 1
+ 20220 20229
+ 20218 20339
+ 20215 20340
+ 20212 20341
+ 20222 20342
+ 20257 20245
+ 20254 20344
+ 20251 20345
+ 20249 20346
+ 20241 20347
= 20348 1
+ 20222 20341
+ 20212 20350
+ 20241 20346
+ 20249 20352
= 20353 20278
= 20352 1
+ 20222 20340
+ 20215 20356
+ 20241 20345
+ 20251 20358
= 20359 20285
= 20358 1
+ 20222 20339
+ 20218 20362
+ 20241 20344
+ 20254 20364
= 20365 20292
+ 20241 20294
+ 20241 1
+ 20257 20368
= 20367 20369
* 112 7419
* 17 20371
+ 20372 8
+ 20372 1
+ 5 20374
= 20373 20375
all 20376
spec 34 20222 3649
spec 20377 20220 20378
spec 20370 20229 20379
refl 20363
law 20381
subst 20366 20362 20263 20380 20382
+ 20241 20292
+ 20254 20368
= 20384 20385
spec 20377 20218 20378
spec 20386 20339 20387
subst 20361 20363 20264 20383 20388
refl 20357
law 20390
subst 20360 20356 20264 20389 20391
+ 20241 20285
+ 20251 20368
= 20393 20394
spec 20377 20215 20378
spec 20395 20340 20396
subst 20355 20357 20265 20392 20397
refl 20351
law 20399
subst 20354 20350 20265 20398 20400
+ 20241 20278
+ 20249 20368
= 20402 20403
spec 20377 20212 20378
spec 20404 20341 20405
subst 20349 20351 20266 20401 20406
+ 20229 20239
+ 20222 20408
+ 20245 20260
+ 20241 20410
= 20411 20368
= 20410 1
+ 20220 20228
+ 20218 20414
+ 20215 20415
+ 20212 20416
+ 20225 20417
+ 20257 12466
+ 20254 20419
+ 20251 20420
+ 20249 20421
+ 20244 20422
= 20423 1
+ 20225 20416
+ 20212 20425
+ 20244 20421
+ 20249 20427
= 20428 20278
= 20427 1
+ 20225 20415
+ 20215 20431
+ 20244 20420
+ 20251 20433
= 20434 20285
= 20433 1
+ 20225 20414
+ 20218 20437
+ 20244 20419
+ 20254 20439
= 20440 20292
+ 20244 20294
+ 20244 1
+ 20257 20443
= 20442 20444
* 590 761
* 583 20446
* 112 20447
* 17 20448
+ 20449 8
+ 20449 1
+ 5 20451
= 20450 20452
all 20453
spec 34 20225 3649
spec 20454 20220 20455
spec 20445 20228 20456
refl 20438
law 20458
subst 20441 20437 20339 20457 20459
+ 20244 20292
+ 20254 20443
= 20461 20462
spec 20454 20218 20455
spec 20463 20414 20464
subst 20436 20438 20340 20460 20465
refl 20432
law 20467
subst 20435 20431 20340 20466 20468
+ 20244 20285
+ 20251 20443
= 20470 20471
spec 20454 20215 20455
spec 20472 20415 20473
subst 20430 20432 20341 20469 20474
refl 20426
law 20476
subst 20429 20425 20341 20475 20477
+ 20244 20278
+ 20249 20443
= 20479 20480
spec 20454 20212 20455
spec 20481 20416 20482
subst 20424 20426 20342 20478 20483
+ 20228 20239
+ 20225 20485
+ 12466 20260
+ 20244 20487
= 20488 20443
= 20487 1
+ 20228 20238
+ 20212 20491
+ 12466 20259
+ 20249 20493
= 20494 20278
= 20493 1
+ 20228 20237
+ 20215 20497
+ 12466 20258
+ 20251 20499
= 20500 20285
= 20499 1
+ 20228 20220
+ 20218 20503
+ 12466 20257
+ 20254 20505
= 20506 20292
+ 12466 1
+ 1 12466
= 20508 20509
spec 15 20228 3649
spec 20510 20220 20511
refl 20504
law 20513
subst 20507 20503 20414 20512 20514
+ 12466 20292
+ 20254 20508
= 20516 20517
* 112 12473
* 17 20519
+ 20520 8
+ 20520 1
+ 5 20522
= 20521 20523
all 20524
spec 34 20228 3649
spec 20525 20218 20526
spec 20518 20220 20527
subst 20502 20504 20415 20515 20528
refl 20498
law 20530
subst 20501 20497 20415 20529 20531
+ 12466 20285
+ 20251 20508
= 20533 20534
spec 20525 20215 20526
spec 20535 20237 20536
subst 20496 20498 20416 20532 20537
refl 20492
law 20539
subst 20495 20491 20416 20538 20540
+ 12466 20278
+ 20249 20508
= 20542 20543
spec 20525 20212 20526
spec 20544 20238 20545
subst 20490 20492 20417 20541 20546
refl 20486
law 20548
subst 20489 20485 20417 20547 20549
+ 20245 1
+ 20244 20508
= 20551 20552
+ 20449 5
+ 20554 1
= 20555 20450
all 20556
spec 23 20225 3649
spec 20557 20228 20558
spec 20553 20239 20559
subst 20413 20486 20418 20550 20560
subst 20413 20418 20342 20484 20561
refl 20409
law 20563
subst 20412 20408 20342 20562 20564
+ 20246 1
+ 20241 20551
= 20566 20567
+ 20372 5
+ 20569 1
= 20570 20373
all 20571
spec 23 20222 3649
spec 20572 20229 20573
spec 20568 20239 20574
subst 20338 20409 20343 20565 20575
subst 20338 20343 20266 20407 20576
refl 20334
law 20578
subst 20337 20333 20266 20577 20579
+ 20247 1
+ 12464 20566
= 20581 20582
+ 12485 5
+ 20584 1
= 20585 20299
all 20586
spec 23 20221 3649
spec 20587 20230 20588
spec 20583 20239 20589
subst 20262 20334 20267 20580 20590
subst 20262 20267 20235 20332 20591
+ 20231 19602
+ 20247 19608
= 20594 20581
= 19608 1
+ 20212 20220
* 6775 20597
+ 20249 20257
* 6713 20599
= 20600 1
+ 20215 20218
+ 20597 20602
+ 20251 20254
+ 20599 20604
= 20605 1
+ 20220 20602
+ 20212 20607
+ 20257 20604
+ 20249 20609
= 20610 20278
= 20609 1
+ 20220 20218
+ 20215 20613
+ 20257 20254
+ 20251 20615
= 20616 20285
+ 1 20257
= 20294 20618
spec 15 20220 3649
spec 20619 20218 20620
refl 20614
law 20622
subst 20617 20613 20237 20621 20623
+ 20257 20285
+ 20251 20294
= 20625 20626
* 435 761
* 112 20628
* 17 20629
+ 20630 8
+ 20630 1
+ 5 20632
= 20631 20633
all 20634
spec 34 20220 3649
spec 20635 20215 20636
spec 20627 20218 20637
subst 20612 20614 20238 20624 20638
refl 20608
law 20640
subst 20611 20607 20238 20639 20641
+ 20599 1
+ 20249 20294
= 20643 20644
* 17 20213
+ 20646 5
+ 20647 1
+ 20646 8
= 20648 20649
all 20650
spec 23 20212 3649
spec 20651 20220 20652
spec 20645 20602 20653
subst 20606 20608 20239 20642 20654
* 51 20597
* 435 20597
+ 20656 20657
* 51 20599
* 583 20599
+ 20659 20660
= 20661 1
+ 20597 20657
+ 20599 20660
= 20664 20643
= 20660 1
* 435 20212
* 435 20220
+ 20667 20668
* 583 20249
* 583 20257
+ 20670 20671
= 20672 1
+ 20215 20668
+ 20251 20671
= 20675 20285
= 20671 1
* 435 20219
* 1 20678
* 583 20256
* 5 20680
= 20681 59
= 20680 1
* 435 11215
* 5 20684
* 583 20255
* 17 20686
= 20687 70
= 20686 1
* 20213 583
* 20226 1
* 127 6944
= 20691 20692
* 5881 1
* 435 59
= 20694 20695
all 20696
spec 86 112 3649
spec 20697 435 20698
spec 20693 583 20699
* 5875 583
* 5877 590
= 20702 7488
spec 7601 112 7602
refl 20701
law 20705
subst 20703 5875 20213 20704 20706
= 1 20702
* 5877 1
* 583 10684
= 20709 20710
spec 7693 112 7694
spec 20711 583 20712
subst 20708 20701 20684 20713 20706
subst 20689 20701 20690 20707 20714
subst 20689 20690 20216 20700 20715
refl 20685
law 20717
subst 20688 20684 20216 20716 20718
* 7391 11215
spec 7677 11215 7678
* 5881 11215
* 5883 20255
* 1 20255
= 20723 20724
refl 20722
law 20726
subst 20725 5881 7391 7603 20727
= 1 20723
spec 7689 11215 7695
subst 20729 20722 20678 20730 20727
subst 20683 20722 20720 20728 20731
subst 20683 20720 20685 20721 20732
subst 20683 20685 20217 20719 20733
refl 20679
law 20735
subst 20682 20678 20217 20734 20736
* 7562 20219
* 7495 1
* 5 6944
= 20739 20740
spec 85 435 11182
spec 20741 20219 20742
* 3947 20219
* 7503 20256
* 1 20256
= 20745 20746
refl 20744
law 20748
subst 20747 3947 7562 11229 20749
= 1 20745
spec 7693 1 7694
spec 7575 20219 20752
subst 20751 20744 20668 20753 20749
subst 20677 20744 20738 20750 20754
subst 20677 20738 20679 20743 20755
subst 20677 20679 20218 20737 20756
refl 20674
law 20758
subst 20676 20668 20218 20757 20759
+ 1 20671
= 20672 20761
= 20670 1
* 435 11173
* 1 20764
* 583 20248
* 5 20766
= 20767 59
= 20766 1
* 5 5875
* 17 5877
= 20771 70
refl 20770
law 20773
subst 20772 5875 20213 20704 20774
* 7391 112
spec 7677 112 7678
* 5881 112
* 5883 127
= 20779 12258
refl 20778
law 20781
subst 20780 5881 7391 7603 20782
= 1 20779
spec 7689 112 7695
subst 20784 20778 20764 20785 20782
subst 20769 20778 20776 20783 20786
subst 20769 20776 20770 20777 20787
subst 20769 20770 20214 20775 20788
refl 20765
law 20790
subst 20768 20764 20214 20789 20791
* 7562 11173
spec 20741 11173 20742
* 3947 11173
* 7503 20248
* 1 20248
= 20796 20797
refl 20795
law 20799
subst 20798 3947 7562 11229 20800
= 1 20796
spec 7575 11173 20752
subst 20802 20795 20667 20803 20800
subst 20763 20795 20793 20801 20804
subst 20763 20793 20765 20794 20805
subst 20763 20765 20215 20792 20806
refl 20669
law 20808
subst 20762 20667 20215 20807 20809
subst 20673 20674 20602 20760 20810
* 583 20278
+ 20670 6944
= 20812 20813
spec 7730 20212 7731
spec 20814 20220 20815
subst 20666 20669 20602 20811 20816
refl 20663
law 20818
subst 20665 20657 20602 20817 20819
+ 1 20660
= 20661 20821
= 20659 1
* 51 20212
* 51 20220
+ 20824 20825
* 51 20249
* 51 20257
+ 20827 20828
= 20829 1
+ 20212 20825
+ 20249 20828
= 20832 20278
spec 56 20220 3649
refl 20831
law 20835
subst 20833 20825 20220 20834 20836
+ 1 20828
= 20829 20838
spec 56 20212 3649
refl 20826
law 20841
subst 20839 20824 20212 20840 20842
subst 20830 20831 20597 20837 20843
* 51 20278
+ 20827 55
= 20845 20846
* 51 8
+ 233 55
= 20848 20849
all 20850
spec 74 51 3649
spec 20851 20212 20852
spec 20847 20220 20853
subst 20823 20826 20597 20844 20854
refl 20658
law 20856
subst 20822 20656 20597 20855 20857
subst 20662 20663 20603 20820 20858
spec 11287 20597 11288
subst 20601 20658 20603 20859 20860
subst 20601 20603 20239 20655 20861
* 6775 19601
* 6713 19607
= 20864 11285
= 19607 1
* 1 7495
+ 64 20867
* 20868 112
* 12674 127
= 20870 1
* 64 112
* 20867 112
+ 20872 20873
* 7924 127
* 12490 127
+ 20875 20876
= 20877 1
+ 20212 20873
+ 20249 20876
= 20880 20278
= 20876 1
* 7495 112
* 1 20883
* 7497 127
* 5 20885
= 20886 59
= 20885 1
* 5 11268
* 590 127
* 17 20890
= 20891 70
spec 7489 112 7490
refl 20889
law 20894
subst 20892 11268 11215 20893 20895
spec 7500 112 7501
subst 20888 20889 20219 20896 20897
refl 20884
law 20899
subst 20887 20883 20219 20898 20900
* 12490 1
* 5 7498
= 20902 20903
spec 85 7495 11182
spec 20904 112 20905
subst 20882 20884 20220 20901 20906
refl 20879
law 20908
subst 20881 20873 20220 20907 20909
+ 1 20876
= 20877 20911
* 7924 1
* 5 70
= 20913 20914
spec 85 5 11182
spec 20915 112 20916
refl 20874
law 20918
subst 20912 20872 20212 20917 20919
subst 20878 20879 20597 20910 20920
* 12674 1
+ 20913 20902
= 20922 20923
+ 10636 5
* 20925 1
+ 10642 59
= 20926 20927
all 20928
spec 80 64 3649
spec 20929 20867 20930
spec 20924 112 20931
subst 20871 20874 20597 20921 20932
= 19607 12258
= 12459 1
* 10625 1
= 12743 1
+ 59 20739
= 12748 1
+ 64 20739
+ 7924 1
= 12752 20941
= 12747 1
* 5 7454
= 12756 1
* 64 583
spec 20915 583 20916
= 12761 7488
= 70 7815
spec 66 5 3649
spec 20949 1 20950
refl 2383
law 20952
subst 20948 59 64 20951 20953
= 1 12761
spec 7447 1 7448
spec 84 583 20956
subst 20955 2383 20944 20957 20953
subst 20945 2383 20946 20954 20958
subst 20945 20946 20867 20947 20959
= 12772 70
spec 7489 1 7490
refl 20740
law 20963
subst 20961 6944 7454 20962 20964
spec 7500 1 7501
subst 20943 20740 20944 20965 20966
subst 20943 20944 20867 20960 20967
refl 20940
law 20969
subst 20942 20739 20867 20968 20970
+ 1 12747
= 12748 20972
refl 20938
law 20974
subst 20973 59 64 20951 20975
subst 20939 20940 20868 20971 20976
* 10627 1
+ 70 7498
= 20978 20979
* 135 1
+ 324 59
= 20981 20982
all 20983
spec 80 5 3649
spec 20984 7495 20985
spec 20980 1 20986
subst 20937 20938 20868 20977 20987
= 12459 64
= 12458 1
= 12458 7815
refl 983
law 20992
subst 20991 844 6713 19517 20993
subst 20990 10809 10625 10828 20994
refl 19600
law 20996
subst 20989 983 10625 20995 20997
subst 20935 20936 20868 20988 20998
subst 20934 19600 20868 20999 20207
subst 20866 20869 20597 20933 21000
refl 20863
law 21002
subst 20865 19601 20597 21001 21003
* 1 19607
= 19608 21005
refl 19602
law 21007
subst 21006 634 6775 11150 21008
subst 20596 20863 20598 21004 21009
subst 20596 20598 20239 20862 21010
refl 20593
law 21012
subst 20595 19602 20239 21011 21013
+ 1 19608
= 19609 21015
= 19606 1
+ 20221 20222
* 6713 21018
+ 12464 20241
* 10695 21020
= 21021 1
+ 21018 20229
+ 21020 1
+ 12464 20368
= 21024 21025
spec 20587 20222 20588
spec 21026 20229 21027
* 51 21018
* 583 21018
+ 21029 21030
* 51 21020
* 590 21020
+ 21032 21033
= 21034 1
+ 21018 21030
+ 21020 21033
= 21037 21024
= 21033 1
+ 20228 20225
spec 20510 20225 20511
* 583 20221
* 583 20222
+ 21042 21043
* 590 12464
* 590 20241
+ 21045 21046
= 21047 1
+ 20228 21043
+ 12466 21046
= 21050 20508
= 21046 1
* 583 7381
* 1 21053
* 590 7406
* 5 21055
= 21056 59
= 21055 1
* 583 7380
* 5 21059
* 590 7382
* 17 21061
= 21062 70
= 21061 1
* 127 7482
* 435 7484
= 21066 3947
refl 21065
law 21068
subst 21067 7482 7382 7491 21069
* 20226 435
* 7384 1
* 435 7487
= 21072 21073
spec 7576 583 7577
spec 21074 435 21075
* 5877 435
* 7425 583
= 21078 7454
spec 7489 127 7490
refl 21077
law 21081
subst 21079 5877 20226 21080 21082
= 1 21078
* 7425 1
* 590 3947
= 21085 21086
spec 7520 127 7521
spec 21087 435 21088
subst 21084 21077 21059 21089 21082
subst 21064 21077 21071 21083 21090
subst 21064 21071 21065 21076 21091
subst 21064 21065 20223 21070 21092
refl 21060
law 21094
subst 21063 21059 20223 21093 21095
* 7495 7380
spec 7500 7380 7501
* 7503 7380
* 7505 7382
* 1 7382
= 21100 21101
refl 21099
law 21103
subst 21102 7503 7495 7508 21104
= 1 21100
spec 7515 7380 7522
subst 21106 21099 21053 21107 21104
subst 21058 21099 21097 21105 21108
subst 21058 21097 21060 21098 21109
subst 21058 21060 20224 21096 21110
refl 21054
law 21112
subst 21057 21053 20224 21111 21113
* 7454 7381
* 7438 1
* 5 7487
= 21116 21117
spec 85 583 11182
spec 21118 7381 21119
* 6944 7381
* 6928 7406
* 1 7406
= 21122 21123
refl 21121
law 21125
subst 21124 6944 7454 20962 21126
= 1 21122
spec 7520 1 7521
spec 7692 7381 21129
subst 21128 21121 21043 21130 21126
subst 21052 21121 21115 21127 21131
subst 21052 21115 21054 21120 21132
subst 21052 21054 20225 21114 21133
refl 21049
law 21135
subst 21051 21043 20225 21134 21136
+ 1 21046
= 21047 21138
= 21045 1
* 583 7550
* 1 21141
* 590 7552
* 5 21143
= 21144 59
= 21143 1
* 5 5877
= 12696 70
refl 21147
law 21149
subst 21148 5877 20226 21080 21150
* 7495 127
spec 7500 127 7501
* 7503 127
* 7505 435
= 21155 7562
refl 21154
law 21157
subst 21156 7503 7495 7508 21158
= 1 21155
spec 7515 127 7522
subst 21160 21154 21141 21161 21158
subst 21146 21154 21152 21159 21162
subst 21146 21152 21147 21153 21163
subst 21146 21147 20227 21151 21164
refl 21142
law 21166
subst 21145 21141 20227 21165 21167
* 7454 7550
spec 21118 7550 21119
* 6944 7550
* 6928 7552
= 21172 11161
refl 21171
law 21174
subst 21173 6944 7454 20962 21175
= 1 21172
spec 7692 7550 21129
subst 21177 21171 21042 21178 21175
subst 21140 21171 21169 21176 21179
subst 21140 21169 21142 21170 21180
subst 21140 21142 20228 21168 21181
refl 21044
law 21183
subst 21139 21042 20228 21182 21184
subst 21048 21049 21040 21137 21185
* 590 20296
+ 21045 7487
= 21187 21188
* 761 8
+ 7516 7430
= 21190 21191
all 21192
spec 74 583 3649
spec 21193 20221 21194
spec 21189 20222 21195
subst 21039 21044 21040 21186 21196
subst 21039 21040 20229 21041 21197
refl 21036
law 21199
subst 21038 21030 20229 21198 21200
+ 1 21033
= 21034 21202
= 21032 1
* 51 20221
* 51 20222
+ 21205 21206
* 51 12464
* 51 20241
+ 21208 21209
= 21210 1
+ 20221 21206
+ 12464 21209
= 21213 20296
spec 56 20222 3649
refl 21212
law 21216
subst 21214 21206 20222 21215 21217
+ 1 21209
= 21210 21219
spec 56 20221 3649
refl 21207
law 21222
subst 21220 21205 20221 21221 21223
subst 21211 21212 21018 21218 21224
* 51 20296
+ 21208 55
= 21226 21227
spec 20851 20221 20852
spec 21228 20222 21229
subst 21204 21207 21018 21225 21230
refl 21031
law 21232
subst 21203 21029 21018 21231 21233
subst 21035 21036 21023 21201 21234
spec 10777 21018 10778
subst 21022 21031 21023 21235 21236
subst 21022 21023 20231 21028 21237
* 6713 19598
* 10695 19605
= 21240 10775
= 19605 1
* 1 7391
+ 64 21243
* 21244 127
* 10622 435
= 21246 1
* 64 127
* 21243 127
+ 21248 21249
* 10621 435
+ 12679 21251
= 21252 1
+ 20221 21249
+ 12464 21251
= 21255 20296
= 21251 1
* 1 7748
* 7395 435
* 5 21259
= 21260 59
= 21259 1
subst 21262 7741 7381 7747 7749
refl 21258
law 21264
subst 21261 7748 7381 21263 21265
* 10621 1
* 5 7675
= 21267 21268
spec 85 7391 11182
spec 21269 127 21270
subst 21257 21258 20222 21266 21271
refl 21254
law 21273
subst 21256 21249 20222 21272 21274
+ 1 21251
= 21252 21276
spec 20915 127 20916
refl 21250
law 21279
subst 21277 21248 20221 21278 21280
subst 21253 21254 21018 21275 21281
* 10622 1
+ 20913 21267
= 21283 21284
spec 20929 21243 20930
spec 21285 127 21286
subst 21247 21250 21018 21282 21287
= 19605 7562
= 19604 1
* 5 11105
= 10626 1
* 5 7562
+ 59 21293
= 10631 1
+ 64 21293
= 10635 20941
= 10630 1
* 64 435
spec 20915 435 20916
= 10647 7454
refl 1549
law 21302
subst 21301 59 64 20951 21303
= 1 10647
spec 84 435 20956
subst 21305 1549 21293 21306 21303
subst 21298 1549 21299 21304 21307
subst 21298 21299 21243 21300 21308
refl 21296
law 21310
subst 21297 21293 21243 21309 21311
+ 1 10630
= 10631 21313
refl 21294
law 21315
subst 21314 59 64 20951 21316
subst 21295 21296 21244 21312 21317
spec 10714 1 10715
spec 72 7562 21319
subst 21292 21294 21244 21318 21320
= 19604 70
= 983 1
* 6775 1
= 10809 1
+ 55 3947
= 10812 1
+ 1 3947
= 10815 8
refl 21328
law 21330
subst 21329 3947 7562 11229 21331
+ 1 7503
= 10812 21333
spec 56 1 3649
refl 21326
law 21336
subst 21334 55 1 21335 21337
subst 21327 21328 11105 21332 21338
spec 11287 1 11288
subst 21325 21326 11105 21339 21340
= 983 64
refl 19029
law 21343
subst 21342 634 6775 11150 21344
subst 21323 21324 11105 21341 21345
refl 19597
law 21347
subst 21322 19029 11105 21346 21348
subst 21290 21291 21244 21321 21349
subst 21289 19597 21244 21350 19954
subst 21242 21245 21018 21288 21351
refl 21239
law 21353
subst 21241 19598 21018 21352 21354
* 1 19605
= 19606 21356
refl 19599
law 21358
subst 21357 844 6713 19517 21359
subst 21017 21239 21019 21355 21360
subst 21017 21019 20231 21238 21361
refl 19603
law 21363
subst 21016 19599 20231 21362 21364
subst 19610 20593 20240 21014 21365
subst 19610 20240 20235 20592 21366
subst 20236 19603 20235 21367 21364
* 1 7383
+ 21369 20867
+ 21243 21370
+ 64 21371
* 21372 8991
* 5 7420
+ 21374 12490
+ 10621 21375
+ 7924 21376
+ 127 435
* 21377 21378
= 21379 1
+ 20212 20221
+ 21381 20265
+ 20249 12464
+ 21383 20270
= 21384 1
+ 21383 1
= 21386 20328
spec 20651 20221 20652
spec 21387 20265 21388
subst 21385 20275 20235 20326 21389
* 64 8991
* 21371 8991
+ 21391 21392
* 7924 21378
* 21376 21378
+ 21394 21395
= 21396 1
+ 21381 21392
+ 21383 21395
= 21399 21386
= 21395 1
+ 20215 20222
+ 21402 20340
+ 20251 20241
+ 21404 20345
= 21405 1
+ 21404 1
= 21407 20394
* 112 7384
* 17 21409
+ 21410 5
+ 21411 1
+ 21410 8
= 21412 21413
all 21414
spec 23 20215 3649
spec 21415 20222 21416
spec 21408 20340 21417
subst 21406 20357 20265 20392 21418
* 21243 8991
* 21370 8991
+ 21420 21421
* 10621 21378
* 21375 21378
+ 21423 21424
= 21425 1
+ 21402 21421
+ 21404 21424
= 21428 21407
= 21424 1
+ 20218 20225
+ 21431 20414
+ 20254 20244
+ 21433 20419
= 21434 1
+ 21433 1
= 21436 20462
* 435 20446
* 112 21438
* 17 21439
+ 21440 5
+ 21441 1
+ 21440 8
= 21442 21443
all 21444
spec 23 20218 3649
spec 21445 20225 21446
spec 21437 20414 21447
subst 21435 20438 20340 20460 21448
* 21369 8991
* 20867 8991
+ 21450 21451
* 21374 21378
* 12490 21378
+ 21453 21454
= 21455 1
+ 21431 21451
+ 21433 21454
= 21458 21436
= 21454 1
* 20867 127
+ 20873 21461
+ 20876 12680
= 21463 1
+ 20220 21461
+ 20257 12680
= 21466 20294
= 12680 1
* 1 21152
= 12691 59
= 12690 1
subst 21471 21147 20227 21151 21153
refl 21469
law 21473
subst 21470 21152 20227 21472 21474
spec 20904 127 20905
subst 21468 21469 20228 21475 21476
refl 21465
law 21478
subst 21467 21461 20228 21477 21479
+ 1 12680
= 21463 21481
refl 21462
law 21483
subst 21482 20873 20220 20907 21484
subst 21464 21465 20414 21480 21485
* 12490 128
+ 20876 20902
= 21487 21488
* 12493 8
* 12493 5
+ 21491 12711
= 21490 21492
all 21493
spec 74 20867 3649
spec 21494 112 21495
spec 21489 127 21496
subst 21460 21462 20414 21486 21497
refl 21457
law 21499
subst 21459 21451 20414 21498 21500
+ 1 21454
= 21455 21502
= 21453 1
* 21369 112
* 21369 127
+ 21505 21506
* 21374 127
* 21374 435
+ 21508 21509
= 21510 1
+ 20218 21506
+ 20254 21509
= 21513 20292
= 21509 1
* 7383 127
* 1 21516
* 7420 435
* 5 21518
= 21519 59
= 21518 1
* 7382 127
* 5 21522
* 7419 435
* 17 21524
= 21525 70
= 21524 1
* 435 20226
* 583 7384
= 21529 1
* 7380 583
* 7382 1
* 435 6944
= 21532 21533
spec 7576 435 7577
spec 21534 583 21535
* 3731 583
* 7482 590
= 21538 7488
refl 21537
law 21540
subst 21539 3731 7380 7744 21541
= 1 21538
* 7482 1
* 583 3947
= 21544 21545
spec 7693 127 7694
spec 21546 583 21547
subst 21543 21537 21528 21548 21541
subst 21530 21537 21531 21542 21549
subst 21530 21531 20223 21536 21550
* 435 5877
* 583 7425
= 21553 6944
refl 21552
law 21555
subst 21554 5877 20226 21080 21556
* 7419 1
* 583 7487
= 21558 21559
spec 7693 583 7694
spec 21560 127 21561
subst 21527 21552 21528 21557 21562
subst 21527 21528 20223 21551 21563
refl 21523
law 21565
subst 21526 21522 20223 21564 21566
* 7420 1
* 17 21558
= 21568 21569
spec 7447 7382 7448
spec 21570 127 21571
subst 21521 21523 20224 21567 21572
refl 21517
law 21574
subst 21520 21516 20224 21573 21575
* 21374 1
* 5 21568
= 21577 21578
spec 85 7383 11182
spec 21579 127 21580
subst 21515 21517 20225 21576 21581
refl 21512
law 21583
subst 21514 21506 20225 21582 21584
+ 1 21509
= 21510 21586
= 21508 1
* 7383 112
* 1 21589
* 7420 127
* 5 21591
= 21592 59
= 21591 1
* 7382 112
* 5 21595
* 7419 127
* 17 21597
= 21598 70
= 21597 1
* 435 11268
* 583 20890
= 21602 6944
refl 21601
law 21604
subst 21603 11268 11215 20893 21605
spec 21560 112 21561
subst 21600 21601 20684 21606 21607
subst 21600 20684 20216 20716 21608
refl 21596
law 21610
subst 21599 21595 20216 21609 21611
spec 21570 112 21571
subst 21594 21596 20217 21612 21613
refl 21590
law 21615
subst 21593 21589 20217 21614 21616
spec 21579 112 21580
subst 21588 21590 20218 21617 21618
refl 21507
law 21620
subst 21587 21505 20218 21619 21621
subst 21511 21512 21431 21585 21622
* 21374 128
+ 21508 21577
= 21624 21625
* 112 20446
* 17 21627
* 21628 8
* 21628 5
* 21628 1
+ 21630 21631
= 21629 21632
all 21633
spec 74 21369 3649
spec 21634 112 21635
spec 21626 127 21636
subst 21504 21507 21431 21623 21637
refl 21452
law 21639
subst 21503 21450 21431 21638 21640
subst 21456 21457 21432 21501 21641
* 21375 1
+ 21577 20902
= 21643 21644
+ 21628 5
* 21646 1
+ 21631 59
= 21647 21648
all 21649
spec 80 21369 3649
spec 21650 20867 21651
spec 21645 8991 21652
subst 21430 21452 21432 21642 21653
subst 21430 21432 20340 21449 21654
refl 21427
law 21656
subst 21429 21421 20340 21655 21657
+ 1 21424
= 21425 21659
= 21423 1
* 21243 112
+ 21662 21249
* 10621 127
+ 21664 21251
= 21665 1
+ 20215 21249
+ 20251 21251
= 21668 20285
refl 21667
law 21670
subst 21669 21249 20222 21272 21671
= 21665 21276
= 21664 1
* 1 20776
* 7395 127
* 5 21676
= 21677 59
= 21676 1
subst 21679 20770 20214 20775 20777
refl 21675
law 21681
subst 21678 20776 20214 21680 21682
spec 21269 112 21270
subst 21674 21675 20215 21683 21684
refl 21663
law 21686
subst 21673 21662 20215 21685 21687
subst 21666 21667 21402 21672 21688
* 10621 128
+ 21664 21267
= 21690 21691
* 14280 8
* 14280 5
* 14280 1
+ 21694 21695
= 21693 21696
all 21697
spec 74 21243 3649
spec 21698 112 21699
spec 21692 127 21700
subst 21661 21663 21402 21689 21701
refl 21422
law 21703
subst 21660 21420 21402 21702 21704
subst 21426 21427 21403 21658 21705
* 21376 1
+ 21267 21643
= 21707 21708
+ 14280 5
* 21710 1
+ 21695 59
= 21711 21712
all 21713
spec 80 21243 3649
spec 21714 21370 21715
spec 21709 8991 21716
subst 21401 21422 21403 21706 21717
subst 21401 21403 20265 21419 21718
refl 21398
law 21720
subst 21400 21392 20265 21719 21721
+ 1 21395
= 21396 21723
= 21394 1
+ 20872 21248
+ 20875 12679
= 21727 1
+ 20212 21248
+ 20249 12679
= 21730 20278
refl 21729
law 21732
subst 21731 21248 20221 21278 21733
+ 1 12679
= 21727 21735
refl 21726
law 21737
subst 21736 20872 20212 20917 21738
subst 21728 21729 21381 21734 21739
* 7924 128
+ 20875 20913
= 21741 21742
* 10636 8
* 10636 5
+ 21745 10642
= 21744 21746
all 21747
spec 74 64 3649
spec 21748 112 21749
spec 21743 127 21750
subst 21725 21726 21381 21740 21751
refl 21393
law 21753
subst 21724 21391 21381 21752 21754
subst 21397 21398 21382 21722 21755
* 21377 1
+ 20913 21707
= 21757 21758
spec 20929 21371 20930
spec 21759 8991 21760
subst 21380 21393 21382 21756 21761
subst 21380 21382 20235 21390 21762
* 21372 902
* 21377 1696
= 21765 21757
refl 21764
law 21767
subst 21766 902 8991 8999 21768
* 1 1696
= 19595 21770
= 19594 1
* 10625 11105
* 10627 10625
= 21774 1
+ 21244 21370
+ 10622 1
+ 10621 1
+ 7924 21778
= 21777 21779
+ 20925 1
+ 10636 8
= 21781 21782
all 21783
spec 23 64 3649
spec 21784 21243 21785
spec 21780 21370 21786
* 7495 11105
+ 21291 21788
* 7497 10625
+ 10626 21790
= 21791 1
+ 21244 21788
+ 10622 21790
= 21794 21777
= 21790 1
+ 20867 21369
+ 12490 1
+ 1 12490
= 21798 21799
spec 15 20867 3649
spec 21800 21369 21801
* 7495 7562
+ 20739 21803
* 7497 7495
+ 12747 21805
= 21806 1
+ 20867 21803
+ 12490 21805
= 21809 21798
= 21805 1
* 5 21101
* 5 7419
* 17 21813
= 21814 1
* 64 7382
spec 20915 7382 20916
* 59 7382
* 69 7419
* 1 7419
= 21819 21820
refl 21818
law 21822
subst 21821 59 64 20951 21823
= 1 21819
spec 84 7382 20956
subst 21825 21818 21812 21826 21823
subst 21815 21818 21816 21824 21827
subst 21815 21816 21369 21817 21828
* 583 7562
* 5 21830
* 590 7495
* 17 21832
= 21833 70
= 21832 1
* 1 7482
* 5 7484
= 21837 59
refl 21836
law 21839
subst 21838 7482 7382 7491 21840
* 7454 435
spec 21118 435 21119
* 6944 435
* 6928 583
= 21845 7454
refl 21844
law 21847
subst 21846 6944 7454 20962 21848
= 1 21845
spec 7692 435 21129
subst 21850 21844 21830 21851 21848
subst 21835 21844 21842 21849 21852
subst 21835 21842 21836 21843 21853
subst 21835 21836 21101 21841 21854
refl 21831
law 21856
subst 21834 21830 21101 21855 21857
spec 7500 7562 7501
subst 21811 21831 21812 21858 21859
subst 21811 21812 21369 21829 21860
refl 21808
law 21862
subst 21810 21803 21369 21861 21863
+ 1 21805
= 21806 21865
refl 21804
law 21867
subst 21866 20739 20867 20968 21868
subst 21807 21808 21797 21864 21869
* 7497 8
+ 12747 7498
= 21871 21872
* 12492 8
* 12492 5
+ 21875 12702
= 21874 21876
all 21877
spec 74 7495 3649
spec 21878 1 21879
spec 21873 7562 21880
subst 21796 21804 21797 21870 21881
subst 21796 21797 21370 21802 21882
refl 21793
law 21884
subst 21795 21788 21370 21883 21885
+ 1 21790
= 21791 21887
refl 21789
law 21889
subst 21888 21291 21244 21321 21890
subst 21792 21793 21776 21886 21891
spec 20980 11105 20986
subst 21775 21789 21776 21892 21893
subst 21775 21776 21372 21787 21894
* 10625 19029
* 10627 983
= 21897 20978
refl 21896
law 21899
subst 21898 19029 11105 21346 21900
* 1 983
= 19594 21902
refl 19030
law 21904
subst 21903 983 10625 20995 21905
subst 21772 21896 21773 21901 21906
subst 21772 21773 21372 21895 21907
refl 19031
law 21909
subst 21771 19030 21372 21908 21910
subst 19596 21764 21373 21769 21911
subst 19596 21373 20235 21763 21912
subst 19596 20235 19603 21368 21913
subst 19596 19603 12458 20211 21914
mp 19032 19593 21915
mp 19028 3649 21916
intro 21917
gen 21918
mp 12330 12331 21919
intro 21920
dne 21921
mp 18997 3649 21922
intro 21923
gen 21924
mp 12330 12331 21925
intro 21926
dne 21927
mp 18966 3649 21928
intro 21929
gen 21930
mp 12330 12331 21931
intro 21932
dne 21933
intro 21934
intro 21935
intro 21936
gen 21937
gen 21938
gen 21939
gen 21940
gen 21941
mp 1734 18941 21942
intro 21943
mp 1221 3649 3649
intro 21945
intro 21946
mp 1223 3649 21947
intro 21948
dne 21949
spec 1116 112 3649
mp 1044 21951 3649
intro 21952
mp 1118 21950 21953
= 18569 112
= 18570 127
* 3728 590
= 21957 435
* 3731 761
= 21959 583
* 7482 794
= 21961 1
= 1 590
= 7073 1132
imp 21964 89
all 21965
imp 21966 89
+ 1137 794
= 17 21968
imp 21969 89
all 21970
imp 21971 89
imp 21972 89
imp 21967 21973
imp 21974 89
imp 21975 89
imp 1128 21976
imp 21977 89
imp 21978 89
imp 247 21979
imp 21980 89
imp 21981 89
all 21982
imp 21983 89
imp 21984 89
all 21985
imp 21986 89
= 7217 5390
imp 21988 89
all 21989
imp 21990 89
+ 5395 904
= 17 21992
imp 21993 89
all 21994
imp 21995 89
imp 21996 89
imp 21991 21997
imp 21998 89
imp 21999 89
imp 5388 22000
imp 22001 89
imp 22002 89
imp 247 22003
imp 22004 89
imp 22005 89
all 22006
imp 22007 89
imp 22008 89
all 22009
imp 22010 89
= 736 5390
imp 22012 89
all 22013
imp 22014 89
+ 5395 112
= 17 22016
imp 22017 89
all 22018
imp 22019 89
imp 22020 89
imp 22015 22021
imp 22022 89
imp 22023 89
imp 5388 22024
imp 22025 89
imp 22026 89
imp 247 22027
imp 22028 89
imp 22029 89
all 22030
imp 22031 89
imp 22032 89
all 22033
imp 22034 89
= 590 1
imp 22035 22036
imp 22011 22037
= 736 3544
imp 22039 89
all 22040
imp 22041 89
+ 3549 112
= 17 22043
imp 22044 89
all 22045
imp 22046 89
imp 22047 89
imp 22042 22048
imp 22049 89
imp 22050 89
imp 3541 22051
imp 22052 89
imp 22053 89
imp 247 22054
imp 22055 89
imp 22056 89
all 22057
imp 22058 89
imp 22059 89
all 22060
imp 22061 89
imp 22062 104
imp 3569 22063
all 22064
spec 1451 904 3649
spec 22065 583 22066
spec 22038 17 22067
mp 21987 22068 3649
mp 1157 22069 3649
refl 583
law 22071
subst 21963 583 17 22070 22072
* 7562 794
= 22074 112
= 1 583
= 6970 1169
imp 22077 89
all 22078
imp 22079 89
+ 1174 761
= 17 22081
imp 22082 89
all 22083
imp 22084 89
imp 22085 89
imp 22080 22086
imp 22087 89
imp 22088 89
imp 1165 22089
imp 22090 89
imp 22091 89
imp 247 22092
imp 22093 89
imp 22094 89
all 22095
imp 22096 89
imp 22097 89
all 22098
imp 22099 89
= 736 1132
imp 22101 89
all 22102
imp 22103 89
+ 1137 112
= 17 22105
imp 22106 89
all 22107
imp 22108 89
imp 22109 89
imp 22104 22110
imp 22111 89
imp 22112 89
imp 1128 22113
imp 22114 89
imp 22115 89
imp 247 22116
imp 22117 89
imp 22118 89
all 22119
imp 22120 89
imp 22121 89
all 22122
imp 22123 89
= 583 1
imp 22124 22125
imp 21987 22126
imp 22035 104
imp 5415 22128
all 22129
spec 1451 794 3649
spec 22130 435 22131
spec 22127 5 22132
mp 22100 22133 3649
mp 1194 22134 3649
refl 435
law 22136
subst 22076 435 5 22135 22137
* 70 794
= 22139 112
= 1107 1523
imp 22141 89
all 22142
imp 22143 89
+ 1528 590
= 17 22145
imp 22146 89
all 22147
imp 22148 89
imp 22149 89
imp 22144 22150
imp 22151 89
imp 22152 89
imp 1520 22153
imp 22154 89
imp 22155 89
imp 247 22156
imp 22157 89
imp 22158 89
all 22159
imp 22160 89
imp 22161 89
all 22162
imp 22163 89
= 6970 1488
imp 22165 89
all 22166
imp 22167 89
+ 1493 761
= 17 22169
imp 22170 89
all 22171
imp 22172 89
imp 22173 89
imp 22168 22174
imp 22175 89
imp 22176 89
imp 1485 22177
imp 22178 89
imp 22179 89
imp 247 22180
imp 22181 89
imp 22182 89
all 22183
imp 22184 89
imp 22185 89
all 22186
imp 22187 89
imp 13791 10209
imp 22188 22189
imp 13735 104
imp 1194 22191
all 22192
spec 1451 590 3649
spec 22193 127 22194
spec 22190 1 22195
mp 22164 22196 3649
= 633 11795
imp 22198 89
all 22199
imp 22200 89
+ 11800 127
= 17 22202
imp 22203 89
all 22204
imp 22205 89
imp 22206 89
imp 22201 22207
imp 22208 89
imp 22209 89
imp 11794 22210
imp 22211 89
imp 22212 89
imp 247 22213
imp 22214 89
imp 22215 89
all 22216
imp 22217 89
imp 22218 89
all 22219
imp 22220 89
= 1119 3357
= 8600 7616
= 127 761
imp 22223 22224
= 6797 13
= 435 5
imp 22226 22227
all 22228
spec 46 112 3649
spec 22229 590 22230
spec 22225 794 22231
= 3618 1
= 1 5729
refl 3357
law 22235
subst 22234 3357 904 3649 22236
subst 22233 904 3357 22237 3649
mp 22222 22232 22238
subst 22221 112 590 22239 3649
mp 12384 22197 22240
refl 127
law 22242
subst 3940 127 1 22241 22243
subst 22140 1 127 22244 3649
subst 22075 5 435 22138 22245
subst 21962 17 583 22073 22246
intro 22247
mp 1196 3649 3649
intro 22249
intro 22250
mp 1198 3649 22251
intro 22252
dne 22253
mp 1196 22248 22254
intro 22255
mp 1009 3649 3649
intro 22257
intro 22258
mp 1198 3649 22259
intro 22260
dne 22261
mp 1009 22256 22262
intro 22263
mp 1199 3649 3649
intro 22265
intro 22266
mp 1201 3649 22267
intro 22268
dne 22269
mp 1199 22264 22270
intro 22271
mp 1194 3649 3649
intro 22273
intro 22274
mp 1201 3649 22275
intro 22276
dne 22277
mp 1194 22272 22278
intro 22279
mp 1202 3649 3649
intro 22281
intro 22282
mp 1204 3649 22283
intro 22284
dne 22285
mp 1202 22280 22286
intro 22287
mp 1157 3649 3649
intro 22289
intro 22290
mp 1204 3649 22291
intro 22292
dne 22293
mp 1157 22288 22294
intro 22295
mp 1205 3649 3649
intro 22297
intro 22298
mp 1207 3649 22299
intro 22300
dne 22301
mp 1205 22296 22302
intro 22303
mp 1120 3649 3649
intro 22305
intro 22306
mp 1207 3649 22307
intro 22308
dne 22309
mp 1120 22304 22310
intro 22311
mp 1208 22312 3649
mp 21960 3649 22313
intro 22314
gen 22315
mp 1210 3649 22316
intro 22317
dne 22318
mp 21958 3649 22319
intro 22320
gen 22321
mp 1213 3649 22322
intro 22323
dne 22324
mp 21956 3649 22325
intro 22326
gen 22327
mp 1216 3649 22328
intro 22329
dne 22330
mp 21955 3649 22331
intro 22332
gen 22333
mp 1219 21954 22334
intro 22335
dne 22336
intro 22337
intro 22338
intro 22339
intro 22340
intro 22341
gen 22342
gen 22343
gen 22344
gen 22345
gen 22346
gen 22347
gen 22348
mp 1464 21944 22349
intro 22350
= 633 18851
imp 22352 89
all 22353
imp 22354 89
+ 18856 127
= 17 22356
imp 22357 89
all 22358
imp 22359 89
imp 22360 89
imp 22355 22361
imp 22362 89
imp 22363 89
imp 18849 22364
imp 22365 89
imp 22366 89
imp 247 22367
imp 22368 89
imp 22369 89
all 22370
imp 22371 89
imp 22372 89
all 22373
imp 22374 89
imp 18876 104
imp 22375 22376
all 22377
all 22378
imp 1451 22379
all 22380
imp 1351 104
imp 1292 22382
all 22383
all 22384
ind 1451
spec 1353 5 3649
mp 1292 22387 3649
subst 9167 51 1 18837 22388
intro 22389
intro 22390
gen 22391
gen 22392
mp 22385 22386 22393
= 17 374
imp 22395 89
imp 1009 22396
imp 22397 89
imp 22398 89
all 22399
= 169 913
imp 22401 89
all 22402
imp 22403 89
imp 22404 286
all 22405
all 22406
* 12012 5
s 22408
= 736 22409
imp 22410 89
all 22411
imp 22412 89
* 1 22409
+ 22414 112
= 17 22415
imp 22416 89
all 22417
imp 22418 89
imp 22419 89
imp 22413 22420
imp 22421 89
imp 22422 89
imp 22407 22423
imp 22424 89
imp 22425 89
imp 247 22426
imp 22427 89
imp 22428 89
all 22429
imp 22430 89
imp 22431 89
all 22432
imp 22433 89
= 5 642
imp 22435 89
imp 12413 22436
imp 22437 89
imp 22438 89
all 22439
imp 22440 89
imp 22434 22441
spec 1422 17 3649
spec 22442 5 22443
mp 22375 22444 3649
= 17 642
imp 22446 89
imp 12413 22447
imp 22448 89
imp 22449 89
all 22450
= 633 22409
imp 22452 89
all 22453
imp 22454 89
+ 22414 127
= 17 22456
imp 22457 89
all 22458
imp 22459 89
imp 22460 89
imp 22455 22461
imp 22462 89
imp 22463 89
imp 22407 22464
imp 22465 89
imp 22466 89
imp 247 22467
imp 22468 89
imp 22469 89
all 22470
imp 22471 89
imp 22472 89
all 22473
imp 22474 89
= 736 3176
imp 22476 89
all 22477
imp 22478 89
+ 3181 112
= 17 22480
imp 22481 89
all 22482
imp 22483 89
imp 22484 89
imp 22479 22485
imp 22486 89
imp 22487 89
imp 3173 22488
imp 22489 89
imp 22490 89
imp 247 22491
imp 22492 89
imp 22493 89
all 22494
imp 22495 89
imp 22496 89
all 22497
imp 22498 89
= 5 19029
imp 22500 89
imp 12328 22501
imp 22502 89
imp 22503 89
all 22504
imp 22505 89
imp 22499 22506
spec 1422 112 3649
spec 22507 5 22508
mp 22475 22509 3649
= 10210 1
mp 22446 3649 3649
intro 22512
intro 22513
mp 22448 3649 22514
intro 22515
dne 22516
subst 5887 17 642 22517 6827
= 10210 19029
imp 12328 9167
imp 940 22520
imp 11846 104
imp 1830 22522
all 22523
spec 22524 5 3649
spec 22521 1 22525
= 112 639
imp 22527 89
imp 975 22528
intro 15297
intro 22530
mp 22529 3649 22531
intro 22532
dne 22533
mp 975 22526 22534
mp 12413 3649 3649
intro 22536
intro 22537
mp 22448 3649 22538
intro 22539
dne 22540
mp 12413 22535 22541
refl 639
law 22543
subst 22519 5 1 22542 22544
subst 22511 642 17 22518 22545
mp 22527 3649 3649
intro 22547
intro 22548
mp 22529 3649 22549
intro 22550
dne 22551
subst 14760 639 17 22546 22552
mp 14759 3649 22553
intro 22554
gen 22555
mp 22451 22510 22556
intro 22557
dne 22558
mp 37 3649 22559
intro 22560
gen 22561
mp 22400 22445 22562
intro 22563
dne 22564
intro 22565
intro 22566
gen 22567
gen 22568
intro 22569
gen 22570
mp 22381 22394 22571
mp 1452 22351 22572
intro 22573
imp 22400 89
= 112 642
imp 22576 89
imp 12413 22577
imp 22578 89
imp 22579 89
all 22580
imp 22581 89
s 10210
= 7 22583
imp 22584 89
all 22585
imp 22586 89
* 1 22583
+ 22588 5
= 112 22589
imp 22590 89
all 22591
imp 22592 89
imp 22593 89
imp 22587 22594
imp 22595 89
imp 22596 89
all 22597
= 435 259
imp 22599 89
all 22600
imp 22601 89
imp 22602 89
imp 257 22603
imp 22604 89
imp 22605 89
all 22606
imp 22607 89
all 22608
spec 406 5 3649
spec 22609 1 22610
spec 404 112 22611
= 127 19029
imp 22613 89
imp 12328 22614
imp 22615 89
imp 22616 89
all 22617
imp 22618 89
spec 22617 1 3649
= 127 240
imp 22621 89
all 22622
imp 22623 89
imp 22624 89
imp 238 22625
imp 22626 89
= 583 259
imp 22628 89
all 22629
imp 22630 89
imp 22631 89
imp 257 22632
imp 22633 89
= 583 278
imp 22635 89
all 22636
imp 22637 89
imp 22638 89
imp 276 22639
imp 22640 89
imp 22634 22641
imp 979 22642
all 22643
all 22644
= 169 984
imp 22646 89
all 22647
imp 22648 89
+ 989 17
= 127 22650
imp 22651 89
all 22652
imp 22653 89
imp 22654 89
imp 22649 22655
imp 22656 89
imp 22657 89
imp 22645 22658
imp 22659 89
imp 22660 89
imp 22627 22661
imp 22662 89
imp 22663 89
all 22664
imp 22665 89
spec 12411 17 3649
s 7923
= 232 22668
imp 22669 89
all 22670
imp 22671 89
* 1 22668
+ 22673 51
= 112 22674
imp 22675 89
all 22676
imp 22677 89
imp 22678 89
imp 22672 22679
imp 22680 89
* 270 127
s 22682
= 269 22683
imp 22684 89
all 22685
imp 22686 89
* 1 22683
+ 22688 267
= 435 22689
imp 22690 89
all 22691
imp 22692 89
imp 22693 89
imp 22687 22694
imp 22695 89
imp 818 22696
imp 1382 22697
all 22698
all 22699
imp 22700 22597
imp 22701 89
imp 22702 89
imp 22681 22703
imp 22704 89
spec 22664 5 3649
mp 22681 3649 3649
= 7 455
imp 22708 89
all 22709
imp 22710 89
* 1 455
+ 22712 5
= 583 22713
imp 22714 89
all 22715
imp 22716 89
imp 22717 89
imp 22711 22718
imp 22719 89
+ 11795 1
* 16623 435
s 22722
= 22721 22723
imp 22724 89
all 22725
imp 22726 89
* 1 22723
+ 22728 2779
= 583 22729
imp 22730 89
all 22731
imp 22732 89
imp 22733 89
imp 22727 22734
imp 22735 89
imp 22720 22736
imp 8900 22737
* 270 583
s 22739
= 269 22740
imp 22741 89
all 22742
imp 22743 89
* 1 22740
+ 22745 267
= 590 22746
imp 22747 89
all 22748
imp 22749 89
imp 22750 89
imp 22744 22751
imp 22752 89
imp 599 22753
imp 3170 22754
all 22755
spec 22756 5 3649
spec 22738 1 22757
= 2481 948
imp 22759 89
all 22760
imp 22761 89
= 736 5
imp 22763 89
all 22764
imp 22765 89
imp 5379 22766
imp 9086 22767
imp 108 17530
imp 16862 22769
all 22770
spec 125 6 3649
spec 22771 583 22772
spec 22768 844 22773
mp 1382 22774 3649
spec 102 583 3649
mp 22762 22775 22776
mp 18846 22758 22777
mp 818 22778 3649
intro 22779
intro 22780
gen 22781
gen 22782
mp 22700 3649 22783
mp 22596 22784 3649
intro 22785
mp 22702 22707 22786
intro 22787
mp 22705 22706 22788
intro 22789
mp 22666 22667 22790
intro 22791
mp 12413 3649 22792
+ 1387 1
* 1653 17
s 22795
= 22794 22796
imp 22797 89
all 22798
imp 22799 89
* 1 22796
+ 22801 1386
= 112 22802
imp 22803 89
all 22804
imp 22805 89
imp 22806 89
imp 22800 22807
imp 22808 89
= 633 22796
imp 22810 89
all 22811
imp 22812 89
+ 22801 127
= 112 22814
imp 22815 89
all 22816
imp 22817 89
imp 22818 89
imp 22813 22819
imp 22820 89
* 12012 112
s 22822
= 912 22823
imp 22824 89
all 22825
imp 22826 89
* 1 22823
+ 22828 435
= 127 22829
imp 22830 89
all 22831
imp 22832 89
imp 22833 89
imp 22827 22834
imp 22835 89
= 7 22823
imp 22837 89
all 22838
imp 22839 89
+ 22828 5
= 127 22841
imp 22842 89
all 22843
imp 22844 89
imp 22845 89
imp 22840 22846
imp 22847 89
imp 22848 14760
imp 22836 22849
* 3174 127
s 22851
= 169 22852
imp 22853 89
all 22854
imp 22855 89
* 1 22852
+ 22857 17
= 435 22858
imp 22859 89
all 22860
imp 22861 89
imp 22862 89
imp 22856 22863
imp 22864 89
= 7 22852
imp 22866 89
all 22867
imp 22868 89
+ 22857 5
= 435 22870
imp 22871 89
all 22872
imp 22873 89
imp 22874 89
imp 22869 22875
imp 22876 89
imp 22877 104
imp 22865 22878
all 22879
= 169 455
imp 22881 89
all 22882
imp 22883 89
+ 22712 17
= 583 22885
imp 22886 89
all 22887
imp 22888 89
imp 22889 89
imp 22884 22890
imp 22891 89
imp 22720 104
imp 22892 22893
all 22894
all 22895
= 590 533
imp 22897 89
all 22898
imp 22899 89
imp 22900 89
imp 531 22901
imp 22902 89
= 590 688
imp 22904 89
all 22905
imp 22906 89
imp 22907 89
imp 687 22908
imp 22909 89
imp 22910 104
imp 22903 22911
all 22912
all 22913
all 22914
spec 701 17 3649
spec 22915 5 22916
spec 22896 632 22917
spec 22880 112 22918
spec 22850 642 22919
mp 22821 22920 3649
= 912 634
imp 22922 89
all 22923
imp 22924 89
= 3072 844
imp 22926 89
all 22927
imp 22928 89
s 10212
= 7 22930
imp 22931 89
all 22932
imp 22933 89
* 1 22930
+ 22935 5
= 127 22936
imp 22937 89
all 22938
imp 22939 89
imp 22940 89
imp 22934 22941
imp 22942 89
+ 984 1
= 22944 22823
imp 22945 89
all 22946
imp 22947 89
+ 22828 983
= 127 22949
imp 22950 89
all 22951
imp 22952 89
imp 22953 89
imp 22948 22954
imp 22955 89
imp 22943 22956
imp 22929 22957
imp 18846 22697
all 22959
spec 22960 127 3649
spec 22958 1 22961
spec 92 632 3649
mp 22925 22962 22963
mp 22596 22964 3649
mp 22809 22921 22965
mp 22576 22793 22966
intro 22967
mp 22579 22620 22968
intro 22969
mp 22619 3649 22970
intro 22971
gen 22972
mp 22598 22612 22973
intro 22974
dne 22975
intro 22976
mp 1366 3649 3649
intro 22978
intro 22979
mp 1368 3649 22980
intro 22981
dne 22982
mp 1366 22977 22983
intro 22984
mp 851 3649 3649
intro 22986
intro 22987
mp 1368 3649 22988
intro 22989
dne 22990
mp 851 22985 22991
intro 22992
mp 1369 3649 3649
intro 22994
intro 22995
mp 1371 3649 22996
intro 22997
dne 22998
mp 1369 22993 22999
intro 23000
mp 247 3649 3649
intro 23002
intro 23003
mp 1371 3649 23004
intro 23005
dne 23006
mp 247 23001 23007
intro 23008
mp 1372 23009 3649
mp 22582 3649 23010
intro 23011
gen 23012
mp 1374 3649 23013
intro 23014
dne 23015
mp 22575 3649 23016
intro 23017
gen 23018
mp 1377 3649 23019
intro 23020
dne 23021
intro 23022
gen 23023
gen 23024
mp 1423 22574 23025
intro 23026
= 17 51
= 633 22668
imp 23029 89
all 23030
imp 23031 89
+ 22673 127
= 112 23033
imp 23034 89
all 23035
imp 23036 89
imp 23037 89
imp 23032 23038
imp 23039 89
= 7 22668
imp 23041 89
all 23042
imp 23043 89
+ 22673 5
= 112 23045
imp 23046 89
all 23047
imp 23048 89
imp 23049 89
imp 23044 23050
imp 23051 89
imp 23052 3730
imp 23040 23053
s 11267
= 169 23055
imp 23056 89
all 23057
imp 23058 89
* 1 23055
+ 23060 17
= 127 23061
imp 23062 89
all 23063
imp 23064 89
imp 23065 89
imp 23059 23066
imp 23067 89
= 7 23055
imp 23069 89
all 23070
imp 23071 89
+ 23060 5
= 127 23073
imp 23074 89
all 23075
imp 23076 89
imp 23077 89
imp 23072 23078
imp 23079 89
imp 23080 104
imp 23068 23081
all 23082
= 583 533
imp 23084 89
all 23085
imp 23086 89
imp 23087 89
imp 531 23088
imp 23089 89
= 583 688
imp 23091 89
all 23092
imp 23093 89
imp 23094 89
imp 687 23095
imp 23096 89
imp 23097 104
imp 23090 23098
all 23099
all 23100
all 23101
spec 701 5 3649
spec 23102 1 23103
spec 699 0 23104
spec 23083 17 23105
spec 23054 51 23106
mp 1339 23107 3649
mp 247 23108 3649
intro 23109
mp 1339 3649 3649
intro 23111
intro 23112
mp 1341 3649 23113
intro 23114
dne 23115
mp 1339 23110 23116
intro 23117
mp 289 3649 3649
intro 23119
intro 23120
mp 1341 3649 23121
intro 23122
dne 23123
mp 289 23118 23124
intro 23125
mp 1342 3649 3649
intro 23127
intro 23128
mp 1344 3649 23129
intro 23130
dne 23131
mp 1342 23126 23132
intro 23133
mp 1344 3649 23004
intro 23135
dne 23136
mp 247 23134 23137
intro 23138
mp 1345 23139 3649
mp 23028 3649 23140
intro 23141
gen 23142
mp 1347 3649 23143
intro 23144
dne 23145
mp 14941 3649 23146
intro 23147
gen 23148
mp 1350 3649 23149
intro 23150
dne 23151
intro 23152
gen 23153
mp 1354 23027 23154
intro 23155
imp 204 89
spec 630 1 3649
spec 629 5 23158
mp 23157 23159 3649
mp 186 3649 23160
intro 23161
dne 23162
intro 23163
gen 23164
gen 23165
mp 1327 23156 23166
intro 23167
* 55 51
= 23169 1
+ 0 5
= 23171 5
+ 0 17
= 23173 17
= 23169 5
imp 14945 1241
imp 1080 1301
imp 23177 89
imp 23178 89
imp 14951 23179
imp 23180 89
imp 23181 89
all 23182
imp 23183 89
imp 23184 89
all 23185
imp 23186 89
imp 23187 89
all 23188
imp 23189 89
imp 23190 89
all 23191
imp 23192 89
imp 14950 23193
imp 23194 89
imp 23176 23195
imp 23196 89
imp 23175 23197
imp 1412 23198
imp 301 23199
imp 1447 23200
imp 23174 23201
= 1243 112
imp 2301 1241
imp 1806 1301
imp 23205 89
imp 23206 89
imp 2307 23207
imp 23208 89
imp 23209 89
all 23210
imp 23211 89
imp 23212 89
all 23213
imp 23214 89
imp 23215 89
all 23216
imp 23217 89
imp 23218 89
all 23219
imp 23220 89
imp 2306 23221
imp 23222 89
imp 23204 23223
imp 23224 89
imp 1294 23225
imp 1009 23226
imp 1292 23227
imp 16476 23228
imp 23203 23229
all 23230
+ 0 127
= 23232 127
imp 16052 1241
imp 1513 1301
imp 23235 89
imp 23236 89
imp 16058 23237
imp 23238 89
imp 23239 89
all 23240
imp 23241 89
imp 23242 89
all 23243
imp 23244 89
imp 23245 89
all 23246
imp 23247 89
imp 23248 89
all 23249
imp 23250 89
imp 16057 23251
imp 23252 89
imp 23234 23253
imp 23254 89
imp 1294 23255
imp 12413 23256
imp 1292 23257
imp 1268 23258
imp 23233 23259
all 23260
all 23261
imp 16098 1241
imp 3106 1301
imp 23264 89
imp 23265 89
imp 16104 23266
imp 23267 89
imp 23268 89
all 23269
imp 23270 89
imp 23271 89
all 23272
imp 23273 89
imp 23274 89
all 23275
imp 23276 89
imp 23277 89
all 23278
imp 23279 89
imp 16103 23280
imp 23281 89
imp 23263 23282
imp 23283 89
imp 1294 23284
imp 1009 23285
imp 1292 23286
imp 940 23287
imp 16027 23288
all 23289
all 23290
all 23291
imp 16144 1112
imp 1292 1200
imp 23294 89
imp 23295 89
imp 1157 23296
imp 23297 89
imp 23298 89
imp 16150 23299
imp 23300 89
imp 23301 89
all 23302
imp 23303 89
imp 23304 89
all 23305
imp 23306 89
imp 23307 89
all 23308
imp 23309 89
imp 23310 89
all 23311
imp 23312 89
imp 16149 23313
imp 23314 89
imp 23293 23315
imp 23316 89
imp 1106 23317
imp 1009 23318
imp 1292 23319
imp 1080 23320
imp 14951 23321
all 23322
all 23323
all 23324
all 23325
spec 18516 0 18517
spec 23326 51 23327
spec 23292 5 23328
spec 23262 1 23329
spec 23231 51 23330
spec 23202 1 23331
spec 3 5 3649
mp 23172 23332 23333
mp 843 23334 3649
mp 301 23335 3649
mp 843 23336 3649
* 233 51
= 23338 1
= 23338 52
refl 23169
law 23341
subst 23340 55 1 21335 23342
subst 23339 52 1 11112 23343
mp 23170 23337 23344
mp 16048 3649 23345
intro 23346
gen 23347
mp 887 16420 23348
intro 23349
dne 23350
gen 23351
mp 1323 23168 23352
intro 23353
spec 181 583 3649
imp 2485 6974
imp 9679 23356
= 7073 17
imp 23358 89
all 23359
imp 23360 89
imp 108 7077
imp 23361 23362
all 23363
spec 125 844 3649
spec 23364 435 23365
spec 23357 583 23366
mp 1111 23367 3649
mp 1118 23368 21953
mp 18445 23355 23369
intro 23370
dne 23371
intro 23372
mp 1113 3649 23373
= 3386 794
imp 11846 15483
imp 23376 89
imp 23377 89
imp 2178 23378
imp 23379 89
imp 23380 89
imp 3106 23381
imp 23382 89
imp 23383 89
imp 23375 23384
imp 23385 89
imp 23386 89
all 23387
imp 23388 89
imp 23389 89
all 23390
imp 23391 89
imp 23392 89
all 23393
imp 23394 89
spec 1218 112 3649
= 3392 761
= 1107 1488
imp 23398 89
all 23399
imp 23400 89
+ 1493 590
= 17 23402
imp 23403 89
all 23404
imp 23405 89
imp 23406 89
imp 23401 23407
imp 23408 89
imp 23409 89
imp 1485 23410
imp 23411 89
imp 23412 89
imp 247 23413
imp 23414 89
imp 23415 89
all 23416
imp 23417 89
imp 23418 89
all 23419
imp 23420 89
imp 19836 89
imp 12328 23422
imp 23423 89
imp 23424 89
imp 1548 23425
imp 23426 89
imp 23427 89
imp 23421 23428
imp 23429 89
imp 23430 89
imp 23397 23431
imp 23432 89
imp 23433 89
all 23434
imp 23435 89
imp 23436 89
all 23437
imp 23438 89
spec 23393 17 3649
= 5879 590
= 3072 1523
imp 23442 89
all 23443
imp 23444 89
+ 1528 583
= 17 23446
imp 23447 89
all 23448
imp 23449 89
imp 23450 89
imp 23445 23451
imp 23452 89
imp 23453 89
imp 1520 23454
imp 23455 89
imp 23456 89
imp 247 23457
imp 23458 89
imp 23459 89
all 23460
imp 23461 89
imp 23462 89
all 23463
imp 23464 89
imp 19829 89
imp 12413 23466
imp 23467 89
imp 23468 89
imp 1080 23469
imp 23470 89
imp 23471 89
imp 23465 23472
imp 23473 89
imp 23474 89
imp 23441 23475
imp 23476 89
imp 23477 89
all 23478
imp 23479 89
spec 23437 5 3649
spec 23478 1 3649
mp 1044 3649 3649
mp 1080 3649 3649
mp 1106 22257 3649
intro 23485
mp 1627 15618 23486
intro 23487
mp 1744 23484 23488
intro 23489
mp 1747 23483 23490
intro 23491
mp 1750 23482 23492
intro 23493
mp 23480 23481 23494
intro 23495
mp 23439 23440 23496
intro 23497
mp 23395 23396 23498
intro 23499
intro 23500
mp 1221 23374 23501
intro 23502
intro 23503
intro 23504
intro 23505
intro 23506
intro 23507
gen 23508
gen 23509
gen 23510
gen 23511
gen 23512
gen 23513
gen 23514
mp 1236 23354 23515
intro 23516
intro 16778
mp 901 3649 23518
spec 181 5 3649
imp 108 22766
imp 1741 23521
spec 22771 1 22772
spec 23522 5 23523
mp 186 23524 3649
mp 204 23525 3649
mp 18294 23520 23526
intro 23527
dne 23528
intro 23529
mp 1036 23519 23530
intro 23531
intro 23532
gen 23533
gen 23534
mp 1042 23517 23535
intro 23536
imp 358 350
spec 206 5 3649
spec 23538 1 23539
mp 200 23540 3649
imp 9978 89
spec 9977 1 3649
intro 3649
mp 890 3649 23544
mp 117 3649 3649
intro 23546
dne 23547
intro 23548
mp 891 23545 23549
intro 23550
mp 894 23543 23551
intro 23552
mp 23542 3649 23553
intro 23554
gen 23555
mp 203 23541 23556
intro 23557
dne 23558
mp 897 3649 23559
intro 23560
= 7953 5
imp 204 23562
imp 108 900
imp 23564 89
imp 23563 23565
imp 23566 89
spec 895 0 3649
= 7955 1
spec 214 1 3649
spec 213 5 23570
mp 204 23571 3649
mp 108 23572 3649
subst 23569 1 5 23573 7959
intro 23574
mp 23563 3649 23575
mp 23564 23576 23518
intro 23577
mp 23567 23568 23578
intro 23579
mp 897 3649 23580
intro 23581
mp 200 23561 23582
intro 23583
dne 23584
gen 23585
gen 23586
mp 899 23537 23587
intro 23588
imp 1378 89
all 23590
imp 23591 89
imp 888 23592
all 23593
imp 1351 89
all 23595
imp 23596 89
ind 888
spec 23595 51 3649
mp 301 23599 3649
intro 23600
mp 23597 23598 23601
imp 18876 89
all 23603
imp 23604 89
spec 23603 58 3649
s 12332
+ 23607 1
= 23608 18851
imp 23609 89
all 23610
imp 23611 89
+ 18856 12332
= 17 23613
imp 23614 89
all 23615
imp 23616 89
imp 23617 89
imp 23612 23618
imp 23619 89
imp 23620 89
imp 18849 23621
imp 23622 89
imp 23623 89
imp 247 23624
imp 23625 89
imp 23626 89
all 23627
imp 23628 89
imp 23629 89
all 23630
imp 23631 89
imp 1412 23632
spec 884 5 3649
spec 23633 1 23634
mp 843 23635 3649
mp 882 23606 23636
intro 23637
mp 23605 3649 23638
intro 23639
gen 23640
mp 887 3649 23641
intro 23642
dne 23643
intro 23644
gen 23645
mp 23594 23602 23646
mp 889 23589 23647
intro 23648
* 634 127
s 23650
+ 23651 1
= 23652 18851
imp 23653 89
all 23654
imp 23655 89
+ 18856 23650
= 17 23657
imp 23658 89
all 23659
imp 23660 89
imp 23661 89
imp 23656 23662
imp 23663 89
imp 23664 89
imp 18849 23665
imp 23666 89
imp 23667 89
imp 247 23668
imp 23669 89
imp 23670 89
all 23671
imp 23672 89
imp 23673 89
all 23674
imp 23675 89
* 844 435
s 23677
+ 23678 1
= 23679 22409
imp 23680 89
all 23681
imp 23682 89
+ 22414 23677
= 17 23684
imp 23685 89
all 23686
imp 23687 89
imp 23688 89
imp 23683 23689
imp 23690 89
imp 23691 89
imp 22407 23692
imp 23693 89
imp 23694 89
imp 247 23695
imp 23696 89
imp 23697 89
all 23698
imp 23699 89
imp 23700 89
all 23701
imp 23702 89
= 7 452
imp 23704 89
all 23705
imp 23706 89
* 1 452
+ 23708 5
= 583 23709
imp 23710 89
all 23711
imp 23712 89
imp 23713 89
imp 23707 23714
imp 23715 89
imp 23716 266
imp 22404 23717
all 23718
all 23719
imp 23720 89
imp 23691 23721
imp 23722 89
imp 23723 89
all 23724
imp 23725 89
imp 23726 89
all 23727
imp 599 266
imp 3170 23729
all 23730
all 23731
imp 23732 89
imp 22487 23733
imp 23734 89
imp 23735 89
all 23736
imp 23737 89
imp 23738 89
all 23739
imp 23740 89
* 369 17
= 794 763
imp 23743 89
all 23744
imp 23745 89
imp 23746 89
imp 760 23747
imp 23748 89
imp 23749 266
imp 754 23750
all 23751
all 23752
imp 23753 89
imp 750 23754
imp 23755 89
imp 23756 89
all 23757
imp 23758 89
imp 23759 89
all 23760
imp 23761 89
all 23762
all 23763
spec 786 5 3649
spec 23764 1 23765
spec 784 369 23766
spec 23741 23742 23767
* 948 583
s 23769
+ 23770 1
= 23771 3176
imp 23772 89
all 23773
imp 23774 89
+ 3181 23769
= 17 23776
imp 23777 89
all 23778
imp 23779 89
imp 23780 89
imp 23775 23781
imp 23782 89
imp 23783 89
imp 3173 23784
imp 23785 89
imp 23786 89
imp 247 23787
imp 23788 89
imp 23789 89
all 23790
imp 23791 89
imp 23792 89
all 23793
imp 23794 89
* 913 590
s 23796
+ 23797 1
= 23798 8647
imp 23799 89
all 23800
imp 23801 89
+ 8652 23796
= 17 23803
imp 23804 89
all 23805
imp 23806 89
imp 23807 89
imp 23802 23808
imp 23809 89
imp 23810 89
imp 8644 23811
imp 23812 89
imp 23813 89
imp 247 23814
imp 23815 89
imp 23816 89
all 23817
imp 23818 89
imp 23819 89
all 23820
imp 23821 89
= 112 240
imp 23823 89
all 23824
imp 23825 89
imp 23826 89
imp 238 23827
imp 23828 89
= 435 278
imp 23830 89
all 23831
imp 23832 89
imp 23833 89
imp 276 23834
imp 23835 89
imp 22605 23836
imp 3170 23837
all 23838
all 23839
= 112 23776
imp 23841 89
all 23842
imp 23843 89
imp 23844 89
imp 23775 23845
imp 23846 89
imp 23847 89
imp 23840 23848
imp 23849 89
imp 23850 89
imp 23829 23851
imp 23852 89
imp 23853 89
all 23854
imp 23855 89
spec 23820 5 3649
spec 23854 1 3649
= 232 23055
imp 23859 89
all 23860
imp 23861 89
+ 23060 51
= 127 23863
imp 23864 89
all 23865
imp 23866 89
imp 23867 89
imp 23862 23868
imp 23869 89
= 302 844
imp 23871 89
all 23872
imp 23873 89
= 302 948
imp 23875 89
all 23876
imp 23877 89
* 51 127
s 23879
= 7 23880
imp 23881 89
all 23882
imp 23883 89
* 1 23880
+ 23885 5
= 435 23886
imp 23887 89
all 23888
imp 23889 89
imp 23890 89
imp 23884 23891
imp 23892 89
imp 23893 23052
imp 23878 23894
spec 23719 0 3649
spec 23895 51 23896
spec 306 435 3649
mp 23874 23897 23898
mp 23870 23899 3649
mp 247 3649 23900
= 5 590
imp 23902 89
* 270 435
s 23904
= 269 23905
imp 23906 89
all 23907
imp 23908 89
* 1 23905
+ 23910 267
= 583 23911
imp 23912 89
all 23913
imp 23914 89
imp 23915 89
imp 23909 23916
imp 23917 89
= 17420 913
imp 23919 89
all 23920
imp 23921 89
= 16624 1053
imp 23923 89
all 23924
imp 23925 89
* 16623 583
s 23927
= 7 23928
imp 23929 89
all 23930
imp 23931 89
* 1 23928
+ 23933 5
= 590 23934
imp 23935 89
all 23936
imp 23937 89
imp 23938 89
imp 23932 23939
imp 23940 89
* 16623 127
s 23942
= 7 23943
imp 23944 89
all 23945
imp 23946 89
* 1 23943
+ 23948 5
= 435 23949
imp 23950 89
all 23951
imp 23952 89
imp 23953 89
imp 23947 23954
imp 23955 89
imp 23941 23956
imp 23926 23957
imp 770 23716
imp 8641 23959
all 23960
spec 23961 6 3649
spec 23958 58 23962
= 16624 6
imp 23964 89
all 23965
imp 23966 89
imp 22766 23967
spec 175 6 3649
spec 23968 590 23969
mp 979 23970 3649
mp 23922 23963 23971
= 736 794
imp 23973 89
all 23974
imp 23975 89
* 369 583
s 23977
= 7 23978
imp 23979 89
all 23980
imp 23981 89
* 1 23978
+ 23983 5
= 590 23984
imp 23985 89
all 23986
imp 23987 89
imp 23988 89
imp 23982 23989
imp 23990 89
= 22721 23928
imp 23992 89
all 23993
imp 23994 89
+ 23933 2779
= 590 23996
imp 23997 89
all 23998
imp 23999 89
imp 24000 89
imp 23995 24001
imp 24002 89
imp 23991 24003
imp 23976 24004
* 270 590
s 24006
= 269 24007
imp 24008 89
all 24009
imp 24010 89
* 1 24007
+ 24012 267
= 761 24013
imp 24014 89
all 24015
imp 24016 89
imp 24017 89
imp 24011 24018
imp 24019 89
imp 770 24020
imp 908 24021
all 24022
spec 24023 5 3649
spec 24005 1 24024
mp 979 24025 3649
all 23961
imp 1927 804
all 24028
all 24029
= 736 1053
imp 24031 89
all 24032
imp 24033 89
imp 695 23991
imp 24034 24035
imp 24030 24036
* 168 794
s 24038
= 7 24039
imp 24040 89
all 24041
imp 24042 89
* 1 24039
+ 24044 5
= 904 24045
imp 24046 89
all 24047
imp 24048 89
imp 24049 89
imp 24043 24050
imp 24051 89
imp 24052 770
imp 1593 24053
all 24054
all 24055
imp 23716 770
imp 8641 24057
imp 24056 24058
all 24059
* 168 904
s 24061
= 7 24062
imp 24063 89
all 24064
imp 24065 89
* 1 24062
+ 24067 5
= 1045 24068
imp 24069 89
all 24070
imp 24071 89
imp 24072 89
imp 24066 24073
imp 24074 89
imp 24075 803
imp 582 24076
all 24077
all 24078
imp 599 803
imp 811 24080
imp 24079 24081
all 24082
all 24083
* 168 1045
s 24085
= 7 24086
imp 24087 89
all 24088
imp 24089 89
* 1 24086
+ 24091 5
= 1166 24092
imp 24093 89
all 24094
imp 24095 89
imp 24096 89
imp 24090 24097
imp 24098 89
= 904 592
imp 24100 89
all 24101
imp 24102 89
imp 24103 89
imp 589 24104
imp 24105 89
imp 24099 24106
imp 582 24107
all 24108
all 24109
= 761 714
imp 24111 89
all 24112
imp 24113 89
imp 24114 89
imp 712 24115
imp 24116 89
imp 24117 24052
imp 811 24118
imp 24110 24119
all 24120
all 24121
all 24122
* 168 1166
s 24124
= 7 24125
imp 24126 89
all 24127
imp 24128 89
* 1 24125
+ 24130 5
= 1129 24131
imp 24132 89
all 24133
imp 24134 89
imp 24135 89
imp 24129 24136
imp 24137 89
imp 24138 599
imp 582 24139
all 24140
all 24141
imp 818 24075
imp 811 24143
imp 24142 24144
all 24145
all 24146
all 24147
all 24148
= 1158 796
imp 24150 89
all 24151
imp 24152 89
imp 24153 89
imp 793 24154
imp 24155 89
imp 24156 599
imp 582 24157
all 24158
all 24159
= 1166 592
imp 24161 89
all 24162
imp 24163 89
imp 24164 89
imp 589 24165
imp 24166 89
imp 818 24167
imp 811 24168
imp 24160 24169
all 24170
all 24171
all 24172
all 24173
all 24174
spec 827 435 3649
spec 24175 127 24176
spec 24149 112 24177
spec 24123 17 24178
spec 24084 948 24179
spec 24060 5 24180
spec 24037 1 24181
mp 24027 24182 3649
mp 22404 24183 3649
mp 266 24184 3649
mp 23716 24026 24185
mp 23918 23972 24186
intro 24187
= 25 761
imp 24189 89
all 24190
imp 24191 89
imp 9167 89
imp 24193 22766
imp 121 24194
spec 210 5 3649
spec 24195 590 24196
= 736 6
imp 24198 89
all 24199
imp 24200 89
imp 24201 121
spec 338 5 3649
spec 24202 590 24203
mp 22404 24204 3649
mp 24192 24197 24205
mp 23903 24206 3649
mp 979 24188 24207
mp 285 3649 24208
intro 24209
s 7909
+ 24211 1
s 6
* 24213 127
s 24214
= 24212 24215
imp 24216 89
all 24217
imp 24218 89
* 1 24215
+ 24220 7909
= 435 24221
imp 24222 89
all 24223
imp 24224 89
imp 24225 89
imp 24219 24226
imp 24227 89
subst 3733 5 590 3649 3945
+ 1055 1
* 1931 127
s 24231
= 24230 24232
imp 24233 89
all 24234
imp 24235 89
* 1 24232
+ 24237 1054
= 435 24238
imp 24239 89
all 24240
imp 24241 89
imp 24242 89
imp 24236 24243
imp 24244 89
= 7 19033
imp 24246 89
all 24247
imp 24248 89
* 1 19033
+ 24250 5
= 127 24251
imp 24252 89
all 24253
imp 24254 89
imp 24255 89
imp 24249 24256
imp 24257 89
= 1107 19033
imp 24259 89
all 24260
imp 24261 89
+ 24250 590
= 127 24263
imp 24264 89
all 24265
imp 24266 89
imp 24267 89
imp 24262 24268
imp 24269 89
= 6970 19059
imp 24271 89
all 24272
imp 24273 89
* 1 19059
+ 24275 761
= 435 24276
imp 24277 89
all 24278
imp 24279 89
imp 24280 89
imp 24274 24281
imp 24282 89
= 7 19059
imp 24284 89
all 24285
imp 24286 89
+ 24275 5
= 435 24288
imp 24289 89
all 24290
imp 24291 89
imp 24292 89
imp 24287 24293
imp 24294 89
imp 24295 22036
imp 24283 24296
= 169 12835
imp 24298 89
all 24299
imp 24300 89
* 1 12835
+ 24302 17
= 583 24303
imp 24304 89
all 24305
imp 24306 89
imp 24307 89
imp 24301 24308
imp 24309 89
= 7 12835
imp 24311 89
all 24312
imp 24313 89
+ 24302 5
= 583 24315
imp 24316 89
all 24317
imp 24318 89
imp 24319 89
imp 24314 24320
imp 24321 89
imp 24322 104
imp 24310 24323
all 24324
= 169 23978
imp 24326 89
all 24327
imp 24328 89
+ 23983 17
= 590 24330
imp 24331 89
all 24332
imp 24333 89
imp 24334 89
imp 24329 24335
imp 24336 89
imp 23991 104
imp 24337 24338
all 24339
all 24340
= 761 533
imp 24342 89
all 24343
imp 24344 89
imp 24345 89
imp 531 24346
imp 24347 89
= 761 688
imp 24349 89
all 24350
imp 24351 89
imp 24352 89
imp 687 24353
imp 24354 89
imp 24355 104
imp 24348 24356
all 24357
all 24358
all 24359
spec 701 112 3649
spec 24360 17 24361
spec 24341 590 24362
spec 24325 583 24363
spec 24297 1 24364
= 1107 11303
imp 24366 89
all 24367
imp 24368 89
* 1 11303
+ 24370 590
= 583 24371
imp 24372 89
all 24373
imp 24374 89
imp 24375 89
imp 24369 24376
imp 24377 89
= 6970 913
imp 24379 89
all 24380
imp 24381 89
= 7073 1053
imp 24383 89
all 24384
imp 24385 89
= 7 11412
imp 24387 89
all 24388
imp 24389 89
* 1 11412
+ 24391 5
= 590 24392
imp 24393 89
all 24394
imp 24395 89
imp 24396 89
imp 24390 24397
imp 24398 89
imp 24399 24295
imp 24386 24400
spec 23961 590 3649
spec 24401 583 24402
spec 92 948 3649
mp 24382 24403 24404
mp 24378 24405 3649
mp 24270 24365 24406
= 169 496
imp 24408 89
all 24409
imp 24410 89
* 1 496
+ 24412 17
= 435 24413
imp 24414 89
all 24415
imp 24416 89
imp 24417 89
imp 24411 24418
imp 24419 89
subst 24420 5 590 3649 3649
mp 24258 24407 24421
subst 24245 583 1 24422 3649
subst 24228 590 5 24229 24423
mp 285 3649 24424
intro 24425
mp 23903 24210 24426
intro 24427
dne 24428
intro 24429
intro 24430
gen 24431
gen 24432
mp 22407 3649 24433
mp 23691 24434 3649
intro 24435
mp 23694 23901 24436
intro 24437
mp 23697 23858 24438
intro 24439
mp 23856 23857 24440
intro 24441
intro 24442
mp 23720 3649 3649
intro 24444
intro 24445
mp 23722 3649 24446
intro 24447
dne 24448
mp 23720 24443 24449
intro 24450
mp 23691 3649 3649
intro 24452
intro 24453
mp 23722 3649 24454
intro 24455
dne 24456
mp 23691 24451 24457
intro 24458
mp 23723 24459 3649
mp 23822 3649 24460
intro 24461
gen 24462
mp 23725 3649 24463
intro 24464
dne 24465
mp 23795 3649 24466
intro 24467
gen 24468
mp 23728 23768 24469
intro 24470
dne 24471
intro 24472
mp 750 3649 3649
intro 24474
intro 24475
mp 833 3649 24476
intro 24477
dne 24478
mp 750 24473 24479
intro 24480
mp 831 3649 3649
intro 24482
intro 24483
mp 833 3649 24484
intro 24485
dne 24486
mp 831 24481 24487
intro 24488
mp 834 3649 3649
intro 24490
intro 24491
mp 836 3649 24492
intro 24493
dne 24494
mp 834 24489 24495
intro 24496
mp 836 3649 23004
intro 24498
dne 24499
mp 247 24497 24500
intro 24501
mp 837 24502 3649
mp 23703 3649 24503
intro 24504
gen 24505
mp 839 3649 24506
intro 24507
dne 24508
mp 23676 3649 24509
intro 24510
gen 24511
mp 842 3649 24512
intro 24513
dne 24514
intro 24515
gen 24516
gen 24517
mp 885 23649 24518
intro 24519
* 369 590
s 24521
= 7 24522
imp 24523 89
all 24524
imp 24525 89
* 1 24522
+ 24527 5
= 761 24528
imp 24529 89
all 24530
imp 24531 89
imp 24532 89
imp 24526 24533
imp 24534 89
imp 24535 89
all 24536
imp 803 89
all 24538
imp 24539 89
= 904 259
imp 24541 89
all 24542
imp 24543 89
imp 24544 89
imp 257 24545
imp 24546 89
imp 24547 89
all 24548
imp 24549 89
all 24550
spec 406 583 3649
spec 24551 435 24552
spec 24540 5 24553
= 169 24522
imp 24555 89
all 24556
imp 24557 89
+ 24527 17
= 761 24559
imp 24560 89
all 24561
imp 24562 89
imp 24563 89
imp 24558 24564
imp 24565 89
* 632 761
s 24567
= 7 24568
imp 24569 89
all 24570
imp 24571 89
* 1 24568
+ 24573 5
= 794 24574
imp 24575 89
all 24576
imp 24577 89
imp 24578 89
imp 24572 24579
imp 24580 89
* 632 583
s 24582
= 169 24583
imp 24584 89
all 24585
imp 24586 89
* 1 24583
+ 24588 17
= 590 24589
imp 24590 89
all 24591
imp 24592 89
imp 24593 89
imp 24587 24594
imp 24595 89
= 7 24583
imp 24597 89
all 24598
imp 24599 89
+ 24588 5
= 590 24601
imp 24602 89
all 24603
imp 24604 89
imp 24605 89
imp 24600 24606
imp 24607 89
imp 24608 104
imp 24596 24609
* 634 590
s 24611
= 169 24612
imp 24613 89
all 24614
imp 24615 89
* 1 24612
+ 24617 17
= 761 24618
imp 24619 89
all 24620
imp 24621 89
imp 24622 89
imp 24616 24623
imp 24624 89
= 7 24612
imp 24626 89
all 24627
imp 24628 89
+ 24617 5
= 761 24630
imp 24631 89
all 24632
imp 24633 89
imp 24634 89
imp 24629 24635
imp 24636 89
imp 24637 104
imp 24625 24638
all 24639
* 369 761
s 24641
= 169 24642
imp 24643 89
all 24644
imp 24645 89
* 1 24642
+ 24647 17
= 794 24648
imp 24649 89
all 24650
imp 24651 89
imp 24652 89
imp 24646 24653
imp 24654 89
= 7 24642
imp 24656 89
all 24657
imp 24658 89
+ 24647 5
= 794 24660
imp 24661 89
all 24662
imp 24663 89
imp 24664 89
imp 24659 24665
imp 24666 89
imp 24667 104
imp 24655 24668
all 24669
all 24670
= 904 533
imp 24672 89
all 24673
imp 24674 89
imp 24675 89
imp 531 24676
imp 24677 89
= 904 688
imp 24679 89
all 24680
imp 24681 89
imp 24682 89
imp 687 24683
imp 24684 89
imp 24685 104
imp 24678 24686
all 24687
all 24688
all 24689
spec 701 435 3649
spec 24690 127 24691
spec 24671 17 24692
spec 24640 1 24693
spec 24610 5 24694
imp 24581 24608
imp 1587 24696
imp 754 24053
all 24698
spec 24699 17 3649
spec 24697 1 24700
mp 1921 24701 3649
mp 24535 24702 3649
mp 22720 24695 24703
mp 22892 24704 3649
subst 24581 1 5 24705 3649
mp 24566 3649 24706
intro 24707
gen 24708
mp 24537 24554 24709
intro 24710
dne 24711
intro 24712
intro 24713
intro 24714
gen 24715
gen 24716
gen 24717
gen 24718
gen 24719
gen 24720
gen 24721
mp 828 24520 24722
intro 24723
imp 434 354
imp 315 24725
all 24726
+ 15154 1
= 24728 5
imp 24729 89
all 24730
imp 24731 89
imp 24732 89
imp 24727 24733
imp 24734 89
imp 24735 89
imp 315 24736
imp 24737 89
imp 24738 89
all 24739
= 15157 5
imp 24741 89
all 24742
imp 24743 89
imp 24744 89
imp 357 24745
imp 24746 89
imp 24747 89
imp 315 24748
imp 24749 89
imp 24750 89
all 24751
imp 24752 89
spec 367 113 3649
spec 24753 5 24754
imp 803 266
imp 1382 24756
all 24757
all 24758
imp 24759 89
imp 1435 24760
imp 24761 89
imp 24762 89
all 24763
imp 24764 89
imp 24765 89
all 24766
imp 24767 89
imp 770 721
imp 754 24769
all 24770
all 24771
imp 24772 89
all 24773
imp 9935 354
imp 315 24775
all 24776
imp 803 721
imp 1382 24778
all 24779
all 24780
imp 24781 89
all 24782
imp 24783 89
imp 2582 24784
imp 24777 24785
imp 315 24786
imp 24052 721
imp 582 24788
all 24789
all 24790
imp 24791 89
all 24792
imp 24793 89
imp 2485 24794
imp 357 24795
imp 315 24796
all 24797
= 1045 592
imp 24799 89
all 24800
imp 24801 89
imp 24802 89
imp 589 24803
imp 24804 89
imp 24805 721
imp 582 24806
all 24807
all 24808
imp 24809 89
all 24810
imp 24811 89
imp 5379 24812
imp 357 24813
imp 315 24814
all 24815
all 24816
spec 734 127 3649
spec 24817 112 24818
spec 24798 17 24819
spec 24787 1 24820
mp 315 24821 3649
mp 24727 24822 3649
= 2148 15154
imp 24824 89
all 24825
imp 24826 89
= 1114 1781
imp 24828 89
all 24829
imp 24830 89
imp 24744 2582
imp 24831 24832
= 2481 17
imp 24834 89
all 24835
imp 24836 89
imp 108 2485
imp 24837 24838
all 24839
spec 125 127 3649
spec 24840 11252 24841
spec 24833 1 24842
= 11252 11252
spec 24825 5 3649
refl 11252
law 24846
mp 24844 24845 24847
intro 24848
mp 24827 24843 24849
mp 24732 24850 3649
mp 2152 24823 24851
imp 24052 266
imp 979 24853
all 24854
all 24855
imp 24856 89
imp 16464 24857
imp 24858 89
imp 24859 89
all 24860
imp 24861 89
imp 24862 89
all 24863
imp 24864 89
= 633 23607
imp 24866 89
all 24867
imp 24868 89
* 1 23607
+ 24870 127
= 5 24871
imp 24872 89
all 24873
imp 24874 89
imp 24875 89
imp 24869 24876
imp 24877 89
= 127 23709
imp 24879 89
all 24880
imp 24881 89
imp 24882 89
imp 23707 24883
imp 24884 89
= 112 23709
imp 24886 89
all 24887
imp 24888 89
imp 24889 89
imp 23707 24890
imp 24891 89
imp 24885 24892
imp 1382 24893
all 24894
all 24895
imp 24896 89
imp 24878 24897
imp 24898 89
imp 24899 89
all 24900
imp 9935 487
imp 315 24902
all 24903
= 8 583
imp 24905 89
all 24906
imp 24907 89
imp 24908 568
imp 315 24909
all 24910
s 12335
= 169 24912
imp 24913 89
all 24914
imp 24915 89
* 1 24912
+ 24917 17
= 5 24918
imp 24919 89
all 24920
imp 24921 89
imp 24922 89
imp 24916 24923
imp 24924 89
= 435 592
imp 24926 89
all 24927
imp 24928 89
imp 24929 89
imp 589 24930
imp 24931 89
imp 24932 606
imp 979 24933
all 24934
all 24935
imp 24936 89
imp 24925 24937
imp 24938 89
imp 24939 89
all 24940
imp 24941 89
imp 350 24942
imp 24911 24943
imp 564 24944
imp 350 439
imp 315 24946
all 24947
= 5 22885
imp 24949 89
all 24950
imp 24951 89
imp 24952 89
imp 22884 24953
imp 24954 89
= 583 763
imp 24956 89
all 24957
imp 24958 89
imp 24959 89
imp 760 24960
imp 24961 89
= 112 763
imp 24963 89
all 24964
imp 24965 89
imp 24966 89
imp 760 24967
imp 24968 89
imp 24962 24969
imp 582 24970
all 24971
all 24972
imp 24973 89
imp 24955 24974
imp 24975 89
imp 24976 89
all 24977
imp 24978 89
imp 434 24979
imp 24948 24980
imp 430 24981
all 24982
spec 622 1 3649
spec 621 5 24984
spec 24983 112 24985
spec 24945 17 24986
mp 311 24987 3649
mp 24904 24988 3649
= 15157 17
imp 24990 89
all 24991
imp 24992 89
= 113 1781
imp 24994 89
all 24995
imp 24996 89
= 128 7827
imp 24998 89
all 24999
imp 25000 89
+ 7827 1
= 25002 5
imp 25003 89
all 25004
imp 25005 89
imp 25006 706
imp 25001 25007
imp 108 2152
imp 9987 25009
all 25010
spec 125 17 3649
spec 25011 15154 25012
spec 25008 5 25013
+ 17 435
= 25015 15154
spec 24995 435 3649
spec 9591 435 9592
mp 25016 25017 25018
intro 25019
mp 24997 25014 25020
mp 24993 25021 3649
mp 117 24989 25022
= 3072 950
imp 25024 89
all 25025
imp 25026 89
+ 955 583
= 17 25028
imp 25029 89
all 25030
imp 25031 89
imp 25032 89
imp 25027 25033
imp 25034 89
imp 24075 266
imp 944 25036
all 25037
all 25038
imp 25039 89
imp 25035 25040
imp 25041 89
imp 25042 89
all 25043
imp 25044 89
imp 25045 89
all 25046
imp 25047 89
spec 25046 1 3649
imp 803 24892
imp 1382 25050
all 25051
all 25052
imp 25053 89
imp 24878 25054
imp 25055 89
spec 24860 17 3649
mp 24878 3649 3649
= 435 23984
imp 25059 89
all 25060
imp 25061 89
imp 25062 89
imp 23982 25063
imp 25064 89
= 127 23984
imp 25066 89
all 25067
imp 25068 89
imp 25069 89
imp 23982 25070
imp 25071 89
imp 25065 25072
imp 9086 25073
= 435 763
imp 25075 89
all 25076
imp 25077 89
imp 25078 89
imp 760 25079
imp 25080 89
imp 24962 25081
imp 944 25082
all 25083
spec 25084 5 3649
spec 25074 1 25085
mp 1382 25086 3649
* 369 794
s 25088
= 7 25089
imp 25090 89
all 25091
imp 25092 89
* 1 25089
+ 25094 5
= 904 25095
imp 25096 89
all 25097
imp 25098 89
imp 25099 89
imp 25093 25100
imp 25101 89
imp 25102 25065
imp 9086 25103
imp 24075 24962
imp 944 25105
all 25106
spec 25107 5 3649
spec 25104 1 25108
mp 1382 25109 3649
mp 803 25110 3649
mp 24885 25087 25111
intro 25112
intro 25113
gen 25114
gen 25115
mp 25053 25058 25116
intro 25117
mp 25056 25057 25118
intro 25119
mp 24862 25049 25120
intro 25121
intro 25122
mp 24896 3649 3649
intro 25124
intro 25125
mp 24898 3649 25126
intro 25127
dne 25128
mp 24896 25123 25129
intro 25130
intro 25058
intro 25132
mp 24898 3649 25133
intro 25134
dne 25135
mp 24878 25131 25136
intro 25137
mp 24899 25138 3649
mp 25048 3649 25139
intro 25140
gen 25141
mp 24901 25023 25142
intro 25143
dne 25144
mp 24865 3649 25145
intro 25146
gen 25147
mp 24774 24852 25148
intro 25149
dne 25150
intro 25151
mp 24732 3649 3649
intro 25153
intro 25154
mp 24734 3649 25155
intro 25156
dne 25157
mp 24732 25152 25158
intro 25159
mp 24727 3649 3649
intro 25161
intro 25162
mp 24734 3649 25163
intro 25164
dne 25165
mp 24727 25160 25166
intro 25167
mp 24735 3649 3649
intro 25169
intro 25170
mp 24737 3649 25171
intro 25172
dne 25173
mp 24735 25168 25174
intro 25175
mp 315 3649 3649
intro 25177
intro 25178
mp 24737 3649 25179
intro 25180
dne 25181
mp 315 25176 25182
intro 25183
mp 24738 25184 3649
mp 24768 3649 25185
intro 25186
gen 25187
mp 24740 24755 25188
intro 25189
dne 25190
gen 25191
gen 25192
gen 25193
gen 25194
mp 787 24724 25195
intro 25196
imp 770 24892
imp 15845 25198
all 25199
all 25200
imp 25201 89
all 25202
imp 25203 89
imp 350 25204
all 25205
spec 25205 5 3649
spec 92 5 3649
mp 18299 25207 25208
intro 25209
= 169 632
imp 25211 89
all 25212
imp 25213 89
imp 25214 25198
all 25215
all 25216
imp 25217 89
all 25218
imp 25219 89
imp 494 25220
imp 25205 25221
all 25222
imp 251 722
all 25224
all 25225
imp 25226 89
all 25227
imp 25228 89
imp 16026 25229
ind 25205
= 0 259
imp 25232 89
all 25233
imp 25234 89
imp 25235 89
imp 257 25236
imp 25237 89
imp 23716 25238
imp 251 25239
all 25240
all 25241
spec 25227 0 3649
imp 97 22766
imp 14945 25244
spec 22771 0 22772
spec 25245 5 25246
mp 251 25247 3649
spec 97 5 3649
mp 16026 25248 25249
mp 18294 23520 25250
intro 25251
dne 25252
intro 25253
intro 25254
gen 25255
gen 25256
mp 25242 25243 25257
intro 25258
intro 25259
mp 25230 25231 25260
mp 350 3649 3649
= 169 634
imp 25263 89
all 25264
imp 25265 89
imp 803 606
imp 25266 25267
all 25268
all 25269
imp 25270 89
all 25271
imp 25272 89
imp 23991 89
all 25274
imp 770 89
all 25276
imp 25277 89
= 794 259
imp 25279 89
all 25280
imp 25281 89
imp 25282 89
imp 257 25283
imp 25284 89
imp 25285 89
all 25286
imp 25287 89
all 25288
spec 406 435 3649
spec 25289 127 25290
spec 25278 5 25291
imp 24052 24969
imp 848 25293
all 25294
all 25295
imp 25296 89
all 25297
imp 25298 89
* 632 435
s 25300
= 169 25301
imp 25302 89
all 25303
imp 25304 89
* 1 25301
+ 25306 17
= 5 25307
imp 25308 89
all 25309
imp 25310 89
imp 25311 89
imp 25305 25312
imp 25313 89
imp 25081 24969
imp 754 25315
all 25316
all 25317
imp 25318 89
imp 25314 25319
imp 25320 89
imp 25321 89
all 25322
= 302 435
imp 25324 89
all 25325
imp 25326 89
= 59 583
imp 25328 89
all 25329
imp 25330 89
imp 9935 25331
imp 315 25332
all 25333
* 634 583
s 25335
= 169 25336
imp 25337 89
all 25338
imp 25339 89
* 1 25336
+ 25341 17
= 5 25342
imp 25343 89
all 25344
imp 25345 89
imp 25346 89
imp 25340 25347
imp 25348 89
= 583 796
imp 25350 89
all 25351
imp 25352 89
imp 25353 89
imp 793 25354
imp 25355 89
= 112 796
imp 25357 89
all 25358
imp 25359 89
imp 25360 89
imp 793 25361
imp 25362 89
imp 25356 25363
imp 1382 25364
all 25365
all 25366
imp 25367 89
imp 25349 25368
imp 25369 89
imp 25370 89
all 25371
imp 25372 89
imp 9935 25373
imp 25334 25374
imp 25327 25375
= 302 583
imp 25377 89
all 25378
imp 25379 89
= 59 590
imp 25381 89
all 25382
imp 25383 89
imp 350 25384
imp 315 25385
all 25386
= 5 24559
imp 25388 89
all 25389
imp 25390 89
imp 25391 89
imp 24558 25392
imp 25393 89
= 590 24045
imp 25395 89
all 25396
imp 25397 89
imp 25398 89
imp 24043 25399
imp 25400 89
= 112 24045
imp 25402 89
all 25403
imp 25404 89
imp 25405 89
imp 24043 25406
imp 25407 89
imp 25401 25408
imp 582 25409
all 25410
all 25411
imp 25412 89
imp 25394 25413
imp 25414 89
imp 25415 89
all 25416
imp 25417 89
imp 24908 25418
imp 25387 25419
imp 25380 25420
all 25421
= 761 592
imp 25423 89
all 25424
imp 25425 89
imp 25426 89
imp 589 25427
imp 25428 89
imp 25429 606
imp 582 25430
all 25431
all 25432
imp 25433 89
imp 578 25434
imp 25435 89
imp 25436 89
all 25437
imp 25438 89
imp 350 25439
imp 571 25440
imp 564 25441
all 25442
all 25443
spec 622 5 3649
spec 25444 112 25445
spec 25422 17 25446
spec 25376 1 25447
mp 430 25448 3649
= 8 590
imp 25450 89
all 25451
imp 25452 89
imp 25453 25331
imp 315 25454
spec 25455 1 3649
mp 315 25456 3649
imp 2152 108
imp 9982 25458
spec 125 1 3649
spec 124 112 25460
spec 25459 435 25461
mp 434 25462 3649
mp 16238 25463 3649
mp 24908 25457 25464
intro 25465
intro 25466
gen 25467
mp 442 25449 25468
imp 5379 108
imp 24192 25470
spec 124 583 25460
spec 25471 112 25472
* 632 590
s 25474
= 7 25475
imp 25476 89
all 25477
imp 25478 89
* 1 25475
+ 25480 5
= 761 25481
imp 25482 89
all 25483
imp 25484 89
imp 25485 89
imp 25479 25486
imp 25487 89
= 8 761
imp 25489 89
all 25490
imp 25491 89
imp 25488 25492
= 8 794
imp 25494 89
all 25495
imp 25496 89
imp 803 25497
all 25498
= 8 904
imp 25500 89
all 25501
imp 25502 89
imp 24547 25503
all 25504
all 25505
spec 627 583 3649
spec 25506 435 25507
spec 25499 17 25508
spec 25493 1 25509
mp 23991 25510 3649
mp 25453 25473 25511
mp 8245 25512 3649
mp 434 25469 25513
imp 24075 25363
imp 18846 25515
all 25516
all 25517
imp 25518 89
all 25519
imp 25520 89
spec 25519 1 3649
= 5 435
imp 25523 89
= 583 24660
imp 25525 89
all 25526
imp 25527 89
imp 25528 89
imp 24659 25529
imp 25530 89
= 127 24660
imp 25532 89
all 25533
imp 25534 89
imp 25535 89
imp 24659 25536
imp 25537 89
imp 25531 25538
imp 9042 25539
= 435 24045
imp 25541 89
all 25542
imp 25543 89
imp 25544 89
imp 24043 25545
imp 25546 89
imp 25401 25547
imp 979 25548
all 25549
spec 25550 5 3649
spec 25540 1 25551
mp 754 25552 3649
* 369 904
s 25554
= 7 25555
imp 25556 89
all 25557
imp 25558 89
* 1 25555
+ 25560 5
= 1045 25561
imp 25562 89
all 25563
imp 25564 89
imp 25565 89
imp 25559 25566
imp 25567 89
imp 25568 25531
imp 9042 25569
imp 24099 25401
imp 979 25571
all 25572
spec 25573 5 3649
spec 25570 1 25574
mp 754 25575 3649
mp 24052 25576 3649
mp 25081 25553 25577
intro 25578
spec 24195 435 24196
spec 24202 435 24203
mp 848 25581 3649
mp 14625 25580 25582
mp 25524 25583 3649
mp 754 25579 25584
mp 24969 3649 25585
intro 25586
* 6 761
s 25588
= 169 25589
imp 25590 89
all 25591
imp 25592 89
* 1 25589
+ 25594 17
= 127 25595
imp 25596 89
all 25597
imp 25598 89
imp 25599 89
imp 25593 25600
imp 25601 89
subst 3733 5 435 3649 3945
* 844 794
s 25604
= 7 25605
imp 25606 89
all 25607
imp 25608 89
* 1 25605
+ 25610 5
= 904 25611
imp 25612 89
all 25613
imp 25614 89
imp 25615 89
imp 25609 25616
imp 25617 89
* 948 761
s 25619
= 7 25620
imp 25621 89
all 25622
imp 25623 89
* 1 25620
+ 25625 5
= 127 25626
imp 25627 89
all 25628
imp 25629 89
imp 25630 89
imp 25624 25631
imp 25632 89
= 633 25605
imp 25634 89
all 25635
imp 25636 89
+ 25610 127
= 904 25638
imp 25639 89
all 25640
imp 25641 89
imp 25642 89
imp 25637 25643
imp 25644 89
* 948 904
s 25646
= 912 25647
imp 25648 89
all 25649
imp 25650 89
* 1 25647
+ 25652 435
= 1045 25653
imp 25654 89
all 25655
imp 25656 89
imp 25657 89
imp 25651 25658
imp 25659 89
= 7 25647
imp 25661 89
all 25662
imp 25663 89
+ 25652 5
= 1045 25665
imp 25666 89
all 25667
imp 25668 89
imp 25669 89
imp 25664 25670
imp 25671 89
imp 25672 14760
imp 25660 25673
* 913 1045
s 25675
= 169 25676
imp 25677 89
all 25678
imp 25679 89
* 1 25676
+ 25681 17
= 1166 25682
imp 25683 89
all 25684
imp 25685 89
imp 25686 89
imp 25680 25687
imp 25688 89
= 7 25676
imp 25690 89
all 25691
imp 25692 89
+ 25681 5
= 1166 25694
imp 25695 89
all 25696
imp 25697 89
imp 25698 89
imp 25693 25699
imp 25700 89
imp 25701 104
imp 25689 25702
all 25703
* 369 1166
s 25705
= 169 25706
imp 25707 89
all 25708
imp 25709 89
* 1 25706
+ 25711 17
= 1129 25712
imp 25713 89
all 25714
imp 25715 89
imp 25716 89
imp 25710 25717
imp 25718 89
= 7 25706
imp 25720 89
all 25721
imp 25722 89
+ 25711 5
= 1129 25724
imp 25725 89
all 25726
imp 25727 89
imp 25728 89
imp 25723 25729
imp 25730 89
imp 25731 104
imp 25719 25732
all 25733
all 25734
= 1158 533
imp 25736 89
all 25737
imp 25738 89
imp 25739 89
imp 531 25740
imp 25741 89
= 1158 688
imp 25743 89
all 25744
imp 25745 89
imp 25746 89
imp 687 25747
imp 25748 89
imp 25749 104
imp 25742 25750
all 25751
all 25752
all 25753
spec 701 794 3649
spec 25754 761 25755
spec 25735 435 25756
spec 25704 112 25757
spec 25674 1 25758
mp 25645 25759 3649
mp 25618 25760 3649
subst 25633 112 1 25761 3649
intro 25762
* 6 904
s 25764
= 169 25765
imp 25766 89
all 25767
imp 25768 89
* 1 25765
+ 25770 17
= 1045 25771
imp 25772 89
all 25773
imp 25774 89
imp 25775 89
imp 25769 25776
imp 25777 89
subst 22076 435 5 25603 22137
subst 25778 5 435 25779 3649
mp 25618 25763 25780
subst 25602 435 5 25603 25781
mp 24969 3649 25782
intro 25783
mp 25524 25587 25784
intro 25785
dne 25786
intro 25787
intro 25788
gen 25789
gen 25790
mp 25296 25522 25791
intro 25792
intro 25793
mp 25318 3649 3649
intro 25795
intro 25796
mp 25320 3649 25797
intro 25798
dne 25799
mp 25318 25794 25800
intro 25801
mp 25314 3649 3649
intro 25803
intro 25804
mp 25320 3649 25805
intro 25806
dne 25807
mp 25314 25802 25808
intro 25809
mp 25321 25810 3649
mp 25521 3649 25811
intro 25812
gen 25813
mp 25323 25514 25814
intro 25815
dne 25816
mp 25299 3649 25817
intro 25818
gen 25819
mp 25275 25292 25820
intro 25821
dne 25822
mp 25273 3649 25823
intro 25824
gen 25825
mp 25203 25262 25826
intro 25827
dne 25828
intro 25829
= 25 168
imp 25831 89
all 25832
imp 25833 89
imp 186 108
imp 25834 25835
spec 124 193 25460
spec 25836 17 25837
spec 102 1 3649
mp 102 25838 25839
mp 494 25840 3649
mp 350 25830 25841
intro 25842
intro 25843
gen 25844
mp 25223 25261 25845
mp 25206 25210 25846
intro 25847
intro 25848
intro 25849
gen 25850
gen 25851
gen 25852
gen 25853
mp 735 25197 25854
intro 25855
+ 541 5
= 25857 435
imp 25858 89
all 25859
imp 25860 89
imp 25861 89
imp 687 25862
imp 25863 89
+ 541 17
= 25865 435
imp 25866 89
all 25867
imp 25868 89
imp 25869 89
imp 531 25870
imp 25871 89
= 736 25301
imp 25873 89
all 25874
imp 25875 89
* 25301 1
+ 25877 112
= 25878 583
imp 25879 89
all 25880
imp 25881 89
imp 25882 89
imp 25876 25883
imp 25884 89
= 7 25301
imp 25886 89
all 25887
imp 25888 89
+ 25877 5
= 25890 583
imp 25891 89
all 25892
imp 25893 89
imp 25894 89
imp 25889 25895
imp 25896 89
imp 25897 9167
imp 25885 25898
* 25336 1
+ 25900 17
= 25901 590
imp 25902 89
all 25903
imp 25904 89
imp 25905 89
imp 25340 25906
imp 25907 89
= 7 25336
imp 25909 89
all 25910
imp 25911 89
+ 25900 5
= 25913 590
imp 25914 89
all 25915
imp 25916 89
imp 25917 89
imp 25912 25918
imp 25919 89
imp 25920 104
imp 25908 25921
all 25922
= 658 761
imp 25924 89
all 25925
imp 25926 89
imp 25927 89
imp 657 25928
imp 25929 89
= 375 761
imp 25931 89
all 25932
imp 25933 89
imp 25934 89
imp 373 25935
imp 25936 89
imp 25937 104
imp 25930 25938
all 25939
all 25940
spec 677 127 3649
spec 25941 252 25942
spec 25923 5 25943
spec 25899 1 25944
+ 25306 5
= 583 25946
imp 25947 89
all 25948
imp 25949 89
imp 25950 89
imp 25889 25951
imp 25952 89
imp 25953 25897
* 585 1
+ 25955 5
= 25956 590
imp 25957 89
all 25958
imp 25959 89
imp 25960 89
imp 589 25961
imp 25962 89
imp 599 25963
all 25964
= 761 259
imp 25966 89
all 25967
imp 25968 89
imp 25969 89
imp 257 25970
imp 25971 89
= 389 761
imp 25973 89
all 25974
imp 25975 89
imp 25976 89
imp 257 25977
imp 25978 89
imp 25972 25979
all 25980
all 25981
spec 682 127 3649
spec 25982 112 25983
spec 25965 17 25984
spec 25954 5 25985
mp 540 25986 3649
mp 25872 25945 25987
spec 25954 1 25985
mp 695 25989 3649
mp 25864 25988 25990
intro 25991
intro 25992
gen 25993
gen 25994
gen 25995
gen 25996
gen 25997
mp 702 25856 25998
intro 25999
mp 257 3649 3649
intro 26001
intro 26002
mp 265 3649 26003
intro 26004
dne 26005
mp 257 3649 26006
mp 263 3649 3649
intro 26008
intro 26009
mp 265 3649 26010
intro 26011
dne 26012
spec 25867 1 3649
* 499 5
+ 26015 17
= 26016 1
subst 3940 127 259 3649 22243
= 26016 42
= 541 532
spec 66 253 3649
spec 26020 1 26021
refl 389
law 26023
subst 26019 388 258 26022 26024
subst 26017 259 127 26018 26025
mp 390 26014 26026
intro 26027
mp 25869 3649 26028
intro 26029
gen 26030
mp 262 26013 26031
intro 26032
dne 26033
mp 393 26007 26034
intro 26035
intro 26036
gen 26037
gen 26038
gen 26039
gen 26040
mp 683 26000 26041
intro 26042
imp 644 89
all 26044
+ 639 17
= 640 26046
= 8600 9590
imp 26048 18547
spec 22229 17 22230
spec 26049 639 26050
+ 10210 127
= 26052 1
+ 19029 112
+ 10210 112
= 26054 26055
imp 350 9167
imp 121 26057
spec 214 5 3649
spec 26058 1 26059
= 736 634
imp 26061 89
all 26062
imp 26063 89
+ 1386 112
= 26065 583
+ 19029 127
= 26067 583
imp 26068 204
imp 26066 26069
imp 17176 26070
+ 983 127
= 26072 590
+ 19956 435
= 26074 590
imp 26075 204
imp 26073 26076
imp 17276 26077
all 26078
= 3072 913
imp 26080 89
all 26081
imp 26082 89
+ 949 435
= 26084 761
+ 19801 17
= 26086 761
imp 26087 204
imp 26085 26088
imp 26083 26089
all 26090
all 26091
+ 914 112
= 26093 794
* 913 1
+ 26095 17
= 26096 794
imp 26097 204
imp 26094 26098
imp 17894 26099
all 26100
all 26101
all 26102
= 640 904
= 643 904
imp 26105 204
imp 26104 26106
imp 638 26107
all 26108
all 26109
all 26110
all 26111
spec 652 435 3649
spec 26112 127 26113
spec 26103 17 26114
spec 26092 112 26115
spec 26079 1 26116
spec 26071 5 26117
mp 26064 26118 3649
mp 644 26119 3649
mp 641 26120 3649
mp 108 26060 26121
= 26052 583
= 26054 583
imp 26124 350
imp 26123 26125
imp 12022 26126
+ 983 435
= 26128 590
+ 19956 127
= 26130 590
imp 26131 204
imp 26129 26132
imp 17721 26133
all 26134
+ 949 583
= 26136 761
imp 26137 26088
imp 17792 26138
all 26139
all 26140
spec 26103 112 26114
spec 26141 17 26142
spec 26135 5 26143
spec 26127 1 26144
mp 638 26145 3649
mp 641 26146 3649
mp 644 26147 3649
mp 204 26122 26148
subst 3733 5 1 26149 3945
subst 3949 1 5 26150 3986
refl 26046
law 26152
subst 26056 5 1 26151 26153
= 1 26065
refl 643
law 26156
subst 26155 643 435 3649 26157
subst 22125 643 26046 26154 26158
subst 26053 435 26046 26159 3649
mp 26047 26051 26160
mp 14759 3649 26161
intro 26162
gen 26163
mp 26045 3649 26164
intro 26165
dne 26166
mp 37 3649 26167
intro 26168
gen 26169
mp 661 3649 26170
intro 26171
dne 26172
intro 26173
mp 669 3649 3649
intro 26175
intro 26176
mp 671 3649 26177
intro 26178
dne 26179
mp 669 26174 26180
intro 26181
mp 373 3649 3649
intro 26183
intro 26184
mp 671 3649 26185
intro 26186
dne 26187
mp 373 26182 26188
intro 26189
mp 672 26190 3649
intro 26191
mp 662 3649 3649
intro 26193
intro 26194
mp 664 3649 26195
intro 26196
dne 26197
mp 662 26192 26198
intro 26199
mp 657 3649 3649
intro 26201
intro 26202
mp 664 3649 26203
intro 26204
dne 26205
mp 657 26200 26206
intro 26207
mp 665 26208 3649
intro 26209
intro 26210
gen 26211
gen 26212
gen 26213
gen 26214
mp 678 26043 26215
intro 26216
s 26052
+ 26218 1
= 26219 26052
imp 26220 89
all 26221
imp 26222 89
spec 181 640 3649
+ 26065 1
= 26225 26052
imp 26226 89
all 26227
imp 26228 89
= 26219 26065
imp 26230 89
all 26231
imp 26232 89
+ 10212 435
s 26234
+ 26235 1
+ 19611 127
= 26236 26237
imp 26238 89
all 26239
imp 26240 89
+ 26237 1
= 26242 5
imp 26243 89
all 26244
imp 26245 89
= 26236 5
imp 26247 89
all 26248
imp 26249 89
imp 26246 26250
imp 26241 26251
* 948 127
+ 26253 583
s 26254
+ 26255 1
= 26256 17
imp 26257 89
all 26258
imp 26259 89
= 26256 5
imp 26261 89
all 26262
imp 26263 89
imp 108 26264
imp 26260 26265
all 26266
s 640
spec 125 26268 3649
spec 26267 643 26269
spec 26252 640 26270
+ 10210 634
+ 26272 1
= 26273 26065
imp 26274 89
all 26275
imp 26276 89
= 26219 26272
imp 26278 89
all 26279
imp 26280 89
+ 10212 844
= 26236 26282
imp 26283 89
all 26284
imp 26285 89
+ 26282 1
= 26287 5
imp 26288 89
all 26289
imp 26290 89
imp 26291 26250
imp 26286 26292
+ 639 632
spec 26267 26294 26269
spec 26293 643 26295
+ 10210 632
+ 26297 1
= 26298 26272
imp 26299 89
all 26300
imp 26301 89
= 26219 26297
imp 26303 89
all 26304
imp 26305 89
+ 10212 634
= 26236 26307
imp 26308 89
all 26309
imp 26310 89
+ 26307 1
= 26312 5
imp 26313 89
all 26314
imp 26315 89
imp 26316 26250
imp 26311 26317
+ 639 369
spec 26267 26319 26269
spec 26318 26294 26320
= 26268 26319
= 26218 1
imp 26323 26250
spec 110 26268 3649
spec 26324 26319 26325
= 1 26297
addS 639 112
law 26328
refl 26319
law 26330
subst 26327 26319 26268 26329 26331
mp 26322 26326 26332
mp 26306 26321 26333
+ 10210 1
= 26335 10210
imp 26336 89
all 26337
imp 26338 89
+ 10212 1
= 26340 10212
imp 26341 89
all 26342
imp 26343 89
+ 10212 5
= 26312 26345
imp 26346 89
all 26347
imp 26348 89
imp 9930 26349
imp 26344 26350
+ 26253 1
= 26352 26253
imp 26353 89
all 26354
imp 26355 89
+ 26253 17
+ 26357 1
+ 26253 5
= 26358 26359
imp 26360 89
all 26361
imp 26362 89
imp 108 26363
imp 26356 26364
all 26365
+ 11302 1
= 26367 112
imp 26368 89
all 26369
imp 26370 89
+ 11302 17
+ 26372 1
= 26373 135
imp 26374 89
all 26375
imp 26376 89
imp 108 26377
imp 26371 26378
all 26379
all 26380
spec 144 639 3649
spec 26381 639 26382
spec 26366 369 26383
spec 26351 632 26384
spec 92 639 3649
mp 26339 26385 26386
mp 638 26387 3649
mp 26302 26334 26388
mp 26281 26296 26389
+ 1386 1
= 26391 26065
imp 26392 89
all 26393
imp 26394 89
= 26273 1386
imp 26396 89
all 26397
imp 26398 89
= 26287 19611
imp 26400 89
all 26401
imp 26402 89
+ 19611 1
= 26404 5
imp 26405 89
all 26406
imp 26407 89
imp 26408 26291
imp 26403 26409
+ 26253 948
+ 26411 1
= 26412 17
imp 26413 89
all 26414
imp 26415 89
= 26412 5
imp 26417 89
all 26418
imp 26419 89
imp 108 26420
imp 26416 26421
all 26422
spec 125 26294 3649
spec 26423 642 26424
spec 26410 643 26425
* 634 168
+ 26427 1
= 26428 1386
imp 26429 89
all 26430
imp 26431 89
= 26273 26427
imp 26433 89
all 26434
imp 26435 89
* 844 369
= 26287 26437
imp 26438 89
all 26439
imp 26440 89
+ 26437 1
= 26442 5
imp 26443 89
all 26444
imp 26445 89
imp 26446 26291
imp 26441 26447
* 632 6
spec 26423 26449 26424
spec 26448 642 26450
= 26294 26449
= 26272 1
imp 26453 26291
spec 110 26294 3649
spec 26454 26449 26455
= 1 26427
mulS 632 5
law 26458
refl 26449
law 26460
subst 26457 26449 26294 26459 26461
mp 26452 26456 26462
mp 26436 26451 26463
= 26442 983
imp 26465 89
all 26466
imp 26467 89
imp 22766 26468
imp 22929 26469
= 1107 948
imp 26471 89
all 26472
imp 26473 89
+ 12458 1
= 26475 949
imp 26476 89
all 26477
imp 26478 89
imp 108 26479
imp 26474 26480
all 26481
* 913 17
+ 26483 1
= 26484 148
imp 26485 89
all 26486
imp 26487 89
imp 108 26488
imp 8905 26489
all 26490
all 26491
spec 157 632 3649
spec 26492 632 26493
spec 26482 6 26494
spec 26470 1 26495
mp 22925 26496 22963
mp 186 26497 3649
mp 26432 26464 26498
mp 26399 26426 26499
= 643 643
spec 26393 17 3649
mp 26501 26502 26157
intro 26503
mp 26395 26500 26504
mp 26277 26390 26505
mp 26233 26271 26506
= 643 640
= 26065 1
imp 26509 26246
spec 110 643 3649
spec 26510 640 26511
= 1 26052
refl 640
law 26514
subst 26513 640 435 3649 26515
subst 26509 435 640 26516 3649
mp 26508 26512 26517
mp 26229 26507 26518
mp 26223 26224 26519
intro 26520
mp 186 26521 23160
intro 26522
dne 26523
intro 26524
intro 26525
intro 26526
gen 26527
gen 26528
gen 26529
gen 26530
gen 26531
gen 26532
mp 653 26217 26533
intro 26534
imp 3949 89
spec 210 1 3649
spec 209 5 26537
mp 204 26538 23541
imp 9167 121
spec 110 5 3649
spec 26540 1 26541
subst 3949 1 5 3649 3986
mp 104 26542 26543
mp 108 3649 26544
intro 26545
mp 26536 26539 26546
intro 26547
gen 26548
gen 26549
mp 631 26535 26550
intro 26551
+ 5 258
= 26553 127
spec 9980 258 3649
* 5 499
+ 17 26556
= 26557 1
spec 7919 258 7920
subst 26558 259 127 26018 26559
mp 26554 26555 26560
intro 26561
mp 9982 3649 26562
intro 26563
gen 26564
mp 262 26013 26565
intro 26566
dne 26567
intro 26568
gen 26569
gen 26570
gen 26571
gen 26572
mp 628 26552 26573
intro 26574
* 6 435
s 26576
* 26577 1
* 25301 17
s 26579
= 26578 26580
imp 26581 89
all 26582
imp 26583 89
imp 2379 26584
all 26585
imp 26586 89
all 26587
imp 204 439
imp 315 26589
all 26590
* 6 583
s 26592
* 26593 1
* 23978 17
s 26595
= 26594 26596
imp 26597 89
all 26598
imp 26599 89
imp 494 26600
all 26601
imp 26602 89
all 26603
imp 26604 89
imp 26591 26605
imp 430 26606
spec 513 17 3649
spec 26607 5 26608
mp 564 26609 3649
mp 571 26610 3649
+ 25306 112
= 5 26612
imp 26613 89
all 26614
imp 26615 89
imp 26616 89
imp 25876 26617
imp 26618 89
imp 770 24969
imp 754 26620
all 26621
all 26622
imp 26623 89
imp 26619 26624
imp 26625 89
imp 26626 89
all 26627
imp 26628 89
s 26015
* 498 435
+ 26631 17
* 26630 26632
+ 435 26633
= 26634 533
imp 26635 89
all 26636
imp 26637 89
imp 26638 89
imp 531 26639
imp 26640 89
* 25336 112
s 26642
* 25335 590
+ 26644 127
* 26643 26645
+ 590 26646
= 26647 592
imp 26648 89
all 26649
imp 26650 89
imp 26651 89
imp 589 26652
imp 26653 89
imp 599 26654
imp 582 26655
all 26656
all 26657
imp 26658 89
imp 26641 26659
imp 26660 89
s 388
* 252 127
+ 26663 5
* 26662 26664
+ 127 26665
spec 26627 26666 3649
= 25 498
imp 26668 89
all 26669
imp 26670 89
imp 121 24201
spec 175 5 3649
spec 26672 252 26673
= 128 498
imp 26675 89
all 26676
imp 26677 89
imp 2152 121
imp 17096 26679
imp 108 706
imp 14931 26681
all 26682
spec 125 5 3649
spec 26683 112 26684
spec 26680 252 26685
mp 14926 26686 3649
+ 23879 1
= 26688 498
imp 26689 89
all 26690
imp 26691 89
= 128 23879
imp 26693 89
all 26694
imp 26695 89
* 51 435
= 2148 26697
imp 26698 89
all 26699
imp 26700 89
+ 26697 1
= 26702 5
imp 26703 89
all 26704
imp 26705 89
imp 26706 2152
imp 26701 26707
= 1114 17
imp 26709 89
all 26710
imp 26711 89
imp 108 2582
imp 26712 26713
all 26714
spec 125 112 3649
spec 26715 11267 26716
spec 26708 252 26717
= 112 11267
imp 14760 2152
spec 110 112 3649
spec 26720 11267 26721
= 1 23879
spec 56 112 3649
refl 11267
law 26725
subst 26723 11267 112 26724 26726
mp 26719 26722 26727
mp 26696 26718 26728
= 26702 639
imp 26730 89
all 26731
imp 26732 89
imp 2152 26733
imp 18896 26734
= 302 634
imp 26736 89
all 26737
imp 26738 89
+ 7923 1
= 26740 1386
imp 26741 89
all 26742
imp 26743 89
imp 108 26744
imp 26739 26745
all 26746
= 26740 148
imp 26748 89
all 26749
imp 26750 89
imp 108 26751
imp 564 26752
all 26753
all 26754
spec 157 51 3649
spec 26755 168 26756
spec 26747 112 26757
spec 26735 112 26758
mp 18892 26759 9392
spec 92 112 3649
mp 18005 26760 26761
mp 26692 26729 26762
mp 26678 26687 26763
mp 26671 26674 26764
mp 531 3649 26765
* 1 26664
+ 26767 127
* 26768 253
+ 26769 5
= 26666 26770
spec 26636 26768 3649
s 541
* 26773 26632
+ 435 26774
* 1 26632
+ 26776 435
* 26777 499
+ 26778 17
= 26775 26779
s 25877
* 25300 583
+ 26782 5
* 26781 26783
+ 583 26784
* 1 26783
+ 26786 583
* 26787 25301
+ 26788 5
= 26785 26789
all 26790
s 25900
* 25335 17
+ 26793 5
* 26792 26794
+ 17 26795
* 1 26794
+ 26797 17
* 26798 25336
+ 26799 5
= 26796 26800
all 26801
all 26802
spec 526 252 3649
spec 26803 127 26804
spec 26791 5 26805
spec 26780 1 26806
mp 26771 26772 26807
intro 26808
mp 26638 26766 26809
intro 26810
mp 26641 3649 26811
= 25955 26646
imp 26813 89
all 26814
imp 26815 89
* 24522 1
= 26817 5
imp 26818 89
all 26819
imp 26820 89
= 7535 24559
imp 26822 89
all 26823
imp 26824 89
imp 26825 89
imp 24558 26826
imp 26827 89
imp 26821 26828
imp 24566 26829
+ 26782 112
* 26580 26831
= 169 24568
imp 26833 89
all 26834
imp 26835 89
+ 24573 17
= 794 26837
imp 26838 89
all 26839
imp 26840 89
imp 26841 89
imp 26836 26842
imp 26843 89
* 24568 1
= 26845 5
imp 26846 89
all 26847
imp 26848 89
+ 794 5
= 26850 26837
imp 26851 89
all 26852
imp 26853 89
imp 26854 89
imp 26836 26855
imp 26856 89
imp 26849 26857
imp 26844 26858
all 26859
= 169 25089
imp 26861 89
all 26862
imp 26863 89
+ 25094 17
= 904 26865
imp 26866 89
all 26867
imp 26868 89
imp 26869 89
imp 26864 26870
imp 26871 89
* 25089 1
= 26873 5
imp 26874 89
all 26875
imp 26876 89
+ 904 5
= 26878 26865
imp 26879 89
all 26880
imp 26881 89
imp 26882 89
imp 26864 26883
imp 26884 89
imp 26877 26885
imp 26872 26886
all 26887
all 26888
= 1045 533
imp 26890 89
all 26891
imp 26892 89
imp 26893 89
imp 531 26894
imp 26895 89
+ 1045 5
= 26897 533
imp 26898 89
all 26899
imp 26900 89
imp 26901 89
imp 531 26902
imp 26903 89
imp 545 26904
imp 26896 26905
all 26906
all 26907
all 26908
spec 559 583 3649
spec 26909 435 26910
spec 26889 5 26911
spec 26860 1 26912
spec 26830 26832 26913
mp 599 26914 3649
= 25955 26643
imp 26916 89
all 26917
imp 26918 89
* 844 590
s 26920
* 26921 127
s 26922
= 26817 26923
imp 26924 89
all 26925
imp 26926 89
* 26923 5
= 26817 26928
imp 26929 89
all 26930
imp 26931 89
imp 26927 26932
= 26845 17
imp 26934 89
all 26935
imp 26936 89
= 26845 69
imp 26938 89
all 26939
imp 26940 89
imp 26937 26941
all 26942
spec 335 26577 3649
spec 26943 26580 26944
spec 26933 26831 26945
* 6 590
s 26947
* 26948 1
= 26949 26923
imp 26950 89
all 26951
imp 26952 89
imp 2577 26953
spec 26954 5 3649
mp 582 26955 3649
mp 26919 26946 26956
mp 26816 26915 26957
intro 26958
intro 26959
gen 26960
gen 26961
mp 26658 26812 26962
intro 26963
mp 26661 26667 26964
intro 26965
mp 26629 3649 26966
intro 26967
gen 26968
mp 26588 26611 26969
intro 26970
dne 26971
intro 26972
intro 26973
intro 26974
gen 26975
gen 26976
gen 26977
gen 26978
mp 623 26575 26979
intro 26980
mp 531 3649 3649
intro 26982
intro 26983
mp 539 3649 26984
intro 26985
dne 26986
mp 531 3649 26987
mp 537 3649 3649
intro 26989
intro 26990
mp 539 3649 26991
intro 26992
dne 26993
= 9523 26612
imp 26995 89
all 26996
imp 26997 89
= 25877 17
imp 26999 89
all 27000
+ 25341 127
= 1477 27002
imp 27003 89
all 27004
imp 27005 89
* 8 25301
+ 27007 112
= 9523 27008
spec 27004 8 3649
* 18 25336
+ 27011 127
= 9590 27012
* 5 25301
+ 27014 112
subst 21963 583 27015 3649 22072
* 17 25336
+ 27017 127
+ 27018 1
= 27019 27012
* 25336 5
= 1 27021
refl 25877
law 27023
subst 27022 25877 17 3649 27024
subst 5887 17 25877 27025 6827
+ 27018 27021
= 27027 1
* 1 7380
+ 7391 112
+ 7381 27030
+ 5 27031
+ 7562 27032
+ 27029 27033
+ 1 27034
= 1 27012
= 27012 1
+ 7381 7391
+ 5 27038
+ 7562 27039
+ 27029 27040
+ 1 27041
+ 27042 112
+ 7406 7395
+ 17 27044
+ 7495 27045
+ 7383 27046
+ 5 27047
+ 27048 127
= 27049 1
+ 27041 112
+ 1 27051
+ 27047 127
+ 5 27053
= 27054 8
= 27053 1
+ 27040 112
+ 27029 27057
+ 27046 127
+ 7383 27059
+ 7383 1
= 27060 27061
= 27059 1
+ 27039 112
+ 7562 27064
+ 27045 127
+ 7495 27066
+ 7495 1
= 27067 27068
= 27066 1
+ 27038 112
+ 5 27071
+ 27044 127
+ 17 27073
= 27074 25
+ 27044 1
+ 7395 1
+ 7406 27077
= 27076 27078
+ 20371 5
+ 27080 1
+ 20371 8
= 27081 27082
all 27083
spec 23 7381 3649
spec 27084 7391 27085
spec 27079 112 27086
refl 27072
law 27088
subst 27075 27071 27031 27087 27089
+ 27045 1
+ 17 27076
= 27091 27092
+ 112 8
= 159 27094
all 27095
spec 23 5 3649
spec 27096 27038 27097
spec 27093 112 27098
subst 27070 27072 27032 27090 27099
refl 27065
law 27101
subst 27069 27064 27032 27100 27102
+ 27046 1
+ 7495 27091
= 27104 27105
+ 7497 5
+ 27107 1
+ 7497 8
= 27108 27109
all 27110
spec 23 7562 3649
spec 27111 27039 27112
spec 27106 112 27113
subst 27063 27065 27033 27103 27114
refl 27058
law 27116
subst 27062 27057 27033 27115 27117
+ 27047 1
+ 7383 27104
= 27119 27120
+ 7420 5
+ 27122 1
+ 7420 8
= 27123 27124
all 27125
spec 23 27029 3649
spec 27126 27040 27127
spec 27121 112 27128
subst 27056 27058 27034 27118 27129
refl 27052
law 27131
subst 27055 27051 27034 27130 27132
+ 27048 1
+ 5 27119
= 27134 27135
spec 23 1 3649
spec 22 27041 27137
spec 27136 112 27138
subst 27050 27052 27035 27133 27139
= 27012 8600
= 27011 1
+ 7380 435
+ 51 27143
* 13 27144
+ 5 17
+ 7382 583
+ 51 27147
* 27146 27148
= 27149 1
+ 27029 7562
+ 1 27151
+ 27152 27039
+ 7383 7495
+ 5 27154
+ 27155 27045
= 27156 1
+ 27151 27039
+ 1 27158
+ 27154 27045
+ 5 27160
= 27161 8
+ 27154 1
+ 7383 27068
= 27163 27164
spec 27126 7562 27127
spec 27165 27039 27166
refl 27159
law 27168
subst 27162 27158 27041 27167 27169
+ 27155 1
+ 5 27163
= 27171 27172
spec 22 27151 27137
spec 27173 27039 27174
subst 27157 27159 27042 27170 27175
* 1 27144
* 5 27144
+ 27177 27178
* 5 27148
* 17 27148
+ 27180 27181
= 27182 1
+ 27152 27178
+ 27155 27181
= 27185 27171
= 27181 1
* 5 27143
+ 10698 27188
* 17 27147
+ 10700 27190
= 27191 1
+ 5 27188
+ 17 27190
= 27194 25
+ 7382 1
* 17 27196
+ 7406 70
= 27197 27198
spec 10714 7380 10715
spec 27199 435 27200
refl 27193
law 27202
subst 27195 27188 27038 27201 27203
+ 1 27190
= 27191 27205
refl 27189
law 27207
subst 27206 10698 5 10704 27208
subst 27192 27193 27039 27204 27209
spec 10710 27143 10716
subst 27187 27189 27039 27210 27211
refl 27184
law 27213
subst 27186 27178 27039 27212 27214
+ 1 27181
= 27182 27216
= 27180 1
* 1 27143
+ 52 27219
* 5 27147
+ 10698 27221
= 27222 1
+ 1 27219
+ 5 27221
= 27225 8
* 5 27196
+ 7383 59
= 27227 27228
spec 73 7380 11119
spec 27229 435 27230
refl 27224
law 27232
subst 27226 27219 27151 27231 27233
+ 1 27221
= 27222 27235
refl 27220
law 27237
subst 27236 52 1 11112 27238
subst 27223 27224 27152 27234 27239
spec 11118 27143 11120
subst 27218 27220 27152 27240 27241
refl 27179
law 27243
subst 27217 27177 27152 27242 27244
subst 27183 27184 27153 27215 27245
* 27146 1
+ 59 70
= 27247 27248
spec 80 1 3649
spec 79 5 27250
spec 27249 27144 27251
subst 27150 27179 27153 27246 27252
subst 27150 27153 27042 27176 27253
* 13 25301
* 27146 25336
= 27256 27247
= 25336 1
+ 27143 51
+ 27147 51
= 27260 1
+ 7380 6775
+ 7382 302
+ 51 27196
= 27263 27264
+ 7419 8
+ 7419 1
+ 5 27267
= 27266 27268
all 27269
spec 34 7380 3649
spec 27270 51 27271
spec 27265 435 27272
+ 7380 2951
+ 7382 2802
= 27275 27196
refl 27274
law 27277
subst 27276 2951 6775 11127 27278
+ 27147 1
+ 7382 1114
= 27280 27281
+ 7419 5
+ 27283 1
= 27284 27266
all 27285
spec 23 7380 3649
spec 27286 435 27287
spec 27282 51 27288
subst 27261 27274 27262 27279 27289
subst 27261 27262 27144 27273 27290
s 27143
= 1 27260
+ 27143 0
s 27294
+ 27147 0
s 27296
= 27297 193
add0 27143
law 27299
refl 27295
law 27301
subst 27298 27294 27143 27300 27302
addS 27143 0
law 27304
subst 27261 27295 27292 27303 27305
refl 27259
law 27307
subst 27293 27259 27292 27306 27308
= 25336 193
= 25335 1
* 6773 435
* 6775 583
= 27313 1
+ 435 7380
spec 11125 7380 11126
+ 26697 7380
+ 14547 7382
+ 1 7382
= 27318 27319
spec 56 435 3649
refl 27317
law 27322
subst 27320 26697 435 27321 27323
= 21324 21326
spec 7935 127 7936
spec 27325 435 27326
subst 27314 27317 27315 27324 27327
subst 27314 27315 27143 27316 27328
= 25335 7454
refl 25300
law 27331
subst 27330 632 6773 6817 27332
subst 27311 27312 27143 27329 27333
refl 25301
law 27335
subst 27310 25300 27143 27334 27336
subst 27258 27292 27259 27309 27337
subst 27258 27259 27144 27291 27338
refl 27255
law 27340
subst 27257 25301 27144 27339 27341
= 27011 25341
spec 7919 1 7920
refl 27007
law 27345
subst 27343 8 13 27344 27346
subst 27142 27255 27145 27342 27347
subst 27142 27145 27042 27254 27348
refl 27008
law 27350
subst 27141 27007 27042 27349 27351
subst 27037 27043 27035 27140 27352
subst 27036 27008 27035 27353 27351
+ 27032 27152
+ 7395 127
+ 7406 27356
+ 17 27357
+ 27358 27155
= 27359 1
+ 7562 27031
+ 27029 27361
+ 1 27362
+ 5 27363
+ 7495 27357
+ 7383 27365
+ 5 27366
+ 17 27367
= 27368 1
+ 5 27362
+ 1 27370
+ 17 27366
+ 5 27372
= 27373 8
= 27372 1
+ 5 27361
+ 27029 27376
+ 17 27365
+ 7383 27378
= 27379 27061
+ 17 27068
+ 7495 25
= 27381 27382
+ 5 113
= 27094 27384
all 27385
spec 34 5 3649
spec 27386 7562 27387
spec 27383 27031 27388
refl 27377
law 27390
subst 27380 27376 27033 27389 27391
+ 17 27061
+ 7383 25
= 27393 27394
spec 27386 27029 27387
spec 27395 27361 27396
subst 27375 27377 27034 27392 27397
refl 27371
law 27399
subst 27374 27370 27034 27398 27400
spec 27386 1 27387
spec 32 27362 27402
subst 27369 27371 27035 27401 27403
+ 27031 27152
+ 5 27405
+ 27357 27155
+ 17 27407
= 27408 25
= 27407 1
+ 7562 27030
+ 27029 27411
+ 1 27412
+ 7381 27413
+ 7495 27356
+ 7383 27415
+ 5 27416
+ 7406 27417
= 27418 1
+ 7381 27412
+ 1 27420
+ 7406 27416
+ 5 27422
= 27423 8
= 27422 1
+ 7381 27411
+ 27029 27426
+ 7406 27415
+ 7383 27428
= 27429 27061
+ 7406 27068
+ 7495 7408
= 27431 27432
+ 20371 1
+ 5 27434
= 27082 27435
all 27436
spec 34 7381 3649
spec 27437 7562 27438
spec 27433 27030 27439
refl 27427
law 27441
subst 27430 27426 27361 27440 27442
+ 7406 27061
+ 7383 7408
= 27444 27445
spec 27437 27029 27438
spec 27446 27411 27447
subst 27425 27427 27362 27443 27448
refl 27421
law 27450
subst 27424 27420 27362 27449 27451
+ 7406 8
+ 5 7408
= 27453 27454
spec 27437 1 27438
spec 27455 27412 27456
subst 27419 27421 27363 27452 27457
+ 27030 27152
+ 7381 27459
+ 27356 27155
+ 7406 27461
= 27462 7408
= 27461 1
+ 7562 112
+ 27029 27465
+ 1 27466
+ 7391 27467
+ 7495 127
+ 7383 27469
+ 5 27470
+ 7395 27471
= 27472 1
+ 7391 27466
+ 1 27474
+ 7395 27470
+ 5 27476
= 27477 8
= 27476 1
+ 7391 27465
+ 27029 27480
+ 7395 27469
+ 7383 27482
= 27483 27061
+ 7395 27068
+ 7495 27077
= 27485 27486
+ 14279 8
+ 5 19727
= 27488 27489
all 27490
spec 34 7391 3649
spec 27491 7562 27492
spec 27487 112 27493
refl 27481
law 27495
subst 27484 27480 27411 27494 27496
+ 7395 27061
+ 7383 27077
= 27498 27499
spec 27491 27029 27492
spec 27500 27465 27501
subst 27479 27481 27412 27497 27502
refl 27475
law 27504
subst 27478 27474 27412 27503 27505
+ 7395 8
+ 5 27077
= 27507 27508
spec 27491 1 27492
spec 27509 27466 27510
subst 27473 27475 27413 27506 27511
+ 112 27152
+ 7391 27513
+ 127 27155
+ 7395 27515
= 27516 27077
= 27515 1
+ 112 27151
+ 1 27519
+ 127 27154
+ 5 27521
= 27522 8
= 27521 1
+ 112 7562
+ 27029 27525
+ 127 7495
+ 7383 27527
= 27528 27061
spec 8601 7562 8602
refl 27526
law 27531
subst 27529 27525 27465 27530 27532
+ 127 27061
+ 7383 128
= 27534 27535
spec 9583 27029 9584
spec 27536 7562 27537
subst 27524 27526 27466 27533 27538
refl 27520
law 27540
subst 27523 27519 27466 27539 27541
+ 5 128
= 19754 27543
spec 9583 1 9584
spec 27544 27151 27545
subst 27518 27520 27467 27542 27546
refl 27514
law 27548
subst 27517 27513 27467 27547 27549
+ 27356 1
+ 7395 128
= 27551 27552
+ 14279 5
+ 27554 1
= 27555 27488
all 27556
spec 23 7391 3649
spec 27557 112 27558
spec 27553 27152 27559
subst 27464 27514 27468 27550 27560
subst 27464 27468 27413 27512 27561
refl 27460
law 27563
subst 27463 27459 27413 27562 27564
+ 27357 1
+ 7406 27551
= 27566 27567
spec 27084 27030 27085
spec 27568 27152 27569
subst 27410 27460 27414 27565 27570
subst 27410 27414 27363 27458 27571
refl 27406
law 27573
subst 27409 27405 27363 27572 27574
+ 27358 1
+ 17 27566
= 27576 27577
spec 27096 27031 27097
spec 27578 27152 27579
subst 27360 27406 27364 27575 27580
subst 27360 27364 27035 27404 27581
+ 27032 25877
+ 27358 27021
= 27584 27576
= 27021 1
* 27144 1
* 27148 5
= 27588 1
* 27143 1
+ 55 27590
* 27147 5
+ 233 27592
= 27593 1
+ 1 27590
+ 5 27592
= 27596 8
= 27592 1
* 7380 1
+ 27599 3947
* 7382 5
+ 27601 7503
= 27602 1
+ 27029 3947
+ 7383 7503
= 27605 27061
refl 27604
law 27607
subst 27606 3947 7562 11229 27608
= 27602 21333
= 27601 1
* 127 7562
= 7663 1
* 12258 435
* 7391 1
* 5 3947
= 27615 27616
spec 85 127 11182
spec 27617 435 27618
* 10684 435
= 7708 7454
spec 7563 1 7564
refl 27620
law 27623
subst 27621 10684 12258 27622 27624
= 1 7708
spec 7576 1 7577
spec 20696 435 27627
subst 27626 27620 27612 27628 27624
subst 27613 27620 27614 27625 27629
subst 27613 27614 27029 27619 27630
* 127 3947
* 435 7503
= 27633 3947
refl 27632
law 27635
subst 27634 3947 7562 11229 27636
spec 21534 1 21535
subst 27611 27632 27612 27637 27638
subst 27611 27612 27029 27631 27639
refl 27600
law 27641
subst 27610 27599 27029 27640 27642
subst 27603 27604 27151 27609 27643
* 27147 1
+ 21532 6944
= 27645 27646
* 27283 1
+ 21558 59
= 27648 27649
all 27650
spec 80 7380 3649
spec 27651 435 27652
spec 27647 1 27653
subst 27598 27600 27151 27644 27654
refl 27595
law 27656
subst 27597 27590 27151 27655 27657
+ 1 27592
= 27593 27659
refl 27591
law 27661
subst 27660 55 1 21335 27662
subst 27594 27595 27152 27658 27663
* 27148 1
+ 55 27645
= 27665 27666
spec 7935 27143 7936
spec 27667 1 27668
subst 27589 27591 27152 27664 27669
= 27021 64
subst 27671 25301 27144 27339 27024
subst 27586 27587 27152 27670 27672
refl 27583
law 27674
subst 27585 25877 27152 27673 27675
+ 1 27021
= 27027 27677
= 27018 1
= 27018 8600
= 27017 1
= 27017 70
refl 27014
law 27683
subst 27682 25301 27144 27339 27684
subst 27681 27178 27039 27212 27685
refl 27015
law 27687
subst 27680 27014 27039 27686 27688
subst 27679 27064 27032 27100 27689
+ 27015 25877
refl 27691
law 27692
subst 27678 27015 27032 27690 27693
subst 27028 27583 27355 27676 27694
subst 27028 27355 27035 27582 27695
subst 27028 27035 27008 27354 27696
subst 27020 25877 17 27026 27697
subst 27013 27015 583 27016 27698
mp 27009 27010 27699
intro 27700
mp 27006 3649 27701
intro 27702
gen 27703
mp 27001 3649 27704
intro 27705
dne 27706
mp 26998 3649 27707
intro 27708
gen 27709
mp 536 26994 27710
intro 27711
dne 27712
mp 550 26988 27713
intro 27714
intro 27715
intro 27716
gen 27717
gen 27718
gen 27719
gen 27720
gen 27721
mp 560 26981 27722
intro 27723
+ 3728 17
* 737 27725
+ 112 27726
= 27727 1
* 1 10636
* 112 112
* 17 27730
* 1 27731
+ 17 10636
+ 5 27733
+ 27732 27734
+ 27729 27735
+ 20212 27736
+ 64 27737
* 5 27725
+ 27739 112
* 27740 632
+ 27741 17
= 1 27742
= 27742 1
+ 27732 27733
+ 27729 27745
+ 20212 27746
+ 64 27747
+ 27748 5
* 5 12730
* 127 127
* 112 27751
* 5 27752
+ 112 12730
+ 27753 27754
+ 27750 27755
+ 20249 27756
+ 7924 27757
+ 27758 17
= 27759 1
+ 27747 5
+ 64 27761
+ 27757 17
+ 7924 27763
= 27764 20941
= 27763 1
+ 27746 5
+ 20212 27767
+ 27756 17
+ 20249 27769
= 27770 20278
= 27769 1
+ 27745 5
+ 27729 27773
+ 27755 17
+ 27750 27775
+ 27750 1
= 27776 27777
= 27775 1
+ 27733 5
+ 27732 27780
+ 27754 17
+ 27753 27782
+ 27753 1
= 27783 27784
= 27782 1
+ 5 10636
+ 17 27787
+ 112 25
+ 17 113
= 27789 27790
all 27544
spec 34 17 3649
spec 27792 5 27793
spec 27791 10636 27794
+ 17 20925
+ 12730 17
+ 112 27797
= 27798 113
+ 12730 1
+ 1 12730
= 27800 27801
spec 15 10636 3649
spec 27802 5 27803
refl 27796
law 27805
subst 27799 20925 27787 27804 27806
+ 27754 1
+ 112 27800
= 27808 27809
spec 19756 10636 19757
spec 27810 5 27811
subst 27786 27796 27788 27807 27812
subst 27786 27788 27734 27795 27813
refl 27781
law 27815
subst 27785 27780 27734 27814 27816
+ 27755 1
+ 27753 27808
= 27818 27819
* 435 435
* 127 27821
* 17 27822
+ 27823 5
+ 27824 1
+ 27823 8
= 27825 27826
all 27827
spec 23 27732 3649
spec 27828 27733 27829
spec 27820 5 27830
subst 27779 27781 27735 27817 27831
refl 27774
law 27833
subst 27778 27773 27735 27832 27834
+ 27756 1
+ 27750 27818
= 27836 27837
* 17 7380
+ 27839 5
+ 27840 1
+ 27839 8
= 27841 27842
all 27843
spec 23 27729 3649
spec 27844 27745 27845
spec 27838 5 27846
subst 27772 27774 27736 27835 27847
refl 27768
law 27849
subst 27771 27767 27736 27848 27850
+ 27757 1
+ 20249 27836
= 27852 27853
spec 20651 27746 20652
spec 27854 5 27855
subst 27766 27768 27737 27851 27856
refl 27762
law 27858
subst 27765 27761 27737 27857 27859
+ 27758 1
+ 7924 27852
= 27861 27862
spec 21784 27747 21785
spec 27863 5 27864
subst 27760 27762 27738 27860 27865
= 27742 42
= 27741 1
+ 27729 17
+ 64 27869
* 27870 8598
+ 27750 112
+ 7924 27872
* 27873 6773
= 27874 1
+ 64 20212
+ 27876 27746
+ 7924 20249
+ 27878 1
+ 7924 20278
= 27879 27880
spec 21784 20212 21785
spec 27881 27746 27882
* 64 8598
* 27869 8598
+ 27884 27885
* 7924 6773
* 27872 6773
+ 27887 27888
= 27889 1
+ 27876 27885
+ 27878 27888
= 27892 27879
= 27888 1
+ 27729 27732
+ 27895 27733
+ 27750 27753
+ 27897 1
+ 27750 27784
= 27898 27899
spec 27844 27732 27845
spec 27900 27733 27901
* 27729 8598
* 17 8598
+ 27903 27904
* 27750 6773
* 112 6773
+ 27906 27907
= 27908 1
+ 27895 27904
+ 27897 27907
= 27911 27898
= 27907 1
+ 10700 10636
* 112 51
+ 27915 12730
= 27916 27801
refl 27914
law 27918
subst 27917 10700 17 5613 27919
* 112 302
+ 27915 324
= 27921 27922
spec 10687 51 10688
spec 27923 112 27924
subst 27913 27914 27733 27920 27925
refl 27910
law 27927
subst 27912 27904 27733 27926 27928
+ 1 27907
= 27908 27930
= 27906 1
* 27729 51
* 27729 112
+ 27933 27934
* 27750 51
* 27750 127
+ 27936 27937
= 27938 1
+ 27729 27934
+ 27750 27937
= 27941 27777
= 27937 1
* 10636 112
* 1 27944
* 12730 127
* 5 27946
= 27947 59
* 112 10684
= 12733 27949
spec 10664 112 10665
spec 27950 112 27951
refl 27945
law 27953
subst 27948 27944 27731 27952 27954
* 27750 1
* 5 12733
= 27956 27957
spec 85 10636 11182
spec 27958 112 27959
subst 27943 27945 27732 27955 27960
refl 27940
law 27962
subst 27942 27934 27732 27961 27963
+ 1 27937
= 27938 27965
spec 53 27729 3649
refl 27935
law 27968
subst 27966 27933 27729 27967 27969
subst 27939 27940 27895 27964 27970
* 27750 302
+ 27936 27956
= 27972 27973
* 27839 8
* 27839 5
* 27839 1
+ 27976 27977
= 27975 27978
all 27979
spec 74 27729 3649
spec 27980 51 27981
spec 27974 112 27982
subst 27932 27935 27895 27971 27983
refl 27905
law 27985
subst 27931 27903 27895 27984 27986
subst 27909 27910 27896 27929 27987
* 27872 1
+ 27956 324
= 27989 27990
* 27840 1
+ 27977 59
= 27992 27993
all 27994
spec 80 27729 3649
spec 27995 17 27996
spec 27991 8598 27997
subst 27894 27905 27896 27988 27998
subst 27894 27896 27746 27902 27999
refl 27891
law 28001
subst 27893 27885 27746 28000 28002
+ 1 27888
= 27889 28004
= 27887 1
* 64 51
+ 28007 20872
* 7924 51
+ 28009 20875
= 28010 1
+ 64 20872
+ 7924 20875
= 28013 20941
refl 28012
law 28015
subst 28014 20872 20212 20917 28016
+ 1 20875
= 28010 28018
spec 53 64 3649
refl 28008
law 28021
subst 28019 28007 64 28020 28022
subst 28011 28012 27876 28017 28023
* 7924 302
+ 28009 20913
= 28025 28026
spec 21748 51 21749
spec 28027 112 28028
subst 28006 28008 27876 28024 28029
refl 27886
law 28031
subst 28005 27884 27876 28030 28032
subst 27890 27891 27877 28003 28033
* 27873 1
+ 20913 27989
= 28035 28036
spec 20929 27869 20930
spec 28037 8598 28038
subst 27875 27886 27877 28034 28039
subst 27875 27877 27748 27883 28040
* 27870 369
* 27873 632
= 28043 28035
refl 28042
law 28045
subst 28044 369 8598 8617 28046
= 27741 12069
= 27740 1
+ 64 27729
+ 28050 17
+ 7924 27750
+ 28052 1
+ 7924 27777
= 28053 28054
spec 21784 27729 21785
spec 28055 17 28056
= 27740 9590
= 27739 1
* 1 27787
* 5 25
+ 7924 59
= 28061 28062
spec 73 5 11119
spec 28063 10636 28064
= 27739 59
= 27725 1
= 27725 42
spec 12259 17 12260
refl 516
law 28070
subst 28068 419 10636 28069 28071
subst 28067 20925 27787 27804 28072
refl 519
law 28074
subst 28066 516 27787 28073 28075
subst 28059 28060 28050 28065 28076
refl 520
law 28078
subst 28058 519 28050 28077 28079
subst 28049 28051 27870 28057 28080
refl 521
law 28082
subst 28048 520 27870 28081 28083
subst 27868 28042 27871 28047 28084
subst 27868 27871 27748 28041 28085
refl 522
law 28087
subst 27867 521 27748 28086 28088
subst 27744 27749 27738 27866 28089
subst 27743 522 27738 28090 28088
+ 27732 27787
+ 27729 28092
+ 20212 28093
+ 64 28094
+ 17 28095
+ 17 12730
+ 27753 28097
+ 27750 28098
+ 20249 28099
+ 7924 28100
+ 112 28101
= 28102 1
+ 17 28094
+ 64 28104
+ 112 28100
+ 7924 28106
= 28107 20941
= 28106 1
+ 17 28093
+ 20212 28110
+ 112 28099
+ 20249 28112
= 28113 20278
= 28112 1
+ 17 28092
+ 27729 28116
+ 112 28098
+ 27750 28118
= 28119 27777
= 28118 1
+ 27732 27788
+ 112 28097
+ 27753 28123
= 28124 27784
refl 28122
law 28126
subst 28125 27788 27734 27795 28127
+ 112 27784
+ 27753 113
= 28129 28130
spec 27792 27732 27793
spec 28131 27787 28132
subst 28121 28122 27735 28128 28133
refl 28117
law 28135
subst 28120 28116 27735 28134 28136
+ 112 27777
+ 27750 113
= 28138 28139
spec 27792 27729 27793
spec 28140 28092 28141
subst 28115 28117 27736 28137 28142
refl 28111
law 28144
subst 28114 28110 27736 28143 28145
+ 112 20278
+ 20249 113
= 28147 28148
spec 27792 20212 27793
spec 28149 28093 28150
subst 28109 28111 27737 28146 28151
refl 28105
law 28153
subst 28108 28104 27737 28152 28154
+ 112 20941
+ 7924 113
= 28156 28157
spec 27792 64 27793
spec 28158 28094 28159
subst 28103 28105 27738 28155 28160
= 27727 113
= 27726 1
+ 1 10650
+ 51 28164
* 28165 27787
+ 5 7550
+ 51 28167
* 28168 28097
= 28169 1
+ 20212 27895
+ 64 28171
+ 27787 28172
+ 20249 27897
+ 7924 28174
+ 28097 28175
= 28176 1
+ 27732 10636
+ 27729 28178
+ 20212 28179
+ 64 28180
+ 5 28181
+ 27753 12730
+ 27750 28183
+ 20249 28184
+ 7924 28185
+ 17 28186
= 28187 1
+ 5 28180
+ 64 28189
+ 17 28185
+ 7924 28191
= 28192 20941
= 28191 1
+ 5 28179
+ 20212 28195
+ 17 28184
+ 20249 28197
= 28198 20278
= 28197 1
+ 5 28178
+ 27729 28201
+ 17 28183
+ 27750 28203
= 28204 27777
+ 17 27784
+ 27753 25
= 28206 28207
spec 27386 27732 27387
spec 28208 10636 28209
refl 28202
law 28211
subst 28205 28201 28092 28210 28212
+ 17 27777
+ 27750 25
= 28214 28215
spec 27386 27729 27387
spec 28216 28178 28217
subst 28200 28202 28093 28213 28218
refl 28196
law 28220
subst 28199 28195 28093 28219 28221
+ 17 20278
+ 20249 25
= 28223 28224
spec 27386 20212 27387
spec 28225 28179 28226
subst 28194 28196 28094 28222 28227
refl 28190
law 28229
subst 28193 28189 28094 28228 28230
+ 17 20941
+ 7924 25
= 28232 28233
spec 27386 64 27387
spec 28234 28180 28235
subst 28188 28190 28095 28231 28236
+ 10636 28172
+ 5 28238
+ 12730 28175
+ 17 28240
= 28241 25
= 28240 1
+ 10636 28171
+ 64 28244
+ 12730 28174
+ 7924 28246
= 28247 20941
= 28246 1
+ 10636 27895
+ 20212 28250
+ 12730 27897
+ 20249 28252
= 28253 20278
= 28252 1
+ 10636 27732
+ 27729 28256
+ 12730 27753
+ 27750 28258
= 28259 27777
spec 27802 27732 27803
refl 28257
law 28262
subst 28260 28256 28178 28261 28263
+ 12730 27777
+ 27750 27800
= 28265 28266
+ 7380 8
+ 7380 1
+ 5 28269
= 28268 28270
all 28271
spec 34 10636 3649
spec 28272 27729 28273
spec 28267 27732 28274
subst 28255 28257 28179 28264 28275
refl 28251
law 28277
subst 28254 28250 28179 28276 28278
+ 12730 20278
+ 20249 27800
= 28280 28281
spec 28272 20212 28273
spec 28282 27895 28283
subst 28249 28251 28180 28279 28284
refl 28245
law 28286
subst 28248 28244 28180 28285 28287
+ 12730 20941
+ 7924 27800
= 28289 28290
spec 28272 64 28273
spec 28291 28171 28292
subst 28243 28245 28181 28288 28293
refl 28239
law 28295
subst 28242 28238 28181 28294 28296
+ 28097 1
+ 17 27800
= 28298 28299
spec 27096 10636 27097
spec 28300 28172 28301
subst 28177 28239 28182 28297 28302
subst 28177 28182 28095 28237 28303
* 51 27787
* 28164 27787
+ 28305 28306
* 51 28097
* 28167 28097
+ 28308 28309
= 28310 1
+ 27787 28306
+ 28097 28309
= 28313 28298
= 28309 1
+ 20212 27732
+ 28050 28316
+ 20249 27753
+ 28052 28318
= 28319 1
+ 27729 28316
+ 64 28321
+ 27750 28318
+ 7924 28323
= 28324 20941
+ 27750 20278
+ 20249 27777
= 28326 28327
+ 27839 1
+ 5 28329
= 27842 28330
all 28331
spec 34 27729 3649
spec 28332 20212 28333
spec 28328 27732 28334
refl 28322
law 28336
subst 28325 28321 28171 28335 28337
spec 28055 28316 28056
subst 28320 28322 28172 28338 28339
* 10650 27787
+ 28060 28341
* 5 28097
* 7550 28097
+ 28343 28344
= 28345 1
+ 28050 28341
+ 28052 28344
= 28348 28053
= 28344 1
* 10650 5
* 10650 10636
+ 28351 28352
* 7550 17
* 7550 12730
+ 28354 28355
= 28356 1
+ 20212 28352
+ 20249 28355
= 28359 20278
= 28355 1
* 112 10636
* 1 28362
* 127 12730
* 5 28364
= 28365 59
= 28364 1
* 419 112
* 3728 127
= 28369 12258
refl 28368
law 28371
subst 28370 419 10636 28069 28372
= 1 28369
* 3728 1
* 127 324
= 28375 28376
spec 20697 17 20698
spec 28377 112 28378
subst 28374 28368 28362 28379 28372
subst 28367 28368 27944 28373 28380
subst 28367 27944 27731 27952 28381
refl 28363
law 28383
subst 28366 28362 27731 28382 28384
* 7550 1
* 5 10684
= 28386 28387
spec 85 112 11182
spec 28388 10636 28389
subst 28361 28363 27732 28385 28390
refl 28358
law 28392
subst 28360 28352 27732 28391 28393
+ 1 28355
= 28356 28395
= 28354 1
* 1 148
* 5 146
= 28399 59
refl 28398
law 28401
subst 28400 148 11173 12261 28402
spec 28388 5 28389
subst 28397 28398 20212 28403 28404
refl 28353
law 28406
subst 28396 28351 20212 28405 28407
subst 28357 28358 28316 28394 28408
* 7550 25
+ 28354 28386
= 28410 28411
* 7552 8
* 7552 5
+ 28414 7553
= 28413 28415
all 28416
spec 74 10650 3649
spec 28417 5 28418
spec 28412 10636 28419
subst 28350 28353 28316 28409 28420
refl 28347
law 28422
subst 28349 28341 28316 28421 28423
+ 1 28344
= 28345 28425
refl 28342
law 28427
subst 28426 28060 28050 28065 28428
subst 28346 28347 28317 28424 28429
* 28167 1
+ 59 28386
= 28431 28432
spec 79 10650 27250
spec 28433 27787 28434
subst 28315 28342 28317 28430 28435
subst 28315 28317 28172 28340 28436
refl 28312
law 28438
subst 28314 28306 28172 28437 28439
+ 1 28309
= 28310 28441
= 28308 1
+ 233 10735
* 51 12730
+ 7923 28445
= 28446 1
+ 5 10735
+ 17 28445
= 28449 25
spec 56 10636 3649
refl 28448
law 28452
subst 28450 10735 10636 28451 28453
+ 1 28445
= 28446 28455
refl 28444
law 28457
subst 28456 233 5 7928 28458
subst 28447 28448 27787 28454 28459
* 51 25
+ 7923 55
= 28461 28462
spec 20851 5 20852
spec 28463 10636 28464
subst 28443 28444 27787 28460 28465
refl 28307
law 28467
subst 28442 28305 27787 28466 28468
subst 28311 28312 28173 28440 28469
* 28168 1
+ 55 28431
= 28471 28472
spec 7935 28164 7936
spec 28473 27787 28474
subst 28170 28307 28173 28470 28475
subst 28170 28173 28095 28304 28476
* 28165 516
* 28168 27725
= 28479 28471
refl 28478
law 28481
subst 28480 516 27787 28073 28482
* 1 27725
= 27726 28484
= 737 1
+ 28164 51
+ 28167 51
= 28488 1
+ 51 10650
+ 1 28490
+ 5 302
= 28492 13673
spec 34 1 3649
spec 33 51 28494
spec 28493 10650 28495
+ 10650 51
+ 1 28497
+ 7550 51
+ 5 28499
= 28500 8
+ 7550 1
+ 1 7550
= 28502 28503
spec 15 10650 3649
spec 28504 51 28505
refl 28498
law 28507
subst 28501 28497 28490 28506 28508
+ 28167 1
+ 5 28502
= 28510 28511
spec 22 10650 27137
spec 28512 51 28513
subst 28489 28498 28491 28509 28514
subst 28489 28491 28165 28496 28515
s 28164
= 1 28488
+ 28164 0
s 28519
+ 28167 0
s 28521
= 28522 193
add0 28164
law 28524
refl 28520
law 28526
subst 28523 28519 28164 28525 28527
addS 28164 0
law 28529
subst 28489 28520 28517 28528 28530
refl 28487
law 28532
subst 28518 28487 28517 28531 28533
= 737 193
= 639 1
* 8598 1
* 6773 5
= 28538 1
+ 55 324
+ 233 4643
= 28541 1
+ 1 324
+ 5 4643
= 28544 8
spec 12259 1 12260
refl 28543
law 28547
subst 28545 324 10650 28546 28548
+ 1 4643
= 28541 28550
refl 28540
law 28552
subst 28551 55 1 21335 28553
subst 28542 28543 28164 28549 28554
spec 12273 1 12274
subst 28539 28540 28164 28555 28556
= 639 64
refl 374
law 28559
subst 28558 369 8598 8617 28560
subst 28536 28537 28164 28557 28561
refl 515
law 28563
subst 28535 374 28164 28562 28564
subst 28486 28517 28487 28534 28565
subst 28486 28487 28165 28516 28566
refl 517
law 28568
subst 28485 515 28165 28567 28569
subst 28163 28478 28166 28483 28570
subst 28163 28166 28095 28477 28571
refl 518
law 28573
subst 28162 517 28095 28572 28574
subst 27728 28096 27738 28161 28575
subst 27728 27738 522 28091 28576
gen 28577
gen 28578
gen 28579
gen 28580
mp 527 27724 28581
intro 28582
imp 494 26584
all 28584
imp 28585 89
all 28586
imp 28587 89
imp 204 28588
all 28589
spec 28589 1 3649
spec 92 1 3649
mp 92 28591 28592
intro 28593
imp 373 26584
all 28595
imp 28596 89
all 28597
imp 28598 89
imp 450 28599
imp 28589 28600
all 28601
imp 1240 505
all 28603
imp 28604 89
all 28605
imp 28606 89
imp 97 28607
ind 28589
* 6 112
s 28610
* 28611 1
* 253 0
s 28613
= 28612 28614
imp 28615 89
all 28616
imp 28617 89
imp 1240 28618
all 28619
spec 28605 0 3649
spec 181 1 3649
imp 97 186
imp 251 28623
all 23522
spec 125 193 3649
spec 28625 0 28626
spec 28624 1 28627
mp 1240 28628 3649
mp 97 28629 16775
mp 180 28622 28630
intro 28631
dne 28632
intro 28633
gen 28634
mp 28620 28621 28635
intro 28636
intro 28637
mp 28608 28609 28638
spec 25836 5 25837
mp 102 28640 25839
mp 450 28641 3649
mp 204 3649 28642
* 25336 17
s 28644
= 26594 28645
imp 28646 89
all 28647
imp 28648 89
imp 9391 28649
all 28650
imp 28651 89
all 28652
imp 28653 89
* 455 5
= 28655 26781
imp 28656 89
all 28657
imp 28658 89
imp 28659 89
all 28660
* 585 5
= 28662 26792
imp 28663 89
all 28664
imp 28665 89
imp 28666 89
all 28667
imp 28668 89
imp 2379 28669
imp 18005 28670
imp 25334 28671
imp 25327 28672
imp 24908 25384
imp 315 28674
all 28675
* 756 5
s 26817
= 28677 28678
imp 28679 89
all 28680
imp 28681 89
imp 28682 89
all 28683
imp 28684 89
imp 450 28685
imp 9982 28686
imp 28676 28687
imp 25380 28688
all 28689
= 302 590
imp 28691 89
all 28692
imp 28693 89
= 59 761
imp 28695 89
all 28696
imp 28697 89
imp 434 28698
imp 315 28699
all 28700
* 789 5
* 24642 1
s 28703
= 28702 28704
imp 28705 89
all 28706
imp 28707 89
imp 28708 89
all 28709
imp 28710 89
imp 450 28711
imp 446 28712
imp 28701 28713
imp 28694 28714
all 28715
all 28716
spec 471 112 3649
spec 28717 17 28718
spec 28690 17 28719
spec 28673 5 28720
mp 430 28721 3649
mp 442 28722 3649
spec 92 17 3649
mp 17949 28723 28724
mp 811 28725 3649
= 7 634
imp 28727 89
all 28728
imp 28729 89
* 26921 17
s 28731
= 26949 28732
imp 28733 89
all 28734
imp 28735 89
imp 28730 28736
all 28737
imp 28738 89
all 28739
imp 28740 89
* 25589 1
* 25620 17
s 28743
= 28742 28744
imp 28745 89
all 28746
imp 28747 89
imp 3222 28748
all 28749
imp 28750 89
all 28751
imp 28752 89
* 127 28732
+ 28754 17
* 26921 28755
s 28756
= 26949 28757
imp 28758 89
all 28759
imp 28760 89
imp 28730 28761
all 28762
* 17 26781
+ 28764 1
spec 28751 28765 3649
* 789 1
= 28767 5
imp 28768 89
all 28769
imp 28770 89
s 27021
* 26643 28772
* 112 28772
+ 28774 5
* 25336 28775
s 28776
= 1 28757
* 26921 1
s 28779
* 127 28780
+ 28781 1
* 26921 28782
s 28783
* 26923 28780
= 28784 28785
* 25620 1
s 28787
* 5 28788
+ 28789 1
* 25620 28790
s 28791
* 25620 5
s 28793
* 28794 28788
= 28792 28795
all 28796
spec 482 25336 3649
spec 28797 112 28798
spec 28786 5 28799
refl 28777
law 28801
subst 28778 28777 28773 28800 28802
imp 3981 89
* 26923 28732
= 26949 28805
imp 28806 89
all 28807
imp 28808 89
* 25620 435
s 28810
= 28767 28811
imp 28812 89
all 28813
imp 28814 89
* 28811 5
= 28767 28816
imp 28817 89
all 28818
imp 28819 89
imp 28815 28820
= 26873 17
imp 28822 89
all 28823
imp 28824 89
= 26873 69
imp 28826 89
all 28827
imp 28828 89
imp 28825 28829
all 28830
* 193 583
s 28832
spec 335 28833 3649
spec 28831 26643 28834
spec 28821 28772 28835
= 28742 28811
imp 28837 89
all 28838
imp 28839 89
imp 2577 28840
spec 28841 1 3649
spec 209 127 26537
spec 338 1 3649
spec 337 127 28844
mp 28730 28845 3649
mp 9935 28843 28846
mp 28804 28847 3649
mp 2146 28842 28848
mp 26953 28836 28849
mp 28809 3649 28850
intro 28851
* 25620 112
s 28853
* 28811 28854
= 28742 28855
imp 28856 89
all 28857
imp 28858 89
subst 3949 1 127 3649 3986
* 844 761
s 28861
* 28862 1
= 28863 5
imp 28864 89
all 28865
imp 28866 89
* 28772 26643
= 1 28805
* 26923 1
* 1 26923
= 28870 28871
spec 66 26643 3649
spec 28872 28772 28873
refl 28773
law 28875
subst 28869 28773 28868 28874 28876
* 24612 1
= 28878 28732
imp 28879 89
all 28880
imp 28881 89
= 28863 28854
imp 28883 89
all 28884
imp 28885 89
* 28854 5
= 28863 28887
imp 28888 89
all 28889
imp 28890 89
imp 28886 28891
* 948 794
s 28893
* 28894 1
= 28895 17
imp 28896 89
all 28897
imp 28898 89
= 28895 69
imp 28900 89
all 28901
imp 28902 89
imp 28899 28903
all 28904
spec 335 24583 3649
spec 28905 28772 28906
spec 28892 26643 28907
* 24583 17
= 28909 28772
spec 28880 17 3649
mp 28910 28911 3649
intro 28912
mp 28882 28908 28913
subst 28867 28868 28773 28877 28914
subst 28859 127 1 28860 28915
mp 28809 3649 28916
intro 28917
mp 28804 28852 28918
intro 28919
dne 28920
subst 28771 28773 28777 28803 28921
intro 28922
gen 28923
mp 28763 28766 28924
intro 28925
mp 28753 3649 28926
intro 28927
gen 28928
mp 28658 3649 28929
intro 28930
dne 28931
mp 28741 3649 28932
intro 28933
gen 28934
mp 28661 28726 28935
intro 28936
dne 28937
mp 28654 3649 28938
intro 28939
gen 28940
mp 28587 28643 28941
intro 28942
dne 28943
intro 28944
intro 28945
gen 28946
mp 28602 28639 28947
mp 28590 28594 28948
intro 28949
intro 28950
gen 28951
gen 28952
mp 514 28583 28953
intro 28954
s 148
* 17 28956
+ 28957 5
* 112 28958
s 28959
= 28960 1
* 17 17
* 5 28962
* 1 28963
+ 7815 7924
+ 28964 28965
+ 51 28966
s 419
* 28968 28956
= 1 28969
= 28969 1
+ 51 7924
+ 51 7815
* 28972 28973
+ 51 10636
+ 51 11173
* 28975 28976
= 28977 1
+ 28964 7924
+ 28973 28979
* 5 27731
+ 28981 10636
+ 28976 28982
= 28983 1
+ 7815 28979
+ 51 28985
+ 11173 28982
+ 51 28987
= 28988 302
+ 28981 1
+ 11173 28990
+ 28981 11175
= 28991 28992
+ 20248 8
+ 20248 1
+ 5 28995
= 28994 28996
all 28997
spec 34 7815 3649
spec 28998 28964 28999
spec 28993 7924 29000
refl 28986
law 29002
subst 28989 28985 28966 29001 29003
+ 28976 1
+ 51 11175
= 29005 29006
spec 13675 7815 13676
spec 29007 28979 29008
subst 28984 28986 28967 29004 29009
* 51 28973
* 7924 28973
+ 29011 29012
* 51 28976
* 10636 28976
+ 29014 29015
= 29016 1
+ 28973 29012
+ 28976 29015
= 29019 29005
= 29015 1
+ 7924 28964
+ 1 10636
= 10638 29023
spec 15 7924 3649
spec 29024 28964 29025
* 7924 7815
+ 28009 29027
* 10636 51
* 10636 11173
+ 29029 29030
= 29031 1
+ 7924 29027
+ 10636 29030
= 29034 10638
= 29030 1
* 1 28962
* 5 29037
* 5 27730
* 17 29039
= 29040 1
* 64 28962
spec 20915 28962 20916
* 59 28962
* 69 27730
* 1 27730
= 29045 29046
refl 29044
law 29048
subst 29047 59 64 20951 29049
= 1 29045
spec 84 28962 20956
subst 29051 29044 29038 29052 29049
subst 29041 29044 29042 29050 29053
subst 29041 29042 28964 29043 29054
* 17 7815
* 5 29056
* 112 11173
* 17 29058
= 29059 70
= 29058 1
* 7815 17
spec 11181 17 11183
* 70 17
* 148 112
= 29065 10650
refl 29064
law 29067
subst 29066 70 7815 11188 29068
= 1 29065
spec 7446 17 11193
subst 29070 29064 29056 29071 29068
subst 29061 29064 29062 29069 29072
subst 29061 29062 29037 29063 29073
refl 29057
law 29075
subst 29060 29056 29037 29074 29076
spec 10644 7815 10645
subst 29036 29057 29038 29077 29078
subst 29036 29038 28964 29055 29079
refl 29033
law 29081
subst 29035 29027 28964 29080 29082
+ 1 29030
= 29031 29084
spec 53 7924 3649
refl 29028
law 29087
subst 29085 28009 7924 29086 29088
subst 29032 29033 29022 29083 29089
* 10636 302
+ 29029 10642
= 29091 29092
* 12730 8
* 12730 5
+ 29095 12733
= 29094 29096
all 29097
spec 74 7924 3649
spec 29098 51 29099
spec 29093 7815 29100
subst 29021 29028 29022 29090 29101
subst 29021 29022 28979 29026 29102
refl 29018
law 29104
subst 29020 29012 28979 29103 29105
+ 1 29015
= 29016 29107
= 29014 1
* 51 7815
+ 16020 29110
* 51 11173
+ 16020 29112
= 29113 1
+ 51 29110
+ 51 29112
= 29116 302
spec 56 7815 3649
refl 29115
law 29119
subst 29117 29110 7815 29118 29120
+ 1 29112
= 29113 29122
refl 29111
law 29124
subst 29123 16020 51 16021 29125
subst 29114 29115 28973 29121 29126
* 51 302
+ 16020 55
= 29128 29129
spec 20851 51 20852
spec 29130 7815 29131
subst 29109 29111 28973 29127 29132
refl 29013
law 29134
subst 29108 29011 28973 29133 29135
subst 29017 29018 28980 29106 29136
* 28975 1
+ 55 10642
= 29138 29139
spec 7935 7924 7936
spec 29140 28973 29141
subst 28978 29013 28980 29137 29142
subst 28978 28980 28967 29010 29143
* 28972 473
* 28975 28956
= 29146 29138
= 28956 1
+ 7815 51
= 11175 11923
spec 15 7815 3649
spec 29150 51 29151
s 7815
+ 11173 51
= 1 29154
= 29154 1
+ 7815 0
s 29157
+ 11173 0
s 29159
= 29160 193
add0 7815
law 29162
refl 29158
law 29164
subst 29161 29157 7815 29163 29165
addS 7815 0
law 29167
subst 29156 29158 29153 29166 29168
refl 29149
law 29170
subst 29155 29149 29153 29169 29171
= 28956 193
refl 473
law 29174
subst 29173 70 7815 11188 29175
subst 29148 29153 29149 29172 29176
subst 29148 29149 28973 29152 29177
refl 29145
law 29179
subst 29147 473 28973 29178 29180
* 1 28956
= 28969 29182
= 28968 1
+ 7924 51
spec 29024 51 29025
s 7924
+ 10636 51
= 1 29188
= 29188 1
+ 7924 0
s 29191
+ 10636 0
s 29193
= 29194 193
add0 7924
law 29196
refl 29192
law 29198
subst 29195 29191 7924 29197 29199
addS 7924 0
law 29201
subst 29190 29192 29187 29200 29202
refl 29185
law 29204
subst 29189 29185 29187 29203 29205
= 28968 193
refl 478
law 29208
subst 29207 69 7924 10653 29209
subst 29184 29187 29185 29206 29210
subst 29184 29185 28972 29186 29211
refl 479
law 29213
subst 29183 478 28972 29212 29214
subst 28971 29145 28974 29181 29215
subst 28971 28974 28967 29144 29216
subst 28970 479 28967 29217 29214
+ 28966 51
+ 11173 10636
+ 28981 29220
+ 29221 51
= 29222 1
+ 51 28965
+ 28964 29224
+ 28981 302
+ 51 28990
= 29226 29227
* 17 27752
+ 29229 8
+ 29229 1
+ 5 29231
= 29230 29232
all 29233
spec 34 28964 3649
spec 29234 51 29235
spec 29228 28965 29236
+ 28965 51
+ 28964 29238
+ 29220 51
+ 28981 29240
= 29241 28990
= 29240 1
+ 7815 28972
+ 11173 302
= 29245 29006
spec 28998 51 28999
spec 29246 7924 29247
+ 7815 29185
+ 11173 29188
= 29250 11175
refl 29249
law 29252
subst 29251 29185 28972 29186 29253
+ 29220 1
+ 11173 10638
= 29255 29256
+ 20248 5
+ 29258 1
= 29259 28994
all 29260
spec 23 7815 3649
spec 29261 7924 29262
spec 29257 51 29263
subst 29243 29249 29244 29254 29264
subst 29243 29244 29224 29248 29265
refl 29239
law 29267
subst 29242 29238 29224 29266 29268
+ 29221 1
+ 28981 29255
= 29270 29271
+ 29229 5
+ 29273 1
= 29274 29230
all 29275
spec 23 28964 3649
spec 29276 28965 29277
spec 29272 51 29278
subst 29223 29239 29225 29269 29279
subst 29223 29225 28967 29237 29280
s 28966
= 1 29222
+ 28966 0
s 29284
+ 29221 0
s 29286
= 29287 193
add0 28966
law 29289
refl 29285
law 29291
subst 29288 29284 28966 29290 29292
addS 28966 0
law 29294
subst 29223 29285 29282 29293 29295
refl 29219
law 29297
subst 29283 29219 29282 29296 29298
= 28960 193
= 28959 1
* 1 7924
+ 29302 5
+ 1 29303
* 17 29304
* 5 10636
+ 29306 17
+ 5 29307
* 112 29308
= 29309 1
* 17 29303
+ 70 29311
* 112 29307
+ 148 29313
= 29314 1
+ 7815 29311
+ 11173 29313
= 29317 11175
= 29313 1
* 17 29302
+ 29320 69
* 112 29306
+ 29322 419
= 29323 1
+ 28964 69
+ 28981 419
= 29326 28990
refl 29325
law 29328
subst 29327 69 7924 10653 29329
+ 1 419
= 29323 29331
= 29322 1
* 17 7924
* 1 29334
* 5 28362
= 29336 59
= 28362 1
* 7924 17
spec 10644 17 10645
* 69 17
= 28368 10650
refl 29341
law 29343
subst 29342 69 7924 10653 29344
= 1 28368
spec 10660 17 10666
subst 29346 29341 29334 29347 29344
subst 29338 29341 29339 29345 29348
subst 29338 29339 28963 29340 29349
refl 29335
law 29351
subst 29337 29334 28963 29350 29352
* 7815 7924
spec 11181 7924 11183
* 70 7924
* 148 10636
= 29357 27729
refl 29356
law 29359
subst 29358 70 7815 11188 29360
= 1 29357
spec 7446 7924 11193
subst 29362 29356 29320 29363 29360
subst 29333 29356 29354 29361 29364
subst 29333 29354 29335 29355 29365
subst 29333 29335 28964 29353 29366
refl 29321
law 29368
subst 29332 29320 28964 29367 29369
subst 29324 29325 28979 29330 29370
+ 29306 1
* 112 29372
+ 29322 324
= 29373 29374
spec 10687 29302 10688
spec 29375 5 29376
subst 29319 29321 28979 29371 29377
refl 29316
law 29379
subst 29318 29311 28979 29378 29380
+ 1 29313
= 29314 29382
refl 29312
law 29384
subst 29383 70 7815 11188 29385
subst 29315 29316 28985 29381 29386
spec 10713 29303 11207
subst 29310 29312 28985 29387 29388
subst 29310 28985 28966 29001 29389
= 28959 324
= 28958 1
+ 29303 1
+ 29307 5
= 29394 1
+ 29302 13
+ 29306 8
+ 5 29372
= 29397 29398
* 17 12730
+ 29400 8
+ 29400 1
+ 5 29402
= 29401 29403
all 29404
spec 34 29302 3649
spec 29405 1 29406
spec 29399 5 29407
+ 29302 8
+ 29306 18
= 29410 29372
refl 29409
law 29412
subst 29411 8 13 27344 29413
+ 29307 1
+ 29306 25
= 29415 29416
+ 29400 5
+ 29418 1
= 29419 29401
all 29420
spec 23 29302 3649
spec 29421 5 29422
spec 29417 1 29423
subst 29395 29409 29396 29414 29424
subst 29395 29396 29304 29408 29425
= 28958 13
= 28957 1
* 5 28973
* 17 28976
= 29430 1
+ 5 29302
spec 7919 29302 7920
* 5 7815
+ 10698 29434
* 17 11173
+ 10700 29436
= 29437 1
+ 5 29434
+ 17 29436
= 29440 25
= 29436 1
* 64 17
spec 20915 17 20916
* 59 17
* 69 112
= 29446 10650
refl 29445
law 29448
subst 29447 59 64 20951 29449
= 1 29446
spec 84 17 20956
subst 29451 29445 29434 29452 29449
subst 29442 29445 29443 29450 29453
subst 29442 29443 29302 29444 29454
refl 29439
law 29456
subst 29441 29434 29302 29455 29457
+ 1 29436
= 29437 29459
refl 29435
law 29461
subst 29460 10698 5 10704 29462
subst 29438 29439 29432 29458 29463
spec 10710 7815 10716
subst 29431 29435 29432 29464 29465
subst 29431 29432 29303 29433 29466
= 28957 70
refl 474
law 29469
subst 29468 473 28973 29178 29470
subst 29428 29429 29303 29467 29471
refl 475
law 29473
subst 29427 474 29303 29472 29474
subst 29392 29393 29304 29426 29475
refl 476
law 29477
subst 29391 475 29304 29476 29478
subst 29301 29305 28966 29390 29479
refl 477
law 29481
subst 29300 476 28966 29480 29482
subst 28961 29282 29219 29299 29483
subst 28961 29219 28967 29281 29484
subst 28961 28967 479 29218 29485
gen 29486
gen 29487
gen 29488
mp 483 28955 29489
intro 29490
* 23978 5
* 24583 1
s 29493
= 29492 29494
imp 29495 89
all 29496
imp 29497 89
imp 29498 89
all 29499
imp 29500 89
= 58 435
imp 29502 89
all 29503
spec 25333 193 3649
spec 306 1 3649
mp 306 29505 29506
imp 706 186
imp 15845 29508
spec 28625 17 28626
spec 29509 112 29510
+ 193 5
= 29512 17
spec 492 5 3649
+ 6 17
= 29515 1
+ 51 13
+ 168 5
= 1 29518
= 29518 1
+ 9569 5
= 29521 1
+ 51 18
= 29523 302
refl 13673
law 29525
subst 29524 8 13 27344 29526
+ 9569 1
+ 51 25
= 29528 29529
spec 13675 5 13676
spec 29530 1 29531
subst 29522 13673 29517 29527 29532
= 29518 13
= 168 1
spec 7919 51 7920
= 1 2905
= 2905 1
= 9597 193
refl 7956
law 29540
subst 29539 7955 5 18525 29541
addS 5 0
law 29543
subst 29538 7956 6 29542 29544
refl 7902
law 29546
subst 29537 7902 6 29545 29547
subst 29535 7902 7915 29536 29548
refl 7
law 29550
subst 29534 6 7915 29549 29551
subst 29520 13672 29517 29533 29552
subst 29519 7 29517 29553 29551
+ 302 5
spec 13675 1 13676
spec 13674 5 29556
= 29515 42
refl 29512
law 29559
subst 29558 193 302 7969 29560
subst 29516 29555 29517 29557 29561
subst 29516 29517 7 29554 29562
subst 29516 7 17 3649 29563
mp 29513 29514 29564
intro 29565
mp 494 29511 29566
mp 1780 29567 3649
mp 2379 29507 29568
* 25475 5
s 28878
= 29570 29571
imp 29572 89
all 29573
imp 29574 89
imp 29575 89
all 29576
imp 29577 89
* 23978 1
* 23977 23977
* 23977 29580
s 29581
= 29579 29582
imp 29583 89
all 29584
= 302 23977
imp 29586 89
all 29587
imp 29588 89
spec 417 451 3649
spec 18902 435 18903
mp 18892 29591 9392
mp 25380 29592 3649
mp 29589 29590 29593
* 634 761
s 29595
* 29596 5
s 28863
= 29597 29598
imp 29599 89
all 29600
imp 29601 89
imp 29602 89
all 29603
imp 29604 89
* 632 25474
* 11910 29606
+ 29607 5
* 25475 29608
= 29609 29571
imp 29610 89
all 29611
imp 29612 89
* 369 23977
* 2779 29614
+ 29615 1
spec 29603 29616 3649
* 23978 29616
* 24583 29615
s 29619
= 29618 29620
spec 29611 29615 3649
= 29609 1
* 23978 29615
+ 29624 29579
* 25475 29607
+ 29626 29570
= 29627 1
+ 29624 29582
* 25474 25474
* 25474 29630
s 29631
+ 29626 29632
= 29633 1
* 584 29615
s 29635
+ 29624 29636
* 24521 29607
s 29638
+ 29626 29639
= 29640 1
+ 23978 584
* 29642 29615
s 29643
+ 25475 24521
* 29645 29607
s 29646
* 1 29607
s 29648
= 29647 29649
= 1 24612
= 24612 1
+ 369 168
* 29653 583
s 29654
+ 632 369
* 29656 590
s 29657
= 29658 1
+ 23977 584
s 29660
= 1 29645
+ 25475 1
+ 25474 1
s 29664
= 29663 29665
spec 11 23977 3649
spec 29666 584 29667
refl 29642
law 29669
subst 29662 29642 29661 29668 29670
= 29658 193
* 29656 1
+ 642 374
= 29673 29674
+ 634 5
* 29676 1
+ 19029 59
= 29677 29678
all 29679
spec 80 369 3649
spec 29680 168 29681
spec 29675 583 29682
refl 29655
law 29684
subst 29672 29654 29660 29683 29685
subst 29659 29661 29642 29671 29686
s 7488
= 24612 29688
s 1465
= 1 29656
addS 369 17
law 29692
refl 29653
law 29694
subst 29691 29653 29690 29693 29695
= 634 193
+ 632 112
= 1 29698
refl 1465
law 29700
subst 29699 1465 127 3649 29701
refl 632
law 29703
subst 29697 127 1465 29702 29704
subst 6796 29690 29653 29696 29705
refl 24583
law 29707
subst 29689 632 29653 29706 29708
subst 29652 29655 29642 29687 29709
subst 29651 24583 29642 29710 29708
refl 29644
law 29712
subst 29650 29642 24583 29711 29713
+ 29624 29635
s 29715
+ 29626 29638
s 29717
= 29718 193
= 1 29646
* 29645 1
* 25475 1
* 24521 1
+ 29722 29723
= 29721 29724
+ 29596 5
* 29726 1
* 29596 1
+ 29728 59
= 29727 29729
all 29730
spec 80 23978 3649
spec 29731 584 29732
spec 29725 29615 29733
refl 29643
law 29735
subst 29720 29643 29715 29734 29736
refl 29716
law 29738
subst 29719 29715 29643 29737 29739
addS 29624 29635
law 29741
subst 29641 29716 29644 29740 29742
subst 29641 29644 29620 29714 29743
+ 29626 193
= 29633 29745
= 1 29638
= 29638 1
* 168 2779
* 583 29614
* 29749 29750
* 590 29606
* 1 29752
= 29753 29631
* 369 11910
= 1 29755
= 29755 1
* 369 267
* 632 23742
= 29759 642
refl 29758
law 29761
subst 29760 267 583 3649 29762
+ 29306 11173
+ 7924 29764
+ 5 29765
= 1 29759
= 29759 1
+ 5 7924
* 8598 29769
* 6773 27733
= 29771 1
+ 29769 29764
+ 27733 1
+ 17 10638
= 29774 29775
spec 27096 7924 27097
spec 29776 29764 29777
* 51 29769
* 112 29769
+ 29779 29780
* 51 27733
* 127 27733
+ 29782 29783
= 29784 1
+ 29769 29780
+ 27733 29783
= 29787 29774
= 29783 1
+ 11173 29306
+ 1 20248
= 28995 29791
spec 15 11173 3649
spec 29792 29306 29793
* 112 7924
+ 148 29795
* 127 10636
+ 146 29797
= 29798 1
+ 11173 29795
+ 20248 29797
= 29801 28995
= 29797 1
* 5 419
* 17 3728
= 29805 70
refl 29804
law 29807
subst 29806 419 10636 28069 29808
* 11173 17
* 20248 1
* 17 10684
= 29811 29812
spec 7447 112 7448
spec 29813 17 29814
* 148 17
* 146 112
= 29817 10650
refl 29816
law 29819
subst 29818 148 11173 12261 29820
= 1 29817
* 146 1
* 127 70
= 29823 29824
spec 20697 5 20698
spec 29825 17 29826
subst 29822 29816 29795 29827 29820
subst 29803 29816 29810 29821 29828
subst 29803 29810 29804 29815 29829
subst 29803 29804 29306 29809 29830
refl 29800
law 29832
subst 29802 29795 29306 29831 29833
+ 1 29797
= 29798 29835
refl 29796
law 29837
subst 29836 148 11173 12261 29838
subst 29799 29800 29790 29834 29839
* 127 25
+ 146 10684
= 29841 29842
* 435 8
+ 5881 3947
= 29844 29845
all 29846
spec 74 112 3649
spec 29847 5 29848
spec 29843 7924 29849
subst 29789 29796 29790 29840 29850
subst 29789 29790 29764 29794 29851
refl 29786
law 29853
subst 29788 29780 29764 29852 29854
+ 1 29783
= 29784 29856
= 29782 1
+ 233 10732
+ 7923 10735
= 29860 1
+ 5 10732
+ 17 10735
= 29863 25
refl 29862
law 29865
subst 29864 10732 7924 10770 29866
+ 1 10735
= 29860 29868
refl 29859
law 29870
subst 29869 233 5 7928 29871
subst 29861 29862 29769 29867 29872
spec 28463 7924 28464
subst 29858 29859 29769 29873 29874
refl 29781
law 29876
subst 29857 29779 29769 29875 29877
subst 29785 29786 29773 29855 29878
spec 12273 29769 12274
subst 29772 29781 29773 29879 29880
subst 29772 29773 29766 29778 29881
* 8598 267
* 6773 23742
= 29884 12271
= 23742 1
* 9569 5
* 8598 17
= 29888 1
+ 233 69
+ 7923 419
= 29891 1
+ 5 69
+ 17 419
= 29894 25
refl 29893
law 29896
subst 29895 69 7924 10653 29897
= 29891 29331
refl 29890
law 29900
subst 29899 233 5 7928 29901
subst 29892 29893 29769 29898 29902
= 28537 28540
spec 7935 17 7936
spec 29904 5 29905
subst 29889 29890 29769 29903 29906
= 23742 7815
refl 267
law 29909
subst 29908 168 9569 9610 29910
subst 29886 29887 29769 29907 29911
refl 29883
law 29913
subst 29885 267 29769 29912 29914
* 1 23742
= 29759 29916
subst 29917 369 8598 8617 29762
subst 29768 29883 29770 29915 29918
subst 29768 29770 29766 29882 29919
subst 29767 29758 29766 29920 29762
* 9569 12247
+ 17 20248
* 8598 29923
= 29924 1
+ 7924 29306
+ 12247 29926
+ 10636 29400
+ 29923 29928
= 29929 1
+ 11173 29926
+ 5 29931
+ 20248 29928
+ 17 29933
= 29934 25
= 29933 1
+ 7924 29790
+ 20248 29400
+ 10636 29938
= 29939 10638
refl 29937
law 29941
subst 29940 29790 29764 29794 29942
+ 20248 10638
+ 10636 28995
= 29944 29945
+ 20213 8
+ 20213 1
+ 5 29948
= 29947 29949
all 29950
spec 34 11173 3649
spec 29951 7924 29952
spec 29946 29306 29953
subst 29936 29937 29765 29943 29954
refl 29932
law 29956
subst 29935 29931 29765 29955 29957
+ 29923 1
+ 17 28995
= 29959 29960
spec 27096 11173 27097
spec 29961 29926 29962
subst 29930 29932 29766 29958 29963
* 51 12247
* 17 12247
+ 29965 29966
* 51 29923
* 112 29923
+ 29968 29969
= 29970 1
+ 12247 29966
+ 29923 29969
= 29973 29959
= 29969 1
+ 69 29436
* 112 20248
+ 419 29977
= 29978 1
+ 7924 29436
+ 10636 29977
= 29981 10638
= 29977 1
* 7924 112
spec 10644 112 10645
* 419 127
= 29986 12258
refl 29446
law 29988
subst 29987 69 7924 10653 29989
= 1 29986
spec 10660 112 10666
subst 29991 29446 29436 29992 29989
subst 29983 29446 29984 29990 29993
subst 29983 29984 29306 29985 29994
refl 29980
law 29996
subst 29982 29436 29306 29995 29997
+ 1 29977
= 29978 29999
refl 29976
law 30001
subst 30000 69 7924 10653 30002
subst 29979 29980 29926 29998 30003
spec 10682 11173 10689
subst 29975 29976 29926 30004 30005
refl 29972
law 30007
subst 29974 29966 29926 30006 30008
+ 1 29969
= 29970 30010
= 29968 1
+ 233 29112
* 51 20248
+ 7923 30014
= 30015 1
+ 5 29112
+ 17 30014
= 30018 25
spec 56 11173 3649
refl 30017
law 30021
subst 30019 29112 11173 30020 30022
+ 1 30014
= 30015 30024
refl 30013
law 30026
subst 30025 233 5 7928 30027
subst 30016 30017 12247 30023 30028
spec 28463 11173 28464
subst 30012 30013 12247 30029 30030
refl 29967
law 30032
subst 30011 29965 12247 30031 30033
subst 29971 29972 29927 30009 30034
spec 29904 12247 29905
subst 29925 29967 29927 30035 30036
subst 29925 29927 29766 29964 30037
* 9569 2779
* 8598 11910
= 30040 28537
refl 30039
law 30042
subst 30041 2779 12247 12281 30043
* 1 11910
= 29755 30045
refl 29749
law 30047
subst 30046 168 9569 9610 30048
subst 29757 30039 29922 30044 30049
subst 29757 29922 29766 30038 30050
subst 29757 29766 29758 29921 30051
subst 29757 29758 23977 29763 30052
subst 29756 29749 23977 30053 30048
* 25474 1
= 30055 29631
= 1 29752
= 29752 1
* 583 369
* 30059 23977
* 590 632
* 30061 25474
* 1 25474
= 30062 30063
spec 7489 369 7490
refl 30060
law 30066
subst 30064 30059 23977 30065 30067
= 1 30062
* 30061 1
* 590 642
= 30070 30071
spec 7520 369 7521
spec 30072 23977 30073
subst 30069 30060 29750 30074 30067
subst 30058 30060 29580 30068 30075
refl 29750
law 30077
subst 30057 29750 29580 30076 30078
refl 29581
law 30080
subst 30056 29580 29750 30079 30081
subst 29754 23977 29749 30054 30082
* 11910 1
* 24521 30084
* 29755 7487
= 30085 30086
* 24567 59
* 639 7430
= 30088 30089
all 30090
* 10210 59
* 1386 70
= 30092 30093
all 30094
all 30095
spec 425 168 3649
spec 30096 583 30097
spec 30091 2779 30098
spec 30087 29614 30099
subst 29748 29751 29581 30083 30100
refl 29635
law 30102
subst 29747 29635 29581 30101 30103
refl 29629
law 30105
subst 29746 29581 29635 30104 30106
subst 29634 29637 29620 29744 30107
+ 29626 1
= 29627 30109
refl 29625
law 30111
subst 30110 29579 29582 3649 30112
subst 29628 29629 29620 30108 30113
+ 29607 1
* 25475 30115
+ 29626 29722
= 30116 30117
* 29596 8
+ 29597 29728
= 30119 30120
all 30121
spec 74 23978 3649
spec 30122 29615 30123
spec 30118 1 30124
subst 29623 29625 29620 30114 30125
mp 29621 29622 30126
intro 30127
mp 29613 29617 30128
intro 30129
mp 29605 3649 30130
intro 30131
gen 30132
mp 29585 29594 30133
intro 30134
dne 30135
mp 29578 3649 30136
intro 30137
gen 30138
mp 29504 29569 30139
intro 30140
dne 30141
mp 29501 3649 30142
intro 30143
gen 30144
mp 449 3649 30145
intro 30146
dne 30147
intro 30148
intro 30149
intro 30150
intro 30151
gen 30152
gen 30153
gen 30154
gen 30155
mp 472 29491 30156
intro 30157
* 3728 69
= 30159 1
* 112 83
* 112 69
* 127 30162
= 30163 1
* 112 20914
* 146 148
= 1 30166
spec 29825 70 29826
refl 421
law 30169
subst 30167 421 30165 30168 30170
= 30163 10684
= 30162 1
* 17 148
= 1 30174
= 30174 1
= 30174 70
refl 20914
law 30178
subst 30177 70 7815 11188 30179
subst 30176 29434 29302 29455 30180
subst 30175 20914 29302 30181 30179
* 17 64
= 29795 1
* 1 69
= 29804 59
refl 30185
law 30187
subst 30186 69 7924 10653 30188
* 7815 5
spec 11181 5 11183
* 70 5
= 29816 7815
refl 30192
law 30194
subst 30193 70 7815 11188 30195
= 1 29816
spec 7446 5 11193
subst 30197 30192 30183 30198 30195
subst 30184 30192 30190 30196 30199
subst 30184 30190 30185 30191 30200
subst 30184 30185 29302 30189 30201
= 30162 324
refl 83
law 30204
subst 30203 59 64 20951 30205
subst 30173 30183 29302 30202 30206
subst 30173 29302 20914 30182 30207
refl 30161
law 30209
subst 30172 83 20914 30208 30210
subst 30164 30165 421 30171 30211
spec 28377 59 28378
subst 30160 30161 421 30212 30213
gen 30214
gen 30215
gen 30216
gen 30217
mp 426 30158 30218
intro 30219
spec 408 1 3649
mp 315 30221 3649
* 17 28962
s 30223
= 1413 30224
imp 30225 89
all 30226
imp 30227 89
s 59
* 6 30229
= 30230 412
spec 30226 30229 3649
s 64
* 193 30233
* 1 1
* 1 30235
s 30236
= 30234 30237
subst 3733 5 193 3649 3945
* 6 5
s 30240
* 24213 30241
= 30242 1
+ 30235 30236
+ 30235 30244
+ 30235 30245
+ 1 30246
+ 1 30247
+ 1 30248
+ 51 30249
+ 51 30250
* 193 193
* 193 30252
s 30253
* 6 6
* 6 30255
s 30256
= 1 30257
= 30257 1
+ 30250 51
+ 410 411
+ 410 30261
+ 410 30262
+ 5 30263
+ 5 30264
+ 5 30265
+ 51 30266
+ 30267 51
= 30268 1
+ 30249 51
+ 51 30270
+ 30266 51
+ 51 30272
= 30273 302
= 30272 1
+ 51 30248
+ 1 30276
spec 28493 30248 28495
+ 30248 51
+ 1 30279
+ 30265 51
+ 5 30281
= 30282 8
= 30281 1
+ 51 30247
+ 1 30285
spec 28493 30247 28495
+ 30247 51
+ 1 30288
+ 30264 51
+ 5 30290
= 30291 8
= 30290 1
+ 51 30246
+ 1 30294
spec 28493 30246 28495
+ 30246 51
+ 1 30297
+ 30263 51
+ 5 30299
= 30300 8
= 30299 1
+ 51 30245
+ 30235 30303
+ 410 302
+ 410 1
+ 51 30306
= 30305 30307
+ 28962 8
+ 28962 1
+ 5 30310
= 30309 30311
all 30312
spec 34 30235 3649
spec 30313 51 30314
spec 30308 30245 30315
+ 30245 51
+ 30235 30317
+ 30262 51
+ 410 30319
= 30320 30306
= 30319 1
+ 51 30244
+ 30235 30323
spec 30308 30244 30315
+ 30244 51
+ 30235 30326
+ 30261 51
+ 410 30328
= 30329 30306
= 30328 1
+ 51 30236
+ 30235 30332
spec 30308 30236 30315
+ 30236 51
+ 30235 30335
+ 411 51
+ 410 30337
= 30338 30306
+ 411 1
+ 1 411
= 30340 30341
spec 15 30236 3649
spec 30342 51 30343
refl 30336
law 30345
subst 30339 30335 30332 30344 30346
+ 30261 1
+ 410 30340
= 30348 30349
+ 28962 5
+ 30351 1
= 30352 30309
all 30353
spec 23 30235 3649
spec 30354 30236 30355
spec 30350 51 30356
subst 30331 30336 30333 30347 30357
subst 30331 30333 30323 30334 30358
refl 30327
law 30360
subst 30330 30326 30323 30359 30361
+ 30262 1
+ 410 30348
= 30363 30364
spec 30354 30244 30355
spec 30365 51 30366
subst 30322 30327 30324 30362 30367
subst 30322 30324 30303 30325 30368
refl 30318
law 30370
subst 30321 30317 30303 30369 30371
+ 30263 1
+ 410 30363
= 30373 30374
spec 30354 30245 30355
spec 30375 51 30376
subst 30302 30318 30304 30372 30377
subst 30302 30304 30294 30316 30378
refl 30298
law 30380
subst 30301 30297 30294 30379 30381
+ 30264 1
+ 5 30373
= 30383 30384
spec 22 30246 27137
spec 30385 51 30386
subst 30293 30298 30295 30382 30387
subst 30293 30295 30285 30296 30388
refl 30289
law 30390
subst 30292 30288 30285 30389 30391
+ 30265 1
+ 5 30383
= 30393 30394
spec 22 30247 27137
spec 30395 51 30396
subst 30284 30289 30286 30392 30397
subst 30284 30286 30276 30287 30398
refl 30280
law 30400
subst 30283 30279 30276 30399 30401
+ 30266 1
+ 5 30393
= 30403 30404
spec 22 30248 27137
spec 30405 51 30406
subst 30275 30280 30277 30402 30407
subst 30275 30277 30250 30278 30408
refl 30271
law 30410
subst 30274 30270 30250 30409 30411
+ 30267 1
+ 51 30403
= 30413 30414
spec 13675 30249 13676
spec 30415 51 30416
subst 30269 30271 30251 30412 30417
s 30250
= 1 30268
+ 30250 0
s 30421
+ 30267 0
s 30423
= 30424 193
add0 30250
law 30426
refl 30422
law 30428
subst 30425 30421 30250 30427 30429
addS 30250 0
law 30431
subst 30269 30422 30419 30430 30432
refl 30260
law 30434
subst 30420 30260 30419 30433 30435
= 30257 193
= 30256 1
+ 1 30235
+ 1 30439
+ 51 30440
* 302 30441
+ 5 410
+ 5 30443
+ 51 30444
* 7915 30445
= 30446 1
+ 1 30245
+ 30441 30448
+ 5 30262
+ 30445 30450
= 30451 1
+ 30440 30448
+ 51 30453
+ 30444 30450
+ 51 30455
= 30456 302
= 30455 1
+ 30439 30448
+ 1 30459
+ 30443 30450
+ 5 30461
= 30462 8
= 30461 1
+ 30235 30448
+ 1 30465
+ 410 30450
+ 5 30467
= 30468 8
+ 410 8
+ 5 30306
= 30470 30471
spec 30313 1 30314
spec 30472 30245 30473
refl 30466
law 30475
subst 30469 30465 30247 30474 30476
+ 30443 1
= 30478 30471
spec 22 30235 27137
spec 30479 30448 30480
subst 30464 30466 30248 30477 30481
refl 30460
law 30483
subst 30463 30459 30248 30482 30484
+ 30444 1
+ 5 30478
= 30486 30487
spec 22 30439 27137
spec 30488 30448 30489
subst 30458 30460 30249 30485 30490
refl 30454
law 30492
subst 30457 30453 30249 30491 30493
+ 30445 1
+ 51 30486
= 30495 30496
spec 13675 30440 13676
spec 30497 30448 30498
subst 30452 30454 30250 30494 30499
* 51 30441
* 1 30441
+ 30501 30502
* 51 30445
* 5 30445
+ 30504 30505
= 30506 1
+ 30441 30502
+ 30445 30505
= 30509 30495
= 30505 1
* 1 30440
+ 52 30512
* 5 30444
+ 10698 30514
= 30515 1
+ 1 30512
+ 5 30514
= 30518 8
= 30514 1
* 1 30439
+ 30235 30521
* 5 30443
+ 410 30523
= 30524 30306
* 5 8
+ 410 59
= 30526 30527
spec 73 1 11119
spec 30528 30235 30529
refl 30522
law 30531
subst 30525 30521 30244 30530 30532
spec 30528 30439 30529
subst 30520 30522 30245 30533 30534
refl 30517
law 30536
subst 30519 30512 30245 30535 30537
+ 1 30514
= 30515 30539
refl 30513
law 30541
subst 30540 52 1 11112 30542
subst 30516 30517 30448 30538 30543
spec 11118 30440 11120
subst 30511 30513 30448 30544 30545
refl 30508
law 30547
subst 30510 30502 30448 30546 30548
+ 1 30505
= 30506 30550
= 30504 1
* 51 30440
+ 16020 30553
* 51 30444
+ 16020 30555
= 30556 1
+ 51 30553
+ 51 30555
= 30559 302
= 30555 1
* 51 30439
+ 55 30562
* 51 30443
+ 233 30564
= 30565 1
+ 1 30562
+ 5 30564
= 30568 8
= 30564 1
* 51 30235
+ 55 30571
* 51 410
+ 233 30573
= 30574 1
+ 1 30571
+ 5 30573
= 30577 8
spec 56 30235 3649
refl 30576
law 30580
subst 30578 30571 30235 30579 30581
+ 1 30573
= 30574 30583
refl 30572
law 30585
subst 30584 55 1 21335 30586
subst 30575 30576 30439 30582 30587
spec 20851 1 20852
spec 20850 30235 30589
subst 30570 30572 30439 30588 30590
refl 30567
law 30592
subst 30569 30562 30439 30591 30593
+ 1 30564
= 30565 30595
refl 30563
law 30597
subst 30596 55 1 21335 30598
subst 30566 30567 30440 30594 30599
spec 20850 30439 30589
subst 30561 30563 30440 30600 30601
refl 30558
law 30603
subst 30560 30553 30440 30602 30604
+ 1 30555
= 30556 30606
refl 30554
law 30608
subst 30607 16020 51 16021 30609
subst 30557 30558 30441 30605 30610
spec 29130 30440 29131
subst 30552 30554 30441 30611 30612
refl 30503
law 30614
subst 30551 30501 30441 30613 30615
subst 30507 30508 30449 30549 30616
spec 7934 30441 7937
subst 30447 30503 30449 30617 30618
subst 30447 30449 30250 30500 30619
* 302 30252
* 7915 30255
= 30622 7932
= 30255 1
* 302 302
* 7915 7915
= 30626 1
+ 302 30439
spec 13674 30439 29556
* 1 302
+ 29128 30630
* 51 7915
* 5 7915
+ 30632 30633
= 30634 1
+ 302 30630
+ 7915 30633
= 30637 13672
= 30633 1
+ 52 30235
+ 10698 410
+ 1 410
= 30641 30642
refl 30640
law 30644
subst 30643 52 1 11112 30645
spec 11118 1 11120
subst 30639 30640 30439 30646 30647
refl 30636
law 30649
subst 30638 30630 30439 30648 30650
+ 1 30633
= 30634 30652
= 30632 1
+ 16020 233
= 30655 1
+ 51 55
+ 51 233
= 30658 302
refl 30657
law 30660
subst 30659 55 1 21335 30661
+ 1 233
= 30655 30663
refl 29129
law 30665
subst 30664 16020 51 16021 30666
subst 30656 30657 302 30662 30667
spec 29130 1 29131
subst 30654 29129 302 30668 30669
refl 30631
law 30671
subst 30653 29128 302 30670 30672
subst 30635 30636 30628 30651 30673
spec 7934 302 7937
subst 30627 30631 30628 30674 30675
subst 30627 30628 30441 30629 30676
* 302 193
* 7915 6
= 30679 7932
refl 30678
law 30681
subst 30680 193 302 7969 30682
* 1 6
= 30255 30684
refl 30252
law 30686
subst 30685 193 302 7969 30687
subst 30624 30678 30625 30683 30688
subst 30624 30625 30441 30677 30689
refl 30621
law 30691
subst 30623 30252 30441 30690 30692
* 1 30255
= 30256 30694
refl 30253
law 30696
subst 30695 193 302 7969 30697
subst 30438 30621 30442 30693 30698
subst 30438 30442 30250 30620 30699
refl 30254
law 30701
subst 30437 30253 30250 30700 30702
subst 30259 30419 30260 30436 30703
subst 30259 30260 30251 30418 30704
subst 30258 30254 30251 30705 30702
+ 51 302
+ 51 30439
* 30707 30708
+ 51 7915
+ 51 30443
* 30710 30711
= 30712 1
+ 1 30448
+ 51 30714
+ 30708 30715
+ 5 30450
+ 51 30717
+ 30711 30718
= 30719 1
+ 30439 30715
+ 51 30721
+ 30443 30718
+ 51 30723
= 30724 302
= 30723 1
+ 30235 30715
+ 1 30727
+ 410 30718
+ 5 30729
= 30730 8
= 30729 1
+ 30235 30714
+ 51 30733
+ 410 30717
+ 51 30735
= 30736 302
= 30735 1
spec 30472 30448 30473
subst 30738 30466 30248 30477 30739
refl 30734
law 30741
subst 30737 30733 30248 30740 30742
spec 30308 30714 30315
subst 30732 30734 30276 30743 30744
refl 30728
law 30746
subst 30731 30727 30276 30745 30747
spec 30479 30715 30480
subst 30726 30728 30277 30748 30749
subst 30726 30277 30250 30278 30750
refl 30722
law 30752
subst 30725 30721 30250 30751 30753
+ 30711 1
+ 51 30478
= 30755 30756
spec 13675 30439 13676
spec 30757 30715 30758
subst 30720 30722 30251 30754 30759
* 51 30708
* 302 30708
+ 30761 30762
* 51 30711
* 7915 30711
+ 30764 30765
= 30766 1
+ 30708 30762
+ 30711 30765
= 30769 30755
= 30765 1
+ 1 30244
+ 30708 30772
+ 5 30261
+ 30711 30774
= 30775 1
+ 30439 30772
+ 51 30777
+ 30443 30774
+ 51 30779
= 30780 302
= 30779 1
+ 30235 30772
+ 1 30783
+ 410 30774
+ 5 30785
= 30786 8
spec 30472 30244 30473
refl 30784
law 30789
subst 30787 30783 30448 30788 30790
spec 30479 30772 30480
subst 30782 30784 30714 30791 30792
refl 30778
law 30794
subst 30781 30777 30714 30793 30795
spec 30757 30772 30758
subst 30776 30778 30715 30796 30797
* 1 30708
+ 30761 30799
* 5 30711
+ 30764 30801
= 30802 1
+ 30708 30799
+ 30711 30801
= 30805 30755
= 30801 1
+ 52 30521
+ 10698 30523
= 30809 1
+ 1 30521
+ 5 30523
= 30812 8
refl 30811
law 30814
subst 30813 30521 30244 30530 30815
+ 1 30523
= 30809 30817
refl 30808
law 30819
subst 30818 52 1 11112 30820
subst 30810 30811 30772 30816 30821
spec 11118 30439 11120
subst 30807 30808 30772 30822 30823
refl 30804
law 30825
subst 30806 30799 30772 30824 30826
+ 1 30801
= 30802 30828
= 30764 1
+ 16020 30562
+ 16020 30564
= 30832 1
+ 51 30562
+ 51 30564
= 30835 302
refl 30834
law 30837
subst 30836 30562 30439 30591 30838
= 30832 30595
refl 30831
law 30841
subst 30840 16020 51 16021 30842
subst 30833 30834 30708 30839 30843
spec 29130 30439 29131
subst 30830 30831 30708 30844 30845
refl 30800
law 30847
subst 30829 30761 30708 30846 30848
subst 30803 30804 30773 30827 30849
spec 7934 30708 7937
subst 30771 30800 30773 30850 30851
subst 30771 30773 30715 30798 30852
refl 30768
law 30854
subst 30770 30762 30715 30853 30855
+ 1 30765
= 30766 30857
refl 30763
law 30859
subst 30858 30761 30708 30846 30860
subst 30767 30768 30716 30856 30861
* 30710 1
+ 55 7932
= 30863 30864
spec 7935 302 7936
spec 30865 30708 30866
subst 30713 30763 30716 30862 30867
subst 30713 30716 30251 30760 30868
* 193 1
s 30870
* 30707 30871
* 30710 30241
= 30873 30863
= 30241 1
+ 30439 51
+ 30443 51
= 30877 1
+ 51 30235
+ 1 30879
spec 28493 30235 28495
+ 30235 51
+ 1 30882
+ 410 51
+ 5 30884
= 30885 8
= 30306 30642
spec 15 30235 3649
spec 30887 51 30888
refl 30883
law 30890
subst 30886 30882 30879 30889 30891
spec 30479 51 30480
subst 30878 30883 30880 30892 30893
subst 30878 30880 30708 30881 30894
s 30439
= 1 30877
+ 30439 0
s 30898
+ 30443 0
s 30900
= 30901 193
add0 30439
law 30903
refl 30899
law 30905
subst 30902 30898 30439 30904 30906
addS 30439 0
law 30908
subst 30878 30899 30896 30907 30909
refl 30876
law 30911
subst 30897 30876 30896 30910 30912
= 30241 193
= 30240 1
* 302 1
* 7915 5
= 30917 1
+ 55 30235
+ 233 410
= 30920 30642
refl 30919
law 30922
subst 30921 55 1 21335 30923
spec 7934 1 7937
subst 30918 30919 30439 30924 30925
= 30240 64
refl 30870
law 30928
subst 30927 193 302 7969 30929
subst 30915 30916 30439 30926 30930
refl 30871
law 30932
subst 30914 30870 30439 30931 30933
subst 30875 30896 30876 30913 30934
subst 30875 30876 30708 30895 30935
refl 30872
law 30937
subst 30874 30871 30708 30936 30938
* 1 30241
= 30242 30940
s 193
= 24213 1
+ 302 51
+ 7915 51
= 30945 1
+ 51 7898
+ 51 7902
= 30948 302
refl 30947
law 30950
subst 30949 7898 302 7943 30951
spec 13674 51 29556
subst 30946 30947 30707 30952 30953
s 302
= 1 30945
+ 302 0
s 30957
+ 7915 0
s 30959
= 30960 193
add0 302
law 30962
refl 30958
law 30964
subst 30961 30957 302 30963 30965
addS 302 0
law 30967
subst 30946 30958 30955 30966 30968
refl 30944
law 30970
subst 30956 30944 30955 30969 30971
= 24213 193
refl 30942
law 30974
subst 30973 193 302 7969 30975
subst 30943 30955 30944 30972 30976
subst 30943 30944 30707 30954 30977
* 30942 30871
refl 30979
law 30980
subst 30941 30942 30707 30978 30981
subst 30243 30872 30709 30939 30982
subst 30243 30709 30251 30869 30983
subst 30243 30251 30254 30706 30984
subst 30238 193 5 30239 30985
mp 30231 30232 30986
intro 30987
mp 30228 3649 30988
intro 30989
gen 30990
mp 196 30222 30991
intro 30992
dne 30993
intro 30994
gen 30995
mp 418 30220 30996
intro 30997
spec 12350 1 12351
mp 315 30999 3649
mp 12348 31000 16811
intro 31001
mp 192 16823 31002
intro 31003
gen 31004
mp 409 30998 31005
intro 31006
imp 396 89
all 31008
= 25857 17
imp 31010 89
all 31011
imp 31012 89
imp 31013 89
imp 687 31014
imp 31015 89
imp 31016 89
all 31017
imp 31018 89
spec 386 7970 3649
spec 31019 17 31020
imp 695 89
all 31022
imp 31023 89
spec 31022 1 3649
imp 25864 695
* 452 1
+ 31027 5
= 31028 583
imp 31029 89
all 31030
imp 31031 89
imp 31032 89
imp 23707 31033
imp 31034 89
imp 31035 23716
all 31036
= 389 590
imp 31038 89
all 31039
imp 31040 89
imp 31041 89
imp 257 31042
imp 31043 89
= 590 259
imp 31045 89
all 31046
imp 31047 89
imp 31048 89
imp 257 31049
imp 31050 89
imp 31044 31051
all 31052
all 31053
spec 400 112 3649
spec 31054 17 31055
spec 31037 5 31056
spec 31026 1 31057
mp 396 31058 3649
mp 266 31025 31059
intro 31060
mp 31024 3649 31061
intro 31062
gen 31063
mp 31009 31021 31064
intro 31065
dne 31066
gen 31067
gen 31068
gen 31069
mp 407 31007 31070
intro 31071
mp 395 3649 26003
intro 31073
dne 31074
mp 257 3649 31075
mp 393 3649 3649
intro 31077
intro 31078
mp 395 3649 31079
intro 31080
dne 31081
spec 535 1 3649
= 1 26016
subst 31084 389 127 3649 26024
subst 10209 389 259 26025 31085
mp 260 31083 31086
intro 31087
mp 537 3649 31088
intro 31089
gen 31090
mp 392 31082 31091
intro 31092
dne 31093
mp 263 31076 31094
intro 31095
intro 31096
gen 31097
gen 31098
gen 31099
gen 31100
mp 401 31072 31101
intro 31102
= 375 168
imp 31104 89
all 31105
imp 31106 89
imp 31107 89
imp 373 31108
imp 31109 89
imp 31110 89
all 31111
imp 31112 89
imp 385 31113
all 31114
= 7 168
imp 31116 89
all 31117
imp 31118 89
+ 1413 5
= 31120 0
imp 31121 89
all 31122
imp 31123 89
imp 31124 89
imp 31119 31125
imp 31126 89
imp 31127 89
all 31128
imp 31129 89
ind 385
+ 58 0
= 31132 0
imp 31133 89
all 31134
imp 31135 89
imp 31136 89
imp 306 31137
imp 31138 89
spec 31128 0 3649
mp 306 3649 29506
* 193 0
+ 31142 0
= 31143 0
spec 31134 0 3649
* 6 0
+ 31146 0
= 31147 1
mul0 193
law 31149
add0 31142
law 31151
subst 31148 31142 0 31150 31152
mp 31144 31145 31153
intro 31154
mp 31136 31141 31155
intro 31156
mp 31139 31140 31157
intro 31158
mp 31130 31131 31159
+ 642 5
= 31161 369
imp 31162 89
all 31163
imp 31164 89
imp 31165 89
imp 9391 31166
imp 31167 89
imp 31168 89
all 31169
imp 31170 89
mp 379 3649 3649
intro 31172
intro 31173
mp 381 3649 31174
intro 31175
dne 31176
+ 19029 5
= 31178 632
imp 31179 89
all 31180
imp 31181 89
imp 31182 89
imp 28730 31183
imp 31184 89
imp 31185 89
all 31186
imp 31187 89
= 6 369
imp 31189 89
= 17420 632
imp 31191 89
all 31192
imp 31193 89
+ 642 168
= 31195 369
imp 31196 89
all 31197
imp 31198 89
imp 31199 89
imp 31194 31200
imp 31201 89
spec 31186 6 3649
imp 29535 89
imp 31204 17480
imp 22766 31205
spec 210 6 3649
spec 31206 369 31207
mp 25214 31208 3649
mp 31190 31209 3649
mp 31194 3649 31210
+ 374 6
= 31212 168
spec 31197 1 3649
+ 639 168
= 31215 1
s 375
s 26046
= 31218 193
refl 31217
law 31220
subst 31219 375 17 3649 31221
addS 374 5
law 31223
subst 31216 31217 168 31222 31224
mp 31213 31214 31225
intro 31226
mp 31199 31211 31227
intro 31228
mp 31202 31203 31229
intro 31230
mp 31188 3649 31231
intro 31232
+ 642 0
= 31234 369
imp 31235 89
all 31236
imp 31237 89
imp 31238 89
imp 18896 31239
imp 31240 89
spec 31186 0 3649
spec 306 112 3649
mp 18896 3649 31243
* 369 193
+ 31245 0
= 31246 168
spec 31236 193 3649
+ 26449 0
= 31249 1
+ 374 369
= 26294 1
+ 64 1
+ 64 168
= 31253 31254
= 1 168
refl 6
law 31257
subst 31256 6 369 3649 31258
subst 12238 369 6 31259 12240
+ 58 6
refl 31261
law 31262
subst 31255 6 369 31260 31263
subst 31252 31212 168 31225 31264
mulS 369 1
law 31266
add0 31245
law 31268
subst 31250 31245 31251 31267 31269
subst 31250 31251 168 31265 31270
mp 31247 31248 31271
intro 31272
mp 31238 31244 31273
intro 31274
mp 31241 31242 31275
intro 31276
mp 31188 3649 31277
intro 31278
mp 31190 31233 31279
intro 31280
dne 31281
mp 31188 3649 31282
intro 31283
gen 31284
mp 378 31177 31285
intro 31286
dne 31287
intro 31288
mp 381 3649 26185
intro 31290
dne 31291
mp 373 31289 31292
mp 31171 3649 31293
intro 31294
gen 31295
mp 384 3649 31296
intro 31297
dne 31298
intro 31299
gen 31300
mp 31115 31160 31301
gen 31302
mp 387 31103 31303
intro 31304
imp 17485 354
imp 315 31306
all 31307
imp 31308 358
imp 31309 89
imp 31310 89
imp 315 31311
imp 31312 89
imp 31313 89
all 31314
imp 31315 89
imp 366 31316
all 31317
imp 16745 354
imp 315 31319
all 31320
imp 31321 200
imp 31322 89
imp 31323 89
imp 315 31324
imp 31325 89
imp 31326 89
all 31327
imp 31328 89
ind 366
= 59 168
imp 31331 89
all 31332
imp 31333 89
imp 16745 31334
imp 315 31335
all 31336
imp 102 89
imp 31337 31338
imp 31339 89
imp 31340 89
imp 306 31341
imp 31342 89
spec 31327 193 3649
= 302 0
imp 31345 89
all 31346
imp 31347 89
spec 181 0 3649
imp 108 315
imp 311 31350
all 31351
spec 125 51 3649
spec 31352 1 31353
spec 31351 0 31354
mp 315 31355 3649
mp 16745 31356 3649
mp 31348 31349 31357
intro 31358
dne 31359
intro 31360
intro 31361
gen 31362
mp 31337 3649 31363
mp 102 31364 25839
intro 31365
mp 31340 31141 31366
intro 31367
mp 31343 31344 31368
intro 31369
mp 31329 31330 31370
= 8 632
imp 31372 89
all 31373
imp 31374 89
imp 31375 354
imp 315 31376
all 31377
imp 706 89
imp 31378 31379
imp 31380 89
imp 31381 89
imp 315 31382
imp 31383 89
imp 31384 89
all 31385
imp 31386 89
* 5 168
= 302 31388
imp 31389 89
all 31390
imp 31391 89
* 17 369
= 59 31393
imp 31394 89
all 31395
imp 31396 89
imp 17485 31397
imp 315 31398
all 31399
= 113 31388
imp 31401 89
all 31402
imp 31403 89
imp 31404 89
imp 31400 31405
imp 31406 89
imp 31407 89
imp 31392 31408
imp 31409 89
spec 31385 30684 3649
= 302 168
imp 31412 89
all 31413
imp 31414 89
spec 322 1 3649
spec 321 6 31416
mp 315 31417 3649
spec 306 5 3649
mp 31415 31418 31419
mp 31392 3649 31420
imp 31256 89
= 70 112
imp 31423 89
all 31424
imp 31425 89
= 70 148
imp 31427 89
all 31428
imp 31429 89
imp 31426 31430
spec 335 1 3649
spec 334 5 31432
spec 31431 168 31433
imp 434 487
imp 315 31435
spec 31436 1 3649
mp 315 31437 3649
spec 337 17 28844
spec 209 168 26537
mp 17485 31440 3649
mp 31422 31441 3649
mp 373 31439 31442
mp 350 31438 31443
mp 354 31434 31444
mp 31397 3649 31445
intro 31446
= 64 31388
spec 31395 5 3649
= 7815 31393
subst 3949 1 168 3649 3986
= 374 11986
spec 66 168 3649
spec 31452 5 31453
subst 31450 168 1 31451 31454
mp 31448 31449 31455
intro 31456
mp 31397 3649 31457
intro 31458
mp 31422 31447 31459
intro 31460
dne 31461
intro 31462
intro 31463
gen 31464
mp 31400 3649 31465
= 8 31388
imp 31467 89
all 31468
imp 31469 89
spec 25011 1 25012
spec 26682 30684 31471
mp 121 31472 3649
spec 345 1 3649
spec 344 6 31474
mp 31415 31475 31419
mp 31470 31473 31476
mp 31404 31466 31477
intro 31478
mp 31407 31421 31479
intro 31480
mp 31410 31411 31481
intro 31482
intro 31483
mp 121 3649 3649
intro 31485
intro 31486
mp 359 3649 31487
intro 31488
dne 31489
mp 121 31484 31490
intro 31491
mp 357 3649 3649
intro 31493
intro 31494
mp 359 3649 31495
intro 31496
dne 31497
mp 357 31492 31498
intro 31499
mp 360 3649 3649
intro 31501
intro 31502
mp 362 3649 31503
intro 31504
dne 31505
mp 360 31500 31506
intro 31507
mp 362 3649 25179
intro 31509
dne 31510
mp 315 31508 31511
intro 31512
mp 363 31513 3649
mp 31387 3649 31514
intro 31515
gen 31516
mp 365 3649 31517
intro 31518
dne 31519
intro 31520
gen 31521
mp 31318 31371 31522
gen 31523
mp 368 31305 31524
intro 31525
+ 10700 1
= 31527 69
imp 31528 89
all 31529
imp 31530 89
= 25 10700
imp 31532 89
all 31533
imp 31534 89
= 113 27915
imp 31536 89
all 31537
imp 31538 89
+ 27915 1
= 31540 5
imp 31541 89
all 31542
imp 31543 89
imp 31544 121
imp 31539 31545
spec 26683 10698 26684
spec 31546 59 31547
= 5 10698
spec 26540 10698 26541
= 1 10700
refl 10698
law 31552
subst 31551 10698 5 10704 31553
mp 31549 31550 31554
mp 31535 31548 31555
= 31540 148
imp 31557 89
all 31558
imp 31559 89
imp 315 31560
imp 17949 31561
= 147 4643
imp 31563 89
all 31564
imp 31565 89
imp 108 31566
imp 18005 31567
all 31568
+ 7559 1
= 31570 148
imp 31571 89
all 31572
imp 31573 89
imp 108 31574
imp 2635 31575
all 31576
all 31577
spec 157 5 3649
spec 31578 5 31579
spec 31569 51 31580
spec 31562 1 31581
mp 18299 31582 25208
mp 315 31583 3649
mp 31531 31556 31584
intro 31585
gen 31586
gen 31587
mp 346 31526 31588
intro 31589
+ 2905 1
= 31591 7902
imp 31592 89
all 31593
imp 31594 89
= 19753 18
imp 31596 89
all 31597
imp 31598 89
imp 31599 14931
all 31600
spec 166 5 3649
spec 31601 1 31602
spec 164 51 31603
= 169 7902
imp 31605 89
all 31606
imp 31607 89
= 31591 168
imp 31609 89
all 31610
imp 31611 89
= 2797 369
imp 31613 89
all 31614
imp 31615 89
= 2797 5
imp 31617 89
all 31618
imp 31619 89
imp 22766 31620
imp 31616 31621
= 12207 17
imp 31623 89
all 31624
imp 31625 89
imp 108 12211
imp 31626 31627
all 31628
spec 125 7902 3649
spec 31629 6 31630
spec 31622 7898 31631
= 7902 6
imp 29538 31620
spec 110 7902 3649
spec 31634 6 31635
subst 31256 6 7915 29549 31258
subst 29538 7915 6 31637 29536
mp 31633 31636 31638
mp 31612 31632 31639
= 7 7902
imp 31641 89
all 31642
imp 31643 89
= 736 168
imp 31645 89
all 31646
imp 31647 89
imp 186 22766
imp 31648 31649
spec 22771 193 22772
spec 31650 7898 31651
mp 173 31652 3649
= 193 7898
imp 7950 186
spec 110 193 3649
spec 31655 7898 31656
mp 31654 31657 8516
mp 31644 31653 31658
mp 31608 31640 31659
mp 31595 31604 31660
intro 31661
gen 31662
gen 31663
mp 339 31590 31664
intro 31665
= 10684 419
imp 31667 89
all 31668
imp 31669 89
* 112 64
= 31671 69
spec 31668 64 3649
* 127 7924
= 31674 1
* 324 5
* 4643 17
= 31677 7815
refl 31676
law 31679
subst 31678 324 17 3649 31680
= 1 31677
spec 20697 1 20698
spec 10663 5 31683
subst 31682 31676 31671 31684 31680
subst 31675 31676 69 31681 31685
mp 31672 31673 31686
intro 31687
mp 31670 3649 31688
intro 31689
gen 31690
mp 327 3649 31691
intro 31692
dne 31693
intro 31694
gen 31695
gen 31696
gen 31697
mp 336 31666 31698
intro 31699
+ 16020 1
= 31701 69
imp 31702 89
all 31703
imp 31704 89
= 302 16020
imp 31706 89
all 31707
imp 31708 89
= 31701 5
imp 31710 89
all 31711
imp 31712 89
imp 31713 315
imp 31709 31714
spec 31352 16020 31353
spec 31715 59 31716
= 51 16020
= 51 1
imp 31719 315
spec 110 51 3649
spec 31720 16020 31721
= 1 16020
refl 16020
law 31724
subst 31723 16020 51 16021 31725
mp 31718 31722 31726
mp 31709 31717 31727
= 31701 148
imp 31729 89
all 31730
imp 31731 89
imp 315 31732
imp 564 31733
= 26740 4643
imp 31735 89
all 31736
imp 31737 89
imp 108 31738
imp 430 31739
all 31740
spec 26755 5 26756
spec 31741 51 31742
spec 31734 1 31743
mp 311 31744 3649
mp 315 31745 3649
mp 31705 31728 31746
intro 31747
intro 31748
gen 31749
gen 31750
mp 323 31700 31751
intro 31752
imp 97 306
spec 175 0 3649
spec 31754 1 31755
mp 97 31756 16775
gen 31757
mp 307 31753 31758
intro 31759
= 51 240
imp 31761 89
all 31762
imp 31763 89
imp 31764 89
imp 238 31765
imp 31766 89
= 51 259
imp 31768 89
all 31769
imp 31770 89
imp 31771 89
imp 257 31772
imp 31773 89
= 51 278
imp 31775 89
all 31776
imp 31777 89
imp 31778 89
imp 276 31779
imp 31780 89
imp 31774 31781
imp 251 31782
all 31783
all 31784
imp 31767 89
imp 31785 31786
imp 31787 89
imp 31788 89
imp 31767 31789
imp 31790 89
imp 31791 89
all 31792
imp 31793 89
spec 299 51 3649
s 16020
= 232 31796
imp 31797 89
all 31798
imp 31799 89
* 1 31796
+ 31801 51
= 51 31802
imp 31803 89
all 31804
imp 31805 89
imp 31806 89
imp 31800 31807
imp 31808 89
* 168 51
s 31810
= 7 31811
imp 31812 89
all 31813
imp 31814 89
* 1 31811
+ 31816 5
= 51 31817
imp 31818 89
all 31819
imp 31820 89
imp 31821 89
imp 31815 31822
imp 31823 89
* 270 51
s 31825
= 269 31826
imp 31827 89
all 31828
imp 31829 89
* 1 31826
+ 31831 267
= 51 31832
imp 31833 89
all 31834
imp 31835 89
imp 31836 89
imp 31830 31837
imp 31838 89
imp 31824 31839
imp 251 31840
all 31841
all 31842
imp 31809 89
imp 31843 31844
imp 31845 89
imp 31846 89
imp 31809 31847
imp 31848 89
spec 31792 51 3649
+ 231 0
= 31851 31796
spec 31798 0 3649
= 31851 1
+ 51 51
= 1 31796
= 31796 1
= 1 31855
= 31855 1
+ 51 0
s 31860
= 31861 193
refl 31861
law 31863
subst 31862 31860 51 18182 31864
addS 51 0
law 31866
subst 31859 31861 231 31865 31867
refl 31855
law 31869
subst 31858 31855 231 31868 31870
= 31796 193
refl 31796
law 31873
subst 31872 16020 51 16021 31874
subst 31857 231 31855 31871 31875
subst 31856 31796 31855 31876 31874
+ 31855 0
add0 31855
law 31879
= 31851 7953
refl 31851
law 31882
subst 31881 231 31855 31871 31883
subst 31854 31878 31855 31880 31884
subst 31854 31855 31796 31877 31885
mp 31852 31853 31886
intro 31887
mp 31800 3649 31888
* 0 31796
+ 31890 51
= 51 31891
spec 31804 0 3649
= 1 31891
= 31891 1
+ 0 51
spec 3 51 3649
= 31891 7898
= 31890 1
* 0 31855
spec 49 31855 3649
= 31890 48
refl 31890
law 31903
subst 31902 31796 31855 31876 31904
subst 31899 31900 0 31901 31905
refl 31891
law 31907
subst 31898 31890 0 31906 31908
subst 31895 31896 51 31897 31909
subst 31894 31891 51 31910 31908
mp 31892 31893 31911
intro 31912
mp 31806 31889 31913
intro 31914
mp 31809 3649 31915
mp 31843 3649 25257
mp 31809 31917 31915
intro 31918
mp 31846 31916 31919
intro 31920
mp 31849 31850 31921
intro 31922
mp 31794 31795 31923
intro 31924
mp 301 31760 31925
intro 31926
imp 117 89
= 221 220
* 112 193
= 220 31930
imp 31931 17524
imp 1780 31932
= 31930 221
imp 31934 15963
imp 14931 31935
all 31936
spec 226 5 3649
spec 31937 17 31938
spec 31933 1 31939
imp 31379 434
spec 206 17 3649
spec 31941 5 31942
mp 31928 31943 3649
mp 446 31940 31944
* 112 6
= 1 31946
refl 220
law 31948
subst 31947 220 221 3649 31949
mp 31929 31945 31950
subst 3733 5 17 31951 3945
mp 37 3649 31952
intro 31953
= 31930 220
imp 31955 14759
imp 132 31956
* 127 193
= 31958 221
= 127 5
imp 31959 31960
imp 9987 31961
all 31962
spec 226 17 3649
spec 31963 5 31964
spec 31957 1 31965
mp 117 31966 3649
mp 222 31967 3649
mp 37 3649 31968
intro 31969
mp 31928 31954 31970
intro 31971
dne 31972
intro 31973
gen 31974
gen 31975
gen 31976
mp 230 31927 31977
intro 31978
= 30684 0
= 127 128
= 1 2683
refl 5571
law 31983
subst 31982 5571 112 5573 31984
subst 31981 0 1 16811 31985
subst 14760 113 17 3649 31986
intro 31987
= 31253 0
= 20941 0
imp 31990 191
spec 218 64 3649
spec 31991 1 31992
+ 7924 5
= 31994 1
= 1 31388
mulS 1 5
law 31997
refl 30684
law 31999
subst 31996 30684 31253 31998 32000
subst 31995 30684 0 3649 32001
mp 31989 31993 32002
mp 191 31988 32003
intro 32004
+ 31946 30684
+ 31946 0
= 32006 32007
+ 1 31388
= 32009 7953
= 31388 0
imp 32010 32011
+ 1 31393
= 32013 13
= 31393 5
imp 32014 32015
all 32016
spec 46 30684 3649
spec 32017 0 32018
spec 32012 31946 32019
* 127 168
+ 32021 31388
= 32022 1
* 113 6
* 11252 168
= 32025 1
* 17 6
* 112 168
= 32028 1
+ 32021 0
= 1 32030
add0 31946
law 32032
refl 32007
law 32034
subst 32031 32007 31946 32033 32035
= 1 32021
refl 31946
law 32038
subst 32037 31946 32027 3649 32039
subst 32029 31946 32007 32036 32040
= 32025 2780
refl 32024
law 32043
subst 32042 113 17 3649 32044
subst 32026 32027 32007 32041 32045
+ 11173 112
+ 64 32047
+ 1 32048
= 1 32025
* 9590 7915
+ 5 127
* 32052 9569
= 32053 1
+ 1 64
+ 32055 32047
+ 29769 1
+ 5 20941
= 32057 32058
spec 22 64 27137
spec 32059 32047 32060
* 1 7915
* 112 7915
+ 32062 32063
* 5 9569
* 127 9569
+ 32065 32066
= 32067 1
+ 32055 32063
+ 29769 32066
= 32070 32057
= 32066 1
+ 112 11173
spec 8601 11173 8602
+ 27915 148
* 127 51
+ 32076 146
= 32077 1
+ 112 148
+ 127 146
= 32080 128
refl 32079
law 32082
subst 32081 148 11173 12261 32083
= 32077 12265
spec 53 112 3649
refl 32075
law 32087
subst 32085 27915 112 32086 32088
subst 32078 32079 32073 32084 32089
* 127 302
+ 32076 10684
= 32091 32092
spec 29847 51 29848
spec 32093 5 32094
subst 32072 32075 32073 32090 32095
subst 32072 32073 32047 32074 32096
refl 32069
law 32098
subst 32071 32063 32047 32097 32099
+ 1 32066
= 32067 32101
= 32065 1
+ 52 64
+ 10698 7924
= 32105 7926
refl 32104
law 32107
subst 32106 52 1 11112 32108
spec 11118 5 11120
subst 32103 32104 32055 32109 32110
refl 32064
law 32112
subst 32102 32062 32055 32111 32113
subst 32068 32069 32056 32100 32114
* 32052 1
+ 59 10684
= 32116 32117
spec 79 112 27250
spec 32118 7915 32119
subst 32054 32064 32056 32115 32120
subst 32054 32056 32049 32061 32121
* 9590 6
* 32052 168
= 32124 32116
refl 32123
law 32126
subst 32125 6 7915 29549 32127
spec 8601 1 8602
subst 32042 113 9590 32129 32044
subst 32026 32123 32051 32128 32130
subst 32026 32051 32049 32122 32131
subst 32050 32024 32049 32132 32044
+ 32047 32055
+ 20248 127
+ 32135 29769
= 32136 1
+ 64 112
+ 1 32138
+ 11173 32139
+ 7924 127
+ 5 32141
+ 20248 32142
= 32143 1
+ 11173 32138
+ 1 32145
+ 20248 32141
+ 5 32147
= 32148 8
+ 20248 20941
+ 7924 28995
= 32150 32151
spec 29951 64 29952
spec 32152 112 32153
refl 32146
law 32155
subst 32149 32145 32048 32154 32156
spec 29951 1 29952
spec 28997 32138 32158
subst 32144 32146 32049 32157 32159
+ 112 32055
+ 11173 32161
+ 127 29769
+ 20248 32163
= 32164 28995
= 32163 1
+ 112 64
+ 1 32167
+ 127 7924
+ 5 32169
= 32170 8
spec 8601 64 8602
refl 32168
law 32173
subst 32171 32167 32138 32172 32174
spec 27544 64 27545
subst 32166 32168 32139 32175 32176
refl 32162
law 32178
subst 32165 32161 32139 32177 32179
+ 32135 1
+ 20248 128
= 32181 32182
+ 20213 5
+ 32184 1
= 32185 29947
all 32186
spec 23 11173 3649
spec 32187 112 32188
spec 32183 32055 32189
subst 32137 32162 32140 32180 32190
subst 32137 32140 32049 32160 32191
+ 32047 30684
+ 32135 31388
= 32194 32181
= 31388 1
= 31388 59
subst 32197 6 7915 29549 32000
subst 32196 32062 32055 32111 32198
refl 32193
law 32200
subst 32195 30684 32055 32199 32201
= 32022 32009
= 32021 1
= 32021 10684
subst 32205 6 7915 29549 32039
subst 32204 32063 32047 32097 32206
refl 32006
law 32208
subst 32203 31946 32047 32207 32209
subst 32023 32193 32134 32202 32210
subst 32023 32134 32049 32192 32211
subst 32023 32049 32024 32133 32212
subst 32023 32024 32007 32046 32213
mp 32008 32020 32214
mp 31980 32005 32215
mp 14759 3649 32216
intro 32217
gen 32218
mp 116 3649 32219
intro 32220
dne 32221
intro 32222
intro 32223
gen 32224
gen 32225
gen 32226
mp 227 31979 32227
intro 32228
+ 5 193
= 32230 0
= 193 0
imp 32231 32232
imp 217 32233
all 32234
= 7953 0
imp 32236 900
ind 217
mp 32237 32238 23518
= 9 0
nz 8
law 32241
s 18
= 32243 1
+ 17 6
= 1 32245
addS 5 1
law 32247
refl 32230
law 32249
subst 32246 32230 9 32248 32250
subst 32244 32230 0 3649 32251
mp 32240 32242 32252
intro 32253
dne 32254
intro 32255
intro 32256
gen 32257
mp 32235 32239 32258
gen 32259
mp 219 32229 32260
intro 32261
spec 24195 1 24196
mp 108 32263 3649
mp 187 32264 3649
mp 186 23524 32265
mp 204 32266 3649
mp 18294 23520 32267
intro 32268
dne 32269
intro 32270
intro 32271
gen 32272
gen 32273
mp 215 32262 32274
intro 32275
spec 1773 1 3649
= 17590 1
= 1 133
refl 135
law 32280
subst 32279 135 17 3649 32281
subst 5887 17 135 32282 6827
= 17590 128
+ 51 9590
+ 112 193
+ 127 6
= 1 32287
= 32287 1
+ 112 302
+ 127 7915
= 32291 1
+ 51 113
+ 51 11252
= 32294 302
refl 32293
law 32296
subst 32295 113 9590 32129 32297
spec 9579 1 9585
subst 32292 32293 32285 32298 32299
= 32287 128
refl 32286
law 32302
subst 32301 193 302 7969 32303
subst 32289 32290 32285 32300 32304
subst 32288 32286 32285 32305 32303
+ 8598 1
+ 6773 5
= 32308 1
+ 6773 1
= 32310 9578
spec 13675 112 13676
spec 32311 1 32312
subst 32309 32293 32285 32298 32313
= 17590 13
refl 736
law 32316
subst 32315 369 8598 8617 32317
subst 32278 32307 32285 32314 32318
subst 32278 32285 32286 32306 32319
subst 32284 193 5 30239 32320
subst 32278 135 17 32283 32321
mp 1738 32277 32322
intro 32323
mp 1775 3649 32324
intro 32325
gen 32326
mp 196 16824 32327
intro 32328
dne 32329
mp 1741 3649 32330
intro 32331
= 112 113
subst 32333 0 1 16811 15187
subst 3730 25 5 3649 32334
mp 37 3649 32335
intro 32336
dne 32337
mp 1741 3649 32338
intro 32339
mp 192 32332 32340
intro 32341
dne 32342
mp 1741 3649 32343
intro 32344
gen 32345
mp 107 3649 32346
intro 32347
dne 32348
intro 32349
intro 32350
gen 32351
gen 32352
mp 211 32276 32353
intro 32354
imp 1324 17429
all 32356
imp 206 32357
all 32358
imp 97 89
imp 32360 16745
all 32361
ind 206
mp 97 3649 16775
intro 32364
dne 32365
intro 32366
gen 32367
mp 32362 32363 32368
spec 175 1 3649
spec 174 17 32370
spec 31941 1 3649
= 633 6
imp 32373 89
all 32374
imp 32375 89
imp 706 32376
spec 175 17 3649
spec 32377 1 32378
mp 121 32379 3649
subst 17530 193 5 30239 32380
mp 1741 3649 32381
intro 32382
mp 358 32372 32383
mp 350 32371 32384
subst 31375 193 5 30239 32385
mp 16633 3649 32386
intro 32387
gen 32388
mp 196 16824 32389
intro 32390
dne 32391
mp 17429 3649 32392
intro 32393
spec 97 6 3649
subst 17485 0 1 16811 32395
mp 17429 3649 32396
intro 32397
mp 192 32394 32398
intro 32399
dne 32400
intro 32401
gen 32402
intro 32403
gen 32404
mp 32359 32369 32405
mp 207 32355 32406
intro 32407
imp 32232 89
= 6 193
imp 32410 89
all 32411
imp 32412 89
imp 32409 32413
imp 198 32414
all 32415
imp 900 89
= 0 193
imp 32418 89
all 32419
imp 32420 89
imp 32417 32421
ind 198
mp 900 3649 16778
intro 32424
dne 32425
intro 32426
mp 32422 32423 32427
= 193 193
spec 32411 1 3649
refl 193
law 32431
mp 32429 32430 32432
intro 32433
intro 32434
intro 32435
gen 32436
mp 32416 32428 32437
mp 199 32408 32438
intro 32439
spec 110 1 3649
spec 109 5 32441
subst 3733 5 1 3649 3945
mp 3949 32442 32443
mp 204 23525 32444
mp 18294 23520 32445
intro 32446
intro 32447
gen 32448
gen 32449
mp 190 32440 32450
intro 32451
nz 1
law 32453
= 32230 7955
+ 1 6
= 32456 7953
= 6 0
imp 32457 32458
+ 1 168
= 32460 13
= 168 5
imp 32461 32462
all 32463
spec 46 193 3649
spec 32464 0 32465
spec 32459 5 32466
= 32245 1
= 1 9596
refl 7955
law 32470
subst 32469 7955 5 18525 32471
subst 29520 5 7955 32472 3649
+ 17 7915
= 32474 1
+ 17 302
= 32476 29529
spec 27386 51 27387
spec 32477 1 32478
subst 32475 13673 29517 29527 32479
= 32245 25
subst 32481 193 302 7969 32250
subst 32468 28492 29517 32480 32482
subst 32468 29517 7 29554 32483
subst 32468 7 7955 32473 32484
mp 32455 32467 32485
mp 32232 32454 32486
mp 89 3649 32487
intro 32488
gen 32489
mp 179 3649 32490
intro 32491
dne 32492
intro 32493
gen 32494
mp 182 32452 32495
intro 32496
spec 31646 1 3649
+ 369 5
= 32499 193
subst 15970 25 5 3649 15978
subst 3733 5 25 32501 3945
= 32499 1
+ 51 42
s 25
s 135
= 1 32506
= 32506 1
+ 42 51
+ 5 112
+ 32510 51
= 32511 1
+ 1 9569
spec 28493 17 28495
+ 1 2905
+ 5 2791
= 32516 8
refl 32515
law 32518
subst 32517 2905 9569 9593 32519
+ 32510 1
= 32521 27384
spec 22 17 27137
spec 32522 51 32523
subst 32512 32515 32513 32520 32524
subst 32512 32513 32504 32514 32525
s 42
= 1 32511
+ 42 0
s 32529
+ 32510 0
s 32531
= 32532 193
add0 42
law 32534
refl 32530
law 32536
subst 32533 32529 42 32535 32537
addS 42 0
law 32539
subst 32512 32530 32527 32538 32540
refl 32509
law 32542
subst 32528 32509 32527 32541 32543
= 32506 193
spec 9591 1 9592
refl 32505
law 32547
subst 32545 25 42 32546 32548
subst 32508 32527 32509 32544 32549
subst 32508 32509 32504 32526 32550
subst 32507 32505 32504 32551 32548
+ 8598 5
= 32553 1
+ 51 135
= 32555 302
refl 29529
law 32557
subst 32556 25 42 32546 32558
= 32307 32293
spec 13675 17 13676
spec 32560 1 32561
subst 32554 29529 32504 32559 32562
= 32499 13
refl 169
law 32565
subst 32564 168 9569 9610 32566
subst 32503 29528 32504 32563 32567
subst 32503 32504 32505 32552 32568
subst 32500 25 5 32502 32569
mp 170 32498 32570
intro 32571
mp 31648 3649 32572
intro 32573
gen 32574
mp 107 3649 32575
intro 32576
dne 32577
intro 32578
gen 32579
gen 32580
mp 176 32497 32581
intro 32582
spec 130 1 3649
+ 113 5
= 32585 18
= 19753 113
= 11252 112
imp 32587 32588
= 24728 8
= 15154 5
imp 32590 32591
all 32592
spec 40 113 3649
spec 32593 17 32594
spec 32589 5 32595
+ 11252 17
= 32597 1
+ 1 32510
+ 133 5
= 1 32600
= 32600 1
+ 17 127
+ 32603 5
= 32604 1
+ 5 9590
spec 32 112 27402
+ 17 11252
= 32608 25
refl 27384
law 32610
subst 32609 113 9590 32129 32611
+ 32603 1
+ 17 128
= 32613 32614
spec 27096 112 27097
spec 32615 1 32616
subst 32605 27384 32606 32612 32617
subst 32605 32606 32599 32607 32618
= 32600 13
spec 8601 5 8602
refl 159
law 32622
subst 32620 135 32510 32621 32623
subst 32602 32521 32599 32619 32624
subst 32601 159 32599 32625 32623
+ 9590 5
+ 32052 17
= 32628 1
+ 1 135
+ 5 133
= 32631 8
refl 32630
law 32633
subst 32632 135 32510 32621 32634
+ 32052 1
= 32636 27543
spec 22 112 27137
spec 32637 5 32638
subst 32629 32630 32599 32635 32639
= 32597 42
refl 32585
law 32642
subst 32641 113 9590 32129 32643
subst 32598 32627 32599 32640 32644
subst 32598 32599 159 32626 32645
subst 32598 159 18 3649 32646
mp 32586 32596 32647
mp 114 32584 32648
intro 32649
mp 132 3649 32650
intro 32651
gen 32652
mp 162 3649 32653
intro 32654
dne 32655
intro 32656
gen 32657
gen 32658
gen 32659
mp 167 32583 32660
intro 32661
+ 5875 1
= 32663 146
imp 32664 89
all 32665
imp 32666 89
+ 5877 1
= 32668 5875
imp 32669 89
all 32670
imp 32671 89
+ 11173 10684
+ 5875 32673
= 32674 146
spec 32670 32673 3649
+ 20248 64
+ 5877 32677
= 32678 10650
= 1 9523
refl 546
law 32681
subst 32680 546 127 3649 32682
subst 3940 127 546 32683 22243
* 9523 5
+ 20248 32685
+ 5877 32686
* 9523 1
= 32687 32688
= 1 11252
refl 113
law 32691
subst 32690 113 17 3649 32692
subst 5887 17 113 32693 6827
= 32687 1
+ 11173 20213
+ 7562 32696
+ 64 32697
* 546 113
* 9523 11252
= 1 32700
= 32700 1
+ 5 435
* 32703 9590
+ 17 583
* 32705 32052
= 32706 1
+ 64 11173
+ 7562 20213
+ 32708 32709
+ 7924 20248
+ 7495 20226
+ 32711 32712
= 32713 1
+ 11173 32709
+ 64 32715
+ 20248 32712
+ 7924 32717
= 32718 20941
+ 20248 27068
+ 7495 28995
= 32720 32721
spec 29951 7562 29952
spec 32722 20213 32723
refl 32716
law 32725
subst 32719 32715 32697 32724 32726
+ 32711 1
= 32728 32151
spec 21784 11173 21785
spec 32729 32709 32730
subst 32714 32716 32698 32727 32731
* 5 9590
* 435 9590
+ 32733 32734
* 17 32052
* 583 32052
+ 32736 32737
= 32738 1
+ 32708 32734
+ 32711 32737
= 32741 32728
= 32737 1
+ 3947 5875
+ 7503 5877
= 32745 1
+ 7562 5875
+ 7495 5877
= 32748 27068
refl 32747
law 32750
subst 32749 5875 20213 20704 32751
+ 1 5877
= 32745 32753
refl 32744
law 32755
subst 32754 3947 7562 11229 32756
subst 32746 32747 32709 32752 32757
* 583 8
+ 7503 6944
= 32759 32760
spec 7730 1 7731
spec 32761 112 32762
subst 32743 32744 32709 32758 32763
refl 32740
law 32765
subst 32742 32734 32709 32764 32766
+ 1 32737
= 32738 32768
= 32736 1
+ 59 11173
+ 69 20248
= 32772 29791
refl 32771
law 32774
subst 32773 59 64 20951 32775
spec 72 112 21319
subst 32770 32771 32708 32776 32777
refl 32735
law 32779
subst 32769 32733 32708 32778 32780
subst 32739 32740 32710 32767 32781
* 32705 1
+ 70 6944
= 32783 32784
spec 20984 435 20985
spec 32785 9590 32786
subst 32707 32735 32710 32782 32787
subst 32707 32710 32698 32732 32788
* 32703 113
* 32705 11252
= 32791 32783
refl 32790
law 32793
subst 32792 113 9590 32129 32794
* 1 11252
= 32700 32796
spec 11125 5 11126
refl 32699
law 32799
subst 32797 546 32703 32798 32800
subst 32702 32790 32704 32795 32801
subst 32702 32704 32698 32789 32802
subst 32701 32699 32698 32803 32800
+ 7562 11173
+ 64 32805
+ 20213 32806
+ 7495 20248
+ 7924 32808
+ 20226 32809
= 32810 1
+ 20213 32805
+ 64 32812
+ 20226 32808
+ 7924 32814
= 32815 20941
= 32814 1
+ 20213 11173
+ 7562 32818
+ 20226 20248
+ 7495 32820
= 32821 27068
+ 20226 1
+ 1 20226
= 32823 32824
spec 15 20213 3649
spec 32825 11173 32826
refl 32819
law 32828
subst 32822 32818 32696 32827 32829
+ 20226 27068
+ 7495 32823
= 32831 32832
+ 7384 8
+ 7384 1
+ 5 32835
= 32834 32836
all 32837
spec 34 20213 3649
spec 32838 7562 32839
spec 32833 11173 32840
subst 32817 32819 32697 32830 32841
refl 32813
law 32843
subst 32816 32812 32697 32842 32844
+ 20226 20941
+ 7924 32823
= 32846 32847
spec 32838 64 32839
spec 32848 32805 32849
subst 32811 32813 32698 32845 32850
* 546 1
+ 11173 32852
+ 20213 32853
+ 20226 32686
= 32855 32823
= 32686 1
+ 64 7562
+ 11173 32858
+ 7924 7495
+ 20248 32860
= 32861 1
+ 11173 7562
+ 64 32863
+ 20248 7495
+ 7924 32865
= 32866 20941
spec 29792 7562 29793
refl 32864
law 32869
subst 32867 32863 32805 32868 32870
spec 32152 7562 32153
subst 32862 32864 32806 32871 32872
= 32686 28995
= 32685 1
* 32703 1
* 32705 5
= 32877 1
+ 59 3947
+ 69 7503
= 32880 1
+ 64 3947
+ 7924 7503
= 32883 20941
refl 32882
law 32885
subst 32884 3947 7562 11229 32886
= 32880 21333
refl 32879
law 32889
subst 32888 59 64 20951 32890
subst 32881 32882 32858 32887 32891
spec 32785 1 32786
subst 32878 32879 32858 32892 32893
= 32685 64
refl 32852
law 32896
subst 32895 546 32703 32798 32897
subst 32875 32876 32858 32894 32898
refl 32853
law 32900
subst 32874 32852 32858 32899 32901
subst 32857 32859 32806 32873 32902
refl 32854
law 32904
subst 32856 32853 32806 32903 32905
+ 1 32686
= 32687 32907
+ 5875 32853
refl 32909
law 32910
subst 32908 5875 20213 20704 32911
subst 32695 32854 32807 32906 32912
subst 32695 32807 32698 32851 32913
subst 32695 32698 32699 32804 32914
subst 32689 113 17 32694 32915
subst 32679 546 127 32684 32916
mp 32675 32676 32917
intro 32918
mp 32672 3649 32919
intro 32920
gen 32921
mp 116 3649 32922
intro 32923
dne 32924
mp 32667 3649 32925
intro 32926
gen 32927
mp 131 3649 32928
intro 32929
dne 32930
intro 32931
intro 32932
gen 32933
gen 32934
gen 32935
gen 32936
mp 158 32662 32937
intro 32938
+ 1043 1
= 32940 133
imp 32941 89
all 32942
imp 32943 89
+ 5879 1
= 32945 1043
imp 32946 89
all 32947
imp 32948 89
+ 1043 8
= 32950 133
spec 32947 8 3649
+ 5879 18
= 32953 9590
+ 9523 1
= 32953 32955
= 32953 1
+ 112 435
+ 5 32958
+ 1 32959
+ 546 113
+ 9523 11252
= 1 32962
= 32962 1
+ 32703 9590
+ 32705 32052
= 32966 1
+ 1 32958
+ 5 32968
spec 32 32958 27402
+ 435 9590
+ 5 32971
+ 583 32052
+ 17 32973
= 32974 25
= 32973 1
+ 1 1043
+ 5 5879
= 32978 8
spec 11125 112 11126
refl 32977
law 32981
subst 32979 1043 32958 32980 32982
spec 19437 1 19438
spec 6720 112 32984
subst 32976 32977 32968 32983 32985
refl 32972
law 32987
subst 32975 32971 32968 32986 32988
+ 32705 1
+ 17 1114
= 32990 32991
spec 27096 435 27097
spec 32992 9590 32993
subst 32967 32972 32969 32989 32994
subst 32967 32969 32960 32970 32995
+ 32703 113
+ 32705 11252
= 32998 32990
refl 32997
law 33000
subst 32999 113 9590 32129 33001
+ 1 11252
= 32962 33003
refl 32961
law 33005
subst 33004 546 32703 32798 33006
subst 32964 32997 32965 33002 33007
subst 32964 32965 32960 32996 33008
subst 32963 32961 32960 33009 33006
+ 32958 13
+ 6704 27146
= 33012 1
+ 1 32703
+ 112 33014
+ 5 32705
+ 127 33016
= 33017 1
+ 112 32703
+ 1 33019
+ 127 32705
+ 5 33021
= 33022 8
+ 127 25
= 33024 32614
spec 9583 5 9584
spec 33025 435 33026
refl 33020
law 33028
subst 33023 33019 32959 33027 33029
spec 27544 32703 27545
subst 33018 33020 32960 33030 33031
+ 435 13
+ 112 33033
+ 583 27146
+ 127 33035
= 33036 128
= 33035 1
+ 1 546
+ 5 9523
= 33040 8
refl 33039
law 33042
subst 33041 546 32703 32798 33043
spec 6720 5 32984
subst 33038 33039 33014 33044 33045
refl 33034
law 33047
subst 33037 33033 33014 33046 33048
+ 6704 1
+ 127 1114
= 33050 33051
+ 546 1
= 33053 9580
all 33054
spec 23 112 3649
spec 33055 435 33056
spec 33052 13 33057
subst 33013 33034 33015 33049 33058
subst 33013 33015 32960 33032 33059
+ 32958 8
+ 6704 18
= 33062 33050
refl 33061
law 33064
subst 33063 8 13 27344 33065
+ 1 18
= 32953 33067
refl 32950
law 33069
subst 33068 1043 32958 32980 33070
subst 32957 33061 33011 33066 33071
subst 32957 33011 32960 33060 33072
subst 32957 32960 32961 33010 33073
subst 32956 113 17 32694 33074
subst 32954 546 127 32684 33075
mp 32951 32952 33076
intro 33077
mp 32949 3649 33078
intro 33079
gen 33080
mp 116 3649 33081
intro 33082
dne 33083
mp 32944 3649 33084
intro 33085
gen 33086
mp 131 3649 33087
intro 33088
dne 33089
intro 33090
intro 33091
gen 33092
gen 33093
gen 33094
gen 33095
mp 145 32939 33096
intro 33097
= 19754 17
spec 2633 8 3649
+ 435 18
= 33101 1
= 33101 13
= 1 15154
subst 33104 11252 112 3649 24847
subst 3981 112 11252 33105 7375
+ 1 32052
+ 15154 5
= 1 33108
= 33108 1
+ 25015 5
= 33111 1
+ 5 8600
spec 32 127 27402
+ 17 546
= 33115 25
spec 6798 1 6799
refl 27543
law 33118
subst 33116 128 8600 33117 33119
+ 25015 1
+ 17 2148
= 33121 33122
spec 27096 127 27097
spec 33123 1 33124
subst 33112 27543 33113 33120 33125
subst 33112 33113 33107 33114 33126
= 33108 13
spec 6798 5 6799
refl 19753
law 33130
subst 33128 11252 32052 33129 33131
subst 33110 32636 33107 33127 33132
subst 33109 19753 33107 33133 33131
+ 127 13
+ 435 27146
= 33136 1
+ 5 15154
= 33138 8
refl 33003
law 33140
subst 33139 11252 32052 33129 33141
spec 6721 1 6722
spec 9582 5 33143
subst 33137 33003 33107 33142 33144
= 33101 2148
refl 19754
law 33147
subst 33146 8 13 27344 33148
subst 33102 33135 33107 33145 33149
subst 33102 33107 19753 33134 33150
subst 33103 11252 112 33106 33151
subst 33102 113 17 32694 33152
mp 33099 33100 33153
intro 33154
mp 2635 3649 33155
intro 33156
gen 33157
mp 116 3649 33158
intro 33159
dne 33160
mp 14931 3649 33161
intro 33162
gen 33163
mp 116 3649 33164
intro 33165
dne 33166
intro 33167
intro 33168
gen 33169
gen 33170
gen 33171
mp 126 33098 33172
intro 33173
spec 106 0 3649
= 9596 1
subst 33176 5 1 3649 18525
mp 23569 33175 33177
intro 33178
intro 33179
gen 33180
gen 33181
mp 111 33174 33182
intro 33183
= 7898 193
spec 100 51 3649
= 1 6
subst 33187 193 302 7969 32432
subst 7952 302 193 33188 7943
mp 33185 33186 33189
intro 33190
gen 33191
mp 103 33184 33192
intro 33193
spec 95 1 3649
spec 3 1 3649
mp 3 33195 33196
intro 33197
gen 33198
mp 98 33194 33199
intro 33200
= 7953 1
spec 90 0 3649
mp 33202 33203 7959
intro 33204
gen 33205
mp 93 33201 33206
intro 33207
* 69 193
* 17 221
= 33209 33210
imp 84 33211
all 33212
* 5 9637
= 1010 33214
ind 84
* 69 0
= 33217 1
* 5 0
* 17 0
= 33220 70
= 1 33219
refl 9637
law 33223
subst 33222 9637 0 9639 33224
refl 33219
law 33226
subst 33221 0 9637 33225 33227
= 1 33220
mul0 5
law 33230
subst 33229 33219 0 33231 33227
subst 12348 33219 33214 33228 33232
mul0 59
law 33234
subst 33218 0 33214 33233 33235
mp 33215 33216 33236
* 419 6
= 33238 1
+ 82 69
* 419 5
+ 33241 419
= 33242 1
+ 83 69
+ 30162 419
= 33245 1
+ 59 5
* 17 33247
+ 69 17
* 112 33249
= 33250 324
= 1 32027
mulS 5 1
law 33253
refl 221
law 33255
subst 33252 221 33247 33254 33256
refl 33248
law 33258
subst 33251 33247 221 33257 33259
= 1 33250
+ 69 1
* 112 33262
+ 30162 324
= 33263 33264
spec 10687 59 10688
spec 33265 5 33266
subst 33261 33248 33244 33267 33259
subst 33246 33248 33210 33260 33268
= 33242 29331
refl 33240
law 33271
subst 33270 82 83 3649 33272
subst 33243 33244 33210 33269 33273
mulS 69 1
law 33275
subst 33239 33240 33210 33274 33276
intro 33277
gen 33278
mp 33213 33237 33279
gen 33280
gen 33281
mp 87 33208 33282
intro 33283
* 2057 5
= 33285 1
* 1 18
* 5 2057
= 33288 1
+ 7815 64
+ 11173 7924
= 33291 1
+ 70 64
+ 148 7924
+ 148 1
= 33294 33295
spec 66 1 3649
spec 65 5 33297
refl 33293
law 33299
subst 33296 64 59 33298 33300
= 33291 7926
spec 65 17 33297
refl 33290
law 33304
subst 33302 7815 70 33303 33305
subst 33292 33293 77 33301 33306
* 5 113
+ 11173 59
= 33308 33309
spec 73 17 11119
spec 33310 5 33311
subst 33289 33290 77 33307 33312
* 1 2057
= 3307 33314
spec 66 18 3649
spec 33315 1 33316
subst 33286 33287 77 33313 33317
gen 33318
gen 33319
gen 33320
mp 81 33284 33321
intro 33322
* 17 32230
+ 69 220
= 33324 33325
imp 72 33326
all 33327
* 5 7953
+ 59 33219
= 33329 33330
ind 72
* 17 7955
= 33333 1
+ 59 0
+ 69 0
= 33336 33262
refl 33335
law 33338
subst 33337 0 33219 33232 33339
= 1 33336
add0 59
law 33342
subst 33341 33335 59 33343 33339
subst 4286 33335 33330 33340 33344
= 33333 70
refl 33329
law 33347
subst 33346 7953 1 7959 33348
subst 33334 59 33330 33345 33349
mp 33331 33332 33350
* 112 32245
= 33352 1
* 17 9
* 112 32243
= 33355 1
+ 68 17
* 112 18
+ 33358 112
= 33359 1
+ 71 17
+ 419 148
+ 33362 112
= 33363 1
+ 70 17
+ 69 33365
+ 148 112
+ 419 33367
+ 419 1
= 33368 33369
mulS 17 1
law 33371
subst 31947 220 33365 33372 31949
refl 33366
law 33374
subst 33370 33365 220 33373 33375
+ 33362 1
+ 419 33295
= 33377 33378
+ 3728 5
+ 33380 1
+ 3728 8
= 33381 33382
all 33383
spec 23 69 3649
spec 33384 70 33385
spec 33379 17 33386
subst 33364 33366 33325 33376 33387
= 33359 9590
refl 33357
law 33390
subst 33389 68 71 3649 33391
subst 33360 33361 33325 33388 33392
mulS 17 8
law 33394
subst 33356 33357 33325 33393 33395
= 33352 324
refl 33324
law 33398
subst 33397 32230 9 32248 33399
subst 33353 33354 33325 33396 33400
intro 33401
gen 33402
mp 33328 33351 33403
gen 33404
gen 33405
mp 75 33323 33406
intro 33407
= 221 7970
imp 65 33409
all 33410
= 9637 48
ind 65
= 33219 1
* 0 5
= 1 33415
refl 48
law 33417
subst 33416 48 0 9174 33418
subst 33414 0 48 33419 9639
mp 33412 33413 33420
= 32027 1
= 33249 1
= 1 7909
spec 62 1 3649
spec 61 5 33425
subst 33424 7970 7911 33426 7972
= 33249 42
refl 33247
law 33429
subst 33428 59 64 3649 33430
subst 33423 7911 7970 33427 33431
subst 33422 33247 7970 33432 33254
intro 33433
gen 33434
mp 33411 33421 33435
gen 33436
mp 67 33408 33437
intro 33438
* 6 193
+ 221 193
= 33440 33441
imp 61 33442
all 33443
+ 9637 0
= 31142 33445
ind 61
= 31146 1
+ 33219 0
= 1 33449
add0 9637
law 33451
refl 33445
law 33453
subst 33450 33445 9637 33452 33454
subst 12348 9637 33445 33455 33225
subst 33448 0 33445 33456 31150
mp 33446 33447 33457
* 168 6
= 33459 1
+ 267 168
= 33461 1
+ 60 6
+ 69 5
+ 33464 168
= 33465 1
+ 60 5
s 33467
+ 33464 17
s 33469
= 33470 1
+ 33247 1
s 33472
+ 33249 5
s 33474
= 33475 1
+ 33247 193
+ 33249 6
= 33478 32456
refl 33477
law 33480
subst 33479 33247 221 33257 33481
= 1 33478
addS 33247 1
law 33484
subst 33483 33477 33473 33485 33481
subst 33476 33477 33441 33482 33486
= 33470 193
+ 33464 1
+ 33262 5
= 33489 33490
+ 516 1
+ 33369 5
= 33492 33493
all 33494
spec 29 59 3649
spec 33495 1 33496
spec 33491 5 33497
refl 33468
law 33499
subst 33488 33467 33472 33498 33500
subst 33471 33473 33441 33487 33501
addS 60 5
law 33503
subst 33466 33468 33441 33502 33504
= 33461 32460
subst 33506 58 60 3649 31263
subst 33462 33463 33441 33505 33507
mulS 6 1
law 33509
subst 33460 31261 33441 33508 33510
intro 33511
gen 33512
mp 33444 33458 33513
gen 33514
mp 63 33439 33515
intro 33516
* 51 193
= 33518 193
imp 56 33519
all 33520
* 51 0
= 33522 0
ind 56
mul0 51
law 33525
mp 33523 33524 33526
* 51 6
= 33528 1
+ 55 51
+ 233 51
= 33531 1
+ 55 0
s 33533
+ 233 0
s 33535
= 33536 1
s 55
= 234 193
refl 33538
law 33540
subst 33539 55 1 3649 33541
= 33536 193
add0 55
law 33544
refl 33534
law 33546
subst 33543 33533 55 33545 33547
subst 33537 33538 193 33542 33548
addS 55 0
law 33550
subst 33532 33534 193 33549 33551
mulS 51 1
law 33553
subst 33529 33530 193 33552 33554
intro 33555
gen 33556
mp 33521 33527 33557
mp 57 33517 33558
intro 33559
= 10698 1
+ 9637 1
+ 33219 5
= 33563 1
= 33563 13
refl 33562
law 33566
subst 33565 9637 0 9639 33567
subst 33564 2 1 33196 33568
mulS 1 0
law 33570
subst 33561 33562 1 33569 33571
gen 33572
mp 54 33560 33573
intro 33574
* 0 193
= 33576 0
imp 49 33577
all 33578
* 0 0
= 33580 0
ind 49
mul0 0
law 33583
mp 33581 33582 33584
* 0 6
= 33586 1
+ 48 0
+ 33415 0
= 33589 1
add0 48
law 33591
subst 33590 48 0 3649 33592
mulS 0 1
law 33594
subst 33587 33588 0 33593 33595
intro 33596
gen 33597
mp 33579 33585 33598
mp 50 33575 33599
intro 33600
= 113 25
imp 33602 14759
= 128 8
imp 33604 31960
all 33605
spec 40 17 3649
spec 33606 5 33607
spec 33603 1 33608
= 32510 1
spec 14 5 7942
subst 33610 13 8 33611 3649
subst 10013 42 8 33612 32546
mp 36 33609 33613
intro 33614
gen 33615
gen 33616
gen 33617
mp 47 33601 33618
intro 33619
+ 17 193
= 33621 32230
imp 33622 37
imp 38 33623
all 33624
= 7955 7953
imp 33626 104
ind 38
subst 33176 7953 1 7959 3649
subst 9167 7955 1 33629 32472
intro 33630
mp 33627 33628 33631
= 32505 9
inj 25 8
law 33634
+ 112 6
= 33636 1
subst 33637 32230 9 32248 3649
= 1 33636
addS 17 1
law 33640
refl 33621
law 33642
subst 33639 33621 32505 33641 33643
subst 32508 33621 9 33638 33644
mp 33633 33635 33645
mp 36 3649 33646
intro 33647
intro 33648
gen 33649
mp 33625 33632 33650
gen 33651
gen 33652
mp 41 33620 33653
intro 33654
+ 112 18
= 33656 1
+ 2057 5
= 33658 1
+ 27146 1
+ 9565 1
= 33661 27790
spec 27096 17 27097
spec 33662 1 33663
= 33658 13
spec 9591 5 9592
refl 19
law 33667
subst 33665 18 27146 33666 33668
subst 33659 33660 31 33664 33669
= 1 33658
= 16529 27789
spec 19756 5 19757
spec 33672 1 33673
subst 33671 19 20 33674 33668
subst 33657 19 31 33670 33675
gen 33676
gen 33677
gen 33678
mp 35 33655 33679
intro 33680
+ 17 13
+ 135 17
= 1 33683
spec 19756 1 19757
spec 27095 5 33685
refl 26
law 33687
subst 33684 26 33682 33686 33688
= 33656 113
refl 20
law 33691
subst 33690 8 13 27344 33692
subst 33657 33682 26 33689 33693
subst 33659 20 26 33694 33674
gen 33695
gen 33696
gen 33697
mp 30 33681 33698
intro 33699
+ 18 193
+ 17 32230
= 33701 33702
imp 21 33703
all 33704
+ 8 0
+ 5 7953
= 33706 33707
ind 21
+ 18 0
= 33710 1
= 1 7955
refl 7953
law 33713
subst 33712 7953 1 7959 33714
subst 15961 1 7953 33715 18186
add0 8
law 33717
subst 33711 8 33707 33716 33718
mp 33708 33709 33719
+ 2057 6
= 33721 1
s 19
s 33658
= 33724 1
s 20
s 33656
= 33727 1
+ 17 9
+ 112 32243
= 33730 113
refl 33729
law 33732
subst 33731 9 32230 32251 33733
= 1 33730
addS 17 8
law 33736
subst 33735 33729 33726 33737 33733
subst 33728 33729 33702 33734 33738
= 33724 193
refl 33723
law 33741
subst 33740 19 20 3649 33742
subst 33725 33726 33702 33739 33743
addS 18 1
law 33745
subst 33722 33723 33702 33744 33746
intro 33747
gen 33748
mp 33705 33720 33749
gen 33750
gen 33751
mp 24 33700 33752
intro 33753
= 32230 29512
imp 14 33755
all 33756
= 7953 2
ind 14
= 1 23171
refl 2
law 33761
subst 33760 2 1 33196 33762
subst 23569 1 2 33763 7959
mp 33758 33759 33764
s 13
= 1 29515
spec 11 1 3649
spec 10 5 33768
subst 33767 29512 33766 33769 29560
= 32243 193
refl 9
law 33772
subst 33771 8 13 3649 33773
subst 32244 33766 29512 33770 33774
subst 32468 9 29512 33775 32248
intro 33776
gen 33777
mp 33757 33765 33778
gen 33779
mp 16 33754 33780
intro 33781
+ 6 193
s 32230
= 33783 33784
imp 10 33785
all 33786
+ 193 0
= 33788 7954
ind 10
+ 6 0
= 33791 1
subst 32410 1 7953 33715 32432
add0 193
law 33794
subst 33792 193 7954 33793 33795
mp 33789 33790 33796
+ 168 6
= 33798 1
s 7
s 29518
= 33801 1
s 9
s 32243
= 33804 193
refl 33803
law 33806
subst 33805 9 32230 32251 33807
= 33801 193
refl 33800
law 33810
subst 33809 7 9 3649 33811
subst 33802 33803 33784 33808 33812
addS 6 1
law 33814
subst 33799 33800 33784 33813 33815
intro 33816
gen 33817
mp 33787 33797 33818
gen 33819
mp 12 33782 33820
intro 33821
+ 0 193
= 33823 193
imp 3 33824
all 33825
+ 0 0
= 33827 0
ind 3
mp 33828 33829 18247
+ 0 6
= 33831 1
s 2
s 23171
= 33834 193
refl 33833
law 33836
subst 33835 2 1 3649 33837
addS 0 1
law 33839
subst 33832 33833 193 33838 33840
intro 33841
gen 33842
mp 33826 33830 33843
mp 4 33822 33844"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 10
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 9
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 8
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 1
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 4
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 2
theorem result15 : part15.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part15.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 10 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 9 result11
    (link Peanis.Theory.pa target part11.rest 8 result12
    (link Peanis.Theory.pa target part12.rest 1 result13
    (link Peanis.Theory.pa target part13.rest 4 result14
    (link Peanis.Theory.pa target part14.rest 2 result15 bodyOk))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (n0 + n1)) → False)) → False) → (((Nat.succ 0) + n8) = (n0 + n1))) → ((((∀ n9 : Nat, ((((n0 + n1) + n9) = (Nat.succ 0)) → False)) → False) → (n8 = 0)) → False)) → False) → ((((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n1) → False)) → False) → (n7 = 0)) → ((((∀ n9 : Nat, (((n1 + n9) = n8) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((n1 + n9) = n8) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n8) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n8) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n8) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n1) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n1) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n1) * n14))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) * n7) = n10) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((n5 = (n6 * n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n5 = n3))) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n2) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = ((n0 + n1) + n2)) → False)) → False) → (((Nat.succ 0) + n8) = ((n0 + n1) + n2))) → ((((∀ n9 : Nat, (((((n0 + n1) + n2) + n9) = (Nat.succ 0)) → False)) → False) → (n8 = 0)) → False)) → False) → ((((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n2) → False)) → False) → (n7 = 0)) → ((((∀ n9 : Nat, (((n2 + n9) = n8) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((n2 + n9) = n8) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n8) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n8) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n8) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n2) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n2) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) * n7) = n10) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((n5 = (n6 * n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n5 = n4))) → (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (n1 + n2)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (n1 + n2)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (n1 + n2)) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (n0 + (n1 + n2))) → False)) → False) → (((Nat.succ 0) + n8) = (n0 + (n1 + n2)))) → ((((∀ n9 : Nat, ((((n0 + (n1 + n2)) + n9) = (Nat.succ 0)) → False)) → False) → (n8 = 0)) → False)) → False) → ((((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (n1 + n2)) → False)) → False) → (n7 = 0)) → ((((∀ n9 : Nat, ((((n1 + n2) + n9) = n8) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, ((((((n1 + n2) + n9) = n8) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n8) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n8) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n8) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (n1 + n2)) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ (n1 + n2)) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ (n1 + n2)) * n14))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) * n7) = n10) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((n5 = (n6 * n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n5 = (n3 * n4))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, ((((∃ n9 : Nat, (((Nat.succ 0) + n9) = (n0 + n1))) → (((Nat.succ 0) + n8) = (n0 + n1))) ∧ ((∃ n9 : Nat, (((n0 + n1) + n9) = (Nat.succ 0))) → (n8 = 0))) ∧ (((∃ n9 : Nat, (((Nat.succ n8) + n9) = n1)) → (n7 = 0)) ∧ ((∃ n9 : Nat, ((n1 + n9) = n8)) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((n1 + n9) = n8) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n8)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n8) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n8) * n14))) + n10)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n1)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n1) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n1) * n14))) + n11)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)))))))) ∧ (((n11 * n12) * n7) = n10))))))))))))) ∧ (n5 = (n6 * n7)))))) → (n5 = n3))) → ((∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n2) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, ((((∃ n9 : Nat, (((Nat.succ 0) + n9) = ((n0 + n1) + n2))) → (((Nat.succ 0) + n8) = ((n0 + n1) + n2))) ∧ ((∃ n9 : Nat, ((((n0 + n1) + n2) + n9) = (Nat.succ 0))) → (n8 = 0))) ∧ (((∃ n9 : Nat, (((Nat.succ n8) + n9) = n2)) → (n7 = 0)) ∧ ((∃ n9 : Nat, ((n2 + n9) = n8)) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((n2 + n9) = n8) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n8)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n8) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n8) * n14))) + n10)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n2)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n2) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n11)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)))))))) ∧ (((n11 * n12) * n7) = n10))))))))))))) ∧ (n5 = (n6 * n7)))))) → (n5 = n4))) → (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (n1 + n2))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (n1 + n2)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (n1 + n2)) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, ((((∃ n9 : Nat, (((Nat.succ 0) + n9) = (n0 + (n1 + n2)))) → (((Nat.succ 0) + n8) = (n0 + (n1 + n2)))) ∧ ((∃ n9 : Nat, (((n0 + (n1 + n2)) + n9) = (Nat.succ 0))) → (n8 = 0))) ∧ (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (n1 + n2))) → (n7 = 0)) ∧ ((∃ n9 : Nat, (((n1 + n2) + n9) = n8)) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, ((((n1 + n2) + n9) = n8) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n8)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n8) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n8) * n14))) + n10)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = (n1 + n2))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ (n1 + n2)) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ (n1 + n2)) * n14))) + n11)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)))))))) ∧ (((n11 * n12) * n7) = n10))))))))))))) ∧ (n5 = (n6 * n7)))))) → (n5 = (n3 * n4))))))))))) :=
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
