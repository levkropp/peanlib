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
v n1
+ 0 1
* 2 2
+ 3 0
v n2
v n0
+ 5 6
* 7 7
+ 8 5
= 4 9
= 0 5
= 1 6
bot
imp 12 13
imp 11 14
imp 15 13
imp 10 16
imp 16 10
imp 18 13
imp 17 19
imp 20 13
all 21
all 22
all 23
all 24"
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
= 25 18
imp 99 89
all 100
imp 101 89
all 102
all 103
= 5 1
= 25 5
imp 106 89
all 107
imp 108 89
imp 105 109
all 110
all 111
v n3
+ 113 1
= 114 17
imp 115 89
all 116
imp 117 89
= 114 5
imp 119 89
all 120
imp 121 89
imp 109 122
imp 118 123
all 124
all 125
all 126
v n4
+ 128 1
= 129 113
imp 130 89
all 131
imp 132 89
+ 128 17
+ 134 1
+ 113 5
= 135 136
imp 137 89
all 138
imp 139 89
imp 109 140
imp 133 141
all 142
all 143
all 144
all 145
* 128 17
+ 147 1
* 113 5
= 148 149
imp 150 89
all 151
imp 152 89
imp 109 153
imp 133 154
all 155
all 156
all 157
all 158
s 17
+ 160 1
= 161 6
imp 162 89
all 163
imp 164 89
imp 109 165
all 166
all 167
= 7 5
imp 169 89
all 170
imp 171 89
imp 172 89
all 173
= 161 5
imp 175 89
all 176
imp 177 89
imp 105 89
imp 178 179
all 180
all 181
= 1 0
imp 183 89
s 1
= 5 185
imp 186 89
all 187
imp 188 89
imp 184 189
all 190
imp 109 89
= 8 17
imp 193 89
all 194
imp 195 89
imp 192 196
all 197
all 198
imp 179 178
imp 109 200
all 201
all 202
+ 128 113
s 204
+ 205 1
= 206 18
imp 207 89
all 208
imp 209 89
* 204 204
+ 211 128
s 212
+ 213 1
* 18 18
+ 215 17
= 214 216
imp 217 89
all 218
imp 219 89
imp 210 220
all 221
all 222
all 223
all 224
+ 113 17
* 226 226
+ 227 113
* 8 8
+ 229 5
= 228 230
= 226 8
imp 231 232
all 233
all 234
all 235
all 236
= 113 5
= 17 1
imp 239 89
imp 238 240
imp 241 89
imp 231 242
all 243
all 244
all 245
all 246
= 113 17
imp 248 179
imp 249 89
* 136 136
+ 251 113
* 25 25
+ 253 17
= 252 254
imp 250 255
imp 255 250
hyp
* 134 134
+ 259 128
* 114 114
+ 261 113
= 260 262
= 128 113
imp 264 240
imp 265 89
imp 263 266
v n5
+ 268 113
* 269 269
+ 270 268
= 271 230
= 268 5
= 113 1
imp 274 89
imp 273 275
imp 276 89
imp 272 277
all 278
v n6
+ 280 17
* 281 281
+ 282 280
= 283 230
= 280 5
imp 285 240
imp 286 89
imp 284 287
all 288
all 289
spec 246 113 258
spec 290 5 291
spec 279 17 292
spec 267 1 293
mp 257 258 294
* 42 42
+ 296 1
= 297 252
= 1 128
mp 248 258 258
intro 300
intro 301
mp 249 258 302
intro 303
dne 304
refl 113
law 306
subst 299 113 17 305 307
= 262 252
= 1 17
mp 105 258 258
intro 311
intro 312
mp 249 258 313
intro 314
dne 315
refl 5
law 317
subst 310 5 1 316 318
refl 254
law 320
subst 309 1 5 319 321
subst 298 17 113 308 322
intro 323
mp 256 295 324
intro 325
gen 326
gen 327
gen 328
gen 329
intro 330
mp 238 258 258
= 226 114
+ 1 113
= 334 13
imp 335 238
+ 1 128
= 337 13
= 128 5
imp 338 339
all 340
spec 46 17 258
spec 341 1 342
spec 336 113 343
= 204 1
+ 128 5
= 13 346
subst 299 113 5 258 307
subst 310 5 113 348 318
refl 114
law 350
subst 347 113 5 349 351
subst 345 8 114 352 258
mp 333 344 353
mp 239 332 354
intro 355
intro 356
+ 227 5
= 228 358
= 337 42
= 128 17
imp 360 361
+ 1 268
= 363 13
imp 364 273
all 365
spec 46 113 258
spec 366 5 367
spec 362 227 368
= 212 1
* 1 1
+ 371 17
+ 211 17
= 372 373
= 1 18
= 1 204
refl 226
law 377
subst 376 226 8 258 378
refl 8
law 380
subst 375 8 226 379 381
refl 358
law 383
subst 374 226 8 382 384
subst 370 230 358 385 258
mp 359 369 386
mp 238 357 387
intro 388
= 212 254
= 204 25
imp 390 391
+ 268 128
* 393 393
+ 394 268
= 395 230
= 393 8
imp 396 397
all 398
= 281 8
imp 284 400
all 401
all 402
spec 236 113 258
spec 403 17 404
spec 399 5 405
spec 392 1 406
mp 231 407 258
mp 232 389 408
intro 409
gen 410
gen 411
gen 412
gen 413
mp 247 331 414
intro 415
+ 204 1
= 417 18
imp 418 89
all 419
imp 420 89
imp 421 89
= 230 228
s 216
+ 424 1
= 425 212
imp 426 89
all 427
imp 428 89
s 228
+ 430 1
= 431 5
imp 432 89
all 433
imp 434 89
= 216 1
imp 436 89
imp 435 437
spec 181 230 258
spec 438 228 439
s 18
+ 441 1
= 442 204
imp 443 89
all 444
imp 445 89
s 226
+ 447 1
+ 268 5
= 448 449
imp 450 89
all 451
imp 452 89
* 449 449
+ 454 268
= 431 455
imp 456 89
all 457
imp 458 89
imp 453 459
s 269
+ 461 1
= 462 18
imp 463 89
all 464
imp 465 89
s 271
+ 467 1
= 468 216
imp 469 89
all 470
imp 471 89
imp 466 472
all 473
all 474
spec 224 5 258
spec 475 1 476
spec 222 113 477
spec 460 17 478
= 8 226
imp 480 89
= 19 204
imp 482 89
all 483
imp 484 89
+ 226 1
= 486 5
imp 487 89
all 488
imp 489 89
= 18 1
imp 491 89
= 448 5
imp 493 89
all 494
imp 495 89
imp 492 496
imp 490 497
spec 202 8 258
spec 498 226 499
+ 393 1
= 501 5
imp 502 89
all 503
imp 504 89
imp 505 89
= 8 393
imp 507 89
all 508
imp 509 89
imp 506 510
spec 198 226 258
spec 511 8 512
mp 422 513 258
mp 485 500 514
subst 375 8 226 258 381
mp 232 258 516
intro 517
mp 481 515 518
mp 446 479 519
mp 429 440 520
= 1 212
refl 228
law 523
subst 522 228 230 258 524
mp 423 521 525
mp 89 258 526
intro 527
s 395
+ 529 1
= 530 5
imp 531 89
all 532
imp 533 89
imp 370 89
imp 534 535
spec 181 228 258
spec 536 230 537
s 393
+ 539 1
= 540 136
imp 541 89
all 542
imp 543 89
= 530 252
imp 545 89
all 546
imp 547 89
imp 544 548
+ 280 268
s 550
+ 551 1
= 552 18
imp 553 89
all 554
imp 555 89
* 550 550
+ 557 280
s 558
+ 559 1
= 560 216
imp 561 89
all 562
imp 563 89
imp 556 564
all 565
v n7
+ 567 113
s 568
+ 569 1
= 570 18
imp 571 89
all 572
imp 573 89
* 568 568
+ 575 567
s 576
+ 577 1
= 578 216
imp 579 89
all 580
imp 581 89
imp 574 582
all 583
all 584
spec 224 113 258
spec 585 17 586
spec 566 5 587
spec 549 1 588
imp 232 89
imp 345 89
= 540 5
imp 592 89
all 593
imp 594 89
imp 591 595
imp 505 596
spec 202 226 258
spec 597 8 598
mp 421 599 258
mp 590 600 258
mp 210 589 601
mp 220 538 602
mp 231 603 258
mp 89 258 604
intro 605
mp 422 528 606
intro 607
dne 608
intro 609
dne 610
intro 611
gen 612
gen 613
gen 614
gen 615
mp 237 416 616
intro 617
+ 211 204
s 619
+ 620 1
= 621 216
imp 622 89
all 623
imp 624 89
= 214 620
imp 626 89
all 627
imp 628 89
+ 394 393
s 630
= 530 631
imp 632 89
all 633
imp 634 89
+ 631 1
= 636 5
imp 637 89
all 638
imp 639 89
imp 640 534
imp 635 641
= 560 17
imp 643 89
all 644
imp 645 89
= 560 5
imp 647 89
all 648
imp 649 89
imp 109 650
imp 646 651
all 652
+ 227 226
s 654
spec 126 430 258
spec 653 655 656
spec 642 230 657
+ 212 1
= 659 619
imp 660 89
all 661
imp 662 89
+ 395 1
= 664 5
imp 665 89
all 666
imp 667 89
= 530 6
imp 669 89
all 670
imp 671 89
imp 668 672
spec 167 228 258
spec 673 654 674
= 129 204
imp 676 89
all 677
imp 678 89
+ 211 1
= 680 211
imp 681 89
all 682
imp 683 89
+ 394 1
= 685 394
imp 686 89
all 687
imp 688 89
+ 268 1
= 690 5
imp 691 89
all 692
imp 693 89
+ 394 5
= 664 695
imp 696 89
all 697
imp 698 89
imp 694 699
imp 689 700
+ 557 1
= 702 557
imp 703 89
all 704
imp 705 89
+ 557 17
+ 707 1
+ 557 5
= 708 709
imp 710 89
all 711
imp 712 89
imp 109 713
imp 706 714
all 715
+ 567 280
* 717 717
+ 718 1
= 719 113
imp 720 89
all 721
imp 722 89
+ 718 17
+ 724 1
= 725 136
imp 726 89
all 727
imp 728 89
imp 109 729
imp 723 730
all 731
all 732
spec 145 227 258
spec 733 227 734
spec 716 113 735
spec 701 226 736
spec 92 227 258
mp 684 737 738
= 690 449
imp 740 89
all 741
imp 742 89
spec 103 113 258
spec 743 17 744
mp 679 739 745
mp 663 675 746
mp 629 658 747
* 205 205
+ 749 1
= 750 216
imp 751 89
all 752
imp 753 89
= 621 749
imp 755 89
all 756
imp 757 89
* 539 539
= 636 759
imp 760 89
all 761
imp 762 89
+ 759 1
= 764 5
imp 765 89
all 766
imp 767 89
imp 768 640
imp 763 769
+ 557 550
s 771
+ 772 1
= 773 17
imp 774 89
all 775
imp 776 89
= 773 5
imp 778 89
all 779
imp 780 89
imp 109 781
imp 777 782
all 783
* 447 447
spec 126 655 258
spec 784 785 786
spec 770 230 787
+ 655 226
= 789 785
spec 756 226 258
+ 620 204
= 792 1
* 17 17
* 17 113
* 113 113
+ 113 796
+ 113 797
+ 795 798
+ 795 799
+ 794 800
+ 17 801
+ 17 802
+ 51 803
= 1 749
= 749 1
+ 17 113
+ 51 807
* 808 808
+ 113 128
+ 51 810
* 811 811
= 812 1
+ 795 797
+ 795 814
+ 794 815
+ 17 816
+ 808 817
* 113 128
* 128 128
+ 128 820
+ 819 821
+ 819 822
+ 796 823
+ 113 824
+ 811 825
= 826 1
+ 807 817
+ 51 828
+ 810 825
+ 51 830
+ 51 1
= 831 832
= 830 1
+ 113 817
+ 17 835
+ 128 825
+ 113 837
= 838 114
= 837 1
+ 113 816
+ 17 841
+ 128 824
+ 113 843
= 844 114
= 843 1
+ 113 815
+ 794 847
+ 128 823
+ 796 849
+ 796 1
= 850 851
= 849 1
+ 113 814
+ 795 854
+ 128 822
+ 819 856
+ 819 1
= 857 858
+ 128 858
+ 819 129
= 860 861
+ 268 8
+ 5 690
= 863 864
all 865
spec 34 113 258
spec 866 795 867
spec 862 797 868
refl 855
law 870
subst 859 854 799 869 871
spec 862 814 868
subst 853 855 800 872 873
refl 848
law 875
subst 852 847 800 874 876
+ 128 851
+ 796 129
= 878 879
spec 866 794 867
spec 880 815 881
subst 846 848 801 877 882
refl 842
law 884
subst 845 841 801 883 885
+ 128 114
+ 113 129
= 887 888
spec 866 17 867
spec 889 816 890
subst 840 842 802 886 891
refl 836
law 893
subst 839 835 802 892 894
+ 810 1
= 896 888
+ 346 1
+ 128 8
= 898 899
all 900
spec 23 17 258
spec 901 113 902
spec 897 817 903
subst 834 836 803 895 904
refl 829
law 906
subst 833 828 803 905 907
+ 811 1
+ 51 896
= 909 910
+ 51 5
+ 912 1
+ 51 8
= 913 914
all 915
spec 23 51 258
spec 916 807 917
spec 911 817 918
subst 827 829 804 908 919
* 51 808
* 807 808
+ 921 922
* 51 811
* 810 811
+ 924 925
= 926 1
+ 808 922
+ 811 925
= 929 909
= 925 1
+ 794 795
+ 17 932
+ 933 814
+ 796 819
+ 113 935
+ 936 822
= 937 1
+ 932 814
+ 17 939
+ 935 822
+ 113 941
= 942 114
+ 935 1
+ 796 858
= 944 945
+ 820 5
+ 947 1
+ 820 8
= 948 949
all 950
spec 23 794 258
spec 951 795 952
spec 946 814 953
refl 940
law 955
subst 943 939 816 954 956
+ 936 1
+ 113 944
= 958 959
spec 901 932 902
spec 960 814 961
subst 938 940 817 957 962
* 17 808
* 113 808
+ 964 965
* 113 811
* 128 811
+ 967 968
= 969 1
+ 933 965
+ 936 968
= 972 958
= 968 1
+ 795 796
+ 113 975
spec 862 796 868
* 113 51
* 113 807
+ 978 979
* 128 51
* 128 810
+ 981 982
= 983 1
+ 113 979
+ 128 982
= 986 129
= 982 1
* 113 17
+ 989 796
* 128 113
+ 991 820
+ 1 820
= 992 993
* 128 1
* 1 128
= 995 996
spec 66 113 258
spec 997 17 998
refl 990
law 1000
subst 994 989 795 999 1001
* 128 114
+ 991 995
= 1003 1004
* 268 8
* 268 5
* 268 1
+ 1007 1008
= 1006 1009
all 1010
spec 74 113 258
spec 1011 17 1012
spec 1005 113 1013
subst 988 990 975 1002 1014
refl 985
law 1016
subst 987 979 975 1015 1017
+ 1 982
= 983 1019
spec 53 113 258
refl 980
law 1022
subst 1020 978 113 1021 1023
subst 984 985 976 1018 1024
* 128 832
+ 981 995
= 1026 1027
spec 1011 51 1012
spec 1028 807 1029
subst 974 980 976 1025 1030
subst 974 976 814 977 1031
refl 971
law 1033
subst 973 965 814 1032 1034
+ 1 968
= 969 1036
= 967 1
* 17 51
* 17 807
+ 1039 1040
* 113 810
+ 978 1042
= 1043 1
+ 17 1040
+ 113 1042
= 1046 114
* 113 114
* 113 1
+ 796 1049
= 1048 1050
* 128 8
* 128 5
+ 1053 995
= 1052 1054
all 1055
spec 74 17 258
spec 1056 17 1057
spec 1051 113 1058
refl 1045
law 1060
subst 1047 1040 932 1059 1061
+ 1 1042
= 1043 1063
spec 53 17 258
refl 1041
law 1066
subst 1064 1039 17 1065 1067
subst 1044 1045 933 1062 1068
* 113 832
+ 978 1049
= 1070 1071
spec 1056 51 1057
spec 1072 807 1073
subst 1038 1041 933 1069 1074
refl 966
law 1076
subst 1037 964 933 1075 1077
subst 970 971 934 1035 1078
* 810 1
+ 1049 995
= 1080 1081
* 346 1
+ 995 59
= 1083 1084
all 1085
spec 80 17 258
spec 1086 113 1087
spec 1082 808 1088
subst 931 966 934 1079 1089
subst 931 934 817 963 1090
refl 928
law 1092
subst 930 922 817 1091 1093
+ 1 925
= 926 1095
= 924 1
* 51 51
* 51 807
+ 1098 1099
* 51 810
+ 1098 1101
= 1102 1
+ 51 1099
+ 51 1101
= 1105 832
= 1101 1
* 51 17
* 51 113
+ 1108 1109
* 51 128
+ 1109 1111
= 1112 1
+ 17 1109
+ 113 1111
= 1115 114
spec 56 113 258
refl 1114
law 1118
subst 1116 1109 113 1117 1119
+ 1 1111
= 1112 1121
spec 56 17 258
refl 1110
law 1124
subst 1122 1108 17 1123 1125
subst 1113 1114 807 1120 1126
* 51 114
+ 1109 55
= 1128 1129
* 51 8
* 51 5
+ 1132 55
= 1131 1133
all 1134
spec 74 51 258
spec 1135 17 1136
spec 1130 113 1137
subst 1107 1110 807 1127 1138
refl 1104
law 1140
subst 1106 1099 807 1139 1141
+ 1 1101
= 1102 1143
spec 56 51 258
refl 1100
law 1146
subst 1144 1098 51 1145 1147
subst 1103 1104 808 1142 1148
* 51 832
+ 1098 55
= 1150 1151
spec 1135 51 1136
spec 1152 807 1153
subst 1097 1100 808 1149 1154
refl 923
law 1156
subst 1096 921 808 1155 1157
subst 927 928 818 1094 1158
* 811 1
+ 55 1080
= 1160 1161
* 912 1
+ 55 59
= 1163 1164
all 1165
spec 80 51 258
spec 1166 807 1167
spec 1162 808 1168
subst 813 923 818 1159 1169
subst 813 818 804 920 1170
* 808 447
* 811 205
= 1173 1160
= 205 1
+ 807 51
+ 810 51
= 1177 1
+ 51 113
+ 17 1179
+ 113 832
+ 51 114
= 1181 1182
+ 5 129
= 899 1184
all 1185
spec 34 17 258
spec 1186 51 1187
spec 1183 113 1188
+ 113 51
+ 17 1190
+ 128 51
+ 113 1192
= 1193 114
= 129 337
spec 15 113 258
spec 1195 51 1196
refl 1191
law 1198
subst 1194 1190 1179 1197 1199
spec 897 51 903
subst 1178 1191 1180 1200 1201
subst 1178 1180 808 1189 1202
s 807
= 1 1177
+ 807 0
s 1206
+ 810 0
s 1208
= 1209 185
add0 807
law 1211
refl 1207
law 1213
subst 1210 1206 807 1212 1214
addS 807 0
law 1216
subst 1178 1207 1204 1215 1217
refl 1176
law 1219
subst 1205 1176 1204 1218 1220
= 205 185
spec 1195 17 1196
refl 447
law 1224
subst 1222 226 807 1223 1225
subst 1175 1204 1176 1221 1226
subst 1175 1176 808 1203 1227
refl 1172
law 1229
subst 1174 447 808 1228 1230
* 1 205
= 749 1232
refl 785
law 1234
subst 1233 447 808 1228 1235
subst 806 1172 809 1231 1236
subst 806 809 804 1171 1237
subst 805 785 804 1238 1235
+ 51 817
+ 1240 807
+ 51 825
+ 1242 810
= 1243 1
+ 817 807
+ 51 1245
+ 825 810
+ 51 1247
= 1248 832
= 1247 1
+ 816 807
+ 17 1251
+ 824 810
+ 113 1253
= 1254 114
= 1253 1
+ 17 800
+ 794 1257
+ 796 114
+ 113 851
= 1259 1260
+ 820 1
+ 5 1262
= 949 1263
all 1264
spec 34 794 258
spec 1265 17 1266
spec 1261 800 1267
+ 815 807
+ 794 1269
+ 823 810
+ 796 1271
= 1272 851
= 1271 1
+ 17 799
+ 795 1275
+ 819 114
+ 113 858
= 1277 1278
* 128 268
+ 1280 8
+ 1280 1
+ 5 1282
= 1281 1283
all 1284
spec 34 795 258
spec 1285 17 1286
spec 1279 799 1287
+ 814 807
+ 795 1289
+ 822 810
+ 819 1291
= 1292 858
= 1291 1
+ 17 798
+ 795 1295
spec 1279 798 1287
+ 797 807
+ 795 1298
+ 821 810
+ 819 1300
= 1301 858
= 1300 1
+ 17 797
+ 113 1304
spec 889 797 890
+ 796 807
+ 113 1307
+ 820 810
+ 128 1309
= 1310 129
= 1309 1
+ 796 113
+ 17 1313
+ 820 128
+ 113 1315
= 1316 114
= 1262 993
spec 15 796 258
spec 1318 113 1319
refl 1314
law 1321
subst 1317 1313 797 1320 1322
+ 820 114
+ 113 1262
= 1324 1325
* 268 268
+ 1327 8
+ 1327 1
+ 5 1329
= 1328 1330
all 1331
spec 34 796 258
spec 1332 17 1333
spec 1326 113 1334
subst 1312 1314 1304 1323 1335
refl 1308
law 1337
subst 1311 1307 1304 1336 1338
+ 821 1
+ 128 1262
= 1340 1341
+ 449 1
= 1343 863
all 1344
spec 23 113 258
spec 1345 796 1346
spec 1342 807 1347
subst 1303 1308 1305 1339 1348
subst 1303 1305 1295 1306 1349
refl 1299
law 1351
subst 1302 1298 1295 1350 1352
+ 822 1
+ 819 1340
= 1354 1355
+ 1280 5
+ 1357 1
= 1358 1281
all 1359
spec 23 795 258
spec 1360 797 1361
spec 1356 807 1362
subst 1294 1299 1296 1353 1363
subst 1294 1296 1275 1297 1364
refl 1290
law 1366
subst 1293 1289 1275 1365 1367
+ 823 1
+ 819 1354
= 1369 1370
spec 1360 814 1361
spec 1371 807 1372
subst 1274 1290 1276 1368 1373
subst 1274 1276 1257 1288 1374
refl 1270
law 1376
subst 1273 1269 1257 1375 1377
+ 824 1
+ 796 1369
= 1379 1380
spec 951 815 952
spec 1381 807 1382
subst 1256 1270 1258 1378 1383
subst 1256 1258 802 1268 1384
refl 1252
law 1386
subst 1255 1251 802 1385 1387
+ 825 1
+ 113 1379
= 1389 1390
spec 901 816 902
spec 1391 807 1392
subst 1250 1252 803 1388 1393
refl 1246
law 1395
subst 1249 1245 803 1394 1396
+ 1242 1
+ 51 1389
= 1398 1399
spec 916 817 917
spec 1400 807 1401
subst 1244 1246 804 1397 1402
+ 1240 226
+ 1242 204
= 1405 1398
refl 1404
law 1407
subst 1406 226 807 1223 1408
+ 1 204
= 792 1410
= 620 1
+ 817 51
+ 825 51
= 1414 1
+ 51 816
+ 17 1416
spec 1183 816 1188
+ 816 51
+ 17 1419
+ 824 51
+ 113 1421
= 1422 114
= 1421 1
+ 51 815
+ 794 1425
+ 796 832
+ 51 851
= 1427 1428
spec 1265 51 1266
spec 1429 815 1430
+ 815 51
+ 794 1432
+ 823 51
+ 796 1434
= 1435 851
= 1434 1
+ 51 814
+ 795 1438
+ 819 832
+ 51 858
= 1440 1441
spec 1285 51 1286
spec 1442 814 1443
+ 814 51
+ 795 1445
+ 822 51
+ 819 1447
= 1448 858
= 1447 1
+ 51 797
+ 795 1451
spec 1442 797 1443
+ 797 51
+ 795 1454
+ 821 51
+ 819 1456
= 1457 858
= 1456 1
+ 51 796
+ 113 1460
+ 128 832
+ 51 129
= 1462 1463
spec 866 51 867
spec 1464 796 1465
+ 796 51
+ 113 1467
+ 820 51
+ 128 1469
= 1470 129
spec 1318 51 1319
refl 1468
law 1473
subst 1471 1467 1460 1472 1474
spec 1342 51 1347
subst 1459 1468 1461 1475 1476
subst 1459 1461 1451 1466 1477
refl 1455
law 1479
subst 1458 1454 1451 1478 1480
spec 1356 51 1362
subst 1450 1455 1452 1481 1482
subst 1450 1452 1438 1453 1483
refl 1446
law 1485
subst 1449 1445 1438 1484 1486
spec 1371 51 1372
subst 1437 1446 1439 1487 1488
subst 1437 1439 1425 1444 1489
refl 1433
law 1491
subst 1436 1432 1425 1490 1492
spec 1381 51 1382
subst 1424 1433 1426 1493 1494
subst 1424 1426 1416 1431 1495
refl 1420
law 1497
subst 1423 1419 1416 1496 1498
spec 1391 51 1392
subst 1415 1420 1417 1499 1500
subst 1415 1417 1240 1418 1501
s 817
= 1 1414
+ 817 0
s 1505
+ 825 0
s 1507
= 1508 185
add0 817
law 1510
refl 1506
law 1512
subst 1509 1505 817 1511 1513
addS 817 0
law 1515
subst 1415 1506 1503 1514 1516
refl 1413
law 1518
subst 1504 1413 1503 1517 1519
= 620 185
= 619 1
+ 795 975
+ 794 1523
+ 1524 807
+ 819 820
+ 819 1526
+ 796 1527
+ 1528 810
= 1529 1
+ 17 815
+ 794 1531
spec 1261 815 1267
+ 1523 807
+ 794 1534
+ 1527 810
+ 796 1536
= 1537 851
= 1536 1
+ 17 814
+ 795 1540
spec 1279 814 1287
+ 975 807
+ 795 1543
+ 1526 810
+ 819 1545
= 1546 858
= 1545 1
+ 795 1304
spec 1279 797 1287
+ 795 1307
+ 819 1309
= 1552 858
refl 1551
law 1554
subst 1553 1307 1304 1336 1555
+ 1526 1
+ 819 1262
= 1557 1558
spec 1360 796 1361
spec 1559 807 1560
subst 1548 1551 1549 1556 1561
subst 1548 1549 1540 1550 1562
refl 1544
law 1564
subst 1547 1543 1540 1563 1565
+ 1527 1
+ 819 1557
= 1567 1568
spec 1360 975 1361
spec 1569 807 1570
subst 1539 1544 1541 1566 1571
subst 1539 1541 1531 1542 1572
refl 1535
law 1574
subst 1538 1534 1531 1573 1575
+ 1528 1
+ 796 1567
= 1577 1578
spec 951 1523 952
spec 1579 807 1580
subst 1530 1535 1532 1576 1581
subst 1530 1532 817 1533 1582
+ 1524 226
+ 1528 204
= 1585 1577
refl 1584
law 1587
subst 1586 226 807 1223 1588
= 619 1410
= 211 1
* 807 807
* 810 810
= 1593 1
+ 932 975
spec 946 975 953
+ 1040 979
+ 1042 982
= 1598 1
+ 932 979
+ 935 982
= 1601 944
refl 1600
law 1603
subst 1602 979 975 1015 1604
= 1598 1019
refl 1597
law 1607
subst 1606 1040 932 1059 1608
subst 1599 1600 1595 1605 1609
spec 1082 807 1088
subst 1594 1597 1595 1610 1611
subst 1594 1595 1524 1596 1612
* 807 226
* 810 204
= 1615 1080
refl 1614
law 1617
subst 1616 226 807 1223 1618
* 1 204
= 211 1620
refl 227
law 1622
subst 1621 226 807 1223 1623
subst 1591 1614 1592 1619 1624
subst 1591 1592 1524 1613 1625
refl 654
law 1627
subst 1590 227 1524 1626 1628
subst 1522 1584 1525 1589 1629
subst 1522 1525 817 1583 1630
refl 655
law 1632
subst 1521 654 817 1631 1633
subst 1412 1503 1413 1520 1634
subst 1412 1413 1240 1502 1635
refl 789
law 1637
subst 1411 655 1240 1636 1638
subst 793 1404 1241 1409 1639
subst 793 1241 804 1403 1640
subst 793 804 785 1239 1641
mp 790 791 1642
intro 1643
mp 758 788 1644
+ 215 1
= 1646 216
imp 1647 89
all 1648
imp 1649 89
= 750 215
imp 1651 89
all 1652
imp 1653 89
= 764 227
imp 1655 89
all 1656
imp 1657 89
+ 227 1
= 1659 5
imp 1660 89
all 1661
imp 1662 89
imp 1663 768
imp 1658 1664
* 551 551
+ 1666 1
= 1667 17
imp 1668 89
all 1669
imp 1670 89
= 1667 5
imp 1672 89
all 1673
imp 1674 89
imp 109 1675
imp 1671 1676
all 1677
spec 126 785 258
spec 1678 229 1679
spec 1665 230 1680
= 540 226
imp 1682 89
all 1683
imp 1684 89
* 226 5
= 764 1686
imp 1687 89
all 1688
imp 1689 89
imp 595 1690
imp 1685 1691
= 552 204
imp 1693 89
all 1694
imp 1695 89
* 551 17
+ 1697 1
* 204 5
= 1698 1699
imp 1700 89
all 1701
imp 1702 89
imp 109 1703
imp 1696 1704
all 1705
s 717
+ 1707 1
= 1708 113
imp 1709 89
all 1710
imp 1711 89
* 1707 17
+ 1713 1
= 1714 149
imp 1715 89
all 1716
imp 1717 89
imp 109 1718
imp 1712 1719
all 1720
all 1721
spec 158 447 258
spec 1722 8 1723
spec 1706 447 1724
spec 1692 8 1725
mp 210 1726 258
mp 210 1727 258
mp 1654 1681 1728
= 1659 358
imp 1730 89
all 1731
imp 1732 89
spec 103 229 258
spec 1733 5 1734
mp 1650 1729 1735
mp 754 1645 1736
mp 625 748 1737
intro 1738
gen 1739
gen 1740
gen 1741
gen 1742
mp 225 618 1743
intro 1744
s 113
+ 1746 1
= 1747 17
imp 1748 89
all 1749
imp 1750 89
spec 190 1 258
mp 184 1752 258
s 128
+ 1754 1
= 1755 113
imp 1756 89
all 1757
imp 1758 89
spec 1757 1 258
+ 1754 5
= 1761 1
= 1 113
= 1 134
refl 136
law 1765
subst 1764 136 17 258 1766
refl 17
law 1768
subst 1763 17 136 1767 1769
= 1761 129
subst 310 5 185 258 318
+ 51 334
+ 113 185
+ 128 6
= 1 1775
= 1775 1
+ 128 912
= 1778 1
+ 51 346
= 1780 832
spec 1195 1 1196
refl 1182
law 1783
subst 1781 114 334 1782 1784
spec 1464 1 1465
subst 1779 1182 1773 1785 1786
= 1775 129
= 6 1
+ 1 51
spec 15 1 258
spec 14 51 1791
+ 5 51
= 1 1793
= 1793 1
+ 1 0
s 1796
+ 5 0
s 1798
= 1799 185
add0 1
law 1801
refl 1797
law 1803
subst 1800 1796 1 1802 1804
addS 1 0
law 1806
subst 1795 1797 185 1805 1807
refl 1790
law 1809
subst 1794 1790 185 1808 1810
subst 1789 1790 832 1792 1811
refl 1774
law 1813
subst 1788 185 832 1812 1814
subst 1777 1181 1773 1787 1815
subst 1776 1774 1773 1816 1814
+ 1179 1
+ 51 128
+ 1819 5
= 1820 1
+ 1819 1
= 1822 1463
spec 916 113 917
spec 1823 1 1824
subst 1821 1182 1773 1785 1825
= 1761 13
= 1754 1
= 1 1192
= 1192 1
+ 113 0
s 1831
+ 128 0
s 1833
= 1834 185
add0 113
law 1836
refl 1832
law 1838
subst 1835 1831 113 1837 1839
addS 113 0
law 1841
subst 1830 1832 1746 1840 1842
refl 1190
law 1844
subst 1829 1190 1746 1843 1845
subst 1828 1190 1179 1197 1846
refl 1747
law 1848
subst 1827 1746 1179 1847 1849
subst 1762 1818 1773 1826 1850
subst 1762 1773 1774 1817 1851
subst 1771 185 5 1772 1852
subst 1762 136 17 1770 1853
mp 1748 1760 1854
intro 1855
mp 1759 258 1856
intro 1857
gen 1858
mp 188 1753 1859
intro 1860
dne 1861
mp 1751 258 1862
intro 1863
= 113 114
= 1 5
refl 1
law 1867
subst 1866 1 0 258 1868
= 1 1831
+ 17 0
add0 17
law 1872
refl 1871
law 1874
subst 1870 1871 17 1873 1875
subst 1865 0 1 1869 1876
subst 274 25 5 258 1877
mp 37 258 1878
intro 1879
dne 1880
mp 1751 258 1881
intro 1882
mp 184 1864 1883
intro 1884
dne 1885
mp 1751 258 1886
intro 1887
gen 1888
mp 108 258 1889
intro 1890
dne 1891
intro 1892
intro 1893
gen 1894
gen 1895
mp 203 1745 1896
intro 1897
imp 178 89
= 8 160
imp 1900 89
all 1901
imp 1902 89
imp 1899 1903
all 1904
imp 198 1905
all 1906
imp 97 89
= 8 0
imp 1909 89
all 1910
imp 1911 89
imp 1908 1912
all 1913
ind 198
spec 97 1 258
mp 97 258 1916
intro 1917
dne 1918
intro 1919
gen 1920
mp 1914 1915 1921
= 25 1746
imp 1923 89
all 1924
imp 1925 89
= 8 1754
imp 1927 89
all 1928
imp 1929 89
= 8 113
imp 1931 89
all 1932
imp 1933 89
spec 167 1 258
spec 166 17 1935
imp 122 89
= 129 5
imp 1938 89
all 1939
imp 1940 89
imp 1941 89
= 8 128
imp 1943 89
all 1944
imp 1945 89
imp 1942 1946
spec 1947 1 258
= 1755 5
imp 1949 89
all 1950
imp 1951 89
= 1755 6
imp 1953 89
all 1954
imp 1955 89
imp 1941 1956
spec 167 17 258
spec 1957 1 1958
mp 122 1959 258
subst 1952 185 5 1772 1960
mp 1751 258 1961
intro 1962
mp 1937 1948 1963
mp 1934 1936 1964
subst 1930 185 5 1772 1965
mp 1926 258 1966
intro 1967
gen 1968
mp 188 1753 1969
intro 1970
dne 1971
mp 1903 258 1972
intro 1973
= 8 1746
imp 1975 89
all 1976
imp 1977 89
spec 97 6 258
subst 1978 0 1 1869 1979
mp 1903 258 1980
intro 1981
mp 184 1974 1982
intro 1983
dne 1984
intro 1985
gen 1986
intro 1987
gen 1988
mp 1907 1922 1989
mp 199 1898 1990
intro 1991
= 185 0
imp 1993 89
= 6 185
imp 1995 89
all 1996
imp 1997 89
imp 1994 1998
imp 190 1999
all 2000
= 0 0
imp 2002 89
= 0 185
imp 2004 89
all 2005
imp 2006 89
imp 2003 2007
ind 190
refl 0
law 2010
mp 2002 258 2011
intro 2012
dne 2013
intro 2014
mp 2008 2009 2015
= 185 185
spec 1996 1 258
refl 185
law 2019
mp 2017 2018 2020
intro 2021
intro 2022
intro 2023
gen 2024
mp 2001 2016 2025
mp 191 1992 2026
intro 2027
= 161 17
imp 2029 89
all 2030
imp 2031 89
spec 173 5 258
= 1747 5
imp 2034 89
all 2035
imp 2036 89
imp 109 2037
imp 1751 2038
= 1755 17
imp 2040 89
all 2041
imp 2042 89
imp 109 1952
imp 2043 2044
all 2045
spec 126 6 258
spec 2046 1 2047
spec 2039 5 2048
mp 178 2049 258
spec 111 1 258
spec 110 5 2051
subst 310 5 1 258 318
mp 1866 2052 2053
mp 196 2050 2054
mp 2032 2033 2055
intro 2056
intro 2057
gen 2058
gen 2059
mp 182 2028 2060
intro 2061
nz 1
law 2063
+ 5 185
= 2065 1798
+ 1 6
= 2067 1796
= 6 0
imp 2068 2069
+ 1 160
= 2071 13
= 160 5
imp 2072 2073
all 2074
spec 46 185 258
spec 2075 0 2076
spec 2070 5 2077
+ 17 6
= 2079 1
+ 160 5
= 2081 1
= 1 1871
add0 5
law 2084
refl 1798
law 2086
subst 2083 1798 5 2085 2087
subst 2082 5 1798 2088 258
+ 51 13
= 1 2081
+ 51 17
+ 2092 5
= 2093 1
+ 51 18
= 2095 832
= 25 42
spec 15 5 258
spec 2097 1 2098
refl 914
law 2100
subst 2096 8 13 2099 2101
+ 2092 1
+ 51 25
= 2103 2104
spec 916 5 917
spec 2105 1 2106
subst 2094 914 2090 2102 2107
= 2081 13
= 160 1
spec 2097 51 2098
+ 17 51
= 1 2112
= 2112 1
s 1871
= 2115 185
refl 1799
law 2117
subst 2116 1798 5 2085 2118
addS 5 0
law 2120
subst 2114 1799 6 2119 2121
refl 1793
law 2123
subst 2113 1793 6 2122 2124
subst 2110 1793 912 2111 2125
refl 7
law 2127
subst 2109 6 912 2126 2128
subst 2082 913 2090 2108 2129
subst 2091 7 2090 2130 2128
+ 5 832
+ 17 912
= 2133 1
+ 17 832
= 2135 2104
+ 113 8
+ 5 114
= 2137 2138
all 2139
spec 34 5 258
spec 2140 51 2141
spec 2136 1 2142
subst 2134 914 2090 2102 2143
= 2079 25
refl 2065
law 2146
subst 2145 185 832 1812 2147
subst 2080 2132 2090 2144 2148
subst 2080 2090 7 2131 2149
subst 2080 7 1798 2089 2150
mp 2066 2078 2151
mp 1993 2064 2152
mp 89 258 2153
intro 2154
gen 2155
mp 171 258 2156
intro 2157
dne 2158
intro 2159
gen 2160
mp 174 2062 2161
intro 2162
= 1747 160
imp 2164 89
all 2165
imp 2166 89
spec 2165 1 258
+ 1746 5
= 2169 185
= 1 136
refl 25
law 2172
subst 2171 25 5 258 2173
subst 310 5 25 2174 318
= 2169 1
+ 51 42
s 25
s 136
= 1 2179
= 2179 1
+ 42 51
+ 5 113
+ 2183 51
= 2184 1
+ 1 2092
= 2132 914
spec 34 1 258
spec 33 51 2188
spec 2187 17 2189
+ 1 2112
+ 5 1190
= 2192 8
= 114 334
spec 15 17 258
spec 2194 51 2195
refl 2191
law 2197
subst 2193 2112 2092 2196 2198
+ 2183 1
= 2200 2138
spec 23 1 258
spec 22 17 2202
spec 2201 51 2203
subst 2185 2191 2186 2199 2204
subst 2185 2186 2177 2190 2205
s 42
= 1 2184
+ 42 0
s 2209
+ 2183 0
s 2211
= 2212 185
add0 42
law 2214
refl 2210
law 2216
subst 2213 2209 42 2215 2217
addS 42 0
law 2219
subst 2185 2210 2207 2218 2220
refl 2182
law 2222
subst 2208 2182 2207 2221 2223
= 2179 185
spec 2194 1 2195
refl 2178
law 2227
subst 2225 25 42 2226 2228
subst 2181 2207 2182 2224 2229
subst 2181 2182 2177 2206 2230
subst 2180 2178 2177 2231 2228
+ 1179 5
= 2233 1
+ 51 136
= 2235 832
refl 2104
law 2237
subst 2236 25 42 2226 2238
= 1818 1182
spec 916 17 917
spec 2240 1 2241
subst 2234 2104 2177 2239 2242
= 2169 13
= 1746 1
= 1 1190
= 1190 1
= 1832 185
refl 2115
law 2249
subst 2248 1871 17 1873 2250
addS 17 0
law 2252
subst 2247 2115 160 2251 2253
refl 2112
law 2255
subst 2246 2112 160 2254 2256
subst 2245 2112 2092 2196 2257
refl 161
law 2259
subst 2244 160 2092 2258 2260
subst 2176 2103 2177 2243 2261
subst 2176 2177 2178 2232 2262
subst 2170 25 5 2175 2263
mp 162 2168 2264
intro 2265
mp 2167 258 2266
intro 2267
gen 2268
mp 108 258 2269
intro 2270
dne 2271
intro 2272
gen 2273
gen 2274
mp 168 2163 2275
intro 2276
* 268 113
+ 2278 1
= 2279 147
imp 2280 89
all 2281
imp 2282 89
* 280 128
+ 2284 1
= 2285 2278
imp 2286 89
all 2287
imp 2288 89
* 5 113
+ 2290 995
+ 2278 2291
= 2292 147
spec 2287 2291 258
* 17 128
+ 2295 64
+ 2284 2296
* 1 113
= 2297 2298
= 1 268
= 1 281
refl 449
law 2302
subst 2301 449 128 258 2303
refl 128
law 2305
subst 2300 128 449 2304 2306
* 281 5
+ 2295 2308
+ 2284 2309
* 281 1
= 2310 2311
= 1 346
subst 2313 114 17 258 351
subst 1763 17 114 2314 1769
= 2310 1
* 1 268
* 113 268
+ 2290 2318
+ 2317 2319
+ 64 2320
* 449 114
* 281 346
= 1 2323
= 2323 1
+ 5 268
* 2326 334
+ 17 280
+ 5 128
* 2328 2329
= 2330 1
+ 64 2290
+ 2317 2318
+ 2332 2333
* 5 17
+ 2335 2295
* 5 280
* 128 280
+ 2337 2338
+ 2336 2339
= 2340 1
+ 2290 2333
+ 64 2342
+ 2295 2339
+ 2335 2344
+ 2335 1
= 2345 2346
+ 2337 1
+ 2295 2348
+ 2295 1
+ 2337 2350
= 2349 2351
+ 2318 8
+ 2318 1
+ 5 2354
= 2353 2355
all 2356
spec 34 2290 258
spec 2357 2317 2358
spec 2352 2318 2359
refl 2343
law 2361
subst 2347 2342 2320 2360 2362
+ 2336 1
+ 2335 2350
= 2364 2365
+ 795 5
+ 2367 1
+ 795 8
= 2368 2369
all 2370
spec 23 64 258
spec 2371 2290 2372
spec 2366 2333 2373
subst 2341 2343 2321 2363 2374
* 5 334
* 268 334
+ 2376 2377
* 17 2329
* 280 2329
+ 2379 2380
= 2381 1
+ 2332 2377
+ 2336 2380
= 2384 2364
= 2380 1
+ 1008 2278
* 280 5
+ 2388 2284
= 2389 1
+ 2317 2278
+ 2337 2284
= 2392 2348
* 280 1
* 1 280
= 2394 2395
spec 66 268 258
spec 2396 113 2397
refl 2391
law 2399
subst 2393 2278 2318 2398 2400
+ 1 2284
= 2389 2402
spec 2396 1 2397
refl 2387
law 2405
subst 2403 1008 2317 2404 2406
subst 2390 2391 2333 2401 2407
* 280 8
+ 2388 2394
= 2409 2410
* 567 8
* 567 5
* 567 1
+ 2413 2414
= 2412 2415
all 2416
spec 74 268 258
spec 2417 1 2418
spec 2411 113 2419
subst 2386 2387 2333 2408 2420
refl 2383
law 2422
subst 2385 2377 2333 2421 2423
+ 1 2380
= 2381 2425
= 2379 1
+ 59 2290
+ 69 2295
+ 1 2295
= 2429 2430
* 1 17
= 70 2432
spec 66 5 258
spec 2433 1 2434
refl 2428
law 2436
subst 2431 59 64 2435 2437
* 113 8
+ 149 1049
= 2439 2440
all 2441
spec 74 5 258
spec 2442 1 2443
spec 72 113 2444
subst 2427 2428 2332 2438 2445
refl 2378
law 2447
subst 2426 2376 2332 2446 2448
subst 2382 2383 2334 2424 2449
* 2328 1
+ 70 2394
= 2451 2452
* 136 1
+ 1049 59
= 2454 2455
all 2456
spec 80 5 258
spec 2457 268 2458
spec 2453 334 2459
subst 2331 2378 2334 2450 2460
subst 2331 2334 2321 2375 2461
* 2326 114
* 2328 346
= 2464 2451
refl 2463
law 2466
subst 2465 114 334 1782 2467
* 1 346
= 2323 2469
+ 280 1
+ 1 280
= 2471 2472
spec 15 268 258
spec 2473 5 2474
refl 2322
law 2476
subst 2470 449 2326 2475 2477
subst 2325 2463 2327 2468 2478
subst 2325 2327 2321 2462 2479
subst 2324 2322 2321 2480 2477
+ 2317 2290
+ 64 2482
+ 2318 2483
+ 2337 2295
+ 2335 2485
+ 2338 2486
= 2487 1
+ 2318 2482
+ 64 2489
+ 2338 2485
+ 2335 2491
= 2492 2346
= 2491 1
+ 2318 2290
+ 2317 2495
+ 2338 2295
+ 2337 2497
= 2498 2348
+ 2338 1
+ 1 2338
= 2500 2501
spec 15 2318 258
spec 2502 2290 2503
refl 2496
law 2505
subst 2499 2495 2319 2504 2506
+ 2338 2348
+ 2337 2500
= 2508 2509
* 268 567
+ 2511 8
+ 2511 1
+ 5 2513
= 2512 2514
all 2515
spec 34 2318 258
spec 2516 2317 2517
spec 2510 2290 2518
subst 2494 2496 2320 2507 2519
refl 2490
law 2521
subst 2493 2489 2320 2520 2522
+ 2338 2346
+ 2335 2500
= 2524 2525
spec 2516 64 2517
spec 2526 2482 2527
subst 2488 2490 2321 2523 2528
* 449 1
+ 2290 2530
+ 2318 2531
+ 2338 2309
= 2533 2500
= 2309 1
+ 64 2317
+ 2290 2536
+ 2335 2337
+ 2295 2538
= 2539 1
+ 2290 2317
+ 64 2541
+ 2295 2337
+ 2335 2543
= 2544 2346
= 2350 2430
spec 15 2290 258
spec 2546 2317 2547
refl 2542
law 2549
subst 2545 2541 2482 2548 2550
+ 2295 2346
= 2552 2365
spec 2357 64 2358
spec 2553 2317 2554
subst 2540 2542 2483 2551 2555
= 2309 2350
= 2308 1
* 2326 1
* 2328 5
= 2560 1
+ 59 1008
+ 69 2388
= 2563 1
+ 64 1008
+ 2335 2388
= 2566 2346
refl 2565
law 2568
subst 2567 1008 2317 2404 2569
+ 1 2388
= 2563 2571
refl 2562
law 2573
subst 2572 59 64 2435 2574
subst 2564 2565 2536 2570 2575
spec 2453 1 2459
subst 2561 2562 2536 2576 2577
= 2308 64
refl 2530
law 2580
subst 2579 449 2326 2475 2581
subst 2558 2559 2536 2578 2582
refl 2531
law 2584
subst 2557 2530 2536 2583 2585
subst 2535 2537 2483 2556 2586
refl 2532
law 2588
subst 2534 2531 2483 2587 2589
+ 1 2309
= 2310 2591
+ 2278 2531
refl 2593
law 2594
subst 2592 2278 2318 2398 2595
subst 2316 2532 2484 2590 2596
subst 2316 2484 2321 2529 2597
subst 2316 2321 2322 2481 2598
subst 2312 114 17 2315 2599
subst 2299 449 128 2307 2600
mp 2293 2294 2601
intro 2602
mp 2289 258 2603
intro 2604
gen 2605
mp 117 258 2606
intro 2607
dne 2608
mp 2283 258 2609
intro 2610
gen 2611
mp 132 258 2612
intro 2613
dne 2614
intro 2615
intro 2616
gen 2617
gen 2618
gen 2619
gen 2620
mp 159 2277 2621
intro 2622
+ 269 1
= 2624 134
imp 2625 89
all 2626
imp 2627 89
+ 280 128
+ 2629 1
= 2630 269
imp 2631 89
all 2632
imp 2633 89
+ 269 8
= 2635 134
spec 2632 8 258
+ 2629 18
= 2638 334
+ 281 1
= 2638 2640
= 2638 1
+ 113 268
+ 5 2643
+ 1 2644
+ 449 114
+ 281 346
= 1 2647
= 2647 1
+ 2326 334
+ 2328 2329
= 2651 1
+ 1 2643
+ 5 2653
spec 2140 1 2141
spec 32 2643 2655
+ 268 334
+ 5 2657
+ 280 2329
+ 17 2659
= 2660 25
= 2659 1
+ 1 269
+ 5 2629
= 2664 8
spec 2473 113 2474
refl 2663
law 2667
subst 2665 269 2643 2666 2668
+ 280 8
+ 5 2471
= 2670 2671
+ 567 8
+ 567 1
+ 5 2674
= 2673 2675
all 2676
spec 34 268 258
spec 2677 1 2678
spec 2672 113 2679
subst 2662 2663 2653 2669 2680
refl 2658
law 2682
subst 2661 2657 2653 2681 2683
+ 2328 1
+ 17 2471
= 2685 2686
+ 136 1
= 2688 2137
all 2689
spec 23 5 258
spec 2690 268 2691
spec 2687 334 2692
subst 2652 2658 2654 2684 2693
subst 2652 2654 2645 2656 2694
+ 2326 114
+ 2328 346
= 2697 2685
refl 2696
law 2699
subst 2698 114 334 1782 2700
+ 1 346
= 2647 2702
refl 2646
law 2704
subst 2703 449 2326 2475 2705
subst 2649 2696 2650 2701 2706
subst 2649 2650 2645 2695 2707
subst 2648 2646 2645 2708 2705
+ 2643 13
+ 128 280
+ 5 17
+ 2711 2712
= 2713 1
+ 1 2326
+ 113 2715
+ 5 2328
+ 128 2717
= 2718 1
+ 113 2326
+ 1 2720
+ 128 2328
+ 5 2722
= 2723 8
+ 128 25
+ 17 129
= 2725 2726
spec 866 5 867
spec 2727 268 2728
refl 2721
law 2730
subst 2724 2720 2644 2729 2731
spec 866 1 867
spec 1185 2326 2733
subst 2719 2721 2645 2732 2734
+ 268 13
+ 113 2736
+ 280 2712
+ 128 2738
= 2739 129
= 2738 1
+ 1 449
+ 5 281
= 2743 8
refl 2742
law 2745
subst 2744 449 2326 2475 2746
spec 2672 5 2679
subst 2741 2742 2715 2747 2748
refl 2737
law 2750
subst 2740 2736 2715 2749 2751
+ 2711 1
+ 128 2471
= 2753 2754
spec 1345 268 1346
spec 2755 13 2756
subst 2714 2737 2716 2752 2757
subst 2714 2716 2645 2735 2758
+ 2643 8
+ 2711 18
= 2761 2753
refl 2760
law 2763
subst 2762 8 13 2099 2764
+ 1 18
= 2638 2766
refl 2635
law 2768
subst 2767 269 2643 2666 2769
subst 2642 2760 2710 2765 2770
subst 2642 2710 2645 2759 2771
subst 2642 2645 2646 2709 2772
subst 2641 114 17 2315 2773
subst 2639 449 128 2307 2774
mp 2636 2637 2775
intro 2776
mp 2634 258 2777
intro 2778
gen 2779
mp 117 258 2780
intro 2781
dne 2782
mp 2628 258 2783
intro 2784
gen 2785
mp 132 258 2786
intro 2787
dne 2788
intro 2789
intro 2790
gen 2791
gen 2792
gen 2793
gen 2794
mp 146 2623 2795
intro 2796
= 129 17
imp 2798 89
all 2799
imp 2800 89
= 690 113
imp 2802 89
all 2803
imp 2804 89
= 899 17
spec 2803 8 258
+ 268 18
= 2808 1
= 2808 13
+ 268 17
= 1 2811
refl 346
law 2813
subst 2812 346 113 258 2814
subst 299 113 346 2815 307
+ 1 2329
+ 2811 5
= 1 2818
= 2818 1
+ 2329 1
+ 17 268
+ 2822 5
= 2823 1
+ 5 337
spec 32 128 2655
+ 17 449
= 2827 25
= 690 363
spec 15 128 258
spec 2829 1 2830
refl 1184
law 2832
subst 2828 129 337 2831 2833
+ 2822 1
+ 17 690
= 2835 2836
spec 2690 128 2691
spec 2837 1 2838
subst 2824 1184 2825 2834 2839
subst 2824 2825 2817 2826 2840
= 2818 13
spec 2829 5 2830
refl 898
law 2844
subst 2842 346 2329 2843 2845
subst 2820 2821 2817 2841 2846
subst 2819 898 2817 2847 2845
+ 128 13
+ 268 2712
= 2850 1
+ 5 2811
= 2852 8
refl 2702
law 2854
subst 2853 346 2329 2843 2855
all 2672
spec 34 128 258
spec 2857 1 2858
spec 865 5 2859
subst 2851 2702 2817 2856 2860
= 2808 690
refl 899
law 2863
subst 2862 8 13 2099 2864
subst 2809 2849 2817 2861 2865
subst 2809 2817 898 2848 2866
subst 2810 346 113 2816 2867
subst 2809 114 17 2315 2868
mp 2806 2807 2869
intro 2870
mp 2805 258 2871
intro 2872
gen 2873
mp 117 258 2874
intro 2875
dne 2876
mp 2801 258 2877
intro 2878
gen 2879
mp 117 258 2880
intro 2881
dne 2882
intro 2883
intro 2884
gen 2885
gen 2886
gen 2887
mp 127 2797 2888
intro 2889
= 1798 1
spec 107 0 258
= 1871 1
subst 2893 5 1 258 2085
mp 2891 2892 2894
intro 2895
intro 2896
gen 2897
gen 2898
mp 112 2890 2899
intro 2900
= 8 8
spec 100 1 258
mp 2902 2903 381
intro 2904
gen 2905
gen 2906
mp 104 2901 2907
intro 2908
spec 95 1 258
spec 3 1 258
mp 3 2910 2911
intro 2912
gen 2913
mp 98 2909 2914
intro 2915
= 1796 1
spec 90 0 258
mp 2917 2918 1802
intro 2919
gen 2920
mp 93 2916 2921
intro 2922
* 69 185
* 5 185
* 17 2925
= 2924 2926
imp 84 2927
all 2928
* 59 0
* 1 0
* 5 2931
= 2930 2932
ind 84
* 69 0
= 2935 1
= 0 1
* 5 0
* 17 0
= 2939 70
= 1 2938
mul0 1
law 2942
refl 2931
law 2944
subst 2941 2931 0 2943 2945
refl 2938
law 2947
subst 2940 0 2931 2946 2948
= 1 2939
mul0 5
law 2951
subst 2950 2938 0 2952 2948
subst 2937 2938 2932 2949 2953
mul0 59
law 2955
subst 2936 0 2932 2954 2956
mp 2933 2934 2957
* 989 6
= 2959 1
+ 82 69
* 989 5
+ 2962 989
= 2963 1
+ 83 69
* 113 69
+ 2966 989
= 2967 1
+ 59 5
* 17 2969
+ 69 17
* 113 2971
= 2972 1049
* 17 6
= 1 2974
mulS 5 1
law 2976
refl 2925
law 2978
subst 2975 2925 2969 2977 2979
refl 2970
law 2981
subst 2973 2969 2925 2980 2982
= 1 2972
+ 69 1
* 113 2985
+ 2966 1049
= 2986 2987
spec 1056 59 1057
spec 2988 5 2989
subst 2984 2970 2965 2990 2982
subst 2968 2970 2926 2983 2991
+ 1 989
= 2963 2993
refl 2961
law 2995
subst 2994 82 83 258 2996
subst 2964 2965 2926 2992 2997
mulS 69 1
law 2999
subst 2960 2961 2926 2998 3000
intro 3001
gen 3002
mp 2929 2958 3003
gen 3004
gen 3005
mp 87 2923 3006
intro 3007
= 1686 1
* 1 18
* 5 226
= 3011 1
+ 2432 64
+ 2290 2335
= 3014 1
+ 70 64
+ 149 2335
+ 149 1
= 3017 3018
spec 66 1 258
spec 65 5 3020
refl 3016
law 3022
subst 3019 64 59 3021 3023
+ 1 2335
= 3014 3025
spec 65 17 3020
refl 3013
law 3028
subst 3026 2432 70 3027 3029
subst 3015 3016 77 3024 3030
* 5 114
+ 2290 59
= 3032 3033
spec 74 1 258
spec 73 17 3035
spec 3034 5 3036
subst 3012 3013 77 3031 3037
* 226 1
* 1 226
= 3039 3040
spec 66 18 258
spec 3041 1 3042
subst 3009 3010 77 3038 3043
gen 3044
gen 3045
gen 3046
mp 81 3008 3047
intro 3048
* 17 2065
* 17 185
+ 69 3051
= 3050 3052
imp 72 3053
all 3054
* 5 1796
+ 59 2938
= 3056 3057
ind 72
* 17 1798
= 3060 1
= 69 1
+ 59 0
+ 69 0
= 3064 2985
refl 3063
law 3066
subst 3065 0 2938 2953 3067
= 1 3064
add0 59
law 3070
subst 3069 3063 59 3071 3067
subst 3062 3063 3057 3068 3072
= 3060 70
refl 3056
law 3075
subst 3074 1796 1 1802 3076
subst 3061 59 3057 3073 3077
mp 3058 3059 3078
* 113 2079
= 3080 1
* 17 9
* 113 441
= 3083 1
+ 68 17
* 113 18
+ 3086 113
= 3087 1
+ 71 17
+ 989 149
+ 3090 113
= 3091 1
+ 70 17
+ 69 3093
+ 149 113
+ 989 3095
+ 989 1
= 3096 3097
* 113 6
= 1 3099
mulS 17 1
law 3101
refl 3051
law 3103
subst 3100 3051 3093 3102 3104
refl 3094
law 3106
subst 3098 3093 3051 3105 3107
+ 3090 1
+ 989 3018
= 3109 3110
+ 991 5
+ 3112 1
+ 991 8
= 3113 3114
all 3115
spec 23 69 258
spec 3116 70 3117
spec 3111 17 3118
subst 3092 3094 3052 3108 3119
= 3087 334
refl 3085
law 3122
subst 3121 68 71 258 3123
subst 3088 3089 3052 3120 3124
mulS 17 8
law 3126
subst 3084 3085 3052 3125 3127
= 3080 1049
addS 5 1
law 3130
refl 3050
law 3132
subst 3129 2065 9 3131 3133
subst 3081 3082 3052 3128 3134
intro 3135
gen 3136
mp 3055 3079 3137
gen 3138
gen 3139
mp 75 3049 3140
intro 3141
* 185 5
= 2925 3143
imp 65 3144
all 3145
= 2931 48
ind 65
= 2938 1
* 0 5
= 1 3150
spec 49 1 258
refl 48
law 3153
subst 3151 48 0 3152 3154
subst 3149 0 48 3155 2943
mp 3147 3148 3156
= 2974 1
= 2971 1
+ 64 5
* 6 17
= 1 3161
spec 62 1 258
spec 61 5 3163
refl 3143
law 3165
subst 3162 3143 3160 3164 3166
= 2971 42
refl 2969
law 3169
subst 3168 59 64 258 3170
subst 3159 3160 3143 3167 3171
subst 3158 2969 3143 3172 2977
intro 3173
gen 3174
mp 3146 3157 3175
gen 3176
mp 67 3142 3177
intro 3178
* 6 185
+ 2925 185
= 3180 3181
imp 61 3182
all 3183
* 185 0
+ 2931 0
= 3185 3186
ind 61
* 6 0
= 3189 1
+ 2938 0
= 1 3191
add0 2931
law 3193
refl 3186
law 3195
subst 3192 3186 2931 3194 3196
subst 2937 2931 3186 3197 2946
mul0 185
law 3199
subst 3190 0 3186 3198 3200
mp 3187 3188 3201
* 160 6
= 3203 1
+ 58 6
* 160 5
+ 3206 160
= 3207 1
+ 60 6
+ 69 5
+ 3210 160
= 3211 1
+ 60 5
s 3213
+ 3210 17
s 3215
= 3216 1
+ 2969 1
s 3218
+ 2971 5
s 3220
= 3221 1
+ 2969 185
+ 2971 6
= 3224 2067
refl 3223
law 3226
subst 3225 2969 2925 2980 3227
= 1 3224
addS 2969 1
law 3230
subst 3229 3223 3219 3231 3227
subst 3222 3223 3181 3228 3232
= 3216 185
+ 3210 1
+ 2985 5
= 3235 3236
+ 989 5
+ 3238 1
+ 3097 5
= 3239 3240
all 3241
spec 29 59 258
spec 3242 1 3243
spec 3237 5 3244
refl 3214
law 3246
subst 3234 3213 3218 3245 3247
subst 3217 3219 3181 3233 3248
addS 60 5
law 3250
subst 3212 3214 3181 3249 3251
= 3207 2071
refl 3205
law 3254
subst 3253 58 60 258 3255
subst 3208 3209 3181 3252 3256
mulS 6 1
law 3258
subst 3204 3205 3181 3257 3259
intro 3260
gen 3261
mp 3184 3202 3262
gen 3263
mp 63 3179 3264
intro 3265
* 51 185
= 3267 185
imp 56 3268
all 3269
* 51 0
= 3271 0
ind 56
mul0 51
law 3274
mp 3272 3273 3275
* 51 6
= 3277 1
+ 55 51
+ 1132 51
= 3280 1
+ 55 0
s 3282
+ 1132 0
s 3284
= 3285 1
s 55
s 1132
= 3288 185
refl 3287
law 3290
subst 3289 55 1 258 3291
= 3285 185
add0 55
law 3294
refl 3283
law 3296
subst 3293 3282 55 3295 3297
subst 3286 3287 185 3292 3298
addS 55 0
law 3300
subst 3281 3283 185 3299 3301
mulS 51 1
law 3303
subst 3278 3279 185 3302 3304
intro 3305
gen 3306
mp 3270 3276 3307
mp 57 3266 3308
intro 3309
* 5 51
= 3311 1
+ 2931 1
+ 2938 5
= 3314 1
= 3314 13
refl 3313
law 3317
subst 3316 2931 0 2943 3318
subst 3315 2 1 2911 3319
mulS 1 0
law 3321
subst 3312 3313 1 3320 3322
gen 3323
mp 54 3310 3324
intro 3325
* 0 185
= 3327 0
imp 49 3328
all 3329
* 0 0
= 3331 0
ind 49
mul0 0
law 3334
mp 3332 3333 3335
* 0 6
= 3337 1
+ 48 0
+ 3150 0
= 3340 1
add0 48
law 3342
subst 3341 48 0 258 3343
mulS 0 1
law 3345
subst 3338 3339 0 3344 3346
intro 3347
gen 3348
mp 3330 3336 3349
mp 50 3326 3350
intro 3351
= 114 25
imp 3353 248
= 129 8
imp 3355 339
all 3356
spec 40 17 258
spec 3357 5 3358
spec 3354 1 3359
= 136 1
= 2183 1
spec 14 5 1791
subst 3362 13 8 3363 258
subst 3361 42 8 3364 2226
mp 36 3360 3365
intro 3366
gen 3367
gen 3368
gen 3369
mp 47 3352 3370
intro 3371
+ 17 185
= 3373 2065
imp 3374 37
imp 38 3375
all 3376
= 1798 1796
imp 3378 105
ind 38
subst 2893 1796 1 1802 258
subst 239 1798 1 3381 2088
intro 3382
mp 3379 3380 3383
= 2178 9
inj 25 8
law 3386
+ 113 6
= 3388 1
subst 3389 2065 9 3131 258
= 1 3388
addS 17 1
law 3392
refl 3373
law 3394
subst 3391 3373 2178 3393 3395
subst 2181 3373 9 3390 3396
mp 3385 3387 3397
mp 36 258 3398
intro 3399
intro 3400
gen 3401
mp 3377 3384 3402
gen 3403
gen 3404
mp 41 3372 3405
intro 3406
+ 113 18
= 3408 1
+ 226 5
= 3410 1
+ 2712 1
+ 807 1
+ 17 114
= 3413 3414
spec 2690 17 2691
spec 3415 1 3416
= 3410 13
spec 2194 5 2195
refl 19
law 3420
subst 3418 18 2712 3419 3421
subst 3411 3412 31 3417 3422
= 1 3410
+ 113 25
= 486 3425
spec 901 5 902
spec 3426 1 3427
subst 3424 19 20 3428 3421
subst 3409 19 31 3423 3429
gen 3430
gen 3431
gen 3432
mp 35 3407 3433
intro 3434
+ 17 13
+ 136 17
= 1 3437
spec 901 1 902
spec 2689 5 3439
refl 26
law 3441
subst 3438 26 3436 3440 3442
= 3408 114
refl 20
law 3445
subst 3444 8 13 2099 3446
subst 3409 3436 26 3443 3447
subst 3411 20 26 3448 3428
gen 3449
gen 3450
gen 3451
mp 30 3435 3452
intro 3453
+ 18 185
+ 17 2065
= 3455 3456
imp 21 3457
all 3458
+ 8 0
+ 5 1796
= 3460 3461
ind 21
+ 18 0
= 3464 1
= 18 25
= 1 1798
refl 1796
law 3468
subst 3467 1796 1 1802 3469
subst 3466 1 1796 3470 381
add0 8
law 3472
subst 3465 8 3461 3471 3473
mp 3462 3463 3474
+ 226 6
= 3476 1
s 19
s 3410
= 3479 1
s 20
s 3408
= 3482 1
+ 17 9
+ 113 441
= 3485 114
= 1 2079
subst 3487 2065 9 3131 2147
refl 3484
law 3489
subst 3486 9 2065 3488 3490
= 1 3485
addS 17 8
law 3493
subst 3492 3484 3481 3494 3490
subst 3483 3484 3456 3491 3495
= 3479 185
refl 3478
law 3498
subst 3497 19 20 258 3499
subst 3480 3481 3456 3496 3500
addS 18 1
law 3502
subst 3477 3478 3456 3501 3503
intro 3504
gen 3505
mp 3459 3475 3506
gen 3507
gen 3508
mp 24 3454 3509
intro 3510
+ 185 5
= 2065 3512
imp 14 3513
all 3514
= 1796 2
ind 14
+ 0 5
= 1 3518
refl 2
law 3520
subst 3519 2 1 2911 3521
subst 2891 1 2 3522 1802
mp 3516 3517 3523
= 441 1
s 13
+ 6 17
= 1 3527
spec 11 1 258
spec 10 5 3529
refl 3512
law 3531
subst 3528 3512 3526 3530 3532
= 441 185
refl 9
law 3535
subst 3534 8 13 258 3536
subst 3525 3526 3512 3533 3537
subst 2080 9 3512 3538 3131
intro 3539
gen 3540
mp 3515 3524 3541
gen 3542
mp 16 3511 3543
intro 3544
+ 6 185
s 2065
= 3546 3547
imp 10 3548
all 3549
+ 185 0
= 3551 1797
ind 10
+ 6 0
= 3554 1
subst 1995 1 1796 3470 2020
add0 185
law 3557
subst 3555 185 1797 3556 3558
mp 3552 3553 3559
+ 160 6
= 3561 1
s 7
s 2081
= 3564 1
s 9
s 441
= 3567 185
refl 3566
law 3569
subst 3568 9 2065 3488 3570
= 3564 185
refl 3563
law 3573
subst 3572 7 9 258 3574
subst 3565 3566 3547 3571 3575
addS 6 1
law 3577
subst 3562 3563 3547 3576 3578
intro 3579
gen 3580
mp 3550 3560 3581
gen 3582
mp 12 3545 3583
intro 3584
+ 0 185
= 3586 185
imp 3 3587
all 3588
+ 0 0
= 3590 0
ind 3
add0 0
law 3593
mp 3591 3592 3594
+ 0 6
= 3596 1
s 2
s 3518
= 3599 185
refl 3598
law 3601
subst 3600 2 1 258 3602
addS 0 1
law 3604
subst 3597 3598 185 3603 3605
intro 3606
gen 3607
mp 3589 3595 3608
mp 4 3585 3609"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 6
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 3
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 6 result1
    (link Peanis.Theory.pa target part1.rest 3 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((((n0 + n2) * (n0 + n2)) + n0) = (((n1 + n3) * (n1 + n3)) + n1)) → (((n0 = n1) → ((n2 = n3) → False)) → False)) → (((((n0 = n1) → ((n2 = n3) → False)) → False) → ((((n0 + n2) * (n0 + n2)) + n0) = (((n1 + n3) * (n1 + n3)) + n1))) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((n0 + n2) * (n0 + n2)) + n0) = (((n1 + n3) * (n1 + n3)) + n1)) → ((n0 = n1) ∧ (n2 = n3))) ∧ (((n0 = n1) ∧ (n2 = n3)) → ((((n0 + n2) * (n0 + n2)) + n0) = (((n1 + n3) * (n1 + n3)) + n1)))))))) :=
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
