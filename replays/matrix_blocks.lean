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
  peanis_table% "v n5
v n4
= 0 1
v n1
v n3
= 3 4
imp 2 5
bot
imp 2 7
v n2
= 3 9
imp 8 10
imp 11 7
imp 6 12
imp 13 7
v n7
v n6
= 15 16
v n0
= 18 3
imp 17 19
imp 17 7
= 18 9
imp 21 22
imp 23 7
imp 20 24
imp 25 7
+ 15 0
* 27 27
+ 28 15
+ 16 1
* 30 30
+ 31 16
= 29 32
= 18 4
imp 33 34
imp 33 7
imp 36 22
imp 37 7
imp 35 38
imp 39 7
imp 26 40
imp 40 26
imp 42 7
imp 41 43
imp 44 7
imp 14 45
all 46
all 47
all 48
all 49
all 50
all 51
all 52
all 53"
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
v n5
= 248 128
= 5 113
imp 249 250
imp 249 89
= 5 17
imp 252 253
imp 254 89
imp 251 255
imp 256 89
v n7
v n6
= 258 259
= 1 5
imp 260 261
imp 260 89
= 1 17
imp 263 264
imp 265 89
imp 262 266
imp 267 89
+ 258 248
* 269 269
+ 270 258
+ 259 128
* 272 272
+ 273 259
= 271 274
= 1 113
imp 275 276
imp 275 89
imp 278 264
imp 279 89
imp 277 280
imp 281 89
imp 268 282
imp 257 283
all 284
all 285
all 286
all 287
all 288
all 289
all 290
all 291
= 128 113
imp 293 264
imp 293 89
imp 295 261
imp 296 89
imp 294 297
imp 298 89
imp 299 89
all 300
imp 301 89
all 302
all 303
all 304
all 305
imp 249 276
imp 252 264
imp 308 89
imp 307 309
imp 310 89
imp 311 105
imp 257 312
all 313
all 314
all 315
all 316
all 317
all 318
imp 282 268
hyp
= 259 248
= 17 128
imp 322 323
imp 322 89
= 17 113
imp 325 326
imp 327 89
imp 324 328
imp 329 89
v n8
= 331 258
imp 332 264
imp 332 89
imp 334 276
imp 335 89
imp 333 336
imp 337 89
+ 331 259
* 339 339
+ 340 331
= 341 271
= 1 128
imp 342 343
imp 342 89
imp 345 276
imp 346 89
imp 344 347
imp 348 89
imp 338 349
imp 330 350
= 5 248
imp 260 352
= 5 128
imp 263 354
imp 355 89
imp 353 356
imp 357 89
v n9
= 359 331
imp 360 261
imp 360 89
imp 362 343
imp 363 89
imp 361 364
imp 365 89
+ 359 258
* 367 367
+ 368 359
= 369 341
= 1 248
imp 370 371
imp 370 89
imp 373 343
imp 374 89
imp 372 375
imp 376 89
imp 366 377
imp 358 378
all 379
= 5 259
imp 332 381
imp 334 253
imp 383 89
imp 382 384
imp 385 89
v n10
= 387 359
imp 388 261
imp 388 89
imp 390 264
imp 391 89
imp 389 392
imp 393 89
+ 387 331
* 395 395
+ 396 387
= 397 369
= 1 259
imp 398 399
imp 398 89
imp 401 264
imp 402 89
imp 400 403
imp 404 89
imp 394 405
imp 386 406
all 407
all 408
imp 360 250
imp 362 253
imp 411 89
imp 410 412
imp 413 89
v n11
= 415 387
imp 416 261
imp 416 89
imp 418 264
imp 419 89
imp 417 420
imp 421 89
+ 415 359
* 423 423
+ 424 415
= 425 397
imp 426 276
imp 426 89
imp 428 264
imp 429 89
imp 427 430
imp 431 89
imp 422 432
imp 414 433
all 434
all 435
all 436
= 387 128
imp 438 250
imp 438 89
imp 440 253
imp 441 89
imp 439 442
imp 443 89
v n12
= 445 415
imp 446 261
imp 446 89
imp 448 264
imp 449 89
imp 447 450
imp 451 89
+ 445 387
* 453 453
+ 454 445
+ 415 128
* 456 456
+ 457 415
= 455 458
imp 459 276
imp 459 89
imp 461 264
imp 462 89
imp 460 463
imp 464 89
imp 452 465
imp 444 466
all 467
all 468
all 469
all 470
v n13
= 472 445
imp 473 261
imp 473 89
imp 475 264
imp 476 89
imp 474 477
imp 478 89
+ 472 248
* 480 480
+ 481 472
+ 445 128
* 483 483
+ 484 445
= 482 485
imp 486 276
imp 486 89
imp 488 264
imp 489 89
imp 487 490
imp 491 89
imp 479 492
imp 257 493
all 494
all 495
all 496
all 497
all 498
v n14
= 500 259
imp 501 261
imp 501 89
imp 503 264
imp 504 89
imp 502 505
imp 506 89
+ 500 248
* 508 508
+ 509 500
= 510 274
imp 511 276
imp 511 89
imp 513 264
imp 514 89
imp 512 515
imp 516 89
imp 507 517
imp 257 518
all 519
all 520
all 521
all 522
all 523
all 524
spec 291 258 321
spec 525 259 526
spec 499 248 527
spec 471 128 528
spec 437 113 529
spec 409 17 530
spec 380 5 531
spec 351 1 532
mp 257 533 321
mp 268 534 321
intro 535
mp 283 321 536
imp 338 89
all 538
imp 360 276
imp 362 261
imp 541 89
imp 540 542
imp 543 89
imp 544 89
all 545
imp 546 89
imp 388 264
imp 390 261
imp 549 89
imp 548 550
imp 551 89
imp 552 89
all 553
imp 554 89
all 555
= 415 113
imp 557 264
imp 557 89
imp 559 261
imp 560 89
imp 558 561
imp 562 89
imp 563 89
all 564
imp 565 89
all 566
all 567
spec 305 258 321
spec 568 259 569
spec 556 5 570
spec 547 17 571
imp 332 253
imp 334 250
imp 574 89
imp 573 575
imp 576 89
imp 540 364
imp 578 89
imp 342 354
imp 345 250
imp 581 89
imp 580 582
imp 583 89
= 17 248
imp 370 585
imp 373 323
imp 587 89
imp 586 588
imp 589 89
imp 377 239
imp 590 591
imp 398 381
imp 401 352
imp 594 89
imp 593 595
imp 596 89
imp 401 371
imp 598 89
imp 400 599
imp 600 89
imp 601 105
imp 597 602
all 603
= 5 258
imp 426 605
imp 428 253
imp 607 89
imp 606 608
imp 609 89
= 1 258
imp 426 611
imp 612 430
imp 613 89
imp 614 105
imp 610 615
all 616
all 617
= 455 425
imp 619 250
imp 619 89
imp 621 253
imp 622 89
imp 620 623
imp 624 89
imp 619 276
imp 621 264
imp 627 89
imp 626 628
imp 629 89
imp 630 105
imp 625 631
all 632
all 633
all 634
+ 472 415
* 636 636
+ 637 472
= 638 128
imp 639 250
imp 639 89
imp 641 253
imp 642 89
imp 640 643
imp 644 89
imp 639 276
imp 641 264
imp 647 89
imp 646 648
imp 649 89
imp 650 105
imp 645 651
all 652
all 653
all 654
all 655
spec 318 341 321
spec 656 271 657
spec 635 128 658
spec 618 113 659
spec 604 5 660
spec 592 1 661
mp 584 662 321
= 113 248
imp 260 664
= 113 128
imp 263 666
imp 667 89
imp 665 668
imp 669 89
imp 579 377
imp 670 671
imp 334 352
imp 673 89
imp 382 674
imp 675 89
imp 390 371
imp 677 89
imp 389 678
imp 679 89
imp 680 601
imp 676 681
all 682
imp 360 605
imp 684 412
imp 685 89
imp 422 614
imp 686 687
all 688
all 689
imp 388 250
imp 390 253
imp 692 89
imp 691 693
imp 694 89
imp 452 630
imp 695 696
all 697
all 698
all 699
= 415 128
imp 701 250
imp 701 89
imp 703 253
imp 704 89
imp 702 705
imp 706 89
= 638 485
imp 708 276
imp 708 89
imp 710 264
imp 711 89
imp 709 712
imp 713 89
imp 479 714
imp 707 715
all 716
all 717
all 718
all 719
= 500 472
imp 721 261
imp 721 89
imp 723 264
imp 724 89
imp 722 725
imp 726 89
+ 472 128
* 728 728
+ 729 472
= 510 730
imp 731 276
imp 731 89
imp 733 264
imp 734 89
imp 732 735
imp 736 89
imp 727 737
imp 257 738
all 739
all 740
all 741
all 742
all 743
v n15
= 745 259
imp 746 261
imp 746 89
imp 748 264
imp 749 89
imp 747 750
imp 751 89
+ 745 248
* 753 753
+ 754 745
= 755 274
imp 756 276
imp 756 89
imp 758 264
imp 759 89
imp 757 760
imp 761 89
imp 752 762
imp 257 763
all 764
all 765
all 766
all 767
all 768
all 769
spec 291 331 321
spec 770 258 771
spec 744 259 772
spec 720 248 773
spec 700 128 774
spec 690 113 775
spec 683 17 776
spec 672 1 777
mp 330 778 321
mp 338 779 321
mp 349 663 780
refl 5
law 782
subst 264 5 1 781 783
subst 579 1 5 784 321
mp 577 321 785
intro 786
gen 787
mp 539 572 788
intro 789
dne 790
intro 791
mp 320 537 792
intro 793
intro 794
gen 795
gen 796
gen 797
gen 798
gen 799
gen 800
gen 801
gen 802
intro 803
mp 308 321 321
intro 805
intro 806
mp 310 321 807
intro 808
dne 809
mp 252 810 321
refl 1
law 812
subst 261 1 17 811 813
mp 254 321 321
intro 815
intro 816
mp 256 321 817
intro 818
dne 819
mp 252 820 321
subst 239 17 1 814 821
mp 105 321 822
intro 823
mp 307 321 321
intro 825
intro 826
mp 310 321 827
intro 828
dne 829
mp 249 830 321
subst 261 1 113 831 813
mp 251 321 321
intro 833
intro 834
mp 256 321 835
intro 836
dne 837
mp 249 838 321
subst 239 113 1 832 839
mp 105 321 840
intro 841
mp 252 824 842
intro 843
dne 844
intro 845
intro 846
gen 847
gen 848
gen 849
gen 850
gen 851
gen 852
mp 319 804 853
intro 854
= 113 17
imp 856 89
imp 856 261
= 1 1
imp 857 859
imp 860 89
imp 858 861
imp 862 89
spec 300 1 321
mp 856 321 321
intro 865
dne 866
intro 867
mp 858 321 868
intro 813
mp 860 869 870
intro 871
mp 863 864 872
intro 873
mp 302 321 874
intro 875
= 5 5
imp 856 877
imp 857 105
imp 879 89
imp 878 880
imp 881 89
spec 300 5 321
intro 783
mp 878 321 884
mp 879 885 868
intro 886
mp 882 883 887
intro 888
mp 302 321 889
intro 890
mp 857 876 891
intro 892
dne 893
gen 894
gen 895
gen 896
gen 897
mp 306 855 898
intro 899
imp 260 252
+ 258 1
* 902 902
+ 903 258
= 341 904
= 259 1
imp 906 89
imp 332 907
imp 908 89
imp 905 909
= 369 230
= 359 5
= 258 1
imp 913 89
imp 912 914
imp 915 89
imp 911 916
all 917
+ 387 17
* 919 919
+ 920 387
= 921 230
= 387 5
imp 923 240
imp 924 89
imp 922 925
all 926
all 927
spec 246 258 321
spec 928 248 929
spec 918 259 930
spec 910 128 931
mp 275 932 321
mp 249 321 321
intro 934
intro 935
mp 901 933 936
intro 937
dne 938
mp 249 838 939
mp 262 321 321
intro 941
intro 942
mp 267 321 943
intro 944
dne 945
mp 260 321 321
intro 947
intro 948
mp 901 933 949
intro 950
dne 951
mp 260 946 952
subst 105 5 113 940 953
intro 954
mp 277 321 955
mp 265 321 321
intro 957
intro 958
mp 267 321 959
intro 960
dne 961
mp 263 962 321
mp 264 321 963
intro 964
+ 331 1
* 966 966
+ 967 331
= 968 271
refl 248
law 970
subst 399 248 128 321 971
+ 1 248
* 973 973
+ 974 1
= 975 271
= 1 331
refl 258
law 978
subst 977 258 259 321 979
refl 274
law 981
subst 976 259 258 980 982
subst 969 128 248 972 983
mp 275 321 984
intro 985
mp 252 820 986
mp 260 946 321
subst 105 5 17 987 988
mp 264 321 989
intro 990
mp 263 965 991
intro 992
dne 993
intro 994
mp 279 956 995
intro 996
intro 997
intro 998
gen 999
gen 1000
gen 1001
gen 1002
gen 1003
gen 1004
gen 1005
gen 1006
mp 292 900 1007
intro 1008
mp 238 321 321
= 226 114
+ 1 113
= 1012 13
imp 1013 238
+ 1 128
= 1015 13
= 128 5
imp 1016 1017
all 1018
spec 46 17 321
spec 1019 1 1020
spec 1014 113 1021
= 204 1
+ 128 5
= 13 1024
refl 113
law 1026
subst 343 113 5 321 1027
subst 264 5 113 1028 783
refl 114
law 1030
subst 1025 113 5 1029 1031
subst 1023 8 114 1032 321
mp 1011 1022 1033
mp 239 1010 1034
intro 1035
intro 1036
+ 227 5
= 228 1038
= 1015 42
= 128 17
imp 1040 1041
= 973 13
= 248 5
imp 1043 1044
all 1045
spec 46 113 321
spec 1046 5 1047
spec 1042 227 1048
= 212 1
* 1 1
+ 1051 17
+ 211 17
= 1052 1053
= 1 18
= 1 204
refl 226
law 1057
subst 1056 226 8 321 1058
refl 8
law 1060
subst 1055 8 226 1059 1061
refl 1038
law 1063
subst 1054 226 8 1062 1064
subst 1050 230 1038 1065 321
mp 1039 1049 1066
mp 238 1037 1067
intro 1068
* 25 25
+ 1070 17
= 212 1071
= 204 25
imp 1072 1073
+ 248 128
* 1075 1075
+ 1076 248
= 1077 230
= 1075 8
imp 1078 1079
all 1080
+ 259 17
* 1082 1082
+ 1083 259
= 1084 230
= 1082 8
imp 1085 1086
all 1087
all 1088
spec 236 113 321
spec 1089 17 1090
spec 1081 5 1091
spec 1074 1 1092
mp 231 1093 321
mp 232 1069 1094
intro 1095
gen 1096
gen 1097
gen 1098
gen 1099
mp 247 1009 1100
intro 1101
+ 204 1
= 1103 18
imp 1104 89
all 1105
imp 1106 89
imp 1107 89
= 230 228
s 216
+ 1110 1
= 1111 212
imp 1112 89
all 1113
imp 1114 89
s 228
+ 1116 1
= 1117 5
imp 1118 89
all 1119
imp 1120 89
= 216 1
imp 1122 89
imp 1121 1123
spec 181 230 321
spec 1124 228 1125
s 18
+ 1127 1
= 1128 204
imp 1129 89
all 1130
imp 1131 89
s 226
+ 1133 1
+ 248 5
= 1134 1135
imp 1136 89
all 1137
imp 1138 89
* 1135 1135
+ 1140 248
= 1117 1141
imp 1142 89
all 1143
imp 1144 89
imp 1139 1145
+ 248 113
s 1147
+ 1148 1
= 1149 18
imp 1150 89
all 1151
imp 1152 89
* 1147 1147
+ 1154 248
s 1155
+ 1156 1
= 1157 216
imp 1158 89
all 1159
imp 1160 89
imp 1153 1161
all 1162
all 1163
spec 224 5 321
spec 1164 1 1165
spec 222 113 1166
spec 1146 17 1167
= 8 226
imp 1169 89
= 19 204
imp 1171 89
all 1172
imp 1173 89
+ 226 1
= 1175 5
imp 1176 89
all 1177
imp 1178 89
= 18 1
imp 1180 89
= 1134 5
imp 1182 89
all 1183
imp 1184 89
imp 1181 1185
imp 1179 1186
spec 202 8 321
spec 1187 226 1188
+ 1075 1
= 1190 5
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
= 8 1075
imp 1196 89
all 1197
imp 1198 89
imp 1195 1199
spec 198 226 321
spec 1200 8 1201
mp 1108 1202 321
mp 1174 1189 1203
subst 1055 8 226 321 1061
mp 232 321 1205
intro 1206
mp 1170 1204 1207
mp 1132 1168 1208
mp 1115 1126 1209
= 1 212
refl 228
law 1212
subst 1211 228 230 321 1213
mp 1109 1210 1214
mp 89 321 1215
intro 1216
s 1077
+ 1218 1
= 1219 5
imp 1220 89
all 1221
imp 1222 89
imp 1050 89
imp 1223 1224
spec 181 228 321
spec 1225 230 1226
s 1075
+ 1228 1
= 1229 136
imp 1230 89
all 1231
imp 1232 89
* 136 136
+ 1234 113
= 1219 1235
imp 1236 89
all 1237
imp 1238 89
imp 1233 1239
+ 259 248
s 1241
+ 1242 1
= 1243 18
imp 1244 89
all 1245
imp 1246 89
* 1241 1241
+ 1248 259
s 1249
+ 1250 1
= 1251 216
imp 1252 89
all 1253
imp 1254 89
imp 1247 1255
all 1256
+ 258 113
s 1258
+ 1259 1
= 1260 18
imp 1261 89
all 1262
imp 1263 89
* 1258 1258
+ 1265 258
s 1266
+ 1267 1
= 1268 216
imp 1269 89
all 1270
imp 1271 89
imp 1264 1272
all 1273
all 1274
spec 224 113 321
spec 1275 17 1276
spec 1257 5 1277
spec 1240 1 1278
imp 232 89
imp 1023 89
= 1229 5
imp 1282 89
all 1283
imp 1284 89
imp 1281 1285
imp 1194 1286
spec 202 226 321
spec 1287 8 1288
mp 1107 1289 321
mp 1280 1290 321
mp 210 1279 1291
mp 220 1227 1292
mp 231 1293 321
mp 89 321 1294
intro 1295
mp 1108 1217 1296
intro 1297
dne 1298
intro 1299
dne 1300
intro 1301
gen 1302
gen 1303
gen 1304
gen 1305
mp 237 1102 1306
intro 1307
+ 211 204
s 1309
+ 1310 1
= 1311 216
imp 1312 89
all 1313
imp 1314 89
= 214 1310
imp 1316 89
all 1317
imp 1318 89
+ 1076 1075
s 1320
= 1219 1321
imp 1322 89
all 1323
imp 1324 89
+ 1321 1
= 1326 5
imp 1327 89
all 1328
imp 1329 89
imp 1330 1223
imp 1325 1331
= 1251 17
imp 1333 89
all 1334
imp 1335 89
= 1251 5
imp 1337 89
all 1338
imp 1339 89
imp 109 1340
imp 1336 1341
all 1342
+ 227 226
s 1344
spec 126 1116 321
spec 1343 1345 1346
spec 1332 230 1347
+ 212 1
= 1349 1309
imp 1350 89
all 1351
imp 1352 89
+ 1077 1
= 1354 5
imp 1355 89
all 1356
imp 1357 89
= 1219 6
imp 1359 89
all 1360
imp 1361 89
imp 1358 1362
spec 167 228 321
spec 1363 1344 1364
= 129 204
imp 1366 89
all 1367
imp 1368 89
+ 211 1
= 1370 211
imp 1371 89
all 1372
imp 1373 89
+ 1076 1
= 1375 1076
imp 1376 89
all 1377
imp 1378 89
+ 248 1
= 1380 5
imp 1381 89
all 1382
imp 1383 89
+ 1076 5
= 1354 1385
imp 1386 89
all 1387
imp 1388 89
imp 1384 1389
imp 1379 1390
+ 1248 1
= 1392 1248
imp 1393 89
all 1394
imp 1395 89
+ 1248 17
+ 1397 1
+ 1248 5
= 1398 1399
imp 1400 89
all 1401
imp 1402 89
imp 109 1403
imp 1396 1404
all 1405
+ 258 259
* 1407 1407
+ 1408 1
= 1409 113
imp 1410 89
all 1411
imp 1412 89
+ 1408 17
+ 1414 1
= 1415 136
imp 1416 89
all 1417
imp 1418 89
imp 109 1419
imp 1413 1420
all 1421
all 1422
spec 145 227 321
spec 1423 227 1424
spec 1406 113 1425
spec 1391 226 1426
spec 92 227 321
mp 1374 1427 1428
= 1380 1135
imp 1430 89
all 1431
imp 1432 89
spec 103 113 321
spec 1433 17 1434
mp 1369 1429 1435
mp 1353 1365 1436
mp 1319 1348 1437
* 205 205
+ 1439 1
= 1440 216
imp 1441 89
all 1442
imp 1443 89
= 1311 1439
imp 1445 89
all 1446
imp 1447 89
* 1228 1228
= 1326 1449
imp 1450 89
all 1451
imp 1452 89
+ 1449 1
= 1454 5
imp 1455 89
all 1456
imp 1457 89
imp 1458 1330
imp 1453 1459
+ 1248 1241
s 1461
+ 1462 1
= 1463 17
imp 1464 89
all 1465
imp 1466 89
= 1463 5
imp 1468 89
all 1469
imp 1470 89
imp 109 1471
imp 1467 1472
all 1473
* 1133 1133
spec 126 1345 321
spec 1474 1475 1476
spec 1460 230 1477
+ 1345 226
= 1479 1475
spec 1446 226 321
+ 1310 204
= 1482 1
* 17 17
* 17 113
* 113 113
+ 113 1486
+ 113 1487
+ 1485 1488
+ 1485 1489
+ 1484 1490
+ 17 1491
+ 17 1492
+ 51 1493
= 1 1439
= 1439 1
+ 17 113
+ 51 1497
* 1498 1498
+ 113 128
+ 51 1500
* 1501 1501
= 1502 1
+ 1485 1487
+ 1485 1504
+ 1484 1505
+ 17 1506
+ 1498 1507
* 113 128
* 128 128
+ 128 1510
+ 1509 1511
+ 1509 1512
+ 1486 1513
+ 113 1514
+ 1501 1515
= 1516 1
+ 1497 1507
+ 51 1518
+ 1500 1515
+ 51 1520
+ 51 1
= 1521 1522
= 1520 1
+ 113 1507
+ 17 1525
+ 128 1515
+ 113 1527
= 1528 114
= 1527 1
+ 113 1506
+ 17 1531
+ 128 1514
+ 113 1533
= 1534 114
= 1533 1
+ 113 1505
+ 1484 1537
+ 128 1513
+ 1486 1539
+ 1486 1
= 1540 1541
= 1539 1
+ 113 1504
+ 1485 1544
+ 128 1512
+ 1509 1546
+ 1509 1
= 1547 1548
+ 128 1548
+ 1509 129
= 1550 1551
+ 248 8
+ 5 1380
= 1553 1554
all 1555
spec 34 113 321
spec 1556 1485 1557
spec 1552 1487 1558
refl 1545
law 1560
subst 1549 1544 1489 1559 1561
spec 1552 1504 1558
subst 1543 1545 1490 1562 1563
refl 1538
law 1565
subst 1542 1537 1490 1564 1566
+ 128 1541
+ 1486 129
= 1568 1569
spec 1556 1484 1557
spec 1570 1505 1571
subst 1536 1538 1491 1567 1572
refl 1532
law 1574
subst 1535 1531 1491 1573 1575
+ 128 114
+ 113 129
= 1577 1578
spec 1556 17 1557
spec 1579 1506 1580
subst 1530 1532 1492 1576 1581
refl 1526
law 1583
subst 1529 1525 1492 1582 1584
+ 1500 1
= 1586 1578
+ 1024 1
+ 128 8
= 1588 1589
all 1590
spec 23 17 321
spec 1591 113 1592
spec 1587 1507 1593
subst 1524 1526 1493 1585 1594
refl 1519
law 1596
subst 1523 1518 1493 1595 1597
+ 1501 1
+ 51 1586
= 1599 1600
+ 51 5
+ 1602 1
+ 51 8
= 1603 1604
all 1605
spec 23 51 321
spec 1606 1497 1607
spec 1601 1507 1608
subst 1517 1519 1494 1598 1609
* 51 1498
* 1497 1498
+ 1611 1612
* 51 1501
* 1500 1501
+ 1614 1615
= 1616 1
+ 1498 1612
+ 1501 1615
= 1619 1599
= 1615 1
+ 1484 1485
+ 17 1622
+ 1623 1504
+ 1486 1509
+ 113 1625
+ 1626 1512
= 1627 1
+ 1622 1504
+ 17 1629
+ 1625 1512
+ 113 1631
= 1632 114
+ 1625 1
+ 1486 1548
= 1634 1635
+ 1510 5
+ 1637 1
+ 1510 8
= 1638 1639
all 1640
spec 23 1484 321
spec 1641 1485 1642
spec 1636 1504 1643
refl 1630
law 1645
subst 1633 1629 1506 1644 1646
+ 1626 1
+ 113 1634
= 1648 1649
spec 1591 1622 1592
spec 1650 1504 1651
subst 1628 1630 1507 1647 1652
* 17 1498
* 113 1498
+ 1654 1655
* 113 1501
* 128 1501
+ 1657 1658
= 1659 1
+ 1623 1655
+ 1626 1658
= 1662 1648
= 1658 1
+ 1485 1486
+ 113 1665
spec 1552 1486 1558
* 113 51
* 113 1497
+ 1668 1669
* 128 51
* 128 1500
+ 1671 1672
= 1673 1
+ 113 1669
+ 128 1672
= 1676 129
= 1672 1
* 113 17
+ 1679 1486
* 128 113
+ 1681 1510
+ 1 1510
= 1682 1683
* 128 1
* 1 128
= 1685 1686
spec 66 113 321
spec 1687 17 1688
refl 1680
law 1690
subst 1684 1679 1485 1689 1691
* 128 114
+ 1681 1685
= 1693 1694
* 248 8
* 248 5
* 248 1
+ 1697 1698
= 1696 1699
all 1700
spec 74 113 321
spec 1701 17 1702
spec 1695 113 1703
subst 1678 1680 1665 1692 1704
refl 1675
law 1706
subst 1677 1669 1665 1705 1707
+ 1 1672
= 1673 1709
spec 53 113 321
refl 1670
law 1712
subst 1710 1668 113 1711 1713
subst 1674 1675 1666 1708 1714
* 128 1522
+ 1671 1685
= 1716 1717
spec 1701 51 1702
spec 1718 1497 1719
subst 1664 1670 1666 1715 1720
subst 1664 1666 1504 1667 1721
refl 1661
law 1723
subst 1663 1655 1504 1722 1724
+ 1 1658
= 1659 1726
= 1657 1
* 17 51
* 17 1497
+ 1729 1730
* 113 1500
+ 1668 1732
= 1733 1
+ 17 1730
+ 113 1732
= 1736 114
* 113 114
* 113 1
+ 1486 1739
= 1738 1740
* 128 8
* 128 5
+ 1743 1685
= 1742 1744
all 1745
spec 74 17 321
spec 1746 17 1747
spec 1741 113 1748
refl 1735
law 1750
subst 1737 1730 1622 1749 1751
+ 1 1732
= 1733 1753
spec 53 17 321
refl 1731
law 1756
subst 1754 1729 17 1755 1757
subst 1734 1735 1623 1752 1758
* 113 1522
+ 1668 1739
= 1760 1761
spec 1746 51 1747
spec 1762 1497 1763
subst 1728 1731 1623 1759 1764
refl 1656
law 1766
subst 1727 1654 1623 1765 1767
subst 1660 1661 1624 1725 1768
* 1500 1
+ 1739 1685
= 1770 1771
* 1024 1
+ 1685 59
= 1773 1774
all 1775
spec 80 17 321
spec 1776 113 1777
spec 1772 1498 1778
subst 1621 1656 1624 1769 1779
subst 1621 1624 1507 1653 1780
refl 1618
law 1782
subst 1620 1612 1507 1781 1783
+ 1 1615
= 1616 1785
= 1614 1
* 51 51
* 51 1497
+ 1788 1789
* 51 1500
+ 1788 1791
= 1792 1
+ 51 1789
+ 51 1791
= 1795 1522
= 1791 1
* 51 17
* 51 113
+ 1798 1799
* 51 128
+ 1799 1801
= 1802 1
+ 17 1799
+ 113 1801
= 1805 114
spec 56 113 321
refl 1804
law 1808
subst 1806 1799 113 1807 1809
+ 1 1801
= 1802 1811
spec 56 17 321
refl 1800
law 1814
subst 1812 1798 17 1813 1815
subst 1803 1804 1497 1810 1816
* 51 114
+ 1799 55
= 1818 1819
* 51 8
* 51 5
+ 1822 55
= 1821 1823
all 1824
spec 74 51 321
spec 1825 17 1826
spec 1820 113 1827
subst 1797 1800 1497 1817 1828
refl 1794
law 1830
subst 1796 1789 1497 1829 1831
+ 1 1791
= 1792 1833
spec 56 51 321
refl 1790
law 1836
subst 1834 1788 51 1835 1837
subst 1793 1794 1498 1832 1838
* 51 1522
+ 1788 55
= 1840 1841
spec 1825 51 1826
spec 1842 1497 1843
subst 1787 1790 1498 1839 1844
refl 1613
law 1846
subst 1786 1611 1498 1845 1847
subst 1617 1618 1508 1784 1848
* 1501 1
+ 55 1770
= 1850 1851
* 1602 1
+ 55 59
= 1853 1854
all 1855
spec 80 51 321
spec 1856 1497 1857
spec 1852 1498 1858
subst 1503 1613 1508 1849 1859
subst 1503 1508 1494 1610 1860
* 1498 1133
* 1501 205
= 1863 1850
= 205 1
+ 1497 51
+ 1500 51
= 1867 1
+ 51 113
+ 17 1869
+ 113 1522
+ 51 114
= 1871 1872
+ 5 129
= 1589 1874
all 1875
spec 34 17 321
spec 1876 51 1877
spec 1873 113 1878
+ 113 51
+ 17 1880
+ 128 51
+ 113 1882
= 1883 114
= 129 1015
spec 15 113 321
spec 1885 51 1886
refl 1881
law 1888
subst 1884 1880 1869 1887 1889
spec 1587 51 1593
subst 1868 1881 1870 1890 1891
subst 1868 1870 1498 1879 1892
s 1497
= 1 1867
+ 1497 0
s 1896
+ 1500 0
s 1898
= 1899 185
add0 1497
law 1901
refl 1897
law 1903
subst 1900 1896 1497 1902 1904
addS 1497 0
law 1906
subst 1868 1897 1894 1905 1907
refl 1866
law 1909
subst 1895 1866 1894 1908 1910
= 205 185
spec 1885 17 1886
refl 1133
law 1914
subst 1912 226 1497 1913 1915
subst 1865 1894 1866 1911 1916
subst 1865 1866 1498 1893 1917
refl 1862
law 1919
subst 1864 1133 1498 1918 1920
* 1 205
= 1439 1922
refl 1475
law 1924
subst 1923 1133 1498 1918 1925
subst 1496 1862 1499 1921 1926
subst 1496 1499 1494 1861 1927
subst 1495 1475 1494 1928 1925
+ 51 1507
+ 1930 1497
+ 51 1515
+ 1932 1500
= 1933 1
+ 1507 1497
+ 51 1935
+ 1515 1500
+ 51 1937
= 1938 1522
= 1937 1
+ 1506 1497
+ 17 1941
+ 1514 1500
+ 113 1943
= 1944 114
= 1943 1
+ 17 1490
+ 1484 1947
+ 1486 114
+ 113 1541
= 1949 1950
+ 1510 1
+ 5 1952
= 1639 1953
all 1954
spec 34 1484 321
spec 1955 17 1956
spec 1951 1490 1957
+ 1505 1497
+ 1484 1959
+ 1513 1500
+ 1486 1961
= 1962 1541
= 1961 1
+ 17 1489
+ 1485 1965
+ 1509 114
+ 113 1548
= 1967 1968
* 128 248
+ 1970 8
+ 1970 1
+ 5 1972
= 1971 1973
all 1974
spec 34 1485 321
spec 1975 17 1976
spec 1969 1489 1977
+ 1504 1497
+ 1485 1979
+ 1512 1500
+ 1509 1981
= 1982 1548
= 1981 1
+ 17 1488
+ 1485 1985
spec 1969 1488 1977
+ 1487 1497
+ 1485 1988
+ 1511 1500
+ 1509 1990
= 1991 1548
= 1990 1
+ 17 1487
+ 113 1994
spec 1579 1487 1580
+ 1486 1497
+ 113 1997
+ 1510 1500
+ 128 1999
= 2000 129
= 1999 1
+ 1486 113
+ 17 2003
+ 1510 128
+ 113 2005
= 2006 114
= 1952 1683
spec 15 1486 321
spec 2008 113 2009
refl 2004
law 2011
subst 2007 2003 1487 2010 2012
+ 1510 114
+ 113 1952
= 2014 2015
* 248 248
+ 2017 8
+ 2017 1
+ 5 2019
= 2018 2020
all 2021
spec 34 1486 321
spec 2022 17 2023
spec 2016 113 2024
subst 2002 2004 1994 2013 2025
refl 1998
law 2027
subst 2001 1997 1994 2026 2028
+ 1511 1
+ 128 1952
= 2030 2031
+ 1135 1
= 2033 1553
all 2034
spec 23 113 321
spec 2035 1486 2036
spec 2032 1497 2037
subst 1993 1998 1995 2029 2038
subst 1993 1995 1985 1996 2039
refl 1989
law 2041
subst 1992 1988 1985 2040 2042
+ 1512 1
+ 1509 2030
= 2044 2045
+ 1970 5
+ 2047 1
= 2048 1971
all 2049
spec 23 1485 321
spec 2050 1487 2051
spec 2046 1497 2052
subst 1984 1989 1986 2043 2053
subst 1984 1986 1965 1987 2054
refl 1980
law 2056
subst 1983 1979 1965 2055 2057
+ 1513 1
+ 1509 2044
= 2059 2060
spec 2050 1504 2051
spec 2061 1497 2062
subst 1964 1980 1966 2058 2063
subst 1964 1966 1947 1978 2064
refl 1960
law 2066
subst 1963 1959 1947 2065 2067
+ 1514 1
+ 1486 2059
= 2069 2070
spec 1641 1505 1642
spec 2071 1497 2072
subst 1946 1960 1948 2068 2073
subst 1946 1948 1492 1958 2074
refl 1942
law 2076
subst 1945 1941 1492 2075 2077
+ 1515 1
+ 113 2069
= 2079 2080
spec 1591 1506 1592
spec 2081 1497 2082
subst 1940 1942 1493 2078 2083
refl 1936
law 2085
subst 1939 1935 1493 2084 2086
+ 1932 1
+ 51 2079
= 2088 2089
spec 1606 1507 1607
spec 2090 1497 2091
subst 1934 1936 1494 2087 2092
+ 1930 226
+ 1932 204
= 2095 2088
refl 2094
law 2097
subst 2096 226 1497 1913 2098
+ 1 204
= 1482 2100
= 1310 1
+ 1507 51
+ 1515 51
= 2104 1
+ 51 1506
+ 17 2106
spec 1873 1506 1878
+ 1506 51
+ 17 2109
+ 1514 51
+ 113 2111
= 2112 114
= 2111 1
+ 51 1505
+ 1484 2115
+ 1486 1522
+ 51 1541
= 2117 2118
spec 1955 51 1956
spec 2119 1505 2120
+ 1505 51
+ 1484 2122
+ 1513 51
+ 1486 2124
= 2125 1541
= 2124 1
+ 51 1504
+ 1485 2128
+ 1509 1522
+ 51 1548
= 2130 2131
spec 1975 51 1976
spec 2132 1504 2133
+ 1504 51
+ 1485 2135
+ 1512 51
+ 1509 2137
= 2138 1548
= 2137 1
+ 51 1487
+ 1485 2141
spec 2132 1487 2133
+ 1487 51
+ 1485 2144
+ 1511 51
+ 1509 2146
= 2147 1548
= 2146 1
+ 51 1486
+ 113 2150
+ 128 1522
+ 51 129
= 2152 2153
spec 1556 51 1557
spec 2154 1486 2155
+ 1486 51
+ 113 2157
+ 1510 51
+ 128 2159
= 2160 129
spec 2008 51 2009
refl 2158
law 2163
subst 2161 2157 2150 2162 2164
spec 2032 51 2037
subst 2149 2158 2151 2165 2166
subst 2149 2151 2141 2156 2167
refl 2145
law 2169
subst 2148 2144 2141 2168 2170
spec 2046 51 2052
subst 2140 2145 2142 2171 2172
subst 2140 2142 2128 2143 2173
refl 2136
law 2175
subst 2139 2135 2128 2174 2176
spec 2061 51 2062
subst 2127 2136 2129 2177 2178
subst 2127 2129 2115 2134 2179
refl 2123
law 2181
subst 2126 2122 2115 2180 2182
spec 2071 51 2072
subst 2114 2123 2116 2183 2184
subst 2114 2116 2106 2121 2185
refl 2110
law 2187
subst 2113 2109 2106 2186 2188
spec 2081 51 2082
subst 2105 2110 2107 2189 2190
subst 2105 2107 1930 2108 2191
s 1507
= 1 2104
+ 1507 0
s 2195
+ 1515 0
s 2197
= 2198 185
add0 1507
law 2200
refl 2196
law 2202
subst 2199 2195 1507 2201 2203
addS 1507 0
law 2205
subst 2105 2196 2193 2204 2206
refl 2103
law 2208
subst 2194 2103 2193 2207 2209
= 1310 185
= 1309 1
+ 1485 1665
+ 1484 2213
+ 2214 1497
+ 1509 1510
+ 1509 2216
+ 1486 2217
+ 2218 1500
= 2219 1
+ 17 1505
+ 1484 2221
spec 1951 1505 1957
+ 2213 1497
+ 1484 2224
+ 2217 1500
+ 1486 2226
= 2227 1541
= 2226 1
+ 17 1504
+ 1485 2230
spec 1969 1504 1977
+ 1665 1497
+ 1485 2233
+ 2216 1500
+ 1509 2235
= 2236 1548
= 2235 1
+ 1485 1994
spec 1969 1487 1977
+ 1485 1997
+ 1509 1999
= 2242 1548
refl 2241
law 2244
subst 2243 1997 1994 2026 2245
+ 2216 1
+ 1509 1952
= 2247 2248
spec 2050 1486 2051
spec 2249 1497 2250
subst 2238 2241 2239 2246 2251
subst 2238 2239 2230 2240 2252
refl 2234
law 2254
subst 2237 2233 2230 2253 2255
+ 2217 1
+ 1509 2247
= 2257 2258
spec 2050 1665 2051
spec 2259 1497 2260
subst 2229 2234 2231 2256 2261
subst 2229 2231 2221 2232 2262
refl 2225
law 2264
subst 2228 2224 2221 2263 2265
+ 2218 1
+ 1486 2257
= 2267 2268
spec 1641 2213 1642
spec 2269 1497 2270
subst 2220 2225 2222 2266 2271
subst 2220 2222 1507 2223 2272
+ 2214 226
+ 2218 204
= 2275 2267
refl 2274
law 2277
subst 2276 226 1497 1913 2278
= 1309 2100
= 211 1
* 1497 1497
* 1500 1500
= 2283 1
+ 1622 1665
spec 1636 1665 1643
+ 1730 1669
+ 1732 1672
= 2288 1
+ 1622 1669
+ 1625 1672
= 2291 1634
refl 2290
law 2293
subst 2292 1669 1665 1705 2294
= 2288 1709
refl 2287
law 2297
subst 2296 1730 1622 1749 2298
subst 2289 2290 2285 2295 2299
spec 1772 1497 1778
subst 2284 2287 2285 2300 2301
subst 2284 2285 2214 2286 2302
* 1497 226
* 1500 204
= 2305 1770
refl 2304
law 2307
subst 2306 226 1497 1913 2308
* 1 204
= 211 2310
refl 227
law 2312
subst 2311 226 1497 1913 2313
subst 2281 2304 2282 2309 2314
subst 2281 2282 2214 2303 2315
refl 1344
law 2317
subst 2280 227 2214 2316 2318
subst 2212 2274 2215 2279 2319
subst 2212 2215 1507 2273 2320
refl 1345
law 2322
subst 2211 1344 1507 2321 2323
subst 2102 2193 2103 2210 2324
subst 2102 2103 1930 2192 2325
refl 1479
law 2327
subst 2101 1345 1930 2326 2328
subst 1483 2094 1931 2099 2329
subst 1483 1931 1494 2093 2330
subst 1483 1494 1475 1929 2331
mp 1480 1481 2332
intro 2333
mp 1448 1478 2334
+ 215 1
= 2336 216
imp 2337 89
all 2338
imp 2339 89
= 1440 215
imp 2341 89
all 2342
imp 2343 89
= 1454 227
imp 2345 89
all 2346
imp 2347 89
+ 227 1
= 2349 5
imp 2350 89
all 2351
imp 2352 89
imp 2353 1458
imp 2348 2354
* 1242 1242
+ 2356 1
= 2357 17
imp 2358 89
all 2359
imp 2360 89
= 2357 5
imp 2362 89
all 2363
imp 2364 89
imp 109 2365
imp 2361 2366
all 2367
spec 126 1475 321
spec 2368 229 2369
spec 2355 230 2370
= 1229 226
imp 2372 89
all 2373
imp 2374 89
* 226 5
= 1454 2376
imp 2377 89
all 2378
imp 2379 89
imp 1285 2380
imp 2375 2381
= 1243 204
imp 2383 89
all 2384
imp 2385 89
* 1242 17
+ 2387 1
* 204 5
= 2388 2389
imp 2390 89
all 2391
imp 2392 89
imp 109 2393
imp 2386 2394
all 2395
s 1407
+ 2397 1
= 2398 113
imp 2399 89
all 2400
imp 2401 89
* 2397 17
+ 2403 1
= 2404 149
imp 2405 89
all 2406
imp 2407 89
imp 109 2408
imp 2402 2409
all 2410
all 2411
spec 158 1133 321
spec 2412 8 2413
spec 2396 1133 2414
spec 2382 8 2415
mp 210 2416 321
mp 210 2417 321
mp 2344 2371 2418
= 2349 1038
imp 2420 89
all 2421
imp 2422 89
spec 103 229 321
spec 2423 5 2424
mp 2340 2419 2425
mp 1444 2335 2426
mp 1315 1438 2427
intro 2428
gen 2429
gen 2430
gen 2431
gen 2432
mp 225 1308 2433
intro 2434
s 113
+ 2436 1
= 2437 17
imp 2438 89
all 2439
imp 2440 89
spec 190 1 321
mp 184 2442 321
s 128
+ 2444 1
= 2445 113
imp 2446 89
all 2447
imp 2448 89
spec 2447 1 321
+ 2444 5
= 2451 1
= 1 134
refl 136
law 2454
subst 2453 136 17 321 2455
refl 17
law 2457
subst 276 17 136 2456 2458
= 2451 129
subst 264 5 185 321 783
+ 51 1012
+ 113 185
+ 128 6
= 1 2464
= 2464 1
+ 128 1602
= 2467 1
+ 51 1024
= 2469 1522
spec 1885 1 1886
refl 1872
law 2472
subst 2470 114 1012 2471 2473
spec 2154 1 2155
subst 2468 1872 2462 2474 2475
= 2464 129
= 6 1
+ 1 51
spec 15 1 321
spec 14 51 2480
+ 5 51
= 1 2482
= 2482 1
+ 1 0
s 2485
+ 5 0
s 2487
= 2488 185
add0 1
law 2490
refl 2486
law 2492
subst 2489 2485 1 2491 2493
addS 1 0
law 2495
subst 2484 2486 185 2494 2496
refl 2479
law 2498
subst 2483 2479 185 2497 2499
subst 2478 2479 1522 2481 2500
refl 2463
law 2502
subst 2477 185 1522 2501 2503
subst 2466 1871 2462 2476 2504
subst 2465 2463 2462 2505 2503
+ 1869 1
+ 51 128
+ 2508 5
= 2509 1
+ 2508 1
= 2511 2153
spec 1606 113 1607
spec 2512 1 2513
subst 2510 1872 2462 2474 2514
= 2451 13
= 2444 1
= 1 1882
= 1882 1
+ 113 0
s 2520
+ 128 0
s 2522
= 2523 185
add0 113
law 2525
refl 2521
law 2527
subst 2524 2520 113 2526 2528
addS 113 0
law 2530
subst 2519 2521 2436 2529 2531
refl 1880
law 2533
subst 2518 1880 2436 2532 2534
subst 2517 1880 1869 1887 2535
refl 2437
law 2537
subst 2516 2436 1869 2536 2538
subst 2452 2507 2462 2515 2539
subst 2452 2462 2463 2506 2540
subst 2460 185 5 2461 2541
subst 2452 136 17 2459 2542
mp 2438 2450 2543
intro 2544
mp 2449 321 2545
intro 2546
gen 2547
mp 188 2443 2548
intro 2549
dne 2550
mp 2441 321 2551
intro 2552
= 113 1
= 113 114
subst 261 1 0 321 813
= 1 2520
+ 17 0
add0 17
law 2559
refl 2558
law 2561
subst 2557 2558 17 2560 2562
subst 2555 0 1 2556 2563
subst 2554 25 5 321 2564
mp 37 321 2565
intro 2566
dne 2567
mp 2441 321 2568
intro 2569
mp 184 2553 2570
intro 2571
dne 2572
mp 2441 321 2573
intro 2574
gen 2575
mp 108 321 2576
intro 2577
dne 2578
intro 2579
intro 2580
gen 2581
gen 2582
mp 203 2435 2583
intro 2584
imp 178 89
= 8 160
imp 2587 89
all 2588
imp 2589 89
imp 2586 2590
all 2591
imp 198 2592
all 2593
imp 97 89
= 8 0
imp 2596 89
all 2597
imp 2598 89
imp 2595 2599
all 2600
ind 198
spec 97 1 321
mp 97 321 2603
intro 2604
dne 2605
intro 2606
gen 2607
mp 2601 2602 2608
= 25 2436
imp 2610 89
all 2611
imp 2612 89
= 8 2444
imp 2614 89
all 2615
imp 2616 89
= 8 113
imp 2618 89
all 2619
imp 2620 89
spec 167 1 321
spec 166 17 2622
imp 122 89
= 129 5
imp 2625 89
all 2626
imp 2627 89
imp 2628 89
= 8 128
imp 2630 89
all 2631
imp 2632 89
imp 2629 2633
spec 2634 1 321
= 2445 5
imp 2636 89
all 2637
imp 2638 89
= 2445 6
imp 2640 89
all 2641
imp 2642 89
imp 2628 2643
spec 167 17 321
spec 2644 1 2645
mp 122 2646 321
subst 2639 185 5 2461 2647
mp 2441 321 2648
intro 2649
mp 2624 2635 2650
mp 2621 2623 2651
subst 2617 185 5 2461 2652
mp 2613 321 2653
intro 2654
gen 2655
mp 188 2443 2656
intro 2657
dne 2658
mp 2590 321 2659
intro 2660
= 8 2436
imp 2662 89
all 2663
imp 2664 89
spec 97 6 321
subst 2665 0 1 2556 2666
mp 2590 321 2667
intro 2668
mp 184 2661 2669
intro 2670
dne 2671
intro 2672
gen 2673
intro 2674
gen 2675
mp 2594 2609 2676
mp 199 2585 2677
intro 2678
= 185 0
imp 2680 89
= 6 185
imp 2682 89
all 2683
imp 2684 89
imp 2681 2685
imp 190 2686
all 2687
= 0 0
imp 2689 89
= 0 185
imp 2691 89
all 2692
imp 2693 89
imp 2690 2694
ind 190
refl 0
law 2697
mp 2689 321 2698
intro 2699
dne 2700
intro 2701
mp 2695 2696 2702
= 185 185
spec 2683 1 321
refl 185
law 2706
mp 2704 2705 2707
intro 2708
intro 2709
intro 2710
gen 2711
mp 2688 2703 2712
mp 191 2679 2713
intro 2714
= 161 17
imp 2716 89
all 2717
imp 2718 89
spec 173 5 321
= 2437 5
imp 2721 89
all 2722
imp 2723 89
imp 109 2724
imp 2441 2725
= 2445 17
imp 2727 89
all 2728
imp 2729 89
imp 109 2639
imp 2730 2731
all 2732
spec 126 6 321
spec 2733 1 2734
spec 2726 5 2735
mp 178 2736 321
spec 111 1 321
spec 110 5 2738
subst 264 5 1 321 783
mp 261 2739 2740
mp 196 2737 2741
mp 2719 2720 2742
intro 2743
intro 2744
gen 2745
gen 2746
mp 182 2715 2747
intro 2748
nz 1
law 2750
+ 5 185
= 2752 2487
+ 1 6
= 2754 2485
= 6 0
imp 2755 2756
+ 1 160
= 2758 13
= 160 5
imp 2759 2760
all 2761
spec 46 185 321
spec 2762 0 2763
spec 2757 5 2764
+ 17 6
= 2766 1
+ 160 5
= 2768 1
= 1 2558
add0 5
law 2771
refl 2487
law 2773
subst 2770 2487 5 2772 2774
subst 2769 5 2487 2775 321
+ 51 13
= 1 2768
+ 51 17
+ 2779 5
= 2780 1
+ 51 18
= 2782 1522
= 25 42
spec 15 5 321
spec 2784 1 2785
refl 1604
law 2787
subst 2783 8 13 2786 2788
+ 2779 1
+ 51 25
= 2790 2791
spec 1606 5 1607
spec 2792 1 2793
subst 2781 1604 2777 2789 2794
= 2768 13
= 160 1
spec 2784 51 2785
+ 17 51
= 1 2799
= 2799 1
s 2558
= 2802 185
refl 2488
law 2804
subst 2803 2487 5 2772 2805
addS 5 0
law 2807
subst 2801 2488 6 2806 2808
refl 2482
law 2810
subst 2800 2482 6 2809 2811
subst 2797 2482 1602 2798 2812
refl 7
law 2814
subst 2796 6 1602 2813 2815
subst 2769 1603 2777 2795 2816
subst 2778 7 2777 2817 2815
+ 5 1522
+ 17 1602
= 2820 1
+ 17 1522
= 2822 2791
+ 113 8
+ 5 114
= 2824 2825
all 2826
spec 34 5 321
spec 2827 51 2828
spec 2823 1 2829
subst 2821 1604 2777 2789 2830
= 2766 25
refl 2752
law 2833
subst 2832 185 1522 2501 2834
subst 2767 2819 2777 2831 2835
subst 2767 2777 7 2818 2836
subst 2767 7 2487 2776 2837
mp 2753 2765 2838
mp 2680 2751 2839
mp 89 321 2840
intro 2841
gen 2842
mp 171 321 2843
intro 2844
dne 2845
intro 2846
gen 2847
mp 174 2749 2848
intro 2849
= 2437 160
imp 2851 89
all 2852
imp 2853 89
spec 2852 1 321
+ 2436 5
= 2856 185
= 1 136
refl 25
law 2859
subst 2858 25 5 321 2860
subst 264 5 25 2861 783
= 2856 1
+ 51 42
s 25
s 136
= 1 2866
= 2866 1
+ 42 51
+ 5 113
+ 2870 51
= 2871 1
+ 1 2779
= 2819 1604
spec 34 1 321
spec 33 51 2875
spec 2874 17 2876
+ 1 2799
+ 5 1880
= 2879 8
= 114 1012
spec 15 17 321
spec 2881 51 2882
refl 2878
law 2884
subst 2880 2799 2779 2883 2885
+ 2870 1
= 2887 2825
spec 23 1 321
spec 22 17 2889
spec 2888 51 2890
subst 2872 2878 2873 2886 2891
subst 2872 2873 2864 2877 2892
s 42
= 1 2871
+ 42 0
s 2896
+ 2870 0
s 2898
= 2899 185
add0 42
law 2901
refl 2897
law 2903
subst 2900 2896 42 2902 2904
addS 42 0
law 2906
subst 2872 2897 2894 2905 2907
refl 2869
law 2909
subst 2895 2869 2894 2908 2910
= 2866 185
spec 2881 1 2882
refl 2865
law 2914
subst 2912 25 42 2913 2915
subst 2868 2894 2869 2911 2916
subst 2868 2869 2864 2893 2917
subst 2867 2865 2864 2918 2915
+ 1869 5
= 2920 1
+ 51 136
= 2922 1522
refl 2791
law 2924
subst 2923 25 42 2913 2925
= 2507 1872
spec 1606 17 1607
spec 2927 1 2928
subst 2921 2791 2864 2926 2929
= 2856 13
= 2436 1
= 1 1880
= 1880 1
= 2521 185
refl 2802
law 2936
subst 2935 2558 17 2560 2937
addS 17 0
law 2939
subst 2934 2802 160 2938 2940
refl 2799
law 2942
subst 2933 2799 160 2941 2943
subst 2932 2799 2779 2883 2944
refl 161
law 2946
subst 2931 160 2779 2945 2947
subst 2863 2790 2864 2930 2948
subst 2863 2864 2865 2919 2949
subst 2857 25 5 2862 2950
mp 162 2855 2951
intro 2952
mp 2854 321 2953
intro 2954
gen 2955
mp 108 321 2956
intro 2957
dne 2958
intro 2959
gen 2960
gen 2961
mp 168 2850 2962
intro 2963
* 248 113
+ 2965 1
= 2966 147
imp 2967 89
all 2968
imp 2969 89
* 259 128
+ 2971 1
= 2972 2965
imp 2973 89
all 2974
imp 2975 89
* 5 113
+ 2977 1685
+ 2965 2978
= 2979 147
spec 2974 2978 321
* 17 128
+ 2982 64
+ 2971 2983
* 1 113
= 2984 2985
= 1 1082
refl 1135
law 2988
subst 2987 1135 128 321 2989
refl 128
law 2991
subst 371 128 1135 2990 2992
* 1082 5
+ 2982 2994
+ 2971 2995
* 1082 1
= 2996 2997
= 1 1024
subst 2999 114 17 321 1031
subst 276 17 114 3000 2458
= 2996 1
* 1 248
* 113 248
+ 2977 3004
+ 3003 3005
+ 64 3006
* 1135 114
* 1082 1024
= 1 3009
= 3009 1
+ 5 248
* 3012 1012
+ 17 259
+ 5 128
* 3014 3015
= 3016 1
+ 64 2977
+ 3003 3004
+ 3018 3019
* 5 17
+ 3021 2982
* 5 259
* 128 259
+ 3023 3024
+ 3022 3025
= 3026 1
+ 2977 3019
+ 64 3028
+ 2982 3025
+ 3021 3030
+ 3021 1
= 3031 3032
+ 3023 1
+ 2982 3034
+ 2982 1
+ 3023 3036
= 3035 3037
+ 3004 8
+ 3004 1
+ 5 3040
= 3039 3041
all 3042
spec 34 2977 321
spec 3043 3003 3044
spec 3038 3004 3045
refl 3029
law 3047
subst 3033 3028 3006 3046 3048
+ 3022 1
+ 3021 3036
= 3050 3051
+ 1485 5
+ 3053 1
+ 1485 8
= 3054 3055
all 3056
spec 23 64 321
spec 3057 2977 3058
spec 3052 3019 3059
subst 3027 3029 3007 3049 3060
* 5 1012
* 248 1012
+ 3062 3063
* 17 3015
* 259 3015
+ 3065 3066
= 3067 1
+ 3018 3063
+ 3022 3066
= 3070 3050
= 3066 1
+ 1698 2965
* 259 5
+ 3074 2971
= 3075 1
+ 3003 2965
+ 3023 2971
= 3078 3034
* 259 1
* 1 259
= 3080 3081
spec 66 248 321
spec 3082 113 3083
refl 3077
law 3085
subst 3079 2965 3004 3084 3086
+ 1 2971
= 3075 3088
spec 3082 1 3083
refl 3073
law 3091
subst 3089 1698 3003 3090 3092
subst 3076 3077 3019 3087 3093
* 259 8
+ 3074 3080
= 3095 3096
* 258 8
* 258 5
* 258 1
+ 3099 3100
= 3098 3101
all 3102
spec 74 248 321
spec 3103 1 3104
spec 3097 113 3105
subst 3072 3073 3019 3094 3106
refl 3069
law 3108
subst 3071 3063 3019 3107 3109
+ 1 3066
= 3067 3111
= 3065 1
+ 59 2977
+ 69 2982
+ 1 2982
= 3115 3116
* 1 17
= 70 3118
spec 66 5 321
spec 3119 1 3120
refl 3114
law 3122
subst 3117 59 64 3121 3123
* 113 8
+ 149 1739
= 3125 3126
all 3127
spec 74 5 321
spec 3128 1 3129
spec 72 113 3130
subst 3113 3114 3018 3124 3131
refl 3064
law 3133
subst 3112 3062 3018 3132 3134
subst 3068 3069 3020 3110 3135
* 3014 1
+ 70 3080
= 3137 3138
* 136 1
+ 1739 59
= 3140 3141
all 3142
spec 80 5 321
spec 3143 248 3144
spec 3139 1012 3145
subst 3017 3064 3020 3136 3146
subst 3017 3020 3007 3061 3147
* 3012 114
* 3014 1024
= 3150 3137
refl 3149
law 3152
subst 3151 114 1012 2471 3153
* 1 1024
= 3009 3155
+ 259 1
+ 1 259
= 3157 3158
spec 15 248 321
spec 3159 5 3160
refl 3008
law 3162
subst 3156 1135 3012 3161 3163
subst 3011 3149 3013 3154 3164
subst 3011 3013 3007 3148 3165
subst 3010 3008 3007 3166 3163
+ 3003 2977
+ 64 3168
+ 3004 3169
+ 3023 2982
+ 3021 3171
+ 3024 3172
= 3173 1
+ 3004 3168
+ 64 3175
+ 3024 3171
+ 3021 3177
= 3178 3032
= 3177 1
+ 3004 2977
+ 3003 3181
+ 3024 2982
+ 3023 3183
= 3184 3034
+ 3024 1
+ 1 3024
= 3186 3187
spec 15 3004 321
spec 3188 2977 3189
refl 3182
law 3191
subst 3185 3181 3005 3190 3192
+ 3024 3034
+ 3023 3186
= 3194 3195
* 248 258
+ 3197 8
+ 3197 1
+ 5 3199
= 3198 3200
all 3201
spec 34 3004 321
spec 3202 3003 3203
spec 3196 2977 3204
subst 3180 3182 3006 3193 3205
refl 3176
law 3207
subst 3179 3175 3006 3206 3208
+ 3024 3032
+ 3021 3186
= 3210 3211
spec 3202 64 3203
spec 3212 3168 3213
subst 3174 3176 3007 3209 3214
* 1135 1
+ 2977 3216
+ 3004 3217
+ 3024 2995
= 3219 3186
= 2995 1
+ 64 3003
+ 2977 3222
+ 3021 3023
+ 2982 3224
= 3225 1
+ 2977 3003
+ 64 3227
+ 2982 3023
+ 3021 3229
= 3230 3032
= 3036 3116
spec 15 2977 321
spec 3232 3003 3233
refl 3228
law 3235
subst 3231 3227 3168 3234 3236
+ 2982 3032
= 3238 3051
spec 3043 64 3044
spec 3239 3003 3240
subst 3226 3228 3169 3237 3241
= 2995 3036
= 2994 1
* 3012 1
* 3014 5
= 3246 1
+ 59 1698
+ 69 3074
= 3249 1
+ 64 1698
+ 3021 3074
= 3252 3032
refl 3251
law 3254
subst 3253 1698 3003 3090 3255
+ 1 3074
= 3249 3257
refl 3248
law 3259
subst 3258 59 64 3121 3260
subst 3250 3251 3222 3256 3261
spec 3139 1 3145
subst 3247 3248 3222 3262 3263
= 2994 64
refl 3216
law 3266
subst 3265 1135 3012 3161 3267
subst 3244 3245 3222 3264 3268
refl 3217
law 3270
subst 3243 3216 3222 3269 3271
subst 3221 3223 3169 3242 3272
refl 3218
law 3274
subst 3220 3217 3169 3273 3275
+ 1 2995
= 2996 3277
+ 2965 3217
refl 3279
law 3280
subst 3278 2965 3004 3084 3281
subst 3002 3218 3170 3276 3282
subst 3002 3170 3007 3215 3283
subst 3002 3007 3008 3167 3284
subst 2998 114 17 3001 3285
subst 2986 1135 128 2993 3286
mp 2980 2981 3287
intro 3288
mp 2976 321 3289
intro 3290
gen 3291
mp 117 321 3292
intro 3293
dne 3294
mp 2970 321 3295
intro 3296
gen 3297
mp 132 321 3298
intro 3299
dne 3300
intro 3301
intro 3302
gen 3303
gen 3304
gen 3305
gen 3306
mp 159 2964 3307
intro 3308
+ 1147 1
= 3310 134
imp 3311 89
all 3312
imp 3313 89
+ 272 1
= 3315 1147
imp 3316 89
all 3317
imp 3318 89
+ 1147 8
= 3320 134
spec 3317 8 321
+ 272 18
= 3323 1012
+ 1082 1
= 3323 3325
= 3323 1
+ 113 248
+ 5 3328
+ 1 3329
+ 1135 114
+ 1082 1024
= 1 3332
= 3332 1
+ 3012 1012
+ 3014 3015
= 3336 1
+ 1 3328
+ 5 3338
spec 2827 1 2828
spec 32 3328 3340
+ 248 1012
+ 5 3342
+ 259 3015
+ 17 3344
= 3345 25
= 3344 1
+ 1 1147
+ 5 272
= 3349 8
spec 3159 113 3160
refl 3348
law 3352
subst 3350 1147 3328 3351 3353
+ 259 8
+ 5 3157
= 3355 3356
+ 258 8
+ 5 902
= 3358 3359
all 3360
spec 34 248 321
spec 3361 1 3362
spec 3357 113 3363
subst 3347 3348 3338 3354 3364
refl 3343
law 3366
subst 3346 3342 3338 3365 3367
+ 3014 1
+ 17 3157
= 3369 3370
+ 136 1
= 3372 2824
all 3373
spec 23 5 321
spec 3374 248 3375
spec 3371 1012 3376
subst 3337 3343 3339 3368 3377
subst 3337 3339 3330 3341 3378
+ 3012 114
+ 3014 1024
= 3381 3369
refl 3380
law 3383
subst 3382 114 1012 2471 3384
+ 1 1024
= 3332 3386
refl 3331
law 3388
subst 3387 1135 3012 3161 3389
subst 3334 3380 3335 3385 3390
subst 3334 3335 3330 3379 3391
subst 3333 3331 3330 3392 3389
+ 3328 13
+ 128 259
+ 5 17
+ 3395 3396
= 3397 1
+ 1 3012
+ 113 3399
+ 5 3014
+ 128 3401
= 3402 1
+ 113 3012
+ 1 3404
+ 128 3014
+ 5 3406
= 3407 8
+ 128 25
+ 17 129
= 3409 3410
spec 1556 5 1557
spec 3411 248 3412
refl 3405
law 3414
subst 3408 3404 3329 3413 3415
spec 1556 1 1557
spec 1875 3012 3417
subst 3403 3405 3330 3416 3418
+ 248 13
+ 113 3420
+ 259 3396
+ 128 3422
= 3423 129
= 3422 1
+ 1 1135
+ 5 1082
= 3427 8
refl 3426
law 3429
subst 3428 1135 3012 3161 3430
spec 3357 5 3363
subst 3425 3426 3399 3431 3432
refl 3421
law 3434
subst 3424 3420 3399 3433 3435
+ 3395 1
+ 128 3157
= 3437 3438
spec 2035 248 2036
spec 3439 13 3440
subst 3398 3421 3400 3436 3441
subst 3398 3400 3330 3419 3442
+ 3328 8
+ 3395 18
= 3445 3437
refl 3444
law 3447
subst 3446 8 13 2786 3448
+ 1 18
= 3323 3450
refl 3320
law 3452
subst 3451 1147 3328 3351 3453
subst 3327 3444 3394 3449 3454
subst 3327 3394 3330 3443 3455
subst 3327 3330 3331 3393 3456
subst 3326 114 17 3001 3457
subst 3324 1135 128 2993 3458
mp 3321 3322 3459
intro 3460
mp 3319 321 3461
intro 3462
gen 3463
mp 117 321 3464
intro 3465
dne 3466
mp 3314 321 3467
intro 3468
gen 3469
mp 132 321 3470
intro 3471
dne 3472
intro 3473
intro 3474
gen 3475
gen 3476
gen 3477
gen 3478
mp 146 3309 3479
intro 3480
= 129 17
imp 3482 89
all 3483
imp 3484 89
= 1380 113
imp 3486 89
all 3487
imp 3488 89
= 1589 17
spec 3487 8 321
+ 248 18
= 3492 1
= 3492 13
+ 248 17
= 1 3495
refl 1024
law 3497
subst 3496 1024 113 321 3498
subst 343 113 1024 3499 1027
+ 1 3015
+ 3495 5
= 1 3502
= 3502 1
+ 3015 1
+ 17 248
+ 3506 5
= 3507 1
+ 5 1015
spec 32 128 3340
+ 17 1135
= 3511 25
= 1380 973
spec 15 128 321
spec 3513 1 3514
refl 1874
law 3516
subst 3512 129 1015 3515 3517
+ 3506 1
+ 17 1380
= 3519 3520
spec 3374 128 3375
spec 3521 1 3522
subst 3508 1874 3509 3518 3523
subst 3508 3509 3501 3510 3524
= 3502 13
spec 3513 5 3514
refl 1588
law 3528
subst 3526 1024 3015 3527 3529
subst 3504 3505 3501 3525 3530
subst 3503 1588 3501 3531 3529
+ 128 13
+ 248 3396
= 3534 1
+ 5 3495
= 3536 8
refl 3386
law 3538
subst 3537 1024 3015 3527 3539
all 3357
spec 34 128 321
spec 3541 1 3542
spec 1555 5 3543
subst 3535 3386 3501 3540 3544
= 3492 1380
refl 1589
law 3547
subst 3546 8 13 2786 3548
subst 3493 3533 3501 3545 3549
subst 3493 3501 1588 3532 3550
subst 3494 1024 113 3500 3551
subst 3493 114 17 3001 3552
mp 3490 3491 3553
intro 3554
mp 3489 321 3555
intro 3556
gen 3557
mp 117 321 3558
intro 3559
dne 3560
mp 3485 321 3561
intro 3562
gen 3563
mp 117 321 3564
intro 3565
dne 3566
intro 3567
intro 3568
gen 3569
gen 3570
gen 3571
mp 127 3481 3572
intro 3573
= 2487 1
spec 107 0 321
= 2558 1
subst 3577 5 1 321 2772
mp 3575 3576 3578
intro 3579
intro 3580
gen 3581
gen 3582
mp 112 3574 3583
intro 3584
= 8 8
spec 100 1 321
mp 3586 3587 1061
intro 3588
gen 3589
gen 3590
mp 104 3585 3591
intro 3592
spec 95 1 321
spec 3 1 321
mp 3 3594 3595
intro 3596
gen 3597
mp 98 3593 3598
intro 3599
= 2485 1
spec 90 0 321
mp 3601 3602 2491
intro 3603
gen 3604
mp 93 3600 3605
intro 3606
* 69 185
* 5 185
* 17 3609
= 3608 3610
imp 84 3611
all 3612
* 59 0
* 1 0
* 5 3615
= 3614 3616
ind 84
* 69 0
= 3619 1
= 0 1
* 5 0
* 17 0
= 3623 70
= 1 3622
mul0 1
law 3626
refl 3615
law 3628
subst 3625 3615 0 3627 3629
refl 3622
law 3631
subst 3624 0 3615 3630 3632
= 1 3623
mul0 5
law 3635
subst 3634 3622 0 3636 3632
subst 3621 3622 3616 3633 3637
mul0 59
law 3639
subst 3620 0 3616 3638 3640
mp 3617 3618 3641
* 1679 6
= 3643 1
+ 82 69
* 1679 5
+ 3646 1679
= 3647 1
+ 83 69
* 113 69
+ 3650 1679
= 3651 1
+ 59 5
* 17 3653
+ 69 17
* 113 3655
= 3656 1739
* 17 6
= 1 3658
mulS 5 1
law 3660
refl 3609
law 3662
subst 3659 3609 3653 3661 3663
refl 3654
law 3665
subst 3657 3653 3609 3664 3666
= 1 3656
+ 69 1
* 113 3669
+ 3650 1739
= 3670 3671
spec 1746 59 1747
spec 3672 5 3673
subst 3668 3654 3649 3674 3666
subst 3652 3654 3610 3667 3675
+ 1 1679
= 3647 3677
refl 3645
law 3679
subst 3678 82 83 321 3680
subst 3648 3649 3610 3676 3681
mulS 69 1
law 3683
subst 3644 3645 3610 3682 3684
intro 3685
gen 3686
mp 3613 3642 3687
gen 3688
gen 3689
mp 87 3607 3690
intro 3691
= 2376 1
* 1 18
* 5 226
= 3695 1
+ 3118 64
+ 2977 3021
= 3698 1
+ 70 64
+ 149 3021
+ 149 1
= 3701 3702
spec 66 1 321
spec 65 5 3704
refl 3700
law 3706
subst 3703 64 59 3705 3707
+ 1 3021
= 3698 3709
spec 65 17 3704
refl 3697
law 3712
subst 3710 3118 70 3711 3713
subst 3699 3700 77 3708 3714
* 5 114
+ 2977 59
= 3716 3717
spec 74 1 321
spec 73 17 3719
spec 3718 5 3720
subst 3696 3697 77 3715 3721
* 226 1
* 1 226
= 3723 3724
spec 66 18 321
spec 3725 1 3726
subst 3693 3694 77 3722 3727
gen 3728
gen 3729
gen 3730
mp 81 3692 3731
intro 3732
* 17 2752
* 17 185
+ 69 3735
= 3734 3736
imp 72 3737
all 3738
* 5 2485
+ 59 3622
= 3740 3741
ind 72
* 17 2487
= 3744 1
= 69 1
+ 59 0
+ 69 0
= 3748 3669
refl 3747
law 3750
subst 3749 0 3622 3637 3751
= 1 3748
add0 59
law 3754
subst 3753 3747 59 3755 3751
subst 3746 3747 3741 3752 3756
= 3744 70
refl 3740
law 3759
subst 3758 2485 1 2491 3760
subst 3745 59 3741 3757 3761
mp 3742 3743 3762
* 113 2766
= 3764 1
* 17 9
* 113 1127
= 3767 1
+ 68 17
* 113 18
+ 3770 113
= 3771 1
+ 71 17
+ 1679 149
+ 3774 113
= 3775 1
+ 70 17
+ 69 3777
+ 149 113
+ 1679 3779
+ 1679 1
= 3780 3781
* 113 6
= 1 3783
mulS 17 1
law 3785
refl 3735
law 3787
subst 3784 3735 3777 3786 3788
refl 3778
law 3790
subst 3782 3777 3735 3789 3791
+ 3774 1
+ 1679 3702
= 3793 3794
+ 1681 5
+ 3796 1
+ 1681 8
= 3797 3798
all 3799
spec 23 69 321
spec 3800 70 3801
spec 3795 17 3802
subst 3776 3778 3736 3792 3803
= 3771 1012
refl 3769
law 3806
subst 3805 68 71 321 3807
subst 3772 3773 3736 3804 3808
mulS 17 8
law 3810
subst 3768 3769 3736 3809 3811
= 3764 1739
addS 5 1
law 3814
refl 3734
law 3816
subst 3813 2752 9 3815 3817
subst 3765 3766 3736 3812 3818
intro 3819
gen 3820
mp 3739 3763 3821
gen 3822
gen 3823
mp 75 3733 3824
intro 3825
* 185 5
= 3609 3827
imp 65 3828
all 3829
= 3615 48
ind 65
= 3622 1
* 0 5
= 1 3834
spec 49 1 321
refl 48
law 3837
subst 3835 48 0 3836 3838
subst 3833 0 48 3839 3627
mp 3831 3832 3840
= 3658 1
= 3655 1
+ 64 5
* 6 17
= 1 3845
spec 62 1 321
spec 61 5 3847
refl 3827
law 3849
subst 3846 3827 3844 3848 3850
= 3655 42
refl 3653
law 3853
subst 3852 59 64 321 3854
subst 3843 3844 3827 3851 3855
subst 3842 3653 3827 3856 3661
intro 3857
gen 3858
mp 3830 3841 3859
gen 3860
mp 67 3826 3861
intro 3862
* 6 185
+ 3609 185
= 3864 3865
imp 61 3866
all 3867
* 185 0
+ 3615 0
= 3869 3870
ind 61
* 6 0
= 3873 1
+ 3622 0
= 1 3875
add0 3615
law 3877
refl 3870
law 3879
subst 3876 3870 3615 3878 3880
subst 3621 3615 3870 3881 3630
mul0 185
law 3883
subst 3874 0 3870 3882 3884
mp 3871 3872 3885
* 160 6
= 3887 1
+ 58 6
* 160 5
+ 3890 160
= 3891 1
+ 60 6
+ 69 5
+ 3894 160
= 3895 1
+ 60 5
s 3897
+ 3894 17
s 3899
= 3900 1
+ 3653 1
s 3902
+ 3655 5
s 3904
= 3905 1
+ 3653 185
+ 3655 6
= 3908 2754
refl 3907
law 3910
subst 3909 3653 3609 3664 3911
= 1 3908
addS 3653 1
law 3914
subst 3913 3907 3903 3915 3911
subst 3906 3907 3865 3912 3916
= 3900 185
+ 3894 1
+ 3669 5
= 3919 3920
+ 1679 5
+ 3922 1
+ 3781 5
= 3923 3924
all 3925
spec 29 59 321
spec 3926 1 3927
spec 3921 5 3928
refl 3898
law 3930
subst 3918 3897 3902 3929 3931
subst 3901 3903 3865 3917 3932
addS 60 5
law 3934
subst 3896 3898 3865 3933 3935
= 3891 2758
refl 3889
law 3938
subst 3937 58 60 321 3939
subst 3892 3893 3865 3936 3940
mulS 6 1
law 3942
subst 3888 3889 3865 3941 3943
intro 3944
gen 3945
mp 3868 3886 3946
gen 3947
mp 63 3863 3948
intro 3949
* 51 185
= 3951 185
imp 56 3952
all 3953
* 51 0
= 3955 0
ind 56
mul0 51
law 3958
mp 3956 3957 3959
* 51 6
= 3961 1
+ 55 51
+ 1822 51
= 3964 1
+ 55 0
s 3966
+ 1822 0
s 3968
= 3969 1
s 55
s 1822
= 3972 185
refl 3971
law 3974
subst 3973 55 1 321 3975
= 3969 185
add0 55
law 3978
refl 3967
law 3980
subst 3977 3966 55 3979 3981
subst 3970 3971 185 3976 3982
addS 55 0
law 3984
subst 3965 3967 185 3983 3985
mulS 51 1
law 3987
subst 3962 3963 185 3986 3988
intro 3989
gen 3990
mp 3954 3960 3991
mp 57 3950 3992
intro 3993
* 5 51
= 3995 1
+ 3615 1
+ 3622 5
= 3998 1
= 3998 13
refl 3997
law 4001
subst 4000 3615 0 3627 4002
subst 3999 2 1 3595 4003
mulS 1 0
law 4005
subst 3996 3997 1 4004 4006
gen 4007
mp 54 3994 4008
intro 4009
* 0 185
= 4011 0
imp 49 4012
all 4013
* 0 0
= 4015 0
ind 49
mul0 0
law 4018
mp 4016 4017 4019
* 0 6
= 4021 1
+ 48 0
+ 3834 0
= 4024 1
add0 48
law 4026
subst 4025 48 0 321 4027
mulS 0 1
law 4029
subst 4022 4023 0 4028 4030
intro 4031
gen 4032
mp 4014 4020 4033
mp 50 4010 4034
intro 4035
= 114 25
imp 4037 856
= 129 8
imp 4039 1017
all 4040
spec 40 17 321
spec 4041 5 4042
spec 4038 1 4043
= 136 1
= 2870 1
spec 14 5 2480
subst 4046 13 8 4047 321
subst 4045 42 8 4048 2913
mp 36 4044 4049
intro 4050
gen 4051
gen 4052
gen 4053
mp 47 4036 4054
intro 4055
+ 17 185
= 4057 2752
imp 4058 37
imp 38 4059
all 4060
= 2487 2485
imp 4062 105
ind 38
subst 3577 2485 1 2491 321
subst 239 2487 1 4065 2775
intro 4066
mp 4063 4064 4067
= 2865 9
inj 25 8
law 4070
+ 113 6
= 4072 1
subst 4073 2752 9 3815 321
= 1 4072
addS 17 1
law 4076
refl 4057
law 4078
subst 4075 4057 2865 4077 4079
subst 2868 4057 9 4074 4080
mp 4069 4071 4081
mp 36 321 4082
intro 4083
intro 4084
gen 4085
mp 4061 4068 4086
gen 4087
gen 4088
mp 41 4056 4089
intro 4090
+ 113 18
= 4092 1
+ 226 5
= 4094 1
+ 3396 1
+ 1497 1
+ 17 114
= 4097 4098
spec 3374 17 3375
spec 4099 1 4100
= 4094 13
spec 2881 5 2882
refl 19
law 4104
subst 4102 18 3396 4103 4105
subst 4095 4096 31 4101 4106
= 1 4094
+ 113 25
= 1175 4109
spec 1591 5 1592
spec 4110 1 4111
subst 4108 19 20 4112 4105
subst 4093 19 31 4107 4113
gen 4114
gen 4115
gen 4116
mp 35 4091 4117
intro 4118
+ 17 13
+ 136 17
= 1 4121
spec 1591 1 1592
spec 3373 5 4123
refl 26
law 4125
subst 4122 26 4120 4124 4126
= 4092 114
refl 20
law 4129
subst 4128 8 13 2786 4130
subst 4093 4120 26 4127 4131
subst 4095 20 26 4132 4112
gen 4133
gen 4134
gen 4135
mp 30 4119 4136
intro 4137
+ 18 185
+ 17 2752
= 4139 4140
imp 21 4141
all 4142
+ 8 0
+ 5 2485
= 4144 4145
ind 21
+ 18 0
= 4148 1
= 18 25
= 1 2487
refl 2485
law 4152
subst 4151 2485 1 2491 4153
subst 4150 1 2485 4154 1061
add0 8
law 4156
subst 4149 8 4145 4155 4157
mp 4146 4147 4158
+ 226 6
= 4160 1
s 19
s 4094
= 4163 1
s 20
s 4092
= 4166 1
+ 17 9
+ 113 1127
= 4169 114
= 1 2766
subst 4171 2752 9 3815 2834
refl 4168
law 4173
subst 4170 9 2752 4172 4174
= 1 4169
addS 17 8
law 4177
subst 4176 4168 4165 4178 4174
subst 4167 4168 4140 4175 4179
= 4163 185
refl 4162
law 4182
subst 4181 19 20 321 4183
subst 4164 4165 4140 4180 4184
addS 18 1
law 4186
subst 4161 4162 4140 4185 4187
intro 4188
gen 4189
mp 4143 4159 4190
gen 4191
gen 4192
mp 24 4138 4193
intro 4194
+ 185 5
= 2752 4196
imp 14 4197
all 4198
= 2485 2
ind 14
+ 0 5
= 1 4202
refl 2
law 4204
subst 4203 2 1 3595 4205
subst 3575 1 2 4206 2491
mp 4200 4201 4207
= 1127 1
s 13
+ 6 17
= 1 4211
spec 11 1 321
spec 10 5 4213
refl 4196
law 4215
subst 4212 4196 4210 4214 4216
= 1127 185
refl 9
law 4219
subst 4218 8 13 321 4220
subst 4209 4210 4196 4217 4221
subst 2767 9 4196 4222 3815
intro 4223
gen 4224
mp 4199 4208 4225
gen 4226
mp 16 4195 4227
intro 4228
+ 6 185
s 2752
= 4230 4231
imp 10 4232
all 4233
+ 185 0
= 4235 2486
ind 10
+ 6 0
= 4238 1
subst 2682 1 2485 4154 2707
add0 185
law 4241
subst 4239 185 2486 4240 4242
mp 4236 4237 4243
+ 160 6
= 4245 1
s 7
s 2768
= 4248 1
s 9
s 1127
= 4251 185
refl 4250
law 4253
subst 4252 9 2752 4172 4254
= 4248 185
refl 4247
law 4257
subst 4256 7 9 321 4258
subst 4249 4250 4231 4255 4259
addS 6 1
law 4261
subst 4246 4247 4231 4260 4262
intro 4263
gen 4264
mp 4234 4244 4265
gen 4266
mp 12 4229 4267
intro 4268
+ 0 185
= 4270 185
imp 3 4271
all 4272
+ 0 0
= 4274 0
ind 3
add0 0
law 4277
mp 4275 4276 4278
+ 0 6
= 4280 1
s 2
s 4202
= 4283 185
refl 4282
law 4285
subst 4284 2 1 321 4286
addS 0 1
law 4288
subst 4281 4282 185 4287 4289
intro 4290
gen 4291
mp 4273 4279 4292
mp 4 4269 4293"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 6
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 1
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 6 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 1 result3 bodyOk))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((n2 = n3) → (n6 = n4)) → ((((n2 = n3) → False) → (n6 = n5)) → False)) → False) → (((((((n0 = n1) → (n7 = n6)) → ((((n0 = n1) → False) → (n7 = n5)) → False)) → False) → (((((((n0 + n2) * (n0 + n2)) + n0) = (((n1 + n3) * (n1 + n3)) + n1)) → (n7 = n4)) → (((((((n0 + n2) * (n0 + n2)) + n0) = (((n1 + n3) * (n1 + n3)) + n1)) → False) → (n7 = n5)) → False)) → False)) → (((((((((n0 + n2) * (n0 + n2)) + n0) = (((n1 + n3) * (n1 + n3)) + n1)) → (n7 = n4)) → (((((((n0 + n2) * (n0 + n2)) + n0) = (((n1 + n3) * (n1 + n3)) + n1)) → False) → (n7 = n5)) → False)) → False) → ((((n0 = n1) → (n7 = n6)) → ((((n0 = n1) → False) → (n7 = n5)) → False)) → False)) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((((n2 = n3) → (n6 = n4)) ∧ (((n2 = n3) → False) → (n6 = n5))) → (((((n0 = n1) → (n7 = n6)) ∧ (((n0 = n1) → False) → (n7 = n5))) → ((((((n0 + n2) * (n0 + n2)) + n0) = (((n1 + n3) * (n1 + n3)) + n1)) → (n7 = n4)) ∧ ((((((n0 + n2) * (n0 + n2)) + n0) = (((n1 + n3) * (n1 + n3)) + n1)) → False) → (n7 = n5)))) ∧ (((((((n0 + n2) * (n0 + n2)) + n0) = (((n1 + n3) * (n1 + n3)) + n1)) → (n7 = n4)) ∧ ((((((n0 + n2) * (n0 + n2)) + n0) = (((n1 + n3) * (n1 + n3)) + n1)) → False) → (n7 = n5))) → (((n0 = n1) → (n7 = n6)) ∧ (((n0 = n1) → False) → (n7 = n5)))))))))))))) :=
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
