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
imp 14 41
all 42
all 43
all 44
all 45
all 46
all 47
all 48
all 49"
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
v n7
v n5
+ 248 249
* 250 250
+ 251 248
v n6
+ 253 128
* 254 254
+ 255 253
= 252 256
imp 257 89
= 1 17
imp 258 259
= 1 113
imp 257 261
hyp
= 249 128
= 5 113
imp 264 265
imp 264 89
= 5 17
imp 267 268
imp 269 89
imp 266 270
mp 266 263 263
intro 272
intro 273
mp 271 263 274
intro 275
dne 276
= 248 253
imp 278 267
v n8
+ 280 253
* 281 281
+ 282 280
+ 248 1
* 284 284
+ 285 248
= 283 286
= 280 248
= 253 1
imp 289 89
imp 288 290
imp 291 89
imp 287 292
v n9
+ 294 248
* 295 295
+ 296 294
= 297 230
= 294 5
= 248 1
imp 300 89
imp 299 301
imp 302 89
imp 298 303
all 304
v n10
+ 306 17
* 307 307
+ 308 306
= 309 230
= 306 5
imp 311 240
imp 312 89
imp 310 313
all 314
all 315
spec 246 248 263
spec 316 249 317
spec 305 253 318
spec 293 128 319
mp 257 320 263
mp 264 263 263
intro 322
intro 323
mp 279 321 324
intro 325
dne 326
mp 264 277 327
= 1 5
imp 278 329
imp 278 89
imp 331 259
imp 332 89
imp 330 333
mp 330 263 263
intro 335
intro 336
mp 334 263 337
intro 338
dne 339
mp 278 263 263
intro 341
intro 342
mp 279 321 343
intro 344
dne 345
mp 278 340 346
subst 105 5 113 328 347
intro 348
mp 262 263 349
mp 332 263 263
intro 351
intro 352
mp 334 263 353
intro 354
dne 355
mp 331 356 263
mp 259 263 357
intro 358
mp 269 263 263
intro 360
intro 361
mp 271 263 362
intro 363
dne 364
+ 280 1
* 366 366
+ 367 280
= 368 252
= 1 253
refl 249
law 371
subst 370 249 128 263 372
+ 1 249
* 374 374
+ 375 1
= 376 252
= 1 280
refl 248
law 379
subst 378 248 253 263 380
refl 256
law 382
subst 377 253 248 381 383
subst 369 128 249 373 384
mp 257 263 385
intro 386
mp 267 365 387
mp 278 340 263
subst 105 5 17 388 389
mp 259 263 390
intro 391
mp 331 359 392
intro 393
dne 394
intro 395
mp 260 350 396
intro 397
intro 398
intro 399
gen 400
gen 401
gen 402
gen 403
gen 404
gen 405
gen 406
gen 407
intro 408
mp 238 263 263
= 226 114
+ 1 113
= 412 13
imp 413 238
+ 1 128
= 415 13
= 128 5
imp 416 417
all 418
spec 46 17 263
spec 419 1 420
spec 414 113 421
= 204 1
+ 128 5
= 13 424
= 1 128
refl 113
law 427
subst 426 113 5 263 428
refl 5
law 430
subst 259 5 113 429 431
refl 114
law 433
subst 425 113 5 432 434
subst 423 8 114 435 263
mp 411 422 436
mp 239 410 437
intro 438
intro 439
+ 227 5
= 228 441
= 415 42
= 128 17
imp 443 444
= 374 13
= 249 5
imp 446 447
all 448
spec 46 113 263
spec 449 5 450
spec 445 227 451
= 212 1
* 1 1
+ 454 17
+ 211 17
= 455 456
= 1 18
= 1 204
refl 226
law 460
subst 459 226 8 263 461
refl 8
law 463
subst 458 8 226 462 464
refl 441
law 466
subst 457 226 8 465 467
subst 453 230 441 468 263
mp 442 452 469
mp 238 440 470
intro 471
* 25 25
+ 473 17
= 212 474
= 204 25
imp 475 476
+ 249 128
* 478 478
+ 479 249
= 480 230
= 478 8
imp 481 482
all 483
+ 253 17
* 485 485
+ 486 253
= 487 230
= 485 8
imp 488 489
all 490
all 491
spec 236 113 263
spec 492 17 493
spec 484 5 494
spec 477 1 495
mp 231 496 263
mp 232 472 497
intro 498
gen 499
gen 500
gen 501
gen 502
mp 247 409 503
intro 504
+ 204 1
= 506 18
imp 507 89
all 508
imp 509 89
imp 510 89
= 230 228
s 216
+ 513 1
= 514 212
imp 515 89
all 516
imp 517 89
s 228
+ 519 1
= 520 5
imp 521 89
all 522
imp 523 89
= 216 1
imp 525 89
imp 524 526
spec 181 230 263
spec 527 228 528
s 18
+ 530 1
= 531 204
imp 532 89
all 533
imp 534 89
s 226
+ 536 1
+ 249 5
= 537 538
imp 539 89
all 540
imp 541 89
* 538 538
+ 543 249
= 520 544
imp 545 89
all 546
imp 547 89
imp 542 548
+ 249 113
s 550
+ 551 1
= 552 18
imp 553 89
all 554
imp 555 89
* 550 550
+ 557 249
s 558
+ 559 1
= 560 216
imp 561 89
all 562
imp 563 89
imp 556 564
all 565
all 566
spec 224 5 263
spec 567 1 568
spec 222 113 569
spec 549 17 570
= 8 226
imp 572 89
= 19 204
imp 574 89
all 575
imp 576 89
+ 226 1
= 578 5
imp 579 89
all 580
imp 581 89
= 18 1
imp 583 89
= 537 5
imp 585 89
all 586
imp 587 89
imp 584 588
imp 582 589
spec 202 8 263
spec 590 226 591
+ 478 1
= 593 5
imp 594 89
all 595
imp 596 89
imp 597 89
= 8 478
imp 599 89
all 600
imp 601 89
imp 598 602
spec 198 226 263
spec 603 8 604
mp 511 605 263
mp 577 592 606
subst 458 8 226 263 464
mp 232 263 608
intro 609
mp 573 607 610
mp 535 571 611
mp 518 529 612
= 1 212
refl 228
law 615
subst 614 228 230 263 616
mp 512 613 617
mp 89 263 618
intro 619
s 480
+ 621 1
= 622 5
imp 623 89
all 624
imp 625 89
imp 453 89
imp 626 627
spec 181 228 263
spec 628 230 629
s 478
+ 631 1
= 632 136
imp 633 89
all 634
imp 635 89
* 136 136
+ 637 113
= 622 638
imp 639 89
all 640
imp 641 89
imp 636 642
+ 253 249
s 644
+ 645 1
= 646 18
imp 647 89
all 648
imp 649 89
* 644 644
+ 651 253
s 652
+ 653 1
= 654 216
imp 655 89
all 656
imp 657 89
imp 650 658
all 659
+ 248 113
s 661
+ 662 1
= 663 18
imp 664 89
all 665
imp 666 89
* 661 661
+ 668 248
s 669
+ 670 1
= 671 216
imp 672 89
all 673
imp 674 89
imp 667 675
all 676
all 677
spec 224 113 263
spec 678 17 679
spec 660 5 680
spec 643 1 681
imp 232 89
imp 423 89
= 632 5
imp 685 89
all 686
imp 687 89
imp 684 688
imp 597 689
spec 202 226 263
spec 690 8 691
mp 510 692 263
mp 683 693 263
mp 210 682 694
mp 220 630 695
mp 231 696 263
mp 89 263 697
intro 698
mp 511 620 699
intro 700
dne 701
intro 702
dne 703
intro 704
gen 705
gen 706
gen 707
gen 708
mp 237 505 709
intro 710
+ 211 204
s 712
+ 713 1
= 714 216
imp 715 89
all 716
imp 717 89
= 214 713
imp 719 89
all 720
imp 721 89
+ 479 478
s 723
= 622 724
imp 725 89
all 726
imp 727 89
+ 724 1
= 729 5
imp 730 89
all 731
imp 732 89
imp 733 626
imp 728 734
= 654 17
imp 736 89
all 737
imp 738 89
= 654 5
imp 740 89
all 741
imp 742 89
imp 109 743
imp 739 744
all 745
+ 227 226
s 747
spec 126 519 263
spec 746 748 749
spec 735 230 750
+ 212 1
= 752 712
imp 753 89
all 754
imp 755 89
+ 480 1
= 757 5
imp 758 89
all 759
imp 760 89
= 622 6
imp 762 89
all 763
imp 764 89
imp 761 765
spec 167 228 263
spec 766 747 767
= 129 204
imp 769 89
all 770
imp 771 89
+ 211 1
= 773 211
imp 774 89
all 775
imp 776 89
+ 479 1
= 778 479
imp 779 89
all 780
imp 781 89
+ 249 1
= 783 5
imp 784 89
all 785
imp 786 89
+ 479 5
= 757 788
imp 789 89
all 790
imp 791 89
imp 787 792
imp 782 793
+ 651 1
= 795 651
imp 796 89
all 797
imp 798 89
+ 651 17
+ 800 1
+ 651 5
= 801 802
imp 803 89
all 804
imp 805 89
imp 109 806
imp 799 807
all 808
+ 248 253
* 810 810
+ 811 1
= 812 113
imp 813 89
all 814
imp 815 89
+ 811 17
+ 817 1
= 818 136
imp 819 89
all 820
imp 821 89
imp 109 822
imp 816 823
all 824
all 825
spec 145 227 263
spec 826 227 827
spec 809 113 828
spec 794 226 829
spec 92 227 263
mp 777 830 831
= 783 538
imp 833 89
all 834
imp 835 89
spec 103 113 263
spec 836 17 837
mp 772 832 838
mp 756 768 839
mp 722 751 840
* 205 205
+ 842 1
= 843 216
imp 844 89
all 845
imp 846 89
= 714 842
imp 848 89
all 849
imp 850 89
* 631 631
= 729 852
imp 853 89
all 854
imp 855 89
+ 852 1
= 857 5
imp 858 89
all 859
imp 860 89
imp 861 733
imp 856 862
+ 651 644
s 864
+ 865 1
= 866 17
imp 867 89
all 868
imp 869 89
= 866 5
imp 871 89
all 872
imp 873 89
imp 109 874
imp 870 875
all 876
* 536 536
spec 126 748 263
spec 877 878 879
spec 863 230 880
+ 748 226
= 882 878
spec 849 226 263
+ 713 204
= 885 1
* 17 17
* 17 113
* 113 113
+ 113 889
+ 113 890
+ 888 891
+ 888 892
+ 887 893
+ 17 894
+ 17 895
+ 51 896
= 1 842
= 842 1
+ 17 113
+ 51 900
* 901 901
+ 113 128
+ 51 903
* 904 904
= 905 1
+ 888 890
+ 888 907
+ 887 908
+ 17 909
+ 901 910
* 113 128
* 128 128
+ 128 913
+ 912 914
+ 912 915
+ 889 916
+ 113 917
+ 904 918
= 919 1
+ 900 910
+ 51 921
+ 903 918
+ 51 923
+ 51 1
= 924 925
= 923 1
+ 113 910
+ 17 928
+ 128 918
+ 113 930
= 931 114
= 930 1
+ 113 909
+ 17 934
+ 128 917
+ 113 936
= 937 114
= 936 1
+ 113 908
+ 887 940
+ 128 916
+ 889 942
+ 889 1
= 943 944
= 942 1
+ 113 907
+ 888 947
+ 128 915
+ 912 949
+ 912 1
= 950 951
+ 128 951
+ 912 129
= 953 954
+ 249 8
+ 5 783
= 956 957
all 958
spec 34 113 263
spec 959 888 960
spec 955 890 961
refl 948
law 963
subst 952 947 892 962 964
spec 955 907 961
subst 946 948 893 965 966
refl 941
law 968
subst 945 940 893 967 969
+ 128 944
+ 889 129
= 971 972
spec 959 887 960
spec 973 908 974
subst 939 941 894 970 975
refl 935
law 977
subst 938 934 894 976 978
+ 128 114
+ 113 129
= 980 981
spec 959 17 960
spec 982 909 983
subst 933 935 895 979 984
refl 929
law 986
subst 932 928 895 985 987
+ 903 1
= 989 981
+ 424 1
+ 128 8
= 991 992
all 993
spec 23 17 263
spec 994 113 995
spec 990 910 996
subst 927 929 896 988 997
refl 922
law 999
subst 926 921 896 998 1000
+ 904 1
+ 51 989
= 1002 1003
+ 51 5
+ 1005 1
+ 51 8
= 1006 1007
all 1008
spec 23 51 263
spec 1009 900 1010
spec 1004 910 1011
subst 920 922 897 1001 1012
* 51 901
* 900 901
+ 1014 1015
* 51 904
* 903 904
+ 1017 1018
= 1019 1
+ 901 1015
+ 904 1018
= 1022 1002
= 1018 1
+ 887 888
+ 17 1025
+ 1026 907
+ 889 912
+ 113 1028
+ 1029 915
= 1030 1
+ 1025 907
+ 17 1032
+ 1028 915
+ 113 1034
= 1035 114
+ 1028 1
+ 889 951
= 1037 1038
+ 913 5
+ 1040 1
+ 913 8
= 1041 1042
all 1043
spec 23 887 263
spec 1044 888 1045
spec 1039 907 1046
refl 1033
law 1048
subst 1036 1032 909 1047 1049
+ 1029 1
+ 113 1037
= 1051 1052
spec 994 1025 995
spec 1053 907 1054
subst 1031 1033 910 1050 1055
* 17 901
* 113 901
+ 1057 1058
* 113 904
* 128 904
+ 1060 1061
= 1062 1
+ 1026 1058
+ 1029 1061
= 1065 1051
= 1061 1
+ 888 889
+ 113 1068
spec 955 889 961
* 113 51
* 113 900
+ 1071 1072
* 128 51
* 128 903
+ 1074 1075
= 1076 1
+ 113 1072
+ 128 1075
= 1079 129
= 1075 1
* 113 17
+ 1082 889
* 128 113
+ 1084 913
+ 1 913
= 1085 1086
* 128 1
* 1 128
= 1088 1089
spec 66 113 263
spec 1090 17 1091
refl 1083
law 1093
subst 1087 1082 888 1092 1094
* 128 114
+ 1084 1088
= 1096 1097
* 249 8
* 249 5
* 249 1
+ 1100 1101
= 1099 1102
all 1103
spec 74 113 263
spec 1104 17 1105
spec 1098 113 1106
subst 1081 1083 1068 1095 1107
refl 1078
law 1109
subst 1080 1072 1068 1108 1110
+ 1 1075
= 1076 1112
spec 53 113 263
refl 1073
law 1115
subst 1113 1071 113 1114 1116
subst 1077 1078 1069 1111 1117
* 128 925
+ 1074 1088
= 1119 1120
spec 1104 51 1105
spec 1121 900 1122
subst 1067 1073 1069 1118 1123
subst 1067 1069 907 1070 1124
refl 1064
law 1126
subst 1066 1058 907 1125 1127
+ 1 1061
= 1062 1129
= 1060 1
* 17 51
* 17 900
+ 1132 1133
* 113 903
+ 1071 1135
= 1136 1
+ 17 1133
+ 113 1135
= 1139 114
* 113 114
* 113 1
+ 889 1142
= 1141 1143
* 128 8
* 128 5
+ 1146 1088
= 1145 1147
all 1148
spec 74 17 263
spec 1149 17 1150
spec 1144 113 1151
refl 1138
law 1153
subst 1140 1133 1025 1152 1154
+ 1 1135
= 1136 1156
spec 53 17 263
refl 1134
law 1159
subst 1157 1132 17 1158 1160
subst 1137 1138 1026 1155 1161
* 113 925
+ 1071 1142
= 1163 1164
spec 1149 51 1150
spec 1165 900 1166
subst 1131 1134 1026 1162 1167
refl 1059
law 1169
subst 1130 1057 1026 1168 1170
subst 1063 1064 1027 1128 1171
* 903 1
+ 1142 1088
= 1173 1174
* 424 1
+ 1088 59
= 1176 1177
all 1178
spec 80 17 263
spec 1179 113 1180
spec 1175 901 1181
subst 1024 1059 1027 1172 1182
subst 1024 1027 910 1056 1183
refl 1021
law 1185
subst 1023 1015 910 1184 1186
+ 1 1018
= 1019 1188
= 1017 1
* 51 51
* 51 900
+ 1191 1192
* 51 903
+ 1191 1194
= 1195 1
+ 51 1192
+ 51 1194
= 1198 925
= 1194 1
* 51 17
* 51 113
+ 1201 1202
* 51 128
+ 1202 1204
= 1205 1
+ 17 1202
+ 113 1204
= 1208 114
spec 56 113 263
refl 1207
law 1211
subst 1209 1202 113 1210 1212
+ 1 1204
= 1205 1214
spec 56 17 263
refl 1203
law 1217
subst 1215 1201 17 1216 1218
subst 1206 1207 900 1213 1219
* 51 114
+ 1202 55
= 1221 1222
* 51 8
* 51 5
+ 1225 55
= 1224 1226
all 1227
spec 74 51 263
spec 1228 17 1229
spec 1223 113 1230
subst 1200 1203 900 1220 1231
refl 1197
law 1233
subst 1199 1192 900 1232 1234
+ 1 1194
= 1195 1236
spec 56 51 263
refl 1193
law 1239
subst 1237 1191 51 1238 1240
subst 1196 1197 901 1235 1241
* 51 925
+ 1191 55
= 1243 1244
spec 1228 51 1229
spec 1245 900 1246
subst 1190 1193 901 1242 1247
refl 1016
law 1249
subst 1189 1014 901 1248 1250
subst 1020 1021 911 1187 1251
* 904 1
+ 55 1173
= 1253 1254
* 1005 1
+ 55 59
= 1256 1257
all 1258
spec 80 51 263
spec 1259 900 1260
spec 1255 901 1261
subst 906 1016 911 1252 1262
subst 906 911 897 1013 1263
* 901 536
* 904 205
= 1266 1253
= 205 1
+ 900 51
+ 903 51
= 1270 1
+ 51 113
+ 17 1272
+ 113 925
+ 51 114
= 1274 1275
+ 5 129
= 992 1277
all 1278
spec 34 17 263
spec 1279 51 1280
spec 1276 113 1281
+ 113 51
+ 17 1283
+ 128 51
+ 113 1285
= 1286 114
= 129 415
spec 15 113 263
spec 1288 51 1289
refl 1284
law 1291
subst 1287 1283 1272 1290 1292
spec 990 51 996
subst 1271 1284 1273 1293 1294
subst 1271 1273 901 1282 1295
s 900
= 1 1270
+ 900 0
s 1299
+ 903 0
s 1301
= 1302 185
add0 900
law 1304
refl 1300
law 1306
subst 1303 1299 900 1305 1307
addS 900 0
law 1309
subst 1271 1300 1297 1308 1310
refl 1269
law 1312
subst 1298 1269 1297 1311 1313
= 205 185
spec 1288 17 1289
refl 536
law 1317
subst 1315 226 900 1316 1318
subst 1268 1297 1269 1314 1319
subst 1268 1269 901 1296 1320
refl 1265
law 1322
subst 1267 536 901 1321 1323
* 1 205
= 842 1325
refl 878
law 1327
subst 1326 536 901 1321 1328
subst 899 1265 902 1324 1329
subst 899 902 897 1264 1330
subst 898 878 897 1331 1328
+ 51 910
+ 1333 900
+ 51 918
+ 1335 903
= 1336 1
+ 910 900
+ 51 1338
+ 918 903
+ 51 1340
= 1341 925
= 1340 1
+ 909 900
+ 17 1344
+ 917 903
+ 113 1346
= 1347 114
= 1346 1
+ 17 893
+ 887 1350
+ 889 114
+ 113 944
= 1352 1353
+ 913 1
+ 5 1355
= 1042 1356
all 1357
spec 34 887 263
spec 1358 17 1359
spec 1354 893 1360
+ 908 900
+ 887 1362
+ 916 903
+ 889 1364
= 1365 944
= 1364 1
+ 17 892
+ 888 1368
+ 912 114
+ 113 951
= 1370 1371
* 128 249
+ 1373 8
+ 1373 1
+ 5 1375
= 1374 1376
all 1377
spec 34 888 263
spec 1378 17 1379
spec 1372 892 1380
+ 907 900
+ 888 1382
+ 915 903
+ 912 1384
= 1385 951
= 1384 1
+ 17 891
+ 888 1388
spec 1372 891 1380
+ 890 900
+ 888 1391
+ 914 903
+ 912 1393
= 1394 951
= 1393 1
+ 17 890
+ 113 1397
spec 982 890 983
+ 889 900
+ 113 1400
+ 913 903
+ 128 1402
= 1403 129
= 1402 1
+ 889 113
+ 17 1406
+ 913 128
+ 113 1408
= 1409 114
= 1355 1086
spec 15 889 263
spec 1411 113 1412
refl 1407
law 1414
subst 1410 1406 890 1413 1415
+ 913 114
+ 113 1355
= 1417 1418
* 249 249
+ 1420 8
+ 1420 1
+ 5 1422
= 1421 1423
all 1424
spec 34 889 263
spec 1425 17 1426
spec 1419 113 1427
subst 1405 1407 1397 1416 1428
refl 1401
law 1430
subst 1404 1400 1397 1429 1431
+ 914 1
+ 128 1355
= 1433 1434
+ 538 1
= 1436 956
all 1437
spec 23 113 263
spec 1438 889 1439
spec 1435 900 1440
subst 1396 1401 1398 1432 1441
subst 1396 1398 1388 1399 1442
refl 1392
law 1444
subst 1395 1391 1388 1443 1445
+ 915 1
+ 912 1433
= 1447 1448
+ 1373 5
+ 1450 1
= 1451 1374
all 1452
spec 23 888 263
spec 1453 890 1454
spec 1449 900 1455
subst 1387 1392 1389 1446 1456
subst 1387 1389 1368 1390 1457
refl 1383
law 1459
subst 1386 1382 1368 1458 1460
+ 916 1
+ 912 1447
= 1462 1463
spec 1453 907 1454
spec 1464 900 1465
subst 1367 1383 1369 1461 1466
subst 1367 1369 1350 1381 1467
refl 1363
law 1469
subst 1366 1362 1350 1468 1470
+ 917 1
+ 889 1462
= 1472 1473
spec 1044 908 1045
spec 1474 900 1475
subst 1349 1363 1351 1471 1476
subst 1349 1351 895 1361 1477
refl 1345
law 1479
subst 1348 1344 895 1478 1480
+ 918 1
+ 113 1472
= 1482 1483
spec 994 909 995
spec 1484 900 1485
subst 1343 1345 896 1481 1486
refl 1339
law 1488
subst 1342 1338 896 1487 1489
+ 1335 1
+ 51 1482
= 1491 1492
spec 1009 910 1010
spec 1493 900 1494
subst 1337 1339 897 1490 1495
+ 1333 226
+ 1335 204
= 1498 1491
refl 1497
law 1500
subst 1499 226 900 1316 1501
+ 1 204
= 885 1503
= 713 1
+ 910 51
+ 918 51
= 1507 1
+ 51 909
+ 17 1509
spec 1276 909 1281
+ 909 51
+ 17 1512
+ 917 51
+ 113 1514
= 1515 114
= 1514 1
+ 51 908
+ 887 1518
+ 889 925
+ 51 944
= 1520 1521
spec 1358 51 1359
spec 1522 908 1523
+ 908 51
+ 887 1525
+ 916 51
+ 889 1527
= 1528 944
= 1527 1
+ 51 907
+ 888 1531
+ 912 925
+ 51 951
= 1533 1534
spec 1378 51 1379
spec 1535 907 1536
+ 907 51
+ 888 1538
+ 915 51
+ 912 1540
= 1541 951
= 1540 1
+ 51 890
+ 888 1544
spec 1535 890 1536
+ 890 51
+ 888 1547
+ 914 51
+ 912 1549
= 1550 951
= 1549 1
+ 51 889
+ 113 1553
+ 128 925
+ 51 129
= 1555 1556
spec 959 51 960
spec 1557 889 1558
+ 889 51
+ 113 1560
+ 913 51
+ 128 1562
= 1563 129
spec 1411 51 1412
refl 1561
law 1566
subst 1564 1560 1553 1565 1567
spec 1435 51 1440
subst 1552 1561 1554 1568 1569
subst 1552 1554 1544 1559 1570
refl 1548
law 1572
subst 1551 1547 1544 1571 1573
spec 1449 51 1455
subst 1543 1548 1545 1574 1575
subst 1543 1545 1531 1546 1576
refl 1539
law 1578
subst 1542 1538 1531 1577 1579
spec 1464 51 1465
subst 1530 1539 1532 1580 1581
subst 1530 1532 1518 1537 1582
refl 1526
law 1584
subst 1529 1525 1518 1583 1585
spec 1474 51 1475
subst 1517 1526 1519 1586 1587
subst 1517 1519 1509 1524 1588
refl 1513
law 1590
subst 1516 1512 1509 1589 1591
spec 1484 51 1485
subst 1508 1513 1510 1592 1593
subst 1508 1510 1333 1511 1594
s 910
= 1 1507
+ 910 0
s 1598
+ 918 0
s 1600
= 1601 185
add0 910
law 1603
refl 1599
law 1605
subst 1602 1598 910 1604 1606
addS 910 0
law 1608
subst 1508 1599 1596 1607 1609
refl 1506
law 1611
subst 1597 1506 1596 1610 1612
= 713 185
= 712 1
+ 888 1068
+ 887 1616
+ 1617 900
+ 912 913
+ 912 1619
+ 889 1620
+ 1621 903
= 1622 1
+ 17 908
+ 887 1624
spec 1354 908 1360
+ 1616 900
+ 887 1627
+ 1620 903
+ 889 1629
= 1630 944
= 1629 1
+ 17 907
+ 888 1633
spec 1372 907 1380
+ 1068 900
+ 888 1636
+ 1619 903
+ 912 1638
= 1639 951
= 1638 1
+ 888 1397
spec 1372 890 1380
+ 888 1400
+ 912 1402
= 1645 951
refl 1644
law 1647
subst 1646 1400 1397 1429 1648
+ 1619 1
+ 912 1355
= 1650 1651
spec 1453 889 1454
spec 1652 900 1653
subst 1641 1644 1642 1649 1654
subst 1641 1642 1633 1643 1655
refl 1637
law 1657
subst 1640 1636 1633 1656 1658
+ 1620 1
+ 912 1650
= 1660 1661
spec 1453 1068 1454
spec 1662 900 1663
subst 1632 1637 1634 1659 1664
subst 1632 1634 1624 1635 1665
refl 1628
law 1667
subst 1631 1627 1624 1666 1668
+ 1621 1
+ 889 1660
= 1670 1671
spec 1044 1616 1045
spec 1672 900 1673
subst 1623 1628 1625 1669 1674
subst 1623 1625 910 1626 1675
+ 1617 226
+ 1621 204
= 1678 1670
refl 1677
law 1680
subst 1679 226 900 1316 1681
= 712 1503
= 211 1
* 900 900
* 903 903
= 1686 1
+ 1025 1068
spec 1039 1068 1046
+ 1133 1072
+ 1135 1075
= 1691 1
+ 1025 1072
+ 1028 1075
= 1694 1037
refl 1693
law 1696
subst 1695 1072 1068 1108 1697
= 1691 1112
refl 1690
law 1700
subst 1699 1133 1025 1152 1701
subst 1692 1693 1688 1698 1702
spec 1175 900 1181
subst 1687 1690 1688 1703 1704
subst 1687 1688 1617 1689 1705
* 900 226
* 903 204
= 1708 1173
refl 1707
law 1710
subst 1709 226 900 1316 1711
* 1 204
= 211 1713
refl 227
law 1715
subst 1714 226 900 1316 1716
subst 1684 1707 1685 1712 1717
subst 1684 1685 1617 1706 1718
refl 747
law 1720
subst 1683 227 1617 1719 1721
subst 1615 1677 1618 1682 1722
subst 1615 1618 910 1676 1723
refl 748
law 1725
subst 1614 747 910 1724 1726
subst 1505 1596 1506 1613 1727
subst 1505 1506 1333 1595 1728
refl 882
law 1730
subst 1504 748 1333 1729 1731
subst 886 1497 1334 1502 1732
subst 886 1334 897 1496 1733
subst 886 897 878 1332 1734
mp 883 884 1735
intro 1736
mp 851 881 1737
+ 215 1
= 1739 216
imp 1740 89
all 1741
imp 1742 89
= 843 215
imp 1744 89
all 1745
imp 1746 89
= 857 227
imp 1748 89
all 1749
imp 1750 89
+ 227 1
= 1752 5
imp 1753 89
all 1754
imp 1755 89
imp 1756 861
imp 1751 1757
* 645 645
+ 1759 1
= 1760 17
imp 1761 89
all 1762
imp 1763 89
= 1760 5
imp 1765 89
all 1766
imp 1767 89
imp 109 1768
imp 1764 1769
all 1770
spec 126 878 263
spec 1771 229 1772
spec 1758 230 1773
= 632 226
imp 1775 89
all 1776
imp 1777 89
* 226 5
= 857 1779
imp 1780 89
all 1781
imp 1782 89
imp 688 1783
imp 1778 1784
= 646 204
imp 1786 89
all 1787
imp 1788 89
* 645 17
+ 1790 1
* 204 5
= 1791 1792
imp 1793 89
all 1794
imp 1795 89
imp 109 1796
imp 1789 1797
all 1798
s 810
+ 1800 1
= 1801 113
imp 1802 89
all 1803
imp 1804 89
* 1800 17
+ 1806 1
= 1807 149
imp 1808 89
all 1809
imp 1810 89
imp 109 1811
imp 1805 1812
all 1813
all 1814
spec 158 536 263
spec 1815 8 1816
spec 1799 536 1817
spec 1785 8 1818
mp 210 1819 263
mp 210 1820 263
mp 1747 1774 1821
= 1752 441
imp 1823 89
all 1824
imp 1825 89
spec 103 229 263
spec 1826 5 1827
mp 1743 1822 1828
mp 847 1738 1829
mp 718 841 1830
intro 1831
gen 1832
gen 1833
gen 1834
gen 1835
mp 225 711 1836
intro 1837
s 113
+ 1839 1
= 1840 17
imp 1841 89
all 1842
imp 1843 89
spec 190 1 263
mp 184 1845 263
s 128
+ 1847 1
= 1848 113
imp 1849 89
all 1850
imp 1851 89
spec 1850 1 263
+ 1847 5
= 1854 1
= 1 134
refl 136
law 1857
subst 1856 136 17 263 1858
refl 17
law 1860
subst 261 17 136 1859 1861
= 1854 129
subst 259 5 185 263 431
+ 51 412
+ 113 185
+ 128 6
= 1 1867
= 1867 1
+ 128 1005
= 1870 1
+ 51 424
= 1872 925
spec 1288 1 1289
refl 1275
law 1875
subst 1873 114 412 1874 1876
spec 1557 1 1558
subst 1871 1275 1865 1877 1878
= 1867 129
= 6 1
+ 1 51
spec 15 1 263
spec 14 51 1883
+ 5 51
= 1 1885
= 1885 1
+ 1 0
s 1888
+ 5 0
s 1890
= 1891 185
add0 1
law 1893
refl 1889
law 1895
subst 1892 1888 1 1894 1896
addS 1 0
law 1898
subst 1887 1889 185 1897 1899
refl 1882
law 1901
subst 1886 1882 185 1900 1902
subst 1881 1882 925 1884 1903
refl 1866
law 1905
subst 1880 185 925 1904 1906
subst 1869 1274 1865 1879 1907
subst 1868 1866 1865 1908 1906
+ 1272 1
+ 51 128
+ 1911 5
= 1912 1
+ 1911 1
= 1914 1556
spec 1009 113 1010
spec 1915 1 1916
subst 1913 1275 1865 1877 1917
= 1854 13
= 1847 1
= 1 1285
= 1285 1
+ 113 0
s 1923
+ 128 0
s 1925
= 1926 185
add0 113
law 1928
refl 1924
law 1930
subst 1927 1923 113 1929 1931
addS 113 0
law 1933
subst 1922 1924 1839 1932 1934
refl 1283
law 1936
subst 1921 1283 1839 1935 1937
subst 1920 1283 1272 1290 1938
refl 1840
law 1940
subst 1919 1839 1272 1939 1941
subst 1855 1910 1865 1918 1942
subst 1855 1865 1866 1909 1943
subst 1863 185 5 1864 1944
subst 1855 136 17 1862 1945
mp 1841 1853 1946
intro 1947
mp 1852 263 1948
intro 1949
gen 1950
mp 188 1846 1951
intro 1952
dne 1953
mp 1844 263 1954
intro 1955
= 113 1
= 113 114
refl 1
law 1959
subst 329 1 0 263 1960
= 1 1923
+ 17 0
add0 17
law 1964
refl 1963
law 1966
subst 1962 1963 17 1965 1967
subst 1958 0 1 1961 1968
subst 1957 25 5 263 1969
mp 37 263 1970
intro 1971
dne 1972
mp 1844 263 1973
intro 1974
mp 184 1956 1975
intro 1976
dne 1977
mp 1844 263 1978
intro 1979
gen 1980
mp 108 263 1981
intro 1982
dne 1983
intro 1984
intro 1985
gen 1986
gen 1987
mp 203 1838 1988
intro 1989
imp 178 89
= 8 160
imp 1992 89
all 1993
imp 1994 89
imp 1991 1995
all 1996
imp 198 1997
all 1998
imp 97 89
= 8 0
imp 2001 89
all 2002
imp 2003 89
imp 2000 2004
all 2005
ind 198
spec 97 1 263
mp 97 263 2008
intro 2009
dne 2010
intro 2011
gen 2012
mp 2006 2007 2013
= 25 1839
imp 2015 89
all 2016
imp 2017 89
= 8 1847
imp 2019 89
all 2020
imp 2021 89
= 8 113
imp 2023 89
all 2024
imp 2025 89
spec 167 1 263
spec 166 17 2027
imp 122 89
= 129 5
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
= 8 128
imp 2035 89
all 2036
imp 2037 89
imp 2034 2038
spec 2039 1 263
= 1848 5
imp 2041 89
all 2042
imp 2043 89
= 1848 6
imp 2045 89
all 2046
imp 2047 89
imp 2033 2048
spec 167 17 263
spec 2049 1 2050
mp 122 2051 263
subst 2044 185 5 1864 2052
mp 1844 263 2053
intro 2054
mp 2029 2040 2055
mp 2026 2028 2056
subst 2022 185 5 1864 2057
mp 2018 263 2058
intro 2059
gen 2060
mp 188 1846 2061
intro 2062
dne 2063
mp 1995 263 2064
intro 2065
= 8 1839
imp 2067 89
all 2068
imp 2069 89
spec 97 6 263
subst 2070 0 1 1961 2071
mp 1995 263 2072
intro 2073
mp 184 2066 2074
intro 2075
dne 2076
intro 2077
gen 2078
intro 2079
gen 2080
mp 1999 2014 2081
mp 199 1990 2082
intro 2083
= 185 0
imp 2085 89
= 6 185
imp 2087 89
all 2088
imp 2089 89
imp 2086 2090
imp 190 2091
all 2092
= 0 0
imp 2094 89
= 0 185
imp 2096 89
all 2097
imp 2098 89
imp 2095 2099
ind 190
refl 0
law 2102
mp 2094 263 2103
intro 2104
dne 2105
intro 2106
mp 2100 2101 2107
= 185 185
spec 2088 1 263
refl 185
law 2111
mp 2109 2110 2112
intro 2113
intro 2114
intro 2115
gen 2116
mp 2093 2108 2117
mp 191 2084 2118
intro 2119
= 161 17
imp 2121 89
all 2122
imp 2123 89
spec 173 5 263
= 1840 5
imp 2126 89
all 2127
imp 2128 89
imp 109 2129
imp 1844 2130
= 1848 17
imp 2132 89
all 2133
imp 2134 89
imp 109 2044
imp 2135 2136
all 2137
spec 126 6 263
spec 2138 1 2139
spec 2131 5 2140
mp 178 2141 263
spec 111 1 263
spec 110 5 2143
subst 259 5 1 263 431
mp 329 2144 2145
mp 196 2142 2146
mp 2124 2125 2147
intro 2148
intro 2149
gen 2150
gen 2151
mp 182 2120 2152
intro 2153
nz 1
law 2155
+ 5 185
= 2157 1890
+ 1 6
= 2159 1888
= 6 0
imp 2160 2161
+ 1 160
= 2163 13
= 160 5
imp 2164 2165
all 2166
spec 46 185 263
spec 2167 0 2168
spec 2162 5 2169
+ 17 6
= 2171 1
+ 160 5
= 2173 1
= 1 1963
add0 5
law 2176
refl 1890
law 2178
subst 2175 1890 5 2177 2179
subst 2174 5 1890 2180 263
+ 51 13
= 1 2173
+ 51 17
+ 2184 5
= 2185 1
+ 51 18
= 2187 925
= 25 42
spec 15 5 263
spec 2189 1 2190
refl 1007
law 2192
subst 2188 8 13 2191 2193
+ 2184 1
+ 51 25
= 2195 2196
spec 1009 5 1010
spec 2197 1 2198
subst 2186 1007 2182 2194 2199
= 2173 13
= 160 1
spec 2189 51 2190
+ 17 51
= 1 2204
= 2204 1
s 1963
= 2207 185
refl 1891
law 2209
subst 2208 1890 5 2177 2210
addS 5 0
law 2212
subst 2206 1891 6 2211 2213
refl 1885
law 2215
subst 2205 1885 6 2214 2216
subst 2202 1885 1005 2203 2217
refl 7
law 2219
subst 2201 6 1005 2218 2220
subst 2174 1006 2182 2200 2221
subst 2183 7 2182 2222 2220
+ 5 925
+ 17 1005
= 2225 1
+ 17 925
= 2227 2196
+ 113 8
+ 5 114
= 2229 2230
all 2231
spec 34 5 263
spec 2232 51 2233
spec 2228 1 2234
subst 2226 1007 2182 2194 2235
= 2171 25
refl 2157
law 2238
subst 2237 185 925 1904 2239
subst 2172 2224 2182 2236 2240
subst 2172 2182 7 2223 2241
subst 2172 7 1890 2181 2242
mp 2158 2170 2243
mp 2085 2156 2244
mp 89 263 2245
intro 2246
gen 2247
mp 171 263 2248
intro 2249
dne 2250
intro 2251
gen 2252
mp 174 2154 2253
intro 2254
= 1840 160
imp 2256 89
all 2257
imp 2258 89
spec 2257 1 263
+ 1839 5
= 2261 185
= 1 136
refl 25
law 2264
subst 2263 25 5 263 2265
subst 259 5 25 2266 431
= 2261 1
+ 51 42
s 25
s 136
= 1 2271
= 2271 1
+ 42 51
+ 5 113
+ 2275 51
= 2276 1
+ 1 2184
= 2224 1007
spec 34 1 263
spec 33 51 2280
spec 2279 17 2281
+ 1 2204
+ 5 1283
= 2284 8
= 114 412
spec 15 17 263
spec 2286 51 2287
refl 2283
law 2289
subst 2285 2204 2184 2288 2290
+ 2275 1
= 2292 2230
spec 23 1 263
spec 22 17 2294
spec 2293 51 2295
subst 2277 2283 2278 2291 2296
subst 2277 2278 2269 2282 2297
s 42
= 1 2276
+ 42 0
s 2301
+ 2275 0
s 2303
= 2304 185
add0 42
law 2306
refl 2302
law 2308
subst 2305 2301 42 2307 2309
addS 42 0
law 2311
subst 2277 2302 2299 2310 2312
refl 2274
law 2314
subst 2300 2274 2299 2313 2315
= 2271 185
spec 2286 1 2287
refl 2270
law 2319
subst 2317 25 42 2318 2320
subst 2273 2299 2274 2316 2321
subst 2273 2274 2269 2298 2322
subst 2272 2270 2269 2323 2320
+ 1272 5
= 2325 1
+ 51 136
= 2327 925
refl 2196
law 2329
subst 2328 25 42 2318 2330
= 1910 1275
spec 1009 17 1010
spec 2332 1 2333
subst 2326 2196 2269 2331 2334
= 2261 13
= 1839 1
= 1 1283
= 1283 1
= 1924 185
refl 2207
law 2341
subst 2340 1963 17 1965 2342
addS 17 0
law 2344
subst 2339 2207 160 2343 2345
refl 2204
law 2347
subst 2338 2204 160 2346 2348
subst 2337 2204 2184 2288 2349
refl 161
law 2351
subst 2336 160 2184 2350 2352
subst 2268 2195 2269 2335 2353
subst 2268 2269 2270 2324 2354
subst 2262 25 5 2267 2355
mp 162 2260 2356
intro 2357
mp 2259 263 2358
intro 2359
gen 2360
mp 108 263 2361
intro 2362
dne 2363
intro 2364
gen 2365
gen 2366
mp 168 2255 2367
intro 2368
* 249 113
+ 2370 1
= 2371 147
imp 2372 89
all 2373
imp 2374 89
* 253 128
+ 2376 1
= 2377 2370
imp 2378 89
all 2379
imp 2380 89
* 5 113
+ 2382 1088
+ 2370 2383
= 2384 147
spec 2379 2383 263
* 17 128
+ 2387 64
+ 2376 2388
* 1 113
= 2389 2390
= 1 249
= 1 485
refl 538
law 2394
subst 2393 538 128 263 2395
refl 128
law 2397
subst 2392 128 538 2396 2398
* 485 5
+ 2387 2400
+ 2376 2401
* 485 1
= 2402 2403
= 1 424
subst 2405 114 17 263 434
subst 261 17 114 2406 1861
= 2402 1
* 1 249
* 113 249
+ 2382 2410
+ 2409 2411
+ 64 2412
* 538 114
* 485 424
= 1 2415
= 2415 1
+ 5 249
* 2418 412
+ 17 253
+ 5 128
* 2420 2421
= 2422 1
+ 64 2382
+ 2409 2410
+ 2424 2425
* 5 17
+ 2427 2387
* 5 253
* 128 253
+ 2429 2430
+ 2428 2431
= 2432 1
+ 2382 2425
+ 64 2434
+ 2387 2431
+ 2427 2436
+ 2427 1
= 2437 2438
+ 2429 1
+ 2387 2440
+ 2387 1
+ 2429 2442
= 2441 2443
+ 2410 8
+ 2410 1
+ 5 2446
= 2445 2447
all 2448
spec 34 2382 263
spec 2449 2409 2450
spec 2444 2410 2451
refl 2435
law 2453
subst 2439 2434 2412 2452 2454
+ 2428 1
+ 2427 2442
= 2456 2457
+ 888 5
+ 2459 1
+ 888 8
= 2460 2461
all 2462
spec 23 64 263
spec 2463 2382 2464
spec 2458 2425 2465
subst 2433 2435 2413 2455 2466
* 5 412
* 249 412
+ 2468 2469
* 17 2421
* 253 2421
+ 2471 2472
= 2473 1
+ 2424 2469
+ 2428 2472
= 2476 2456
= 2472 1
+ 1101 2370
* 253 5
+ 2480 2376
= 2481 1
+ 2409 2370
+ 2429 2376
= 2484 2440
* 253 1
* 1 253
= 2486 2487
spec 66 249 263
spec 2488 113 2489
refl 2483
law 2491
subst 2485 2370 2410 2490 2492
+ 1 2376
= 2481 2494
spec 2488 1 2489
refl 2479
law 2497
subst 2495 1101 2409 2496 2498
subst 2482 2483 2425 2493 2499
* 253 8
+ 2480 2486
= 2501 2502
* 248 8
* 248 5
* 248 1
+ 2505 2506
= 2504 2507
all 2508
spec 74 249 263
spec 2509 1 2510
spec 2503 113 2511
subst 2478 2479 2425 2500 2512
refl 2475
law 2514
subst 2477 2469 2425 2513 2515
+ 1 2472
= 2473 2517
= 2471 1
+ 59 2382
+ 69 2387
+ 1 2387
= 2521 2522
* 1 17
= 70 2524
spec 66 5 263
spec 2525 1 2526
refl 2520
law 2528
subst 2523 59 64 2527 2529
* 113 8
+ 149 1142
= 2531 2532
all 2533
spec 74 5 263
spec 2534 1 2535
spec 72 113 2536
subst 2519 2520 2424 2530 2537
refl 2470
law 2539
subst 2518 2468 2424 2538 2540
subst 2474 2475 2426 2516 2541
* 2420 1
+ 70 2486
= 2543 2544
* 136 1
+ 1142 59
= 2546 2547
all 2548
spec 80 5 263
spec 2549 249 2550
spec 2545 412 2551
subst 2423 2470 2426 2542 2552
subst 2423 2426 2413 2467 2553
* 2418 114
* 2420 424
= 2556 2543
refl 2555
law 2558
subst 2557 114 412 1874 2559
* 1 424
= 2415 2561
+ 253 1
+ 1 253
= 2563 2564
spec 15 249 263
spec 2565 5 2566
refl 2414
law 2568
subst 2562 538 2418 2567 2569
subst 2417 2555 2419 2560 2570
subst 2417 2419 2413 2554 2571
subst 2416 2414 2413 2572 2569
+ 2409 2382
+ 64 2574
+ 2410 2575
+ 2429 2387
+ 2427 2577
+ 2430 2578
= 2579 1
+ 2410 2574
+ 64 2581
+ 2430 2577
+ 2427 2583
= 2584 2438
= 2583 1
+ 2410 2382
+ 2409 2587
+ 2430 2387
+ 2429 2589
= 2590 2440
+ 2430 1
+ 1 2430
= 2592 2593
spec 15 2410 263
spec 2594 2382 2595
refl 2588
law 2597
subst 2591 2587 2411 2596 2598
+ 2430 2440
+ 2429 2592
= 2600 2601
* 249 248
+ 2603 8
+ 2603 1
+ 5 2605
= 2604 2606
all 2607
spec 34 2410 263
spec 2608 2409 2609
spec 2602 2382 2610
subst 2586 2588 2412 2599 2611
refl 2582
law 2613
subst 2585 2581 2412 2612 2614
+ 2430 2438
+ 2427 2592
= 2616 2617
spec 2608 64 2609
spec 2618 2574 2619
subst 2580 2582 2413 2615 2620
* 538 1
+ 2382 2622
+ 2410 2623
+ 2430 2401
= 2625 2592
= 2401 1
+ 64 2409
+ 2382 2628
+ 2427 2429
+ 2387 2630
= 2631 1
+ 2382 2409
+ 64 2633
+ 2387 2429
+ 2427 2635
= 2636 2438
= 2442 2522
spec 15 2382 263
spec 2638 2409 2639
refl 2634
law 2641
subst 2637 2633 2574 2640 2642
+ 2387 2438
= 2644 2457
spec 2449 64 2450
spec 2645 2409 2646
subst 2632 2634 2575 2643 2647
= 2401 2442
= 2400 1
* 2418 1
* 2420 5
= 2652 1
+ 59 1101
+ 69 2480
= 2655 1
+ 64 1101
+ 2427 2480
= 2658 2438
refl 2657
law 2660
subst 2659 1101 2409 2496 2661
+ 1 2480
= 2655 2663
refl 2654
law 2665
subst 2664 59 64 2527 2666
subst 2656 2657 2628 2662 2667
spec 2545 1 2551
subst 2653 2654 2628 2668 2669
= 2400 64
refl 2622
law 2672
subst 2671 538 2418 2567 2673
subst 2650 2651 2628 2670 2674
refl 2623
law 2676
subst 2649 2622 2628 2675 2677
subst 2627 2629 2575 2648 2678
refl 2624
law 2680
subst 2626 2623 2575 2679 2681
+ 1 2401
= 2402 2683
+ 2370 2623
refl 2685
law 2686
subst 2684 2370 2410 2490 2687
subst 2408 2624 2576 2682 2688
subst 2408 2576 2413 2621 2689
subst 2408 2413 2414 2573 2690
subst 2404 114 17 2407 2691
subst 2391 538 128 2399 2692
mp 2385 2386 2693
intro 2694
mp 2381 263 2695
intro 2696
gen 2697
mp 117 263 2698
intro 2699
dne 2700
mp 2375 263 2701
intro 2702
gen 2703
mp 132 263 2704
intro 2705
dne 2706
intro 2707
intro 2708
gen 2709
gen 2710
gen 2711
gen 2712
mp 159 2369 2713
intro 2714
+ 550 1
= 2716 134
imp 2717 89
all 2718
imp 2719 89
+ 254 1
= 2721 550
imp 2722 89
all 2723
imp 2724 89
+ 550 8
= 2726 134
spec 2723 8 263
+ 254 18
= 2729 412
+ 485 1
= 2729 2731
= 2729 1
+ 113 249
+ 5 2734
+ 1 2735
+ 538 114
+ 485 424
= 1 2738
= 2738 1
+ 2418 412
+ 2420 2421
= 2742 1
+ 1 2734
+ 5 2744
spec 2232 1 2233
spec 32 2734 2746
+ 249 412
+ 5 2748
+ 253 2421
+ 17 2750
= 2751 25
= 2750 1
+ 1 550
+ 5 254
= 2755 8
spec 2565 113 2566
refl 2754
law 2758
subst 2756 550 2734 2757 2759
+ 253 8
+ 5 2563
= 2761 2762
+ 248 8
+ 5 284
= 2764 2765
all 2766
spec 34 249 263
spec 2767 1 2768
spec 2763 113 2769
subst 2753 2754 2744 2760 2770
refl 2749
law 2772
subst 2752 2748 2744 2771 2773
+ 2420 1
+ 17 2563
= 2775 2776
+ 136 1
= 2778 2229
all 2779
spec 23 5 263
spec 2780 249 2781
spec 2777 412 2782
subst 2743 2749 2745 2774 2783
subst 2743 2745 2736 2747 2784
+ 2418 114
+ 2420 424
= 2787 2775
refl 2786
law 2789
subst 2788 114 412 1874 2790
+ 1 424
= 2738 2792
refl 2737
law 2794
subst 2793 538 2418 2567 2795
subst 2740 2786 2741 2791 2796
subst 2740 2741 2736 2785 2797
subst 2739 2737 2736 2798 2795
+ 2734 13
+ 128 253
+ 5 17
+ 2801 2802
= 2803 1
+ 1 2418
+ 113 2805
+ 5 2420
+ 128 2807
= 2808 1
+ 113 2418
+ 1 2810
+ 128 2420
+ 5 2812
= 2813 8
+ 128 25
+ 17 129
= 2815 2816
spec 959 5 960
spec 2817 249 2818
refl 2811
law 2820
subst 2814 2810 2735 2819 2821
spec 959 1 960
spec 1278 2418 2823
subst 2809 2811 2736 2822 2824
+ 249 13
+ 113 2826
+ 253 2802
+ 128 2828
= 2829 129
= 2828 1
+ 1 538
+ 5 485
= 2833 8
refl 2832
law 2835
subst 2834 538 2418 2567 2836
spec 2763 5 2769
subst 2831 2832 2805 2837 2838
refl 2827
law 2840
subst 2830 2826 2805 2839 2841
+ 2801 1
+ 128 2563
= 2843 2844
spec 1438 249 1439
spec 2845 13 2846
subst 2804 2827 2806 2842 2847
subst 2804 2806 2736 2825 2848
+ 2734 8
+ 2801 18
= 2851 2843
refl 2850
law 2853
subst 2852 8 13 2191 2854
+ 1 18
= 2729 2856
refl 2726
law 2858
subst 2857 550 2734 2757 2859
subst 2733 2850 2800 2855 2860
subst 2733 2800 2736 2849 2861
subst 2733 2736 2737 2799 2862
subst 2732 114 17 2407 2863
subst 2730 538 128 2399 2864
mp 2727 2728 2865
intro 2866
mp 2725 263 2867
intro 2868
gen 2869
mp 117 263 2870
intro 2871
dne 2872
mp 2720 263 2873
intro 2874
gen 2875
mp 132 263 2876
intro 2877
dne 2878
intro 2879
intro 2880
gen 2881
gen 2882
gen 2883
gen 2884
mp 146 2715 2885
intro 2886
= 129 17
imp 2888 89
all 2889
imp 2890 89
= 783 113
imp 2892 89
all 2893
imp 2894 89
= 992 17
spec 2893 8 263
+ 249 18
= 2898 1
= 2898 13
+ 249 17
= 1 2901
refl 424
law 2903
subst 2902 424 113 263 2904
subst 426 113 424 2905 428
+ 1 2421
+ 2901 5
= 1 2908
= 2908 1
+ 2421 1
+ 17 249
+ 2912 5
= 2913 1
+ 5 415
spec 32 128 2746
+ 17 538
= 2917 25
= 783 374
spec 15 128 263
spec 2919 1 2920
refl 1277
law 2922
subst 2918 129 415 2921 2923
+ 2912 1
+ 17 783
= 2925 2926
spec 2780 128 2781
spec 2927 1 2928
subst 2914 1277 2915 2924 2929
subst 2914 2915 2907 2916 2930
= 2908 13
spec 2919 5 2920
refl 991
law 2934
subst 2932 424 2421 2933 2935
subst 2910 2911 2907 2931 2936
subst 2909 991 2907 2937 2935
+ 128 13
+ 249 2802
= 2940 1
+ 5 2901
= 2942 8
refl 2792
law 2944
subst 2943 424 2421 2933 2945
all 2763
spec 34 128 263
spec 2947 1 2948
spec 958 5 2949
subst 2941 2792 2907 2946 2950
= 2898 783
refl 992
law 2953
subst 2952 8 13 2191 2954
subst 2899 2939 2907 2951 2955
subst 2899 2907 991 2938 2956
subst 2900 424 113 2906 2957
subst 2899 114 17 2407 2958
mp 2896 2897 2959
intro 2960
mp 2895 263 2961
intro 2962
gen 2963
mp 117 263 2964
intro 2965
dne 2966
mp 2891 263 2967
intro 2968
gen 2969
mp 117 263 2970
intro 2971
dne 2972
intro 2973
intro 2974
gen 2975
gen 2976
gen 2977
mp 127 2887 2978
intro 2979
= 1890 1
spec 107 0 263
= 1963 1
subst 2983 5 1 263 2177
mp 2981 2982 2984
intro 2985
intro 2986
gen 2987
gen 2988
mp 112 2980 2989
intro 2990
= 8 8
spec 100 1 263
mp 2992 2993 464
intro 2994
gen 2995
gen 2996
mp 104 2991 2997
intro 2998
spec 95 1 263
spec 3 1 263
mp 3 3000 3001
intro 3002
gen 3003
mp 98 2999 3004
intro 3005
= 1888 1
spec 90 0 263
mp 3007 3008 1894
intro 3009
gen 3010
mp 93 3006 3011
intro 3012
* 69 185
* 5 185
* 17 3015
= 3014 3016
imp 84 3017
all 3018
* 59 0
* 1 0
* 5 3021
= 3020 3022
ind 84
* 69 0
= 3025 1
= 0 1
* 5 0
* 17 0
= 3029 70
= 1 3028
mul0 1
law 3032
refl 3021
law 3034
subst 3031 3021 0 3033 3035
refl 3028
law 3037
subst 3030 0 3021 3036 3038
= 1 3029
mul0 5
law 3041
subst 3040 3028 0 3042 3038
subst 3027 3028 3022 3039 3043
mul0 59
law 3045
subst 3026 0 3022 3044 3046
mp 3023 3024 3047
* 1082 6
= 3049 1
+ 82 69
* 1082 5
+ 3052 1082
= 3053 1
+ 83 69
* 113 69
+ 3056 1082
= 3057 1
+ 59 5
* 17 3059
+ 69 17
* 113 3061
= 3062 1142
* 17 6
= 1 3064
mulS 5 1
law 3066
refl 3015
law 3068
subst 3065 3015 3059 3067 3069
refl 3060
law 3071
subst 3063 3059 3015 3070 3072
= 1 3062
+ 69 1
* 113 3075
+ 3056 1142
= 3076 3077
spec 1149 59 1150
spec 3078 5 3079
subst 3074 3060 3055 3080 3072
subst 3058 3060 3016 3073 3081
+ 1 1082
= 3053 3083
refl 3051
law 3085
subst 3084 82 83 263 3086
subst 3054 3055 3016 3082 3087
mulS 69 1
law 3089
subst 3050 3051 3016 3088 3090
intro 3091
gen 3092
mp 3019 3048 3093
gen 3094
gen 3095
mp 87 3013 3096
intro 3097
= 1779 1
* 1 18
* 5 226
= 3101 1
+ 2524 64
+ 2382 2427
= 3104 1
+ 70 64
+ 149 2427
+ 149 1
= 3107 3108
spec 66 1 263
spec 65 5 3110
refl 3106
law 3112
subst 3109 64 59 3111 3113
+ 1 2427
= 3104 3115
spec 65 17 3110
refl 3103
law 3118
subst 3116 2524 70 3117 3119
subst 3105 3106 77 3114 3120
* 5 114
+ 2382 59
= 3122 3123
spec 74 1 263
spec 73 17 3125
spec 3124 5 3126
subst 3102 3103 77 3121 3127
* 226 1
* 1 226
= 3129 3130
spec 66 18 263
spec 3131 1 3132
subst 3099 3100 77 3128 3133
gen 3134
gen 3135
gen 3136
mp 81 3098 3137
intro 3138
* 17 2157
* 17 185
+ 69 3141
= 3140 3142
imp 72 3143
all 3144
* 5 1888
+ 59 3028
= 3146 3147
ind 72
* 17 1890
= 3150 1
= 69 1
+ 59 0
+ 69 0
= 3154 3075
refl 3153
law 3156
subst 3155 0 3028 3043 3157
= 1 3154
add0 59
law 3160
subst 3159 3153 59 3161 3157
subst 3152 3153 3147 3158 3162
= 3150 70
refl 3146
law 3165
subst 3164 1888 1 1894 3166
subst 3151 59 3147 3163 3167
mp 3148 3149 3168
* 113 2171
= 3170 1
* 17 9
* 113 530
= 3173 1
+ 68 17
* 113 18
+ 3176 113
= 3177 1
+ 71 17
+ 1082 149
+ 3180 113
= 3181 1
+ 70 17
+ 69 3183
+ 149 113
+ 1082 3185
+ 1082 1
= 3186 3187
* 113 6
= 1 3189
mulS 17 1
law 3191
refl 3141
law 3193
subst 3190 3141 3183 3192 3194
refl 3184
law 3196
subst 3188 3183 3141 3195 3197
+ 3180 1
+ 1082 3108
= 3199 3200
+ 1084 5
+ 3202 1
+ 1084 8
= 3203 3204
all 3205
spec 23 69 263
spec 3206 70 3207
spec 3201 17 3208
subst 3182 3184 3142 3198 3209
= 3177 412
refl 3175
law 3212
subst 3211 68 71 263 3213
subst 3178 3179 3142 3210 3214
mulS 17 8
law 3216
subst 3174 3175 3142 3215 3217
= 3170 1142
addS 5 1
law 3220
refl 3140
law 3222
subst 3219 2157 9 3221 3223
subst 3171 3172 3142 3218 3224
intro 3225
gen 3226
mp 3145 3169 3227
gen 3228
gen 3229
mp 75 3139 3230
intro 3231
* 185 5
= 3015 3233
imp 65 3234
all 3235
= 3021 48
ind 65
= 3028 1
* 0 5
= 1 3240
spec 49 1 263
refl 48
law 3243
subst 3241 48 0 3242 3244
subst 3239 0 48 3245 3033
mp 3237 3238 3246
= 3064 1
= 3061 1
+ 64 5
* 6 17
= 1 3251
spec 62 1 263
spec 61 5 3253
refl 3233
law 3255
subst 3252 3233 3250 3254 3256
= 3061 42
refl 3059
law 3259
subst 3258 59 64 263 3260
subst 3249 3250 3233 3257 3261
subst 3248 3059 3233 3262 3067
intro 3263
gen 3264
mp 3236 3247 3265
gen 3266
mp 67 3232 3267
intro 3268
* 6 185
+ 3015 185
= 3270 3271
imp 61 3272
all 3273
* 185 0
+ 3021 0
= 3275 3276
ind 61
* 6 0
= 3279 1
+ 3028 0
= 1 3281
add0 3021
law 3283
refl 3276
law 3285
subst 3282 3276 3021 3284 3286
subst 3027 3021 3276 3287 3036
mul0 185
law 3289
subst 3280 0 3276 3288 3290
mp 3277 3278 3291
* 160 6
= 3293 1
+ 58 6
* 160 5
+ 3296 160
= 3297 1
+ 60 6
+ 69 5
+ 3300 160
= 3301 1
+ 60 5
s 3303
+ 3300 17
s 3305
= 3306 1
+ 3059 1
s 3308
+ 3061 5
s 3310
= 3311 1
+ 3059 185
+ 3061 6
= 3314 2159
refl 3313
law 3316
subst 3315 3059 3015 3070 3317
= 1 3314
addS 3059 1
law 3320
subst 3319 3313 3309 3321 3317
subst 3312 3313 3271 3318 3322
= 3306 185
+ 3300 1
+ 3075 5
= 3325 3326
+ 1082 5
+ 3328 1
+ 3187 5
= 3329 3330
all 3331
spec 29 59 263
spec 3332 1 3333
spec 3327 5 3334
refl 3304
law 3336
subst 3324 3303 3308 3335 3337
subst 3307 3309 3271 3323 3338
addS 60 5
law 3340
subst 3302 3304 3271 3339 3341
= 3297 2163
refl 3295
law 3344
subst 3343 58 60 263 3345
subst 3298 3299 3271 3342 3346
mulS 6 1
law 3348
subst 3294 3295 3271 3347 3349
intro 3350
gen 3351
mp 3274 3292 3352
gen 3353
mp 63 3269 3354
intro 3355
* 51 185
= 3357 185
imp 56 3358
all 3359
* 51 0
= 3361 0
ind 56
mul0 51
law 3364
mp 3362 3363 3365
* 51 6
= 3367 1
+ 55 51
+ 1225 51
= 3370 1
+ 55 0
s 3372
+ 1225 0
s 3374
= 3375 1
s 55
s 1225
= 3378 185
refl 3377
law 3380
subst 3379 55 1 263 3381
= 3375 185
add0 55
law 3384
refl 3373
law 3386
subst 3383 3372 55 3385 3387
subst 3376 3377 185 3382 3388
addS 55 0
law 3390
subst 3371 3373 185 3389 3391
mulS 51 1
law 3393
subst 3368 3369 185 3392 3394
intro 3395
gen 3396
mp 3360 3366 3397
mp 57 3356 3398
intro 3399
* 5 51
= 3401 1
+ 3021 1
+ 3028 5
= 3404 1
= 3404 13
refl 3403
law 3407
subst 3406 3021 0 3033 3408
subst 3405 2 1 3001 3409
mulS 1 0
law 3411
subst 3402 3403 1 3410 3412
gen 3413
mp 54 3400 3414
intro 3415
* 0 185
= 3417 0
imp 49 3418
all 3419
* 0 0
= 3421 0
ind 49
mul0 0
law 3424
mp 3422 3423 3425
* 0 6
= 3427 1
+ 48 0
+ 3240 0
= 3430 1
add0 48
law 3432
subst 3431 48 0 263 3433
mulS 0 1
law 3435
subst 3428 3429 0 3434 3436
intro 3437
gen 3438
mp 3420 3426 3439
mp 50 3416 3440
intro 3441
= 114 25
= 113 17
imp 3443 3444
= 129 8
imp 3446 417
all 3447
spec 40 17 263
spec 3448 5 3449
spec 3445 1 3450
= 136 1
= 2275 1
spec 14 5 1883
subst 3453 13 8 3454 263
subst 3452 42 8 3455 2318
mp 36 3451 3456
intro 3457
gen 3458
gen 3459
gen 3460
mp 47 3442 3461
intro 3462
+ 17 185
= 3464 2157
imp 3465 37
imp 38 3466
all 3467
= 1890 1888
imp 3469 105
ind 38
subst 2983 1888 1 1894 263
subst 239 1890 1 3472 2180
intro 3473
mp 3470 3471 3474
= 2270 9
inj 25 8
law 3477
+ 113 6
= 3479 1
subst 3480 2157 9 3221 263
= 1 3479
addS 17 1
law 3483
refl 3464
law 3485
subst 3482 3464 2270 3484 3486
subst 2273 3464 9 3481 3487
mp 3476 3478 3488
mp 36 263 3489
intro 3490
intro 3491
gen 3492
mp 3468 3475 3493
gen 3494
gen 3495
mp 41 3463 3496
intro 3497
+ 113 18
= 3499 1
+ 226 5
= 3501 1
+ 2802 1
+ 900 1
+ 17 114
= 3504 3505
spec 2780 17 2781
spec 3506 1 3507
= 3501 13
spec 2286 5 2287
refl 19
law 3511
subst 3509 18 2802 3510 3512
subst 3502 3503 31 3508 3513
= 1 3501
+ 113 25
= 578 3516
spec 994 5 995
spec 3517 1 3518
subst 3515 19 20 3519 3512
subst 3500 19 31 3514 3520
gen 3521
gen 3522
gen 3523
mp 35 3498 3524
intro 3525
+ 17 13
+ 136 17
= 1 3528
spec 994 1 995
spec 2779 5 3530
refl 26
law 3532
subst 3529 26 3527 3531 3533
= 3499 114
refl 20
law 3536
subst 3535 8 13 2191 3537
subst 3500 3527 26 3534 3538
subst 3502 20 26 3539 3519
gen 3540
gen 3541
gen 3542
mp 30 3526 3543
intro 3544
+ 18 185
+ 17 2157
= 3546 3547
imp 21 3548
all 3549
+ 8 0
+ 5 1888
= 3551 3552
ind 21
+ 18 0
= 3555 1
= 18 25
= 1 1890
refl 1888
law 3559
subst 3558 1888 1 1894 3560
subst 3557 1 1888 3561 464
add0 8
law 3563
subst 3556 8 3552 3562 3564
mp 3553 3554 3565
+ 226 6
= 3567 1
s 19
s 3501
= 3570 1
s 20
s 3499
= 3573 1
+ 17 9
+ 113 530
= 3576 114
= 1 2171
subst 3578 2157 9 3221 2239
refl 3575
law 3580
subst 3577 9 2157 3579 3581
= 1 3576
addS 17 8
law 3584
subst 3583 3575 3572 3585 3581
subst 3574 3575 3547 3582 3586
= 3570 185
refl 3569
law 3589
subst 3588 19 20 263 3590
subst 3571 3572 3547 3587 3591
addS 18 1
law 3593
subst 3568 3569 3547 3592 3594
intro 3595
gen 3596
mp 3550 3566 3597
gen 3598
gen 3599
mp 24 3545 3600
intro 3601
+ 185 5
= 2157 3603
imp 14 3604
all 3605
= 1888 2
ind 14
+ 0 5
= 1 3609
refl 2
law 3611
subst 3610 2 1 3001 3612
subst 2981 1 2 3613 1894
mp 3607 3608 3614
= 530 1
s 13
+ 6 17
= 1 3618
spec 11 1 263
spec 10 5 3620
refl 3603
law 3622
subst 3619 3603 3617 3621 3623
= 530 185
refl 9
law 3626
subst 3625 8 13 263 3627
subst 3616 3617 3603 3624 3628
subst 2172 9 3603 3629 3221
intro 3630
gen 3631
mp 3606 3615 3632
gen 3633
mp 16 3602 3634
intro 3635
+ 6 185
s 2157
= 3637 3638
imp 10 3639
all 3640
+ 185 0
= 3642 1889
ind 10
+ 6 0
= 3645 1
subst 2087 1 1888 3561 2112
add0 185
law 3648
subst 3646 185 1889 3647 3649
mp 3643 3644 3650
+ 160 6
= 3652 1
s 7
s 2173
= 3655 1
s 9
s 530
= 3658 185
refl 3657
law 3660
subst 3659 9 2157 3579 3661
= 3655 185
refl 3654
law 3664
subst 3663 7 9 263 3665
subst 3656 3657 3638 3662 3666
addS 6 1
law 3668
subst 3653 3654 3638 3667 3669
intro 3670
gen 3671
mp 3641 3651 3672
gen 3673
mp 12 3636 3674
intro 3675
+ 0 185
= 3677 185
imp 3 3678
all 3679
+ 0 0
= 3681 0
ind 3
add0 0
law 3684
mp 3682 3683 3685
+ 0 6
= 3687 1
s 2
s 3609
= 3690 185
refl 3689
law 3692
subst 3691 2 1 263 3693
addS 0 1
law 3695
subst 3688 3689 185 3694 3696
intro 3697
gen 3698
mp 3680 3686 3699
mp 4 3676 3700"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((n2 = n3) → (n6 = n4)) → ((((n2 = n3) → False) → (n6 = n5)) → False)) → False) → (((((n0 = n1) → (n7 = n6)) → ((((n0 = n1) → False) → (n7 = n5)) → False)) → False) → (((((((n0 + n2) * (n0 + n2)) + n0) = (((n1 + n3) * (n1 + n3)) + n1)) → (n7 = n4)) → (((((((n0 + n2) * (n0 + n2)) + n0) = (((n1 + n3) * (n1 + n3)) + n1)) → False) → (n7 = n5)) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((((n2 = n3) → (n6 = n4)) ∧ (((n2 = n3) → False) → (n6 = n5))) → ((((n0 = n1) → (n7 = n6)) ∧ (((n0 = n1) → False) → (n7 = n5))) → ((((((n0 + n2) * (n0 + n2)) + n0) = (((n1 + n3) * (n1 + n3)) + n1)) → (n7 = n4)) ∧ ((((((n0 + n2) * (n0 + n2)) + n0) = (((n1 + n3) * (n1 + n3)) + n1)) → False) → (n7 = n5))))))))))))) :=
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
