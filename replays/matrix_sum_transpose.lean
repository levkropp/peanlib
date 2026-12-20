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
v n0
+ 1 2
v n1
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n2
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
v n4
s 22
+ 23 2
v n5
s 25
* 26 4
s 27
= 24 28
imp 29 8
all 30
imp 31 8
* 2 28
+ 33 22
= 12 34
imp 35 8
all 36
imp 37 8
imp 38 8
imp 32 39
imp 40 8
s 4
+ 42 2
v n6
= 43 44
imp 45 8
all 46
imp 47 8
s 12
+ 49 2
v n3
s 51
* 52 22
s 53
= 50 54
imp 55 8
all 56
imp 57 8
* 2 54
+ 59 12
= 25 60
imp 61 8
all 62
imp 63 8
imp 64 8
imp 58 65
imp 66 8
+ 52 2
v n11
s 69
* 70 4
s 71
= 68 72
imp 73 8
all 74
imp 75 8
* 2 72
+ 77 51
= 12 78
imp 79 8
all 80
imp 81 8
imp 82 8
imp 76 83
imp 84 8
v n12
= 43 86
imp 87 8
all 88
imp 89 8
v n8
+ 91 51
* 92 92
+ 93 91
s 94
v n15
* 95 96
s 97
= 43 98
imp 99 8
all 100
imp 101 8
v n16
* 2 98
+ 104 4
= 103 105
imp 106 8
all 107
imp 108 8
imp 109 8
imp 102 110
imp 111 8
+ 12 4
s 113
+ 114 2
s 52
* 116 22
s 117
= 115 118
imp 119 8
all 120
imp 121 8
* 2 118
+ 123 113
= 25 124
imp 125 8
all 126
imp 127 8
imp 128 8
imp 122 129
imp 130 8
imp 131 8
imp 112 132
imp 133 8
imp 134 8
imp 67 135
imp 136 8
imp 137 8
all 138
imp 139 8
imp 140 8
all 141
imp 142 8
imp 90 143
all 144
imp 145 8
imp 85 146
imp 147 8
imp 148 8
imp 21 149
imp 150 8
imp 151 8
all 152
imp 153 8
imp 154 8
all 155
imp 156 8
imp 157 132
imp 158 8
imp 159 8
imp 67 160
imp 161 8
imp 162 8
all 163
imp 164 8
imp 165 8
all 166
imp 167 8
imp 48 168
all 169
imp 170 8
imp 41 171
imp 172 8
imp 173 8
imp 21 174
imp 175 8
imp 176 8
all 177
imp 178 8
imp 179 8
all 180
imp 181 8
s 44
* 183 4
s 184
= 68 185
imp 186 8
all 187
imp 188 8
* 2 185
+ 190 51
= 12 191
imp 192 8
all 193
imp 194 8
imp 195 8
imp 189 196
imp 197 8
v n7
= 43 199
imp 200 8
all 201
imp 202 8
v n10
s 204
* 205 4
s 206
= 68 207
imp 208 8
all 209
imp 210 8
* 2 207
+ 212 51
= 12 213
imp 214 8
all 215
imp 216 8
imp 217 8
imp 211 218
imp 219 8
= 43 69
imp 221 8
all 222
imp 223 8
+ 51 91
* 225 225
+ 226 51
s 227
* 228 96
s 229
= 43 230
imp 231 8
all 232
imp 233 8
* 2 230
+ 235 4
= 103 236
imp 237 8
all 238
imp 239 8
imp 240 8
imp 234 241
imp 242 8
imp 243 132
imp 244 8
imp 245 8
imp 67 246
imp 247 8
imp 248 8
all 249
imp 250 8
imp 251 8
all 252
imp 253 8
imp 224 254
all 255
imp 256 8
imp 220 257
imp 258 8
imp 259 8
imp 21 260
imp 261 8
imp 262 8
all 263
imp 264 8
imp 265 8
all 266
imp 267 8
imp 268 132
imp 269 8
imp 270 8
imp 67 271
imp 272 8
imp 273 8
all 274
imp 275 8
imp 276 8
all 277
imp 278 8
imp 203 279
all 280
imp 281 8
imp 198 282
imp 283 8
imp 284 8
imp 21 285
imp 286 8
imp 287 8
all 288
imp 289 8
imp 290 8
all 291
imp 292 8
= 4 2
imp 293 294
imp 182 295
all 296
all 297
all 298
all 299
all 300
all 301"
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
s 127
+ 223 1
v n5
s 225
= 224 226
imp 227 89
all 228
imp 229 89
* 223 5
+ 231 112
= 232 225
* 223 1
+ 234 17
= 235 225
imp 236 204
imp 233 237
imp 230 238
all 239
all 240
all 241
all 242
all 243
all 244
s 112
= 169 246
imp 247 89
all 248
imp 249 89
* 246 1
+ 251 17
= 252 127
imp 253 89
all 254
imp 255 89
imp 256 89
imp 250 257
imp 258 89
= 7 246
imp 260 89
all 261
imp 262 89
+ 251 5
= 264 127
imp 265 89
all 266
imp 267 89
imp 268 89
imp 263 269
imp 270 89
imp 271 104
imp 259 272
all 273
all 274
all 275
all 276
* 168 112
s 278
= 7 279
imp 280 89
all 281
imp 282 89
* 1 279
+ 284 5
= 127 285
imp 286 89
all 287
imp 288 89
imp 289 89
imp 283 290
imp 291 89
* 279 1
+ 293 5
= 294 127
imp 295 89
all 296
imp 297 89
imp 298 89
imp 283 299
imp 300 89
imp 292 301
all 302
all 303
all 304
all 305
* 246 127
s 307
= 169 308
imp 309 89
all 310
imp 311 89
* 1 308
+ 313 17
= 225 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
= 7 308
imp 322 89
all 323
imp 324 89
+ 313 5
= 225 326
imp 327 89
all 328
imp 329 89
imp 330 89
imp 325 331
imp 332 89
imp 333 104
imp 321 334
all 335
all 336
all 337
all 338
all 339
+ 51 1
* 51 5
s 342
= 341 343
imp 344 89
all 345
imp 346 89
* 1 343
+ 348 0
= 17 349
imp 350 89
all 351
imp 352 89
imp 353 89
imp 347 354
imp 355 89
+ 246 1
= 357 343
imp 358 89
all 359
imp 360 89
+ 348 112
= 17 362
imp 363 89
all 364
imp 365 89
imp 366 89
imp 361 367
imp 368 89
= 7 0
imp 370 89
all 371
imp 372 89
v n9
s 374
* 375 5
s 376
= 357 377
imp 378 89
all 379
imp 380 89
* 1 377
+ 382 112
= 17 383
imp 384 89
all 385
imp 386 89
imp 387 89
imp 381 388
imp 389 89
v n10
= 7 391
imp 392 89
all 393
imp 394 89
v n8
+ 396 112
* 397 397
+ 398 396
s 399
v n13
* 400 401
s 402
= 7 403
imp 404 89
all 405
imp 406 89
v n14
* 1 403
+ 409 5
= 408 410
imp 411 89
all 412
imp 413 89
imp 414 89
imp 407 415
imp 416 89
s 18
+ 418 1
s 246
* 420 127
s 421
= 419 422
imp 423 89
all 424
imp 425 89
* 1 422
+ 427 18
= 225 428
imp 429 89
all 430
imp 431 89
imp 432 89
imp 426 433
imp 434 89
imp 435 89
imp 417 436
imp 437 89
imp 438 89
imp 321 439
imp 440 89
imp 441 89
all 442
imp 443 89
imp 444 89
all 445
imp 446 89
imp 395 447
all 448
imp 449 89
imp 390 450
imp 451 89
imp 452 89
imp 356 453
imp 454 89
imp 455 89
all 456
imp 457 89
imp 458 89
all 459
imp 460 89
imp 461 436
imp 462 89
imp 463 89
imp 321 464
imp 465 89
imp 466 89
all 467
imp 468 89
imp 469 89
all 470
imp 471 89
imp 373 472
all 473
imp 474 89
imp 369 475
imp 476 89
imp 477 89
imp 356 478
imp 479 89
imp 480 89
all 481
imp 482 89
imp 483 89
all 484
imp 485 89
imp 486 191
all 487
all 488
all 489
all 490
+ 112 396
* 492 492
+ 493 112
s 494
* 495 401
s 496
= 7 497
imp 498 89
all 499
imp 500 89
* 1 497
+ 502 5
= 408 503
imp 504 89
all 505
imp 506 89
imp 507 89
imp 501 508
imp 509 89
imp 510 436
imp 511 89
imp 512 89
imp 321 513
imp 514 89
imp 515 89
all 516
imp 517 89
imp 518 89
all 519
imp 520 89
imp 395 521
all 522
imp 523 89
imp 390 524
imp 525 89
imp 526 89
imp 356 527
imp 528 89
imp 529 89
all 530
imp 531 89
imp 532 89
all 533
imp 534 89
imp 535 436
imp 536 89
imp 537 89
imp 321 538
imp 539 89
imp 540 89
all 541
imp 542 89
imp 543 89
all 544
imp 545 89
imp 373 546
all 547
imp 548 89
imp 369 549
imp 550 89
imp 551 89
imp 356 552
imp 553 89
imp 554 89
all 555
imp 556 89
imp 557 89
all 558
imp 559 89
imp 560 191
all 561
all 562
all 563
all 564
s 223
* 566 5
s 567
= 357 568
imp 569 89
all 570
imp 571 89
* 1 568
+ 573 112
= 17 574
imp 575 89
all 576
imp 577 89
imp 578 89
imp 572 579
imp 580 89
= 7 226
imp 582 89
all 583
imp 584 89
s 391
* 586 5
s 587
= 357 588
imp 589 89
all 590
imp 591 89
* 1 588
+ 593 112
= 17 594
imp 595 89
all 596
imp 597 89
imp 598 89
imp 592 599
imp 600 89
v n11
= 7 602
imp 603 89
all 604
imp 605 89
* 495 408
s 607
= 7 608
imp 609 89
all 610
imp 611 89
v n15
* 1 608
+ 614 5
= 613 615
imp 616 89
all 617
imp 618 89
imp 619 89
imp 612 620
imp 621 89
imp 622 436
imp 623 89
imp 624 89
imp 321 625
imp 626 89
imp 627 89
all 628
imp 629 89
imp 630 89
all 631
imp 632 89
imp 606 633
all 634
imp 635 89
imp 601 636
imp 637 89
imp 638 89
imp 356 639
imp 640 89
imp 641 89
all 642
imp 643 89
imp 644 89
all 645
imp 646 89
imp 647 436
imp 648 89
imp 649 89
imp 321 650
imp 651 89
imp 652 89
all 653
imp 654 89
imp 655 89
all 656
imp 657 89
imp 585 658
all 659
imp 660 89
imp 581 661
imp 662 89
imp 663 89
imp 356 664
imp 665 89
imp 666 89
all 667
imp 668 89
imp 669 89
all 670
imp 671 89
v n6
s 673
* 674 5
s 675
= 224 676
imp 677 89
all 678
imp 679 89
* 1 676
+ 681 127
= 17 682
imp 683 89
all 684
imp 685 89
imp 686 89
imp 680 687
imp 688 89
v n7
= 7 690
imp 691 89
all 692
imp 693 89
v n12
s 695
* 696 5
s 697
= 357 698
imp 699 89
all 700
imp 701 89
* 1 698
+ 703 112
= 17 704
imp 705 89
all 706
imp 707 89
imp 708 89
imp 702 709
imp 710 89
= 7 401
imp 712 89
all 713
imp 714 89
v n16
* 495 716
s 717
= 7 718
imp 719 89
all 720
imp 721 89
v n17
* 1 718
+ 724 5
= 723 725
imp 726 89
all 727
imp 728 89
imp 729 89
imp 722 730
imp 731 89
imp 732 436
imp 733 89
imp 734 89
imp 321 735
imp 736 89
imp 737 89
all 738
imp 739 89
imp 740 89
all 741
imp 742 89
imp 715 743
all 744
imp 745 89
imp 711 746
imp 747 89
imp 748 89
imp 356 749
imp 750 89
imp 751 89
all 752
imp 753 89
imp 754 89
all 755
imp 756 89
imp 757 436
imp 758 89
imp 759 89
imp 321 760
imp 761 89
imp 762 89
all 763
imp 764 89
imp 765 89
all 766
imp 767 89
imp 694 768
all 769
imp 770 89
imp 689 771
imp 772 89
imp 773 89
imp 356 774
imp 775 89
imp 776 89
all 777
imp 778 89
imp 779 89
all 780
imp 781 89
s 690
* 783 5
s 784
= 357 785
imp 786 89
all 787
imp 788 89
* 1 785
+ 790 112
= 17 791
imp 792 89
all 793
imp 794 89
imp 795 89
imp 789 796
imp 797 89
= 7 396
imp 799 89
all 800
imp 801 89
+ 112 374
* 803 803
+ 804 112
s 805
* 806 602
s 807
= 7 808
imp 809 89
all 810
imp 811 89
* 1 808
+ 813 5
= 695 814
imp 815 89
all 816
imp 817 89
imp 818 89
imp 812 819
imp 820 89
imp 821 436
imp 822 89
imp 823 89
imp 321 824
imp 825 89
imp 826 89
all 827
imp 828 89
imp 829 89
all 830
imp 831 89
imp 802 832
all 833
imp 834 89
imp 798 835
imp 836 89
imp 837 89
imp 356 838
imp 839 89
imp 840 89
all 841
imp 842 89
imp 843 89
all 844
imp 845 89
= 17 8
imp 847 89
imp 846 848
imp 849 89
imp 850 89
imp 782 851
imp 852 89
imp 853 89
all 854
imp 855 89
imp 856 89
all 857
imp 858 89
imp 672 859
all 860
all 861
all 862
all 863
all 864
+ 112 690
* 866 866
+ 867 112
s 868
* 869 396
s 870
= 7 871
imp 872 89
all 873
imp 874 89
* 1 871
+ 876 5
= 374 877
imp 878 89
all 879
imp 880 89
imp 881 89
imp 875 882
imp 883 89
imp 884 436
imp 885 89
imp 886 89
imp 321 887
imp 888 89
imp 889 89
all 890
imp 891 89
imp 892 89
all 893
imp 894 89
imp 373 895
all 896
imp 897 89
imp 369 898
imp 899 89
imp 900 89
imp 356 901
imp 902 89
imp 903 89
all 904
imp 905 89
imp 906 89
all 907
imp 908 89
imp 909 191
all 910
all 911
all 912
all 913
s 231
= 357 915
imp 916 89
all 917
imp 918 89
* 1 915
+ 920 112
= 17 921
imp 922 89
all 923
imp 924 89
imp 925 89
imp 919 926
imp 927 89
= 7 225
imp 929 89
all 930
imp 931 89
imp 373 521
all 933
imp 934 89
imp 369 935
imp 936 89
imp 937 89
imp 356 938
imp 939 89
imp 940 89
all 941
imp 942 89
imp 943 89
all 944
imp 945 89
imp 946 436
imp 947 89
imp 948 89
imp 321 949
imp 950 89
imp 951 89
all 952
imp 953 89
imp 954 89
all 955
imp 956 89
imp 932 957
all 958
imp 959 89
imp 928 960
imp 961 89
imp 962 89
imp 356 963
imp 964 89
imp 965 89
all 966
imp 967 89
imp 968 89
all 969
imp 970 89
imp 971 191
all 972
all 973
all 974
all 975
* 400 408
s 977
= 7 978
imp 979 89
all 980
imp 981 89
* 1 978
+ 983 5
= 613 984
imp 985 89
all 986
imp 987 89
imp 988 89
imp 982 989
imp 990 89
imp 991 436
imp 992 89
imp 993 89
imp 321 994
imp 995 89
imp 996 89
all 997
imp 998 89
imp 999 89
all 1000
imp 1001 89
imp 606 1002
all 1003
imp 1004 89
imp 601 1005
imp 1006 89
imp 1007 89
imp 356 1008
imp 1009 89
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
all 1014
imp 1015 89
imp 1016 436
imp 1017 89
imp 1018 89
imp 321 1019
imp 1020 89
imp 1021 89
all 1022
imp 1023 89
imp 1024 89
all 1025
imp 1026 89
imp 585 1027
all 1028
imp 1029 89
imp 581 1030
imp 1031 89
imp 1032 89
imp 356 1033
imp 1034 89
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
all 1039
imp 1040 89
* 400 716
s 1042
= 7 1043
imp 1044 89
all 1045
imp 1046 89
* 1 1043
+ 1048 5
= 723 1049
imp 1050 89
all 1051
imp 1052 89
imp 1053 89
imp 1047 1054
imp 1055 89
imp 1056 436
imp 1057 89
imp 1058 89
imp 321 1059
imp 1060 89
imp 1061 89
all 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 715 1067
all 1068
imp 1069 89
imp 711 1070
imp 1071 89
imp 1072 89
imp 356 1073
imp 1074 89
imp 1075 89
all 1076
imp 1077 89
imp 1078 89
all 1079
imp 1080 89
imp 1081 436
imp 1082 89
imp 1083 89
imp 321 1084
imp 1085 89
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
all 1090
imp 1091 89
imp 694 1092
all 1093
imp 1094 89
imp 689 1095
imp 1096 89
imp 1097 89
imp 356 1098
imp 1099 89
imp 1100 89
all 1101
imp 1102 89
imp 1103 89
all 1104
imp 1105 89
+ 374 112
* 1107 1107
+ 1108 374
s 1109
* 1110 602
s 1111
= 7 1112
imp 1113 89
all 1114
imp 1115 89
* 1 1112
+ 1117 5
= 695 1118
imp 1119 89
all 1120
imp 1121 89
imp 1122 89
imp 1116 1123
imp 1124 89
imp 1125 436
imp 1126 89
imp 1127 89
imp 321 1128
imp 1129 89
imp 1130 89
all 1131
imp 1132 89
imp 1133 89
all 1134
imp 1135 89
imp 802 1136
all 1137
imp 1138 89
imp 798 1139
imp 1140 89
imp 1141 89
imp 356 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
imp 1147 89
all 1148
imp 1149 89
imp 1150 848
imp 1151 89
imp 1152 89
imp 1106 1153
imp 1154 89
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
all 1159
imp 1160 89
imp 1041 1161
all 1162
all 1163
all 1164
all 1165
all 1166
= 341 6
imp 1168 89
all 1169
imp 1170 89
all 1171
s 396
* 1173 5
s 1174
= 357 1175
imp 1176 89
all 1177
imp 1178 89
* 1 1175
+ 1180 112
= 17 1181
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
imp 1179 1186
imp 1187 89
= 7 374
imp 1189 89
all 1190
imp 1191 89
* 495 695
s 1193
= 7 1194
imp 1195 89
all 1196
imp 1197 89
* 1 1194
+ 1199 5
= 401 1200
imp 1201 89
all 1202
imp 1203 89
imp 1204 89
imp 1198 1205
imp 1206 89
imp 1207 436
imp 1208 89
imp 1209 89
imp 321 1210
imp 1211 89
imp 1212 89
all 1213
imp 1214 89
imp 1215 89
all 1216
imp 1217 89
imp 1192 1218
all 1219
imp 1220 89
imp 1188 1221
imp 1222 89
imp 1223 89
imp 356 1224
imp 1225 89
imp 1226 89
all 1227
imp 1228 89
imp 1229 89
all 1230
imp 1231 89
imp 1232 436
imp 1233 89
imp 1234 89
imp 321 1235
imp 1236 89
imp 1237 89
all 1238
imp 1239 89
imp 1240 89
all 1241
imp 1242 89
imp 373 1243
all 1244
imp 1245 89
imp 356 1246
imp 1247 89
imp 1248 89
imp 356 1249
imp 1250 89
imp 1251 89
all 1252
imp 1253 89
imp 1254 89
all 1255
imp 1256 89
all 1257
all 1258
all 1259
+ 673 112
* 1261 1261
+ 1262 673
s 1263
* 1264 690
s 1265
= 7 1266
imp 1267 89
all 1268
imp 1269 89
* 1 1266
+ 1271 5
= 396 1272
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
imp 1270 1277
imp 1278 89
imp 1279 436
imp 1280 89
imp 1281 89
imp 321 1282
imp 1283 89
imp 1284 89
all 1285
imp 1286 89
imp 1287 89
all 1288
imp 1289 89
imp 373 1290
all 1291
imp 1292 89
imp 356 1293
imp 1294 89
imp 1295 89
imp 356 1296
imp 1297 89
imp 1298 89
all 1299
imp 1300 89
imp 1301 89
all 1302
imp 1303 89
all 1304
all 1305
all 1306
* 495 374
s 1308
= 7 1309
imp 1310 89
all 1311
imp 1312 89
* 1 1309
+ 1314 5
= 391 1315
imp 1316 89
all 1317
imp 1318 89
imp 1319 89
imp 1313 1320
imp 1321 89
imp 1322 436
imp 1323 89
imp 1324 89
imp 321 1325
imp 1326 89
imp 1327 89
all 1328
imp 1329 89
imp 1330 89
all 1331
imp 1332 89
imp 585 1333
all 1334
imp 1335 89
imp 581 1336
imp 1337 89
imp 1338 89
imp 356 1339
imp 1340 89
imp 1341 89
all 1342
imp 1343 89
imp 1344 89
all 1345
imp 1346 89
+ 112 391
* 1348 1348
+ 1349 112
s 1350
* 1351 602
s 1352
= 7 1353
imp 1354 89
all 1355
imp 1356 89
* 1 1353
+ 1358 5
= 695 1359
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
imp 1357 1364
imp 1365 89
imp 1366 436
imp 1367 89
imp 1368 89
imp 321 1369
imp 1370 89
imp 1371 89
all 1372
imp 1373 89
imp 1374 89
all 1375
imp 1376 89
imp 694 1377
all 1378
imp 1379 89
imp 689 1380
imp 1381 89
imp 1382 89
imp 356 1383
imp 1384 89
imp 1385 89
all 1386
imp 1387 89
imp 1388 89
all 1389
imp 1390 89
+ 127 225
* 1392 1392
+ 1393 127
s 1394
* 1395 673
s 1396
= 7 1397
imp 1398 89
all 1399
imp 1400 89
* 1 1397
+ 1402 5
= 690 1403
imp 1404 89
all 1405
imp 1406 89
imp 1407 89
imp 1401 1408
imp 1409 89
imp 1410 848
imp 1411 89
imp 1412 89
imp 1391 1413
imp 1414 89
imp 1415 89
all 1416
imp 1417 89
imp 1418 89
all 1419
imp 1420 89
imp 1347 1421
all 1422
all 1423
all 1424
all 1425
all 1426
= 341 17
imp 1428 89
all 1429
imp 1430 89
= 341 5
imp 1432 89
all 1433
imp 1434 89
= 341 69
imp 1436 89
all 1437
imp 1438 89
imp 1435 1439
imp 1431 1440
all 1441
all 1442
* 112 1
= 1444 17
imp 1445 89
all 1446
imp 1447 89
= 1444 69
imp 1449 89
all 1450
imp 1451 89
imp 1448 1452
all 1453
all 1454
all 1455
imp 173 108
all 1457
all 1458
= 25 69
imp 1460 89
all 1461
imp 1462 89
imp 1435 1463
all 1464
all 1465
= 8 112
imp 1467 89
all 1468
imp 1469 89
= 59 17
imp 1471 89
all 1472
imp 1473 89
imp 1470 1474
imp 1435 1475
all 1476
imp 121 89
imp 1477 1478
imp 1479 89
imp 1480 89
imp 1435 1481
imp 1482 89
imp 1483 89
all 1484
imp 1485 89
all 1486
all 1487
= 264 17
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
imp 263 1493
imp 1494 89
imp 1495 89
all 1496
imp 1497 89
all 1498
all 1499
imp 301 292
all 1501
all 1502
all 1503
all 1504
imp 292 89
all 1506
imp 1507 89
all 1508
all 1509
all 1510
imp 1435 197
all 1512
* 5 5
* 5 1514
s 1515
= 58 1516
imp 1517 89
all 1518
imp 1519 89
imp 1435 1520
all 1521
* 112 17
* 1523 59
* 148 70
= 1524 1525
all 1526
all 1527
all 1528
all 1529
= 341 127
imp 1531 89
all 1532
imp 1533 89
= 8 127
imp 1535 89
all 1536
imp 1537 89
= 59 225
imp 1539 89
all 1540
imp 1541 89
imp 1538 1542
imp 1435 1543
all 1544
= 25 112
imp 1546 89
all 1547
imp 1548 89
* 168 225
s 1550
* 1551 5
* 246 225
s 1553
* 1554 1
s 1555
= 1552 1556
imp 1557 89
all 1558
imp 1559 89
imp 1560 89
all 1561
imp 1562 89
imp 219 1563
imp 1549 1564
imp 1545 1565
imp 1534 1566
all 1567
all 1568
all 1569
all 1570
s 70
* 5 1572
+ 1573 1
* 17 1574
s 1575
s 69
* 1577 1572
= 1576 1578
all 1579
all 1580
all 1581
= 59 112
imp 1583 89
all 1584
imp 1585 89
imp 204 1586
imp 1435 1587
all 1588
= 7 112
imp 1590 89
all 1591
imp 1592 89
* 6 127
s 1594
* 1595 1
* 308 17
s 1597
= 1596 1598
imp 1599 89
all 1600
imp 1601 89
imp 1593 1602
all 1603
imp 1604 89
all 1605
imp 1606 89
imp 1589 1607
imp 1431 1608
all 1609
all 1610
s 251
+ 1523 5
* 1612 1613
+ 17 1614
* 1 1613
+ 1616 17
* 1617 246
+ 1618 5
= 1615 1619
all 1620
all 1621
all 1622
all 1623
* 308 1
= 1625 5
imp 1626 89
all 1627
imp 1628 89
+ 225 5
= 1630 314
imp 1631 89
all 1632
imp 1633 89
imp 1634 89
imp 312 1635
imp 1636 89
imp 1629 1637
imp 321 1638
all 1639
all 1640
all 1641
all 1642
all 1643
= 341 112
imp 1645 89
all 1646
imp 1647 89
= 59 127
imp 1649 89
all 1650
imp 1651 89
imp 1470 1652
imp 1435 1653
all 1654
= 5 314
imp 1656 89
all 1657
imp 1658 89
imp 1659 89
imp 312 1660
imp 1661 89
= 169 225
imp 1663 89
all 1664
imp 1665 89
* 168 673
s 1667
= 7 1668
imp 1669 89
all 1670
imp 1671 89
* 1 1668
+ 1673 5
= 690 1674
imp 1675 89
all 1676
imp 1677 89
imp 1678 89
imp 1672 1679
imp 1680 89
= 112 1674
imp 1682 89
all 1683
imp 1684 89
imp 1685 89
imp 1672 1686
imp 1687 89
imp 1681 1688
imp 1666 1689
all 1690
all 1691
imp 1692 89
imp 1662 1693
imp 1694 89
imp 1695 89
all 1696
imp 1697 89
imp 1470 1698
imp 1655 1699
imp 1648 1700
all 1701
all 1702
all 1703
all 1704
imp 292 1538
all 1706
all 1707
all 1708
all 1709
= 128 5
imp 1711 89
all 1712
imp 1713 89
* 168 127
s 1715
= 7 1716
imp 1717 89
all 1718
imp 1719 89
* 1 1716
+ 1721 5
= 112 1722
imp 1723 89
all 1724
imp 1725 89
imp 1726 89
imp 1720 1727
imp 1728 89
imp 1681 1729
imp 1666 1730
all 1731
all 1732
imp 1733 89
all 1734
imp 1735 89
imp 1714 1736
imp 1477 1737
imp 1435 1738
all 1739
all 1740
all 1741
all 1742
= 169 673
imp 1744 89
all 1745
imp 1746 89
* 168 690
s 1748
= 7 1749
imp 1750 89
all 1751
imp 1752 89
* 1 1749
+ 1754 5
= 396 1755
imp 1756 89
all 1757
imp 1758 89
imp 1759 89
imp 1753 1760
imp 1761 89
imp 1762 292
imp 1747 1763
all 1764
all 1765
imp 1766 89
imp 928 1767
imp 1768 89
imp 1769 89
all 1770
imp 1771 89
imp 1772 89
all 1773
imp 1774 89
all 1775
all 1776
all 1777
all 1778
* 226 5
s 1780
= 224 1781
imp 1782 89
all 1783
imp 1784 89
* 1 1781
+ 1786 127
= 17 1787
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
imp 1785 1792
imp 1793 89
= 7 673
imp 1795 89
all 1796
imp 1797 89
s 602
* 1799 5
s 1800
= 357 1801
imp 1802 89
all 1803
imp 1804 89
* 1 1801
+ 1806 112
= 17 1807
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
imp 1805 1812
imp 1813 89
= 7 695
imp 1815 89
all 1816
imp 1817 89
* 495 613
s 1819
= 7 1820
imp 1821 89
all 1822
imp 1823 89
* 1 1820
+ 1825 5
= 716 1826
imp 1827 89
all 1828
imp 1829 89
imp 1830 89
imp 1824 1831
imp 1832 89
imp 1833 436
imp 1834 89
imp 1835 89
imp 321 1836
imp 1837 89
imp 1838 89
all 1839
imp 1840 89
imp 1841 89
all 1842
imp 1843 89
imp 1818 1844
all 1845
imp 1846 89
imp 1814 1847
imp 1848 89
imp 1849 89
imp 356 1850
imp 1851 89
imp 1852 89
all 1853
imp 1854 89
imp 1855 89
all 1856
imp 1857 89
imp 1858 436
imp 1859 89
imp 1860 89
imp 321 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
imp 1798 1869
all 1870
imp 1871 89
imp 1794 1872
imp 1873 89
imp 1874 89
imp 356 1875
imp 1876 89
imp 1877 89
all 1878
imp 1879 89
imp 1880 89
all 1881
imp 1882 89
= 357 676
imp 1884 89
all 1885
imp 1886 89
+ 681 112
= 17 1888
imp 1889 89
all 1890
imp 1891 89
imp 1892 89
imp 1887 1893
imp 1894 89
* 495 391
s 1896
= 7 1897
imp 1898 89
all 1899
imp 1900 89
* 1 1897
+ 1902 5
= 602 1903
imp 1904 89
all 1905
imp 1906 89
imp 1907 89
imp 1901 1908
imp 1909 89
imp 1910 436
imp 1911 89
imp 1912 89
imp 321 1913
imp 1914 89
imp 1915 89
all 1916
imp 1917 89
imp 1918 89
all 1919
imp 1920 89
imp 694 1921
all 1922
imp 1923 89
imp 1895 1924
imp 1925 89
imp 1926 89
imp 356 1927
imp 1928 89
imp 1929 89
all 1930
imp 1931 89
imp 1932 89
all 1933
imp 1934 89
+ 127 112
s 1936
+ 1937 1
s 226
* 1939 5
s 1940
= 1938 1941
imp 1942 89
all 1943
imp 1944 89
* 1 1941
+ 1946 1936
= 17 1947
imp 1948 89
all 1949
imp 1950 89
imp 1951 89
imp 1945 1952
imp 1953 89
= 7 674
imp 1955 89
all 1956
imp 1957 89
imp 1958 1869
all 1959
imp 1960 89
imp 1954 1961
imp 1962 89
imp 1963 89
imp 356 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
all 1970
imp 1971 89
imp 1935 1972
imp 1883 1973
all 1974
all 1975
all 1976
all 1977
all 1978
all 1979
* 1110 391
s 1981
= 7 1982
imp 1983 89
all 1984
imp 1985 89
* 1 1982
+ 1987 5
= 602 1988
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
imp 1986 1993
imp 1994 89
imp 1995 436
imp 1996 89
imp 1997 89
imp 321 1998
imp 1999 89
imp 2000 89
all 2001
imp 2002 89
imp 2003 89
all 2004
imp 2005 89
imp 1798 2006
all 2007
imp 2008 89
imp 1794 2009
imp 2010 89
imp 2011 89
imp 356 2012
imp 2013 89
imp 2014 89
all 2015
imp 2016 89
imp 2017 89
all 2018
imp 2019 89
* 1936 1936
+ 2021 127
s 2022
* 2023 225
s 2024
= 7 2025
imp 2026 89
all 2027
imp 2028 89
* 1 2025
+ 2030 5
= 673 2031
imp 2032 89
all 2033
imp 2034 89
imp 2035 89
imp 2029 2036
imp 2037 89
imp 1958 2006
all 2039
imp 2040 89
imp 1954 2041
imp 2042 89
imp 2043 89
imp 356 2044
imp 2045 89
imp 2046 89
all 2047
imp 2048 89
imp 2049 89
all 2050
imp 2051 89
imp 2038 2052
imp 2020 2053
all 2054
all 2055
all 2056
all 2057
all 2058
all 2059
s 586
* 2061 5
s 2062
= 357 2063
imp 2064 89
all 2065
imp 2066 89
* 1 2063
+ 2068 112
= 17 2069
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
imp 2067 2074
imp 2075 89
= 7 1799
imp 2077 89
all 2078
imp 2079 89
imp 2080 633
all 2081
imp 2082 89
imp 2076 2083
imp 2084 89
imp 2085 89
imp 356 2086
imp 2087 89
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
all 2092
imp 2093 89
imp 2094 436
imp 2095 89
imp 2096 89
imp 321 2097
imp 2098 89
imp 2099 89
all 2100
imp 2101 89
imp 2102 89
all 2103
imp 2104 89
imp 932 2105
all 2106
imp 2107 89
imp 928 2108
imp 2109 89
imp 2110 89
imp 356 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
all 2117
imp 2118 89
+ 391 112
* 2120 2120
+ 2121 391
s 2122
* 2123 602
s 2124
= 7 2125
imp 2126 89
all 2127
imp 2128 89
* 1 2125
+ 2130 5
= 695 2131
imp 2132 89
all 2133
imp 2134 89
imp 2135 89
imp 2129 2136
imp 2137 89
imp 2138 436
imp 2139 89
imp 2140 89
imp 321 2141
imp 2142 89
imp 2143 89
all 2144
imp 2145 89
imp 2146 89
all 2147
imp 2148 89
imp 694 2149
all 2150
imp 2151 89
imp 1895 2152
imp 2153 89
imp 2154 89
imp 356 2155
imp 2156 89
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
all 2161
imp 2162 89
imp 2163 848
imp 2164 89
imp 2165 89
imp 782 2166
imp 2167 89
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
all 2172
imp 2173 89
imp 2119 2174
all 2175
all 2176
all 2177
all 2178
all 2179
+ 690 112
* 2181 2181
+ 2182 690
s 2183
* 2184 396
s 2185
= 7 2186
imp 2187 89
all 2188
imp 2189 89
* 1 2186
+ 2191 5
= 374 2192
imp 2193 89
all 2194
imp 2195 89
imp 2196 89
imp 2190 2197
imp 2198 89
imp 2199 436
imp 2200 89
imp 2201 89
imp 321 2202
imp 2203 89
imp 2204 89
all 2205
imp 2206 89
imp 2207 89
all 2208
imp 2209 89
imp 373 2210
all 2211
imp 2212 89
imp 369 2213
imp 2214 89
imp 2215 89
imp 356 2216
imp 2217 89
imp 2218 89
all 2219
imp 2220 89
imp 2221 89
all 2222
imp 2223 89
imp 2224 191
all 2225
all 2226
all 2227
all 2228
* 400 374
s 2230
= 7 2231
imp 2232 89
all 2233
imp 2234 89
* 1 2231
+ 2236 5
= 391 2237
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
imp 2235 2242
imp 2243 89
imp 2244 436
imp 2245 89
imp 2246 89
imp 321 2247
imp 2248 89
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
all 2253
imp 2254 89
imp 585 2255
all 2256
imp 2257 89
imp 581 2258
imp 2259 89
imp 2260 89
imp 356 2261
imp 2262 89
imp 2263 89
all 2264
imp 2265 89
imp 2266 89
all 2267
imp 2268 89
imp 689 2152
imp 2270 89
imp 2271 89
imp 356 2272
imp 2273 89
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
all 2278
imp 2279 89
+ 225 127
* 2281 2281
+ 2282 225
s 2283
* 2284 673
s 2285
= 7 2286
imp 2287 89
all 2288
imp 2289 89
* 1 2286
+ 2291 5
= 690 2292
imp 2293 89
all 2294
imp 2295 89
imp 2296 89
imp 2290 2297
imp 2298 89
imp 2299 848
imp 2300 89
imp 2301 89
imp 2280 2302
imp 2303 89
imp 2304 89
all 2305
imp 2306 89
imp 2307 89
all 2308
imp 2309 89
imp 2269 2310
all 2311
all 2312
all 2313
all 2314
all 2315
= 357 1781
imp 2317 89
all 2318
imp 2319 89
+ 1786 112
= 17 2321
imp 2322 89
all 2323
imp 2324 89
imp 2325 89
imp 2320 2326
imp 2327 89
imp 2328 2009
imp 2329 89
imp 2330 89
imp 356 2331
imp 2332 89
imp 2333 89
all 2334
imp 2335 89
imp 2336 89
all 2337
imp 2338 89
imp 2339 104
imp 2020 2340
all 2341
all 2342
all 2343
all 2344
all 2345
all 2346
* 400 613
s 2348
= 7 2349
imp 2350 89
all 2351
imp 2352 89
* 1 2349
+ 2354 5
= 716 2355
imp 2356 89
all 2357
imp 2358 89
imp 2359 89
imp 2353 2360
imp 2361 89
imp 2362 436
imp 2363 89
imp 2364 89
imp 321 2365
imp 2366 89
imp 2367 89
all 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
imp 1818 2373
all 2374
imp 2375 89
imp 1814 2376
imp 2377 89
imp 2378 89
imp 356 2379
imp 2380 89
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
all 2385
imp 2386 89
imp 2387 436
imp 2388 89
imp 2389 89
imp 321 2390
imp 2391 89
imp 2392 89
all 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
imp 1798 2398
all 2399
imp 2400 89
imp 1794 2401
imp 2402 89
imp 2403 89
imp 356 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
imp 606 1844
all 2413
imp 2414 89
imp 601 2415
imp 2416 89
imp 2417 89
imp 356 2418
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
imp 2423 89
all 2424
imp 2425 89
imp 2426 436
imp 2427 89
imp 2428 89
imp 321 2429
imp 2430 89
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
all 2435
imp 2436 89
imp 694 2437
all 2438
imp 2439 89
imp 1895 2440
imp 2441 89
imp 2442 89
imp 356 2443
imp 2444 89
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
imp 2451 104
imp 2412 2452
all 2453
all 2454
= 224 1941
imp 2456 89
all 2457
imp 2458 89
+ 1946 127
= 17 2460
imp 2461 89
all 2462
imp 2463 89
imp 2464 89
imp 2459 2465
imp 2466 89
imp 1958 2398
all 2468
imp 2469 89
imp 2467 2470
imp 2471 89
imp 2472 89
imp 356 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
all 2479
imp 2480 89
imp 2080 1844
all 2482
imp 2483 89
imp 2076 2484
imp 2485 89
imp 2486 89
imp 356 2487
imp 2488 89
imp 2489 89
all 2490
imp 2491 89
imp 2492 89
all 2493
imp 2494 89
imp 2495 436
imp 2496 89
imp 2497 89
imp 321 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 2503 89
all 2504
imp 2505 89
imp 694 2506
all 2507
imp 2508 89
imp 1895 2509
imp 2510 89
imp 2511 89
imp 356 2512
imp 2513 89
imp 2514 89
all 2515
imp 2516 89
imp 2517 89
all 2518
imp 2519 89
imp 2520 104
imp 2481 2521
all 2522
all 2523
imp 2455 2524
all 2525
= 224 343
imp 2527 89
all 2528
imp 2529 89
+ 348 127
= 17 2531
imp 2532 89
all 2533
imp 2534 89
imp 2535 89
imp 2530 2536
imp 2537 89
imp 373 1027
all 2539
imp 2540 89
imp 2538 2541
imp 2542 89
imp 2543 89
imp 356 2544
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
imp 2549 89
all 2550
imp 2551 89
imp 373 633
all 2553
imp 2554 89
imp 369 2555
imp 2556 89
imp 2557 89
imp 356 2558
imp 2559 89
imp 2560 89
all 2561
imp 2562 89
imp 2563 89
all 2564
imp 2565 89
imp 2566 436
imp 2567 89
imp 2568 89
imp 321 2569
imp 2570 89
imp 2571 89
all 2572
imp 2573 89
imp 2574 89
all 2575
imp 2576 89
imp 1798 2577
all 2578
imp 2579 89
imp 2328 2580
imp 2581 89
imp 2582 89
imp 356 2583
imp 2584 89
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
imp 2591 104
imp 2552 2592
all 2593
all 2594
ind 2455
= 17 1
= 1 5
imp 373 1844
all 2599
imp 2600 89
imp 369 2601
imp 2602 89
imp 2603 89
imp 356 2604
imp 2605 89
imp 2606 89
all 2607
imp 2608 89
imp 2609 89
all 2610
imp 2611 89
imp 2612 436
imp 2613 89
imp 2614 89
imp 321 2615
imp 2616 89
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
imp 694 2623
all 2624
imp 2625 89
imp 1895 2626
imp 2627 89
imp 2628 89
imp 356 2629
imp 2630 89
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
all 2635
imp 2636 89
imp 2637 191
imp 373 743
all 2639
imp 2640 89
imp 369 2641
imp 2642 89
imp 2643 89
imp 356 2644
imp 2645 89
imp 2646 89
all 2647
imp 2648 89
imp 2649 89
all 2650
imp 2651 89
imp 2652 436
imp 2653 89
imp 2654 89
imp 321 2655
imp 2656 89
imp 2657 89
all 2658
imp 2659 89
imp 2660 89
all 2661
imp 2662 89
imp 932 2663
all 2664
imp 2665 89
imp 928 2666
imp 2667 89
imp 2668 89
imp 356 2669
imp 2670 89
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
all 2675
imp 2676 89
imp 2677 191
all 2678
v n18
= 2680 503
imp 2681 89
all 2682
imp 2683 89
imp 2684 89
imp 501 2685
imp 2686 89
imp 2687 436
imp 2688 89
imp 2689 89
imp 321 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
imp 2695 89
all 2696
imp 2697 89
imp 373 2698
all 2699
imp 2700 89
imp 369 2701
imp 2702 89
imp 2703 89
imp 356 2704
imp 2705 89
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
all 2710
imp 2711 89
imp 2712 436
imp 2713 89
imp 2714 89
imp 321 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
imp 2720 89
all 2721
imp 2722 89
imp 932 2723
all 2724
imp 2725 89
imp 928 2726
imp 2727 89
imp 2728 89
imp 356 2729
imp 2730 89
imp 2731 89
all 2732
imp 2733 89
imp 2734 89
all 2735
imp 2736 89
imp 2737 191
all 2738
all 2739
hyp
spec 975 127 2741
spec 2740 112 2742
spec 2679 17 2743
spec 2638 1 2744
mp 2591 2745 2741
refl 1
law 2747
subst 2598 1 0 2746 2748
imp 373 2398
all 2750
imp 2751 89
imp 369 2752
imp 2753 89
imp 2754 89
imp 356 2755
imp 2756 89
imp 2757 89
all 2758
imp 2759 89
imp 2760 89
all 2761
imp 2762 89
imp 2763 191
imp 395 1067
all 2765
imp 2766 89
imp 390 2767
imp 2768 89
imp 2769 89
imp 356 2770
imp 2771 89
imp 2772 89
all 2773
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
imp 2778 436
imp 2779 89
imp 2780 89
imp 321 2781
imp 2782 89
imp 2783 89
all 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
imp 373 2789
all 2790
imp 2791 89
imp 369 2792
imp 2793 89
imp 2794 89
imp 356 2795
imp 2796 89
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
imp 2803 191
all 2804
= 2680 410
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
imp 407 2810
imp 2811 89
imp 2812 436
imp 2813 89
imp 2814 89
imp 321 2815
imp 2816 89
imp 2817 89
all 2818
imp 2819 89
imp 2820 89
all 2821
imp 2822 89
imp 395 2823
all 2824
imp 2825 89
imp 390 2826
imp 2827 89
imp 2828 89
imp 356 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
imp 2834 89
all 2835
imp 2836 89
imp 2837 436
imp 2838 89
imp 2839 89
imp 321 2840
imp 2841 89
imp 2842 89
all 2843
imp 2844 89
imp 2845 89
all 2846
imp 2847 89
imp 373 2848
all 2849
imp 2850 89
imp 369 2851
imp 2852 89
imp 2853 89
imp 356 2854
imp 2855 89
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
imp 2862 191
all 2863
all 2864
spec 490 127 2741
spec 2865 112 2866
spec 2805 17 2867
spec 2764 5 2868
mp 2552 2869 2741
subst 2597 0 1 2749 2870
intro 2871
intro 2872
gen 2873
gen 2874
mp 2595 2596 2875
= 224 785
imp 2877 89
all 2878
imp 2879 89
+ 790 127
= 17 2881
imp 2882 89
all 2883
imp 2884 89
imp 2885 89
imp 2880 2886
imp 2887 89
s 401
* 2889 5
s 2890
= 357 2891
imp 2892 89
all 2893
imp 2894 89
* 1 2891
+ 2896 112
= 17 2897
imp 2898 89
all 2899
imp 2900 89
imp 2901 89
imp 2895 2902
imp 2903 89
= 7 408
imp 2905 89
all 2906
imp 2907 89
* 400 723
s 2909
= 7 2910
imp 2911 89
all 2912
imp 2913 89
* 1 2910
+ 2915 5
= 2680 2916
imp 2917 89
all 2918
imp 2919 89
imp 2920 89
imp 2914 2921
imp 2922 89
imp 2923 436
imp 2924 89
imp 2925 89
imp 321 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
imp 2931 89
all 2932
imp 2933 89
imp 2908 2934
all 2935
imp 2936 89
imp 2904 2937
imp 2938 89
imp 2939 89
imp 356 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
imp 2948 436
imp 2949 89
imp 2950 89
imp 321 2951
imp 2952 89
imp 2953 89
all 2954
imp 2955 89
imp 2956 89
all 2957
imp 2958 89
imp 802 2959
all 2960
imp 2961 89
imp 2888 2962
imp 2963 89
imp 2964 89
imp 356 2965
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
* 2123 695
s 2974
= 7 2975
imp 2976 89
all 2977
imp 2978 89
* 1 2975
+ 2980 5
= 401 2981
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
imp 2979 2986
imp 2987 89
imp 2988 436
imp 2989 89
imp 2990 89
imp 321 2991
imp 2992 89
imp 2993 89
all 2994
imp 2995 89
imp 2996 89
all 2997
imp 2998 89
imp 1192 2999
all 3000
imp 3001 89
imp 1188 3002
imp 3003 89
imp 3004 89
imp 356 3005
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
= 112 8
imp 3014 89
imp 3013 3015
imp 3016 89
imp 3017 89
imp 2973 3018
imp 3019 89
imp 3020 89
all 3021
imp 3022 89
imp 3023 89
all 3024
s 674
* 3026 5
s 3027
= 357 3028
imp 3029 89
all 3030
imp 3031 89
* 1 3028
+ 3033 112
= 17 3034
imp 3035 89
all 3036
imp 3037 89
imp 3038 89
imp 3032 3039
imp 3040 89
= 7 783
imp 3042 89
all 3043
imp 3044 89
imp 3045 1092
all 3046
imp 3047 89
imp 3041 3048
imp 3049 89
imp 3050 89
imp 356 3051
imp 3052 89
imp 3053 89
all 3054
imp 3055 89
imp 3056 89
all 3057
imp 3058 89
= 224 1175
imp 3060 89
all 3061
imp 3062 89
+ 1180 127
= 17 3064
imp 3065 89
all 3066
imp 3067 89
imp 3068 89
imp 3063 3069
imp 3070 89
s 408
* 3072 5
s 3073
= 357 3074
imp 3075 89
all 3076
imp 3077 89
* 1 3074
+ 3079 112
= 17 3080
imp 3081 89
all 3082
imp 3083 89
imp 3084 89
imp 3078 3085
imp 3086 89
= 7 613
imp 3088 89
all 3089
imp 3090 89
* 400 2680
s 3092
= 7 3093
imp 3094 89
all 3095
imp 3096 89
v n19
* 1 3093
+ 3099 5
= 3098 3100
imp 3101 89
all 3102
imp 3103 89
imp 3104 89
imp 3097 3105
imp 3106 89
imp 3107 436
imp 3108 89
imp 3109 89
imp 321 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
imp 3115 89
all 3116
imp 3117 89
imp 3091 3118
all 3119
imp 3120 89
imp 3087 3121
imp 3122 89
imp 3123 89
imp 356 3124
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
all 3130
imp 3131 89
imp 3132 436
imp 3133 89
imp 3134 89
imp 321 3135
imp 3136 89
imp 3137 89
all 3138
imp 3139 89
imp 3140 89
all 3141
imp 3142 89
imp 1192 3143
all 3144
imp 3145 89
imp 3071 3146
imp 3147 89
imp 3148 89
imp 356 3149
imp 3150 89
imp 3151 89
all 3152
imp 3153 89
imp 3154 89
all 3155
imp 3156 89
+ 602 112
* 3158 3158
+ 3159 602
s 3160
* 3161 401
s 3162
= 7 3163
imp 3164 89
all 3165
imp 3166 89
* 1 3163
+ 3168 5
= 408 3169
imp 3170 89
all 3171
imp 3172 89
imp 3173 89
imp 3167 3174
imp 3175 89
imp 3176 436
imp 3177 89
imp 3178 89
imp 321 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
imp 395 3187
all 3188
imp 3189 89
imp 390 3190
imp 3191 89
imp 3192 89
imp 356 3193
imp 3194 89
imp 3195 89
all 3196
imp 3197 89
imp 3198 89
all 3199
imp 3200 89
imp 3201 848
imp 3202 89
imp 3203 89
imp 3157 3204
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
all 3210
imp 3211 89
imp 3059 3212
imp 585 2959
all 3214
imp 3215 89
imp 581 3216
imp 3217 89
imp 3218 89
imp 356 3219
imp 3220 89
imp 3221 89
all 3222
imp 3223 89
imp 3224 89
all 3225
imp 3226 89
s 613
* 3228 5
s 3229
= 357 3230
imp 3231 89
all 3232
imp 3233 89
* 1 3230
+ 3235 112
= 17 3236
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
imp 3234 3241
imp 3242 89
= 7 716
imp 3244 89
all 3245
imp 3246 89
* 400 3098
s 3248
= 7 3249
imp 3250 89
all 3251
imp 3252 89
v n20
* 1 3249
+ 3255 5
= 3254 3256
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
imp 3253 3261
imp 3262 89
imp 3263 436
imp 3264 89
imp 3265 89
imp 321 3266
imp 3267 89
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
all 3272
imp 3273 89
imp 3247 3274
all 3275
imp 3276 89
imp 3243 3277
imp 3278 89
imp 3279 89
imp 356 3280
imp 3281 89
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
all 3286
imp 3287 89
imp 3288 436
imp 3289 89
imp 3290 89
imp 321 3291
imp 3292 89
imp 3293 89
all 3294
imp 3295 89
imp 3296 89
all 3297
imp 3298 89
imp 694 3299
all 3300
imp 3301 89
imp 689 3302
imp 3303 89
imp 3304 89
imp 356 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
* 1110 408
s 3314
= 7 3315
imp 3316 89
all 3317
imp 3318 89
* 1 3315
+ 3320 5
= 613 3321
imp 3322 89
all 3323
imp 3324 89
imp 3325 89
imp 3319 3326
imp 3327 89
imp 3328 436
imp 3329 89
imp 3330 89
imp 321 3331
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
imp 3336 89
all 3337
imp 3338 89
imp 606 3339
all 3340
imp 3341 89
imp 601 3342
imp 3343 89
imp 3344 89
imp 356 3345
imp 3346 89
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
all 3351
imp 3352 89
imp 3353 848
imp 3354 89
imp 3355 89
imp 3313 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
imp 3227 3364
all 3365
imp 606 3118
all 3367
imp 3368 89
imp 601 3369
imp 3370 89
imp 3371 89
imp 356 3372
imp 3373 89
imp 3374 89
all 3375
imp 3376 89
imp 3377 89
all 3378
imp 3379 89
imp 3380 436
imp 3381 89
imp 3382 89
imp 321 3383
imp 3384 89
imp 3385 89
all 3386
imp 3387 89
imp 3388 89
all 3389
imp 3390 89
imp 585 3391
all 3392
imp 3393 89
imp 581 3394
imp 3395 89
imp 3396 89
imp 356 3397
imp 3398 89
imp 3399 89
all 3400
imp 3401 89
imp 3402 89
all 3403
imp 3404 89
* 400 3254
s 3406
= 7 3407
imp 3408 89
all 3409
imp 3410 89
v n21
* 1 3407
+ 3413 5
= 3412 3414
imp 3415 89
all 3416
imp 3417 89
imp 3418 89
imp 3411 3419
imp 3420 89
imp 3421 436
imp 3422 89
imp 3423 89
imp 321 3424
imp 3425 89
imp 3426 89
all 3427
imp 3428 89
imp 3429 89
all 3430
imp 3431 89
imp 715 3432
all 3433
imp 3434 89
imp 711 3435
imp 3436 89
imp 3437 89
imp 356 3438
imp 3439 89
imp 3440 89
all 3441
imp 3442 89
imp 3443 89
all 3444
imp 3445 89
imp 3446 436
imp 3447 89
imp 3448 89
imp 321 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
imp 3454 89
all 3455
imp 3456 89
imp 694 3457
all 3458
imp 3459 89
imp 689 3460
imp 3461 89
imp 3462 89
imp 356 3463
imp 3464 89
imp 3465 89
all 3466
imp 3467 89
imp 3468 89
all 3469
imp 3470 89
* 1110 613
s 3472
= 7 3473
imp 3474 89
all 3475
imp 3476 89
* 1 3473
+ 3478 5
= 716 3479
imp 3480 89
all 3481
imp 3482 89
imp 3483 89
imp 3477 3484
imp 3485 89
imp 3486 436
imp 3487 89
imp 3488 89
imp 321 3489
imp 3490 89
imp 3491 89
all 3492
imp 3493 89
imp 3494 89
all 3495
imp 3496 89
imp 802 3497
all 3498
imp 3499 89
imp 798 3500
imp 3501 89
imp 3502 89
imp 356 3503
imp 3504 89
imp 3505 89
all 3506
imp 3507 89
imp 3508 89
all 3509
imp 3510 89
imp 3511 848
imp 3512 89
imp 3513 89
imp 3471 3514
imp 3515 89
imp 3516 89
all 3517
imp 3518 89
imp 3519 89
all 3520
imp 3521 89
imp 3405 3522
all 3523
all 3524
= 3254 984
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
imp 982 3530
imp 3531 89
imp 3532 436
imp 3533 89
imp 3534 89
imp 321 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
all 3541
imp 3542 89
imp 606 3543
all 3544
imp 3545 89
imp 601 3546
imp 3547 89
imp 3548 89
imp 356 3549
imp 3550 89
imp 3551 89
all 3552
imp 3553 89
imp 3554 89
all 3555
imp 3556 89
imp 3557 436
imp 3558 89
imp 3559 89
imp 321 3560
imp 3561 89
imp 3562 89
all 3563
imp 3564 89
imp 3565 89
all 3566
imp 3567 89
imp 585 3568
all 3569
imp 3570 89
imp 581 3571
imp 3572 89
imp 3573 89
imp 356 3574
imp 3575 89
imp 3576 89
all 3577
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
v n22
= 3583 1049
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
imp 1047 3588
imp 3589 89
imp 3590 436
imp 3591 89
imp 3592 89
imp 321 3593
imp 3594 89
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
all 3599
imp 3600 89
imp 715 3601
all 3602
imp 3603 89
imp 711 3604
imp 3605 89
imp 3606 89
imp 356 3607
imp 3608 89
imp 3609 89
all 3610
imp 3611 89
imp 3612 89
all 3613
imp 3614 89
imp 3615 436
imp 3616 89
imp 3617 89
imp 321 3618
imp 3619 89
imp 3620 89
all 3621
imp 3622 89
imp 3623 89
all 3624
imp 3625 89
imp 694 3626
all 3627
imp 3628 89
imp 689 3629
imp 3630 89
imp 3631 89
imp 356 3632
imp 3633 89
imp 3634 89
all 3635
imp 3636 89
imp 3637 89
all 3638
imp 3639 89
= 723 1118
imp 3641 89
all 3642
imp 3643 89
imp 3644 89
imp 1116 3645
imp 3646 89
imp 3647 436
imp 3648 89
imp 3649 89
imp 321 3650
imp 3651 89
imp 3652 89
all 3653
imp 3654 89
imp 3655 89
all 3656
imp 3657 89
imp 802 3658
all 3659
imp 3660 89
imp 798 3661
imp 3662 89
imp 3663 89
imp 356 3664
imp 3665 89
imp 3666 89
all 3667
imp 3668 89
imp 3669 89
all 3670
imp 3671 89
imp 3672 848
imp 3673 89
imp 3674 89
imp 3640 3675
imp 3676 89
imp 3677 89
all 3678
imp 3679 89
imp 3680 89
all 3681
imp 3682 89
imp 3582 3683
all 3684
all 3685
all 3686
spec 1166 225 2741
spec 3687 127 3688
spec 3525 112 3689
spec 3366 17 3690
spec 3213 5 3691
mp 2481 3692 2741
= 112 17
= 224 588
imp 3695 89
all 3696
imp 3697 89
+ 593 127
= 17 3699
imp 3700 89
all 3701
imp 3702 89
imp 3703 89
imp 3698 3704
imp 3705 89
* 495 3098
s 3707
= 7 3708
imp 3709 89
all 3710
imp 3711 89
* 1 3708
+ 3713 5
= 3254 3714
imp 3715 89
all 3716
imp 3717 89
imp 3718 89
imp 3712 3719
imp 3720 89
imp 3721 436
imp 3722 89
imp 3723 89
imp 321 3724
imp 3725 89
imp 3726 89
all 3727
imp 3728 89
imp 3729 89
all 3730
imp 3731 89
imp 3091 3732
all 3733
imp 3734 89
imp 3087 3735
imp 3736 89
imp 3737 89
imp 356 3738
imp 3739 89
imp 3740 89
all 3741
imp 3742 89
imp 3743 89
all 3744
imp 3745 89
imp 3746 436
imp 3747 89
imp 3748 89
imp 321 3749
imp 3750 89
imp 3751 89
all 3752
imp 3753 89
imp 3754 89
all 3755
imp 3756 89
imp 606 3757
all 3758
imp 3759 89
imp 3706 3760
imp 3761 89
imp 3762 89
imp 356 3763
imp 3764 89
imp 3765 89
all 3766
imp 3767 89
imp 3768 89
all 3769
imp 3770 89
+ 695 112
* 3772 3772
+ 3773 695
s 3774
* 3775 408
s 3776
= 7 3777
imp 3778 89
all 3779
imp 3780 89
* 1 3777
+ 3782 5
= 613 3783
imp 3784 89
all 3785
imp 3786 89
imp 3787 89
imp 3781 3788
imp 3789 89
imp 3790 436
imp 3791 89
imp 3792 89
imp 321 3793
imp 3794 89
imp 3795 89
all 3796
imp 3797 89
imp 3798 89
all 3799
imp 3800 89
imp 606 3801
all 3802
imp 3803 89
imp 601 3804
imp 3805 89
imp 3806 89
imp 356 3807
imp 3808 89
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
all 3813
imp 3814 89
= 127 8
imp 3816 89
imp 3815 3817
imp 3818 89
imp 3819 89
imp 3771 3820
imp 3821 89
imp 3822 89
all 3823
imp 3824 89
imp 3825 89
all 3826
+ 226 1
= 3828 1175
imp 3829 89
all 3830
imp 3831 89
+ 1180 225
= 17 3833
imp 3834 89
all 3835
imp 3836 89
imp 3837 89
imp 3832 3838
imp 3839 89
s 696
* 3841 5
s 3842
= 357 3843
imp 3844 89
all 3845
imp 3846 89
* 1 3843
+ 3848 112
= 17 3849
imp 3850 89
all 3851
imp 3852 89
imp 3853 89
imp 3847 3854
imp 3855 89
= 7 2889
imp 3857 89
all 3858
imp 3859 89
* 495 723
s 3861
= 7 3862
imp 3863 89
all 3864
imp 3865 89
* 1 3862
+ 3867 5
= 2680 3868
imp 3869 89
all 3870
imp 3871 89
imp 3872 89
imp 3866 3873
imp 3874 89
imp 3875 436
imp 3876 89
imp 3877 89
imp 321 3878
imp 3879 89
imp 3880 89
all 3881
imp 3882 89
imp 3883 89
all 3884
imp 3885 89
imp 3860 3886
all 3887
imp 3888 89
imp 3856 3889
imp 3890 89
imp 3891 89
imp 356 3892
imp 3893 89
imp 3894 89
all 3895
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
imp 3900 436
imp 3901 89
imp 3902 89
imp 321 3903
imp 3904 89
imp 3905 89
all 3906
imp 3907 89
imp 3908 89
all 3909
imp 3910 89
imp 1192 3911
all 3912
imp 3913 89
imp 3840 3914
imp 3915 89
imp 3916 89
imp 356 3917
imp 3918 89
imp 3919 89
all 3920
imp 3921 89
imp 3922 89
all 3923
imp 3924 89
s 2889
* 3926 5
s 3927
= 357 3928
imp 3929 89
all 3930
imp 3931 89
* 1 3928
+ 3933 112
= 17 3934
imp 3935 89
all 3936
imp 3937 89
imp 3938 89
imp 3932 3939
imp 3940 89
= 7 3072
imp 3942 89
all 3943
imp 3944 89
* 495 2680
s 3946
= 7 3947
imp 3948 89
all 3949
imp 3950 89
* 1 3947
+ 3952 5
= 3098 3953
imp 3954 89
all 3955
imp 3956 89
imp 3957 89
imp 3951 3958
imp 3959 89
imp 3960 436
imp 3961 89
imp 3962 89
imp 321 3963
imp 3964 89
imp 3965 89
all 3966
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
imp 3945 3971
all 3972
imp 3973 89
imp 3941 3974
imp 3975 89
imp 3976 89
imp 356 3977
imp 3978 89
imp 3979 89
all 3980
imp 3981 89
imp 3982 89
all 3983
imp 3984 89
imp 3985 436
imp 3986 89
imp 3987 89
imp 321 3988
imp 3989 89
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
imp 395 3996
all 3997
imp 3998 89
imp 390 3999
imp 4000 89
imp 4001 89
imp 356 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
imp 4007 89
all 4008
imp 4009 89
= 224 1801
imp 4011 89
all 4012
imp 4013 89
+ 1806 127
= 17 4015
imp 4016 89
all 4017
imp 4018 89
imp 4019 89
imp 4014 4020
imp 4021 89
* 495 3254
s 4023
= 7 4024
imp 4025 89
all 4026
imp 4027 89
* 1 4024
+ 4029 5
= 3412 4030
imp 4031 89
all 4032
imp 4033 89
imp 4034 89
imp 4028 4035
imp 4036 89
imp 4037 436
imp 4038 89
imp 4039 89
imp 321 4040
imp 4041 89
imp 4042 89
all 4043
imp 4044 89
imp 4045 89
all 4046
imp 4047 89
imp 3247 4048
all 4049
imp 4050 89
imp 3243 4051
imp 4052 89
imp 4053 89
imp 356 4054
imp 4055 89
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
imp 4062 436
imp 4063 89
imp 4064 89
imp 321 4065
imp 4066 89
imp 4067 89
all 4068
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
imp 1818 4073
all 4074
imp 4075 89
imp 4022 4076
imp 4077 89
imp 4078 89
imp 356 4079
imp 4080 89
imp 4081 89
all 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
+ 401 112
* 4088 4088
+ 4089 401
s 4090
* 4091 613
s 4092
= 7 4093
imp 4094 89
all 4095
imp 4096 89
* 1 4093
+ 4098 5
= 716 4099
imp 4100 89
all 4101
imp 4102 89
imp 4103 89
imp 4097 4104
imp 4105 89
imp 4106 436
imp 4107 89
imp 4108 89
imp 321 4109
imp 4110 89
imp 4111 89
all 4112
imp 4113 89
imp 4114 89
all 4115
imp 4116 89
imp 1818 4117
all 4118
imp 4119 89
imp 1814 4120
imp 4121 89
imp 4122 89
imp 356 4123
imp 4124 89
imp 4125 89
all 4126
imp 4127 89
imp 4128 89
all 4129
imp 4130 89
imp 4131 848
imp 4132 89
imp 4133 89
imp 4087 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
imp 4010 4142
s 3072
* 4144 5
s 4145
= 357 4146
imp 4147 89
all 4148
imp 4149 89
* 1 4146
+ 4151 112
= 17 4152
imp 4153 89
all 4154
imp 4155 89
imp 4156 89
imp 4150 4157
imp 4158 89
= 7 3228
imp 4160 89
all 4161
imp 4162 89
imp 4163 3732
all 4164
imp 4165 89
imp 4159 4166
imp 4167 89
imp 4168 89
imp 356 4169
imp 4170 89
imp 4171 89
all 4172
imp 4173 89
imp 4174 89
all 4175
imp 4176 89
imp 4177 436
imp 4178 89
imp 4179 89
imp 321 4180
imp 4181 89
imp 4182 89
all 4183
imp 4184 89
imp 4185 89
all 4186
imp 4187 89
imp 932 4188
all 4189
imp 4190 89
imp 928 4191
imp 4192 89
imp 4193 89
imp 356 4194
imp 4195 89
imp 4196 89
all 4197
imp 4198 89
imp 4199 89
all 4200
imp 4201 89
s 716
* 4203 5
s 4204
= 357 4205
imp 4206 89
all 4207
imp 4208 89
* 1 4205
+ 4210 112
= 17 4211
imp 4212 89
all 4213
imp 4214 89
imp 4215 89
imp 4209 4216
imp 4217 89
= 7 723
imp 4219 89
all 4220
imp 4221 89
* 495 3412
s 4223
= 7 4224
imp 4225 89
all 4226
imp 4227 89
* 1 4224
+ 4229 5
= 3583 4230
imp 4231 89
all 4232
imp 4233 89
imp 4234 89
imp 4228 4235
imp 4236 89
imp 4237 436
imp 4238 89
imp 4239 89
imp 321 4240
imp 4241 89
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
imp 4222 4248
all 4249
imp 4250 89
imp 4218 4251
imp 4252 89
imp 4253 89
imp 356 4254
imp 4255 89
imp 4256 89
all 4257
imp 4258 89
imp 4259 89
all 4260
imp 4261 89
imp 4262 436
imp 4263 89
imp 4264 89
imp 321 4265
imp 4266 89
imp 4267 89
all 4268
imp 4269 89
imp 4270 89
all 4271
imp 4272 89
imp 694 4273
all 4274
imp 4275 89
imp 689 4276
imp 4277 89
imp 4278 89
imp 356 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
all 4285
imp 4286 89
+ 408 112
* 4288 4288
+ 4289 408
s 4290
* 4291 716
s 4292
= 7 4293
imp 4294 89
all 4295
imp 4296 89
* 1 4293
+ 4298 5
= 723 4299
imp 4300 89
all 4301
imp 4302 89
imp 4303 89
imp 4297 4304
imp 4305 89
imp 4306 436
imp 4307 89
imp 4308 89
imp 321 4309
imp 4310 89
imp 4311 89
all 4312
imp 4313 89
imp 4314 89
all 4315
imp 4316 89
imp 694 4317
all 4318
imp 4319 89
imp 1895 4320
imp 4321 89
imp 4322 89
imp 356 4323
imp 4324 89
imp 4325 89
all 4326
imp 4327 89
imp 4328 89
all 4329
imp 4330 89
imp 4331 848
imp 4332 89
imp 4333 89
imp 4287 4334
imp 4335 89
imp 4336 89
all 4337
imp 4338 89
imp 4339 89
all 4340
imp 4341 89
imp 4202 4342
all 4343
imp 2080 4048
all 4345
imp 4346 89
imp 2076 4347
imp 4348 89
imp 4349 89
imp 356 4350
imp 4351 89
imp 4352 89
all 4353
imp 4354 89
imp 4355 89
all 4356
imp 4357 89
imp 4358 436
imp 4359 89
imp 4360 89
imp 321 4361
imp 4362 89
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
imp 932 4369
all 4370
imp 4371 89
imp 928 4372
imp 4373 89
imp 4374 89
imp 356 4375
imp 4376 89
imp 4377 89
all 4378
imp 4379 89
imp 4380 89
all 4381
imp 4382 89
* 495 3583
s 4384
= 7 4385
imp 4386 89
all 4387
imp 4388 89
v n23
* 1 4385
+ 4391 5
= 4390 4392
imp 4393 89
all 4394
imp 4395 89
imp 4396 89
imp 4389 4397
imp 4398 89
imp 4399 436
imp 4400 89
imp 4401 89
imp 321 4402
imp 4403 89
imp 4404 89
all 4405
imp 4406 89
imp 4407 89
all 4408
imp 4409 89
imp 715 4410
all 4411
imp 4412 89
imp 711 4413
imp 4414 89
imp 4415 89
imp 356 4416
imp 4417 89
imp 4418 89
all 4419
imp 4420 89
imp 4421 89
all 4422
imp 4423 89
imp 4424 436
imp 4425 89
imp 4426 89
imp 321 4427
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
imp 4432 89
all 4433
imp 4434 89
imp 694 4435
all 4436
imp 4437 89
imp 689 4438
imp 4439 89
imp 4440 89
imp 356 4441
imp 4442 89
imp 4443 89
all 4444
imp 4445 89
imp 4446 89
all 4447
imp 4448 89
* 2123 723
s 4450
= 7 4451
imp 4452 89
all 4453
imp 4454 89
* 1 4451
+ 4456 5
= 2680 4457
imp 4458 89
all 4459
imp 4460 89
imp 4461 89
imp 4455 4462
imp 4463 89
imp 4464 436
imp 4465 89
imp 4466 89
imp 321 4467
imp 4468 89
imp 4469 89
all 4470
imp 4471 89
imp 4472 89
all 4473
imp 4474 89
imp 694 4475
all 4476
imp 4477 89
imp 1895 4478
imp 4479 89
imp 4480 89
imp 356 4481
imp 4482 89
imp 4483 89
all 4484
imp 4485 89
imp 4486 89
all 4487
imp 4488 89
imp 4489 848
imp 4490 89
imp 4491 89
imp 4449 4492
imp 4493 89
imp 4494 89
all 4495
imp 4496 89
imp 4497 89
all 4498
imp 4499 89
imp 4383 4500
all 4501
all 4502
= 3583 615
imp 4504 89
all 4505
imp 4506 89
imp 4507 89
imp 612 4508
imp 4509 89
imp 4510 436
imp 4511 89
imp 4512 89
imp 321 4513
imp 4514 89
imp 4515 89
all 4516
imp 4517 89
imp 4518 89
all 4519
imp 4520 89
imp 2080 4521
all 4522
imp 4523 89
imp 2076 4524
imp 4525 89
imp 4526 89
imp 356 4527
imp 4528 89
imp 4529 89
all 4530
imp 4531 89
imp 4532 89
all 4533
imp 4534 89
imp 4535 436
imp 4536 89
imp 4537 89
imp 321 4538
imp 4539 89
imp 4540 89
all 4541
imp 4542 89
imp 4543 89
all 4544
imp 4545 89
imp 932 4546
all 4547
imp 4548 89
imp 928 4549
imp 4550 89
imp 4551 89
imp 356 4552
imp 4553 89
imp 4554 89
all 4555
imp 4556 89
imp 4557 89
all 4558
imp 4559 89
v n24
= 4561 725
imp 4562 89
all 4563
imp 4564 89
imp 4565 89
imp 722 4566
imp 4567 89
imp 4568 436
imp 4569 89
imp 4570 89
imp 321 4571
imp 4572 89
imp 4573 89
all 4574
imp 4575 89
imp 4576 89
all 4577
imp 4578 89
imp 715 4579
all 4580
imp 4581 89
imp 711 4582
imp 4583 89
imp 4584 89
imp 356 4585
imp 4586 89
imp 4587 89
all 4588
imp 4589 89
imp 4590 89
all 4591
imp 4592 89
imp 4593 436
imp 4594 89
imp 4595 89
imp 321 4596
imp 4597 89
imp 4598 89
all 4599
imp 4600 89
imp 4601 89
all 4602
imp 4603 89
imp 694 4604
all 4605
imp 4606 89
imp 689 4607
imp 4608 89
imp 4609 89
imp 356 4610
imp 4611 89
imp 4612 89
all 4613
imp 4614 89
imp 4615 89
all 4616
imp 4617 89
= 3098 2131
imp 4619 89
all 4620
imp 4621 89
imp 4622 89
imp 2129 4623
imp 4624 89
imp 4625 436
imp 4626 89
imp 4627 89
imp 321 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
imp 4633 89
all 4634
imp 4635 89
imp 694 4636
all 4637
imp 4638 89
imp 1895 4639
imp 4640 89
imp 4641 89
imp 356 4642
imp 4643 89
imp 4644 89
all 4645
imp 4646 89
imp 4647 89
all 4648
imp 4649 89
imp 4650 848
imp 4651 89
imp 4652 89
imp 4618 4653
imp 4654 89
imp 4655 89
all 4656
imp 4657 89
imp 4658 89
all 4659
imp 4660 89
imp 4560 4661
all 4662
all 4663
all 4664
spec 2179 690 2741
spec 4665 673 4666
spec 4503 127 4667
spec 4344 225 4668
spec 4143 17 4669
mp 3925 4670 2741
= 127 112
= 225 127
= 673 1
+ 112 17
= 1936 1
= 1 225
refl 127
law 4678
subst 4677 127 8 2741 4679
+ 1 112
= 4681 18
= 1 127
+ 674 1
= 4684 377
imp 4685 89
all 4686
imp 4687 89
+ 382 673
= 17 4689
imp 4690 89
all 4691
imp 4692 89
imp 4693 89
imp 4688 4694
imp 4695 89
imp 395 3299
all 4697
imp 4698 89
imp 4696 4699
imp 4700 89
imp 4701 89
imp 356 4702
imp 4703 89
imp 4704 89
all 4705
imp 4706 89
imp 4707 89
all 4708
imp 4709 89
+ 783 1
= 4711 588
imp 4712 89
all 4713
imp 4714 89
+ 593 690
= 17 4716
imp 4717 89
all 4718
imp 4719 89
imp 4720 89
imp 4715 4721
imp 4722 89
imp 4222 3432
all 4724
imp 4725 89
imp 4218 4726
imp 4727 89
imp 4728 89
imp 356 4729
imp 4730 89
imp 4731 89
all 4732
imp 4733 89
imp 4734 89
all 4735
imp 4736 89
imp 4737 436
imp 4738 89
imp 4739 89
imp 321 4740
imp 4741 89
imp 4742 89
all 4743
imp 4744 89
imp 4745 89
all 4746
imp 4747 89
imp 606 4748
all 4749
imp 4750 89
imp 4723 4751
imp 4752 89
imp 4753 89
imp 356 4754
imp 4755 89
imp 4756 89
all 4757
imp 4758 89
imp 4759 89
all 4760
imp 4761 89
imp 1814 4076
imp 4763 89
imp 4764 89
imp 356 4765
imp 4766 89
imp 4767 89
all 4768
imp 4769 89
imp 4770 89
all 4771
imp 4772 89
= 127 1
imp 4773 4774
imp 4762 4775
s 723
* 4777 5
s 4778
= 357 4779
imp 4780 89
all 4781
imp 4782 89
* 1 4779
+ 4784 112
= 17 4785
imp 4786 89
all 4787
imp 4788 89
imp 4789 89
imp 4783 4790
imp 4791 89
= 7 2680
imp 4793 89
all 4794
imp 4795 89
* 400 3412
s 4797
= 7 4798
imp 4799 89
all 4800
imp 4801 89
* 1 4798
+ 4803 5
= 3583 4804
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
imp 4802 4809
imp 4810 89
imp 4811 436
imp 4812 89
imp 4813 89
imp 321 4814
imp 4815 89
imp 4816 89
all 4817
imp 4818 89
imp 4819 89
all 4820
imp 4821 89
imp 4796 4822
all 4823
imp 4824 89
imp 4792 4825
imp 4826 89
imp 4827 89
imp 356 4828
imp 4829 89
imp 4830 89
all 4831
imp 4832 89
imp 4833 89
all 4834
imp 4835 89
imp 4836 436
imp 4837 89
imp 4838 89
imp 321 4839
imp 4840 89
imp 4841 89
all 4842
imp 4843 89
imp 4844 89
all 4845
imp 4846 89
imp 1818 4847
all 4848
imp 4849 89
imp 4022 4850
imp 4851 89
imp 4852 89
imp 356 4853
imp 4854 89
imp 4855 89
all 4856
imp 4857 89
imp 4858 89
all 4859
imp 4860 89
imp 715 4273
all 4862
imp 4863 89
imp 711 4864
imp 4865 89
imp 4866 89
imp 356 4867
imp 4868 89
imp 4869 89
all 4870
imp 4871 89
imp 4872 89
all 4873
imp 4874 89
imp 4875 104
imp 4861 4876
all 4877
spec 4878 112 2741
spec 4776 5 4879
mp 4710 4880 2741
mp 3771 4881 2741
refl 112
law 4883
subst 4683 112 5 4882 4884
= 25 18
= 1 112
= 3828 588
imp 4888 89
all 4889
imp 4890 89
+ 593 225
= 17 4892
imp 4893 89
all 4894
imp 4895 89
imp 4896 89
imp 4891 4897
imp 4898 89
imp 4899 3804
imp 4900 89
imp 4901 89
imp 356 4902
imp 4903 89
imp 4904 89
all 4905
imp 4906 89
imp 4907 89
all 4908
imp 4909 89
= 4684 1801
imp 4911 89
all 4912
imp 4913 89
+ 1806 673
= 17 4915
imp 4916 89
all 4917
imp 4918 89
imp 4919 89
imp 4914 4920
imp 4921 89
imp 4922 4120
imp 4923 89
imp 4924 89
imp 356 4925
imp 4926 89
imp 4927 89
all 4928
imp 4929 89
imp 4930 89
all 4931
imp 4932 89
= 112 1
imp 4131 4934
imp 4933 4935
= 224 698
imp 4937 89
all 4938
imp 4939 89
+ 703 127
= 17 4941
imp 4942 89
all 4943
imp 4944 89
imp 4945 89
imp 4940 4946
imp 4947 89
imp 715 4317
all 4949
imp 4950 89
imp 4948 4951
imp 4952 89
imp 4953 89
imp 356 4954
imp 4955 89
imp 4956 89
all 4957
imp 4958 89
imp 4959 89
all 4960
imp 4961 89
imp 711 4951
imp 4963 89
imp 4964 89
imp 356 4965
imp 4966 89
imp 4967 89
all 4968
imp 4969 89
imp 4970 89
all 4971
imp 4972 89
imp 4973 104
imp 4962 4974
all 4975
+ 613 112
* 4977 4977
+ 4978 613
s 4979
* 4980 723
s 4981
= 7 4982
imp 4983 89
all 4984
imp 4985 89
* 1 4982
+ 4987 5
= 2680 4988
imp 4989 89
all 4990
imp 4991 89
imp 4992 89
imp 4986 4993
imp 4994 89
imp 4995 436
imp 4996 89
imp 4997 89
imp 321 4998
imp 4999 89
imp 5000 89
all 5001
imp 5002 89
imp 5003 89
all 5004
imp 5005 89
imp 1798 5006
all 5007
imp 5008 89
imp 1794 5009
imp 5010 89
imp 5011 89
imp 356 5012
imp 5013 89
imp 5014 89
all 5015
imp 5016 89
imp 5017 89
all 5018
imp 5019 89
imp 2328 5009
imp 5021 89
imp 5022 89
imp 356 5023
imp 5024 89
imp 5025 89
all 5026
imp 5027 89
imp 5028 89
all 5029
imp 5030 89
imp 5031 104
imp 5020 5032
all 5033
all 5034
* 1110 2680
s 5036
= 7 5037
imp 5038 89
all 5039
imp 5040 89
* 1 5037
+ 5042 5
= 3098 5043
imp 5044 89
all 5045
imp 5046 89
imp 5047 89
imp 5041 5048
imp 5049 89
imp 5050 436
imp 5051 89
imp 5052 89
imp 321 5053
imp 5054 89
imp 5055 89
all 5056
imp 5057 89
imp 5058 89
all 5059
imp 5060 89
imp 1798 5061
all 5062
imp 5063 89
imp 1794 5064
imp 5065 89
imp 5066 89
imp 356 5067
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
all 5073
imp 5074 89
imp 2328 5064
imp 5076 89
imp 5077 89
imp 356 5078
imp 5079 89
imp 5080 89
all 5081
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
imp 5086 104
imp 5075 5087
all 5088
all 5089
all 5090
= 3254 1988
imp 5092 89
all 5093
imp 5094 89
imp 5095 89
imp 1986 5096
imp 5097 89
imp 5098 436
imp 5099 89
imp 5100 89
imp 321 5101
imp 5102 89
imp 5103 89
all 5104
imp 5105 89
imp 5106 89
all 5107
imp 5108 89
imp 1798 5109
all 5110
imp 5111 89
imp 1794 5112
imp 5113 89
imp 5114 89
imp 356 5115
imp 5116 89
imp 5117 89
all 5118
imp 5119 89
imp 5120 89
all 5121
imp 5122 89
imp 2328 5112
imp 5124 89
imp 5125 89
imp 356 5126
imp 5127 89
imp 5128 89
all 5129
imp 5130 89
imp 5131 89
all 5132
imp 5133 89
imp 5134 104
imp 5123 5135
all 5136
all 5137
all 5138
all 5139
spec 2346 374 2741
spec 5140 396 5141
spec 5091 673 5142
spec 5035 690 5143
spec 4976 17 5144
spec 4936 1 5145
mp 4910 5146 2741
mp 3815 5147 2741
refl 17
law 5149
subst 4887 17 1 5148 5150
refl 8
law 5152
subst 4886 1 17 5151 5153
subst 4682 5 112 4885 5154
subst 4676 8 127 4680 5155
subst 4674 4675 127 5156 2741
intro 5157
mp 3816 2741 2741
intro 5159
intro 5160
mp 3818 2741 5161
intro 5162
dne 5163
mp 3816 5158 5164
intro 5165
mp 3815 2741 2741
intro 5167
intro 5168
mp 3818 2741 5169
intro 5170
dne 5171
mp 3815 5166 5172
intro 5173
mp 3819 2741 2741
intro 5175
intro 5176
mp 3821 2741 5177
intro 5178
dne 5179
mp 3819 5174 5180
intro 5181
mp 3771 2741 2741
intro 5183
intro 5184
mp 3821 2741 5185
intro 5186
dne 5187
mp 3771 5182 5188
intro 5189
mp 3822 5190 2741
mp 4673 2741 5191
intro 5192
gen 5193
mp 3824 2741 5194
intro 5195
dne 5196
mp 4672 2741 5197
intro 5198
gen 5199
mp 3827 4671 5200
intro 5201
dne 5202
intro 5203
mp 3014 2741 2741
intro 5205
intro 5206
mp 3016 2741 5207
intro 5208
dne 5209
mp 3014 5204 5210
intro 5211
mp 3013 2741 2741
intro 5213
intro 5214
mp 3016 2741 5215
intro 5216
dne 5217
mp 3013 5212 5218
intro 5219
mp 3017 2741 2741
intro 5221
intro 5222
mp 3019 2741 5223
intro 5224
dne 5225
mp 3017 5220 5226
intro 5227
mp 2973 2741 2741
intro 5229
intro 5230
mp 3019 2741 5231
intro 5232
dne 5233
mp 2973 5228 5234
intro 5235
mp 3020 5236 2741
mp 3694 2741 5237
intro 5238
gen 5239
mp 3022 2741 5240
intro 5241
dne 5242
mp 37 2741 5243
intro 5244
gen 5245
mp 3025 3693 5246
intro 5247
dne 5248
intro 5249
intro 5250
gen 5251
gen 5252
intro 5253
gen 5254
mp 2526 2876 5255
gen 5256
gen 5257
gen 5258
intro 5259
imp 2467 2041
imp 5261 89
imp 5262 89
imp 356 5263
imp 5264 89
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
all 5269
imp 5270 89
= 357 1941
imp 5272 89
all 5273
imp 5274 89
+ 1946 112
= 17 5276
imp 5277 89
all 5278
imp 5279 89
imp 5280 89
imp 5275 5281
imp 5282 89
imp 5283 2041
imp 5284 89
imp 5285 89
imp 356 5286
imp 5287 89
imp 5288 89
all 5289
imp 5290 89
imp 5291 89
all 5292
imp 5293 89
imp 5294 104
imp 5271 5295
all 5296
all 5297
imp 2343 5298
all 5299
imp 373 2255
all 5301
imp 5302 89
imp 2538 5303
imp 5304 89
imp 5305 89
imp 356 5306
imp 5307 89
imp 5308 89
all 5309
imp 5310 89
imp 5311 89
all 5312
imp 5313 89
imp 369 5303
imp 5315 89
imp 5316 89
imp 356 5317
imp 5318 89
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
all 5323
imp 5324 89
imp 5325 104
imp 5314 5326
all 5327
all 5328
ind 2343
imp 373 2006
all 5331
imp 5332 89
imp 369 5333
imp 5334 89
imp 5335 89
imp 356 5336
imp 5337 89
imp 5338 89
all 5339
imp 5340 89
imp 5341 89
all 5342
imp 5343 89
imp 5344 191
* 2184 602
s 5346
= 7 5347
imp 5348 89
all 5349
imp 5350 89
* 1 5347
+ 5352 5
= 695 5353
imp 5354 89
all 5355
imp 5356 89
imp 5357 89
imp 5351 5358
imp 5359 89
imp 5360 436
imp 5361 89
imp 5362 89
imp 321 5363
imp 5364 89
imp 5365 89
all 5366
imp 5367 89
imp 5368 89
all 5369
imp 5370 89
imp 373 5371
all 5372
imp 5373 89
imp 369 5374
imp 5375 89
imp 5376 89
imp 356 5377
imp 5378 89
imp 5379 89
all 5380
imp 5381 89
imp 5382 89
all 5383
imp 5384 89
imp 5385 191
all 5386
= 401 2192
imp 5388 89
all 5389
imp 5390 89
imp 5391 89
imp 2190 5392
imp 5393 89
imp 5394 436
imp 5395 89
imp 5396 89
imp 321 5397
imp 5398 89
imp 5399 89
all 5400
imp 5401 89
imp 5402 89
all 5403
imp 5404 89
imp 373 5405
all 5406
imp 5407 89
imp 369 5408
imp 5409 89
imp 5410 89
imp 356 5411
imp 5412 89
imp 5413 89
all 5414
imp 5415 89
imp 5416 89
all 5417
imp 5418 89
imp 5419 191
all 5420
all 5421
spec 2228 127 2741
spec 5422 112 5423
spec 5387 17 5424
spec 5345 1 5425
mp 5325 5426 2741
subst 2598 1 0 5427 2748
spec 5345 5 5425
mp 5314 5429 2741
subst 2597 0 1 5428 5430
intro 5431
intro 5432
gen 5433
gen 5434
mp 5329 5330 5435
* 3161 695
s 5437
= 7 5438
imp 5439 89
all 5440
imp 5441 89
* 1 5438
+ 5443 5
= 401 5444
imp 5445 89
all 5446
imp 5447 89
imp 5448 89
imp 5442 5449
imp 5450 89
imp 5451 436
imp 5452 89
imp 5453 89
imp 321 5454
imp 5455 89
imp 5456 89
all 5457
imp 5458 89
imp 5459 89
all 5460
imp 5461 89
imp 802 5462
all 5463
imp 5464 89
imp 2888 5465
imp 5466 89
imp 5467 89
imp 356 5468
imp 5469 89
imp 5470 89
all 5471
imp 5472 89
imp 5473 89
all 5474
imp 5475 89
+ 673 225
* 5477 5477
+ 5478 673
s 5479
* 5480 690
s 5481
= 7 5482
imp 5483 89
all 5484
imp 5485 89
* 1 5482
+ 5487 5
= 396 5488
imp 5489 89
all 5490
imp 5491 89
imp 5492 89
imp 5486 5493
imp 5494 89
imp 5495 3015
imp 5496 89
imp 5497 89
imp 5476 5498
imp 5499 89
imp 5500 89
all 5501
imp 5502 89
imp 5503 89
all 5504
imp 3045 2149
all 5506
imp 5507 89
imp 3041 5508
imp 5509 89
imp 5510 89
imp 356 5511
imp 5512 89
imp 5513 89
all 5514
imp 5515 89
imp 5516 89
all 5517
imp 5518 89
* 3775 401
s 5520
= 7 5521
imp 5522 89
all 5523
imp 5524 89
* 1 5521
+ 5526 5
= 408 5527
imp 5528 89
all 5529
imp 5530 89
imp 5531 89
imp 5525 5532
imp 5533 89
imp 5534 436
imp 5535 89
imp 5536 89
imp 321 5537
imp 5538 89
imp 5539 89
all 5540
imp 5541 89
imp 5542 89
all 5543
imp 5544 89
imp 1192 5545
all 5546
imp 5547 89
imp 3071 5548
imp 5549 89
imp 5550 89
imp 356 5551
imp 5552 89
imp 5553 89
all 5554
imp 5555 89
imp 5556 89
all 5557
imp 5558 89
+ 690 673
* 5560 5560
+ 5561 690
s 5562
* 5563 396
s 5564
= 7 5565
imp 5566 89
all 5567
imp 5568 89
* 1 5565
+ 5570 5
= 374 5571
imp 5572 89
all 5573
imp 5574 89
imp 5575 89
imp 5569 5576
imp 5577 89
imp 5578 848
imp 5579 89
imp 5580 89
imp 5559 5581
imp 5582 89
imp 5583 89
all 5584
imp 5585 89
imp 5586 89
all 5587
imp 5588 89
imp 5519 5589
imp 585 5462
all 5591
imp 5592 89
imp 581 5593
imp 5594 89
imp 5595 89
imp 356 5596
imp 5597 89
imp 5598 89
all 5599
imp 5600 89
imp 5601 89
all 5602
imp 5603 89
* 4091 408
s 5605
= 7 5606
imp 5607 89
all 5608
imp 5609 89
* 1 5606
+ 5611 5
= 613 5612
imp 5613 89
all 5614
imp 5615 89
imp 5616 89
imp 5610 5617
imp 5618 89
imp 5619 436
imp 5620 89
imp 5621 89
imp 321 5622
imp 5623 89
imp 5624 89
all 5625
imp 5626 89
imp 5627 89
all 5628
imp 5629 89
imp 694 5630
all 5631
imp 5632 89
imp 689 5633
imp 5634 89
imp 5635 89
imp 356 5636
imp 5637 89
imp 5638 89
all 5639
imp 5640 89
imp 5641 89
all 5642
imp 5643 89
+ 396 127
* 5645 5645
+ 5646 396
s 5647
* 5648 374
s 5649
= 7 5650
imp 5651 89
all 5652
imp 5653 89
* 1 5650
+ 5655 5
= 391 5656
imp 5657 89
all 5658
imp 5659 89
imp 5660 89
imp 5654 5661
imp 5662 89
imp 5663 848
imp 5664 89
imp 5665 89
imp 5644 5666
imp 5667 89
imp 5668 89
all 5669
imp 5670 89
imp 5671 89
all 5672
imp 5673 89
imp 5604 5674
all 5675
imp 585 447
all 5677
imp 5678 89
imp 581 5679
imp 5680 89
imp 5681 89
imp 356 5682
imp 5683 89
imp 5684 89
all 5685
imp 5686 89
imp 5687 89
all 5688
imp 5689 89
* 2123 613
s 5691
= 7 5692
imp 5693 89
all 5694
imp 5695 89
* 1 5692
+ 5697 5
= 716 5698
imp 5699 89
all 5700
imp 5701 89
imp 5702 89
imp 5696 5703
imp 5704 89
imp 5705 436
imp 5706 89
imp 5707 89
imp 321 5708
imp 5709 89
imp 5710 89
all 5711
imp 5712 89
imp 5713 89
all 5714
imp 5715 89
imp 694 5716
all 5717
imp 5718 89
imp 689 5719
imp 5720 89
imp 5721 89
imp 356 5722
imp 5723 89
imp 5724 89
all 5725
imp 5726 89
imp 5727 89
all 5728
imp 5729 89
* 2284 391
s 5731
= 7 5732
imp 5733 89
all 5734
imp 5735 89
* 1 5732
+ 5737 5
= 602 5738
imp 5739 89
all 5740
imp 5741 89
imp 5742 89
imp 5736 5743
imp 5744 89
imp 5745 848
imp 5746 89
imp 5747 89
imp 5730 5748
imp 5749 89
imp 5750 89
all 5751
imp 5752 89
imp 5753 89
all 5754
imp 5755 89
imp 5690 5756
all 5757
all 5758
= 613 2237
imp 5760 89
all 5761
imp 5762 89
imp 5763 89
imp 2235 5764
imp 5765 89
imp 5766 436
imp 5767 89
imp 5768 89
imp 321 5769
imp 5770 89
imp 5771 89
all 5772
imp 5773 89
imp 5774 89
all 5775
imp 5776 89
imp 585 5777
all 5778
imp 5779 89
imp 581 5780
imp 5781 89
imp 5782 89
imp 356 5783
imp 5784 89
imp 5785 89
all 5786
imp 5787 89
imp 5788 89
all 5789
imp 5790 89
= 723 2131
imp 5792 89
all 5793
imp 5794 89
imp 5795 89
imp 2129 5796
imp 5797 89
imp 5798 436
imp 5799 89
imp 5800 89
imp 321 5801
imp 5802 89
imp 5803 89
all 5804
imp 5805 89
imp 5806 89
all 5807
imp 5808 89
imp 694 5809
all 5810
imp 5811 89
imp 689 5812
imp 5813 89
imp 5814 89
imp 356 5815
imp 5816 89
imp 5817 89
all 5818
imp 5819 89
imp 5820 89
all 5821
imp 5822 89
= 695 2292
imp 5824 89
all 5825
imp 5826 89
imp 5827 89
imp 2290 5828
imp 5829 89
imp 5830 848
imp 5831 89
imp 5832 89
imp 5823 5833
imp 5834 89
imp 5835 89
all 5836
imp 5837 89
imp 5838 89
all 5839
imp 5840 89
imp 5791 5841
all 5842
all 5843
all 5844
spec 2315 225 2741
spec 5845 127 5846
spec 5759 112 5847
spec 5676 17 5848
spec 5590 5 5849
mp 5271 5850 2741
= 224 377
imp 5852 89
all 5853
imp 5854 89
+ 382 127
= 17 5856
imp 5857 89
all 5858
imp 5859 89
imp 5860 89
imp 5855 5861
imp 5862 89
imp 395 5630
all 5864
imp 5865 89
imp 5863 5866
imp 5867 89
imp 5868 89
imp 356 5869
imp 5870 89
imp 5871 89
all 5872
imp 5873 89
imp 5874 89
all 5875
imp 5876 89
+ 396 690
* 5878 5878
+ 5879 396
s 5880
* 5881 374
s 5882
= 7 5883
imp 5884 89
all 5885
imp 5886 89
* 1 5883
+ 5888 5
= 391 5889
imp 5890 89
all 5891
imp 5892 89
imp 5893 89
imp 5887 5894
imp 5895 89
imp 5896 3817
imp 5897 89
imp 5898 89
imp 5877 5899
imp 5900 89
imp 5901 89
all 5902
imp 5903 89
imp 5904 89
all 5905
s 783
* 5907 5
s 5908
= 3828 5909
imp 5910 89
all 5911
imp 5912 89
* 1 5909
+ 5914 225
= 17 5915
imp 5916 89
all 5917
imp 5918 89
imp 5919 89
imp 5913 5920
imp 5921 89
= 7 1173
imp 5923 89
all 5924
imp 5925 89
imp 5926 5462
all 5927
imp 5928 89
imp 5922 5929
imp 5930 89
imp 5931 89
imp 356 5932
imp 5933 89
imp 5934 89
all 5935
imp 5936 89
imp 5937 89
all 5938
imp 5939 89
s 1173
* 5941 5
s 5942
= 357 5943
imp 5944 89
all 5945
imp 5946 89
* 1 5943
+ 5948 112
= 17 5949
imp 5950 89
all 5951
imp 5952 89
imp 5953 89
imp 5947 5954
imp 5955 89
= 7 375
imp 5957 89
all 5958
imp 5959 89
imp 5960 5545
all 5961
imp 5962 89
imp 5956 5963
imp 5964 89
imp 5965 89
imp 356 5966
imp 5967 89
imp 5968 89
all 5969
imp 5970 89
imp 5971 89
all 5972
imp 5973 89
* 4291 613
s 5975
= 7 5976
imp 5977 89
all 5978
imp 5979 89
* 1 5976
+ 5981 5
= 716 5982
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
imp 5980 5987
imp 5988 89
imp 5989 436
imp 5990 89
imp 5991 89
imp 321 5992
imp 5993 89
imp 5994 89
all 5995
imp 5996 89
imp 5997 89
all 5998
imp 5999 89
imp 606 6000
all 6001
imp 6002 89
imp 3706 6003
imp 6004 89
imp 6005 89
imp 356 6006
imp 6007 89
imp 6008 89
all 6009
imp 6010 89
imp 6011 89
all 6012
imp 6013 89
+ 374 396
* 6015 6015
+ 6016 374
s 6017
* 6018 391
s 6019
= 7 6020
imp 6021 89
all 6022
imp 6023 89
* 1 6020
+ 6025 5
= 602 6026
imp 6027 89
all 6028
imp 6029 89
imp 6030 89
imp 6024 6031
imp 6032 89
imp 6033 848
imp 6034 89
imp 6035 89
imp 6014 6036
imp 6037 89
imp 6038 89
all 6039
imp 6040 89
imp 6041 89
all 6042
imp 6043 89
imp 5974 6044
imp 585 5630
all 6046
imp 6047 89
imp 581 6048
imp 6049 89
imp 6050 89
imp 356 6051
imp 6052 89
imp 6053 89
all 6054
imp 6055 89
imp 6056 89
all 6057
imp 6058 89
* 4980 716
s 6060
= 7 6061
imp 6062 89
all 6063
imp 6064 89
* 1 6061
+ 6066 5
= 723 6067
imp 6068 89
all 6069
imp 6070 89
imp 6071 89
imp 6065 6072
imp 6073 89
imp 6074 436
imp 6075 89
imp 6076 89
imp 321 6077
imp 6078 89
imp 6079 89
all 6080
imp 6081 89
imp 6082 89
all 6083
imp 6084 89
imp 694 6085
all 6086
imp 6087 89
imp 689 6088
imp 6089 89
imp 6090 89
imp 356 6091
imp 6092 89
imp 6093 89
all 6094
imp 6095 89
imp 6096 89
all 6097
imp 6098 89
+ 391 127
* 6100 6100
+ 6101 391
s 6102
* 6103 602
s 6104
= 7 6105
imp 6106 89
all 6107
imp 6108 89
* 1 6105
+ 6110 5
= 695 6111
imp 6112 89
all 6113
imp 6114 89
imp 6115 89
imp 6109 6116
imp 6117 89
imp 6118 848
imp 6119 89
imp 6120 89
imp 6099 6121
imp 6122 89
imp 6123 89
all 6124
imp 6125 89
imp 6126 89
all 6127
imp 6128 89
imp 6059 6129
all 6130
imp 585 2373
all 6132
imp 6133 89
imp 581 6134
imp 6135 89
imp 6136 89
imp 356 6137
imp 6138 89
imp 6139 89
all 6140
imp 6141 89
imp 6142 89
all 6143
imp 6144 89
imp 689 4478
imp 6146 89
imp 6147 89
imp 356 6148
imp 6149 89
imp 6150 89
all 6151
imp 6152 89
imp 6153 89
all 6154
imp 6155 89
* 2284 695
s 6157
= 7 6158
imp 6159 89
all 6160
imp 6161 89
* 1 6158
+ 6163 5
= 401 6164
imp 6165 89
all 6166
imp 6167 89
imp 6168 89
imp 6162 6169
imp 6170 89
imp 6171 848
imp 6172 89
imp 6173 89
imp 6156 6174
imp 6175 89
imp 6176 89
all 6177
imp 6178 89
imp 6179 89
all 6180
imp 6181 89
imp 6145 6182
all 6183
all 6184
= 723 2237
imp 6186 89
all 6187
imp 6188 89
imp 6189 89
imp 2235 6190
imp 6191 89
imp 6192 436
imp 6193 89
imp 6194 89
imp 321 6195
imp 6196 89
imp 6197 89
all 6198
imp 6199 89
imp 6200 89
all 6201
imp 6202 89
imp 585 6203
all 6204
imp 6205 89
imp 581 6206
imp 6207 89
imp 6208 89
imp 356 6209
imp 6210 89
imp 6211 89
all 6212
imp 6213 89
imp 6214 89
all 6215
imp 6216 89
imp 689 4639
imp 6218 89
imp 6219 89
imp 356 6220
imp 6221 89
imp 6222 89
all 6223
imp 6224 89
imp 6225 89
all 6226
imp 6227 89
= 408 2292
imp 6229 89
all 6230
imp 6231 89
imp 6232 89
imp 2290 6233
imp 6234 89
imp 6235 848
imp 6236 89
imp 6237 89
imp 6228 6238
imp 6239 89
imp 6240 89
all 6241
imp 6242 89
imp 6243 89
all 6244
imp 6245 89
imp 6217 6246
all 6247
all 6248
all 6249
spec 2315 690 2741
spec 6250 673 6251
spec 6185 225 6252
spec 6131 127 6253
spec 6045 17 6254
mp 5940 6255 2741
imp 4696 5866
imp 6257 89
imp 6258 89
imp 356 6259
imp 6260 89
imp 6261 89
all 6262
imp 6263 89
imp 6264 89
all 6265
imp 6266 89
imp 4723 6003
imp 6268 89
imp 6269 89
imp 356 6270
imp 6271 89
imp 6272 89
all 6273
imp 6274 89
imp 6275 89
all 6276
imp 6277 89
imp 601 6003
imp 6279 89
imp 6280 89
imp 356 6281
imp 6282 89
imp 6283 89
all 6284
imp 6285 89
imp 6286 89
all 6287
imp 6288 89
imp 6289 4774
imp 6278 6290
imp 1818 6085
all 6292
imp 6293 89
imp 4022 6294
imp 6295 89
imp 6296 89
imp 356 6297
imp 6298 89
imp 6299 89
all 6300
imp 6301 89
imp 6302 89
all 6303
imp 6304 89
imp 1814 6294
imp 6306 89
imp 6307 89
imp 356 6308
imp 6309 89
imp 6310 89
all 6311
imp 6312 89
imp 6313 89
all 6314
imp 6315 89
imp 6316 104
imp 6305 6317
all 6318
spec 6319 112 2741
spec 6291 5 6320
mp 6267 6321 2741
mp 5877 6322 2741
subst 4683 112 5 6323 4884
= 357 5883
imp 6325 89
all 6326
imp 6327 89
+ 5888 112
= 391 6329
imp 6330 89
all 6331
imp 6332 89
imp 6333 89
imp 6328 6334
imp 6335 89
= 224 6020
imp 6337 89
all 6338
imp 6339 89
+ 6025 127
= 602 6341
imp 6342 89
all 6343
imp 6344 89
imp 6345 89
imp 6340 6346
imp 6347 89
imp 6033 4934
imp 6348 6349
+ 391 374
* 6351 6351
+ 6352 391
s 6353
* 6354 602
s 6355
= 169 6356
imp 6357 89
all 6358
imp 6359 89
* 1 6356
+ 6361 17
= 695 6362
imp 6363 89
all 6364
imp 6365 89
imp 6366 89
imp 6360 6367
imp 6368 89
= 7 6356
imp 6370 89
all 6371
imp 6372 89
+ 6361 5
= 695 6374
imp 6375 89
all 6376
imp 6377 89
imp 6378 89
imp 6373 6379
imp 6380 89
imp 6381 104
imp 6369 6382
all 6383
* 246 695
s 6385
= 169 6386
imp 6387 89
all 6388
imp 6389 89
* 1 6386
+ 6391 17
= 401 6392
imp 6393 89
all 6394
imp 6395 89
imp 6396 89
imp 6390 6397
imp 6398 89
= 7 6386
imp 6400 89
all 6401
imp 6402 89
+ 6391 5
= 401 6404
imp 6405 89
all 6406
imp 6407 89
imp 6408 89
imp 6403 6409
imp 6410 89
imp 6411 104
imp 6399 6412
all 6413
all 6414
= 408 314
imp 6416 89
all 6417
imp 6418 89
imp 6419 89
imp 312 6420
imp 6421 89
= 408 326
imp 6423 89
all 6424
imp 6425 89
imp 6426 89
imp 325 6427
imp 6428 89
imp 6429 104
imp 6422 6430
all 6431
all 6432
all 6433
spec 339 374 2741
spec 6434 396 6435
spec 6415 5562 6436
spec 6384 17 6437
spec 6350 1 6438
mp 6336 6439 2741
mp 5896 6440 2741
subst 4887 17 1 6441 5150
subst 4886 1 17 6442 5153
subst 4682 5 112 6324 6443
subst 4676 8 127 4680 6444
subst 4674 4675 127 6445 2741
intro 6446
mp 5897 2741 5161
intro 6448
dne 6449
mp 3816 6447 6450
intro 6451
mp 5896 2741 2741
intro 6453
intro 6454
mp 5897 2741 6455
intro 6456
dne 6457
mp 5896 6452 6458
intro 6459
mp 5898 2741 2741
intro 6461
intro 6462
mp 5900 2741 6463
intro 6464
dne 6465
mp 5898 6460 6466
intro 6467
mp 5877 2741 2741
intro 6469
intro 6470
mp 5900 2741 6471
intro 6472
dne 6473
mp 5877 6468 6474
intro 6475
mp 5901 6476 2741
mp 4673 2741 6477
intro 6478
gen 6479
mp 5903 2741 6480
intro 6481
dne 6482
mp 4672 2741 6483
intro 6484
gen 6485
mp 5906 6256 6486
intro 6487
dne 6488
intro 6489
mp 5496 2741 5207
intro 6491
dne 6492
mp 3014 6490 6493
intro 6494
mp 5495 2741 2741
intro 6496
intro 6497
mp 5496 2741 6498
intro 6499
dne 6500
mp 5495 6495 6501
intro 6502
mp 5497 2741 2741
intro 6504
intro 6505
mp 5499 2741 6506
intro 6507
dne 6508
mp 5497 6503 6509
intro 6510
mp 5476 2741 2741
intro 6512
intro 6513
mp 5499 2741 6514
intro 6515
dne 6516
mp 5476 6511 6517
intro 6518
mp 5500 6519 2741
mp 3694 2741 6520
intro 6521
gen 6522
mp 5502 2741 6523
intro 6524
dne 6525
mp 37 2741 6526
intro 6527
gen 6528
mp 5505 5851 6529
intro 6530
dne 6531
intro 6532
intro 6533
gen 6534
gen 6535
intro 6536
gen 6537
mp 5300 5436 6538
gen 6539
gen 6540
gen 6541
mp 2347 5260 6542
intro 6543
imp 5505 89
imp 5578 3817
imp 6546 89
imp 6547 89
imp 5559 6548
imp 6549 89
imp 6550 89
all 6551
imp 6552 89
imp 6553 89
all 6554
imp 6555 89
* 674 112
s 6557
= 169 6558
imp 6559 89
all 6560
imp 6561 89
* 1 6558
+ 6563 17
= 127 6564
imp 6565 89
all 6566
imp 6567 89
imp 6568 89
imp 6562 6569
imp 6570 89
* 3026 112
s 6572
= 419 6573
imp 6574 89
all 6575
imp 6576 89
* 1 6573
+ 6578 18
= 127 6579
imp 6580 89
all 6581
imp 6582 89
imp 6583 89
imp 6577 6584
imp 6585 89
imp 6586 89
imp 5578 6587
imp 6588 89
imp 6589 89
imp 6571 6590
imp 6591 89
imp 6592 89
all 6593
imp 6594 89
imp 6595 89
all 6596
= 224 223
imp 6598 89
all 6599
imp 6600 89
spec 2256 112 2741
spec 92 246 2741
mp 6601 6602 6603
= 225 8
imp 6605 89
imp 5896 6606
imp 6607 89
imp 6608 89
imp 5877 6609
imp 6610 89
imp 6611 89
all 6612
imp 6613 89
imp 6614 89
all 6615
imp 6616 89
= 673 8
imp 6618 89
imp 6033 6619
imp 6620 89
imp 6621 89
imp 6014 6622
imp 6623 89
imp 6624 89
all 6625
imp 6626 89
imp 6627 89
all 6628
imp 6629 89
= 3828 377
imp 6631 89
all 6632
imp 6633 89
+ 382 225
= 17 6635
imp 6636 89
all 6637
imp 6638 89
imp 6639 89
imp 6634 6640
imp 6641 89
imp 6642 5866
imp 6643 89
imp 6644 89
imp 356 6645
imp 6646 89
imp 6647 89
all 6648
imp 6649 89
imp 6650 89
all 6651
imp 6652 89
= 225 25
imp 6654 89
imp 5896 6655
imp 6656 89
imp 6657 89
imp 6653 6658
imp 6659 89
imp 6660 89
all 6661
imp 6662 89
spec 6628 5 2741
spec 6661 1 2741
= 225 349
imp 6666 89
all 6667
imp 6668 89
imp 6669 89
imp 347 6670
imp 6671 89
= 225 791
imp 6673 89
all 6674
imp 6675 89
imp 6676 89
imp 789 6677
imp 6678 89
= 396 314
imp 6680 89
all 6681
imp 6682 89
imp 6683 89
imp 312 6684
imp 6685 89
= 396 428
imp 6687 89
all 6688
imp 6689 89
imp 6690 89
imp 426 6691
imp 6692 89
imp 6693 89
imp 5451 6694
imp 6695 89
imp 6696 89
imp 6686 6697
imp 6698 89
imp 6699 89
all 6700
imp 6701 89
imp 6702 89
all 6703
imp 6704 89
imp 802 6705
all 6706
imp 6707 89
imp 6679 6708
imp 6709 89
imp 6710 89
imp 6672 6711
imp 6712 89
imp 6713 89
all 6714
imp 6715 89
spec 5557 112 2741
* 51 112
s 6718
= 341 6719
imp 6720 89
all 6721
imp 6722 89
* 1 6719
+ 6724 0
= 127 6725
imp 6726 89
all 6727
imp 6728 89
imp 6729 89
imp 6723 6730
imp 6731 89
* 246 673
s 6733
= 169 6734
imp 6735 89
all 6736
imp 6737 89
* 1 6734
+ 6739 17
= 690 6740
imp 6741 89
all 6742
imp 6743 89
imp 6744 89
imp 6738 6745
imp 6746 89
* 420 673
s 6748
= 419 6749
imp 6750 89
all 6751
imp 6752 89
* 1 6749
+ 6754 18
= 690 6755
imp 6756 89
all 6757
imp 6758 89
imp 6759 89
imp 6753 6760
imp 6761 89
imp 6762 89
imp 2138 6763
imp 6764 89
imp 6765 89
imp 6747 6766
imp 6767 89
imp 6768 89
all 6769
imp 6770 89
imp 6771 89
all 6772
imp 6773 89
imp 694 6774
all 6775
imp 6776 89
imp 6571 6777
imp 6778 89
imp 6779 89
imp 6732 6780
imp 6781 89
spec 6714 17 2741
mp 6732 2741 2741
mp 6571 2741 2741
* 246 690
s 6786
= 169 6787
imp 6788 89
all 6789
imp 6790 89
* 1 6787
+ 6792 17
= 396 6793
imp 6794 89
all 6795
imp 6796 89
imp 6797 89
imp 6791 6798
imp 6799 89
* 420 690
s 6801
= 419 6802
imp 6803 89
all 6804
imp 6805 89
* 1 6802
+ 6807 18
= 396 6808
imp 6809 89
all 6810
imp 6811 89
imp 6812 89
imp 6806 6813
imp 6814 89
imp 6815 89
imp 5451 6816
imp 6817 89
imp 6818 89
imp 6800 6819
imp 6820 89
imp 6821 89
all 6822
imp 6823 89
imp 6824 89
all 6825
imp 6826 89
imp 5926 6827
spec 6828 1 2741
+ 690 1
= 6830 783
imp 6831 89
all 6832
imp 6833 89
= 169 396
imp 6835 89
all 6836
imp 6837 89
+ 396 1
= 6839 5
imp 6840 89
all 6841
imp 6842 89
imp 6843 186
imp 6838 6844
= 357 17
imp 6846 89
all 6847
imp 6848 89
= 357 5
imp 6850 89
all 6851
imp 6852 89
imp 108 6853
imp 6849 6854
all 6855
spec 125 193 2741
spec 6856 673 6857
spec 6845 674 6858
mp 694 6859 2741
spec 102 673 2741
mp 6834 6860 6861
mp 3045 6829 6862
intro 6863
gen 6864
mp 6776 6785 6865
intro 6866
mp 6779 6784 6867
intro 6868
mp 6782 6783 6869
intro 6870
mp 6716 6717 6871
intro 6872
mp 5559 2741 6873
mp 5578 2741 2741
= 3828 6573
imp 6876 89
all 6877
imp 6878 89
+ 6578 225
= 127 6880
imp 6881 89
all 6882
imp 6883 89
imp 6884 89
imp 6879 6885
imp 6886 89
* 5907 127
s 6888
= 4684 6889
imp 6890 89
all 6891
imp 6892 89
* 1 6889
+ 6894 673
= 225 6895
imp 6896 89
all 6897
imp 6898 89
imp 6899 89
imp 6893 6900
imp 6901 89
= 7 6889
imp 6903 89
all 6904
imp 6905 89
+ 6894 5
= 225 6907
imp 6908 89
all 6909
imp 6910 89
imp 6911 89
imp 6906 6912
imp 6913 89
= 225 1
imp 6914 6915
imp 6902 6916
* 5941 225
s 6918
= 169 6919
imp 6920 89
all 6921
imp 6922 89
* 1 6919
+ 6924 17
= 673 6925
imp 6926 89
all 6927
imp 6928 89
imp 6929 89
imp 6923 6930
imp 6931 89
= 7 6919
imp 6933 89
all 6934
imp 6935 89
+ 6924 5
= 673 6937
imp 6938 89
all 6939
imp 6940 89
imp 6941 89
imp 6936 6942
imp 6943 89
imp 6944 104
imp 6932 6945
all 6946
= 7 6734
imp 6948 89
all 6949
imp 6950 89
+ 6739 5
= 690 6952
imp 6953 89
all 6954
imp 6955 89
imp 6956 89
imp 6951 6957
imp 6958 89
imp 6959 104
imp 6747 6960
all 6961
all 6962
= 396 326
imp 6964 89
all 6965
imp 6966 89
imp 6967 89
imp 325 6968
imp 6969 89
imp 6970 104
imp 6686 6971
all 6972
all 6973
all 6974
spec 339 112 2741
spec 6975 17 6976
spec 6963 226 6977
spec 6947 127 6978
spec 6917 8 6979
mp 6887 6980 2741
mp 6586 6981 2741
mp 3816 6875 6982
intro 6983
mp 6547 6874 6984
intro 6985
mp 6550 6665 6986
intro 6987
mp 6663 6664 6988
intro 6989
intro 6990
mp 6586 2741 2741
intro 6992
intro 6993
mp 6588 2741 6994
intro 6995
dne 6996
mp 6586 6991 6997
intro 6998
intro 6875
intro 7000
mp 6588 2741 7001
intro 7002
dne 7003
mp 5578 6999 7004
intro 7005
mp 6589 2741 2741
intro 7007
intro 7008
mp 6591 2741 7009
intro 7010
dne 7011
mp 6589 7006 7012
intro 7013
intro 6785
intro 7015
mp 6591 2741 7016
intro 7017
dne 7018
mp 6571 7014 7019
intro 7020
mp 6592 7021 2741
mp 6630 2741 7022
intro 7023
gen 7024
mp 6594 2741 7025
intro 7026
dne 7027
mp 6617 2741 7028
intro 7029
gen 7030
mp 6597 6604 7031
intro 7032
dne 7033
intro 7034
mp 2257 2741 2741
intro 7036
intro 7037
mp 2259 2741 7038
intro 7039
dne 7040
mp 2257 7035 7041
intro 7042
mp 581 2741 2741
intro 7044
intro 7045
mp 2259 2741 7046
intro 7047
dne 7048
mp 581 7043 7049
intro 7050
mp 2260 2741 2741
intro 7052
intro 7053
mp 2262 2741 7054
intro 7055
dne 7056
mp 2260 7051 7057
intro 7058
mp 356 2741 2741
intro 7060
intro 7061
mp 2262 2741 7062
intro 7063
dne 7064
mp 356 7059 7065
intro 7066
mp 2263 7067 2741
mp 6556 2741 7068
intro 7069
gen 7070
mp 2265 2741 7071
intro 7072
dne 7073
mp 6545 2741 7074
intro 7075
gen 7076
mp 2268 2741 7077
intro 7078
dne 7079
intro 7080
gen 7081
gen 7082
gen 7083
gen 7084
gen 7085
mp 2316 6544 7086
intro 7087
= 5 0
= 17 0
* 51 17
s 7091
= 224 7092
imp 7093 89
all 7094
imp 7095 89
* 1 7092
+ 7097 127
= 112 7098
imp 7099 89
all 7100
imp 7101 89
imp 7102 89
imp 7096 7103
imp 7104 89
= 7 7092
imp 7106 89
all 7107
imp 7108 89
+ 7097 5
= 112 7110
imp 7111 89
all 7112
imp 7113 89
imp 7114 89
imp 7109 7115
imp 7116 89
imp 7117 4934
imp 7105 7118
= 169 6719
imp 7120 89
all 7121
imp 7122 89
+ 6724 17
= 127 7124
imp 7125 89
all 7126
imp 7127 89
imp 7128 89
imp 7123 7129
imp 7130 89
= 7 6719
imp 7132 89
all 7133
imp 7134 89
+ 6724 5
= 127 7136
imp 7137 89
all 7138
imp 7139 89
imp 7140 89
imp 7135 7141
imp 7142 89
imp 7143 104
imp 7131 7144
all 7145
= 673 314
imp 7147 89
all 7148
imp 7149 89
imp 7150 89
imp 312 7151
imp 7152 89
= 673 326
imp 7154 89
all 7155
imp 7156 89
imp 7157 89
imp 325 7158
imp 7159 89
imp 7160 104
imp 7153 7161
all 7162
all 7163
all 7164
spec 339 5 2741
spec 7165 1 7166
spec 337 0 7167
spec 7146 17 7168
spec 7119 0 7169
mp 369 7170 2741
mp 356 7171 2741
intro 7172
mp 2212 2741 2741
intro 7174
intro 7175
mp 2214 2741 7176
intro 7177
dne 7178
mp 2212 7173 7179
intro 7180
mp 369 2741 2741
intro 7182
intro 7183
mp 2214 2741 7184
intro 7185
dne 7186
mp 369 7181 7187
intro 7188
mp 2215 2741 2741
intro 7190
intro 7191
mp 2217 2741 7192
intro 7193
dne 7194
mp 2215 7189 7195
intro 7196
mp 2217 2741 7062
intro 7198
dne 7199
mp 356 7197 7200
intro 7201
mp 2218 7202 2741
mp 7090 2741 7203
intro 7204
gen 7205
mp 2220 2741 7206
intro 7207
dne 7208
mp 7089 2741 7209
intro 7210
gen 7211
mp 2223 2741 7212
intro 7213
dne 7214
intro 7215
gen 7216
gen 7217
gen 7218
gen 7219
mp 2229 7088 7220
intro 7221
imp 585 2105
all 7223
imp 7224 89
imp 581 7225
imp 7226 89
imp 7227 89
imp 356 7228
imp 7229 89
imp 7230 89
all 7231
imp 7232 89
imp 7233 89
all 7234
imp 7235 89
= 224 3028
imp 7237 89
all 7238
imp 7239 89
+ 3033 127
= 17 7241
imp 7242 89
all 7243
imp 7244 89
imp 7245 89
imp 7240 7246
imp 7247 89
imp 3045 768
all 7249
imp 7250 89
imp 7248 7251
imp 7252 89
imp 7253 89
imp 356 7254
imp 7255 89
imp 7256 89
all 7257
imp 7258 89
imp 7259 89
all 7260
imp 7261 89
imp 5519 848
imp 7263 89
imp 7264 89
imp 7262 7265
imp 7266 89
imp 7267 89
all 7268
imp 7269 89
imp 7270 89
all 7271
imp 7272 89
imp 7236 7273
all 7274
imp 2176 7275
all 7276
s 375
* 7278 5
s 7279
= 357 7280
imp 7281 89
all 7282
imp 7283 89
* 1 7280
+ 7285 112
= 17 7286
imp 7287 89
all 7288
imp 7289 89
imp 7290 89
imp 7284 7291
imp 7292 89
= 7 586
imp 7294 89
all 7295
imp 7296 89
imp 7297 521
all 7298
imp 7299 89
imp 7293 7300
imp 7301 89
imp 7302 89
imp 356 7303
imp 7304 89
imp 7305 89
all 7306
imp 7307 89
imp 7308 89
all 7309
imp 7310 89
imp 7311 436
imp 7312 89
imp 7313 89
imp 321 7314
imp 7315 89
imp 7316 89
all 7317
imp 7318 89
imp 7319 89
all 7320
imp 7321 89
imp 373 7322
all 7323
imp 7324 89
imp 369 7325
imp 7326 89
imp 7327 89
imp 356 7328
imp 7329 89
imp 7330 89
all 7331
imp 7332 89
imp 7333 89
all 7334
imp 7335 89
imp 373 1869
all 7337
imp 7338 89
imp 2538 7339
imp 7340 89
imp 7341 89
imp 356 7342
imp 7343 89
imp 7344 89
all 7345
imp 7346 89
imp 7347 89
all 7348
imp 7349 89
imp 5344 848
imp 7351 89
imp 7352 89
imp 7350 7353
imp 7354 89
imp 7355 89
all 7356
imp 7357 89
imp 7358 89
all 7359
imp 7360 89
imp 7336 7361
all 7362
ind 2176
imp 373 658
all 7365
imp 7366 89
imp 356 7367
imp 7368 89
imp 7369 89
imp 356 7370
imp 7371 89
imp 7372 89
all 7373
imp 7374 89
imp 7375 89
all 7376
imp 7377 89
= 5 2
imp 7379 89
imp 5325 7380
imp 7381 89
imp 7382 89
imp 7378 7383
imp 7384 89
imp 7385 89
all 7386
imp 7387 89
spec 7359 0 2741
imp 356 549
imp 7390 89
imp 7391 89
imp 356 7392
imp 7393 89
imp 7394 89
all 7395
imp 7396 89
imp 7397 89
all 7398
imp 7399 89
imp 356 2213
imp 7401 89
imp 7402 89
imp 356 7403
imp 7404 89
imp 7405 89
all 7406
imp 7407 89
imp 7408 89
all 7409
imp 7410 89
+ 0 0
= 1 7412
imp 7413 89
imp 7411 7414
imp 7415 89
imp 7416 89
imp 7400 7417
imp 7418 89
spec 7386 0 2741
imp 1192 633
all 7421
imp 7422 89
imp 1188 7423
imp 7424 89
imp 7425 89
imp 356 7426
imp 7427 89
imp 7428 89
all 7429
imp 7430 89
imp 7431 89
all 7432
imp 7433 89
imp 7434 436
imp 7435 89
imp 7436 89
imp 321 7437
imp 7438 89
imp 7439 89
all 7440
imp 7441 89
imp 7442 89
all 7443
imp 7444 89
imp 373 7445
all 7446
imp 7447 89
imp 356 7448
imp 7449 89
imp 7450 89
imp 356 7451
imp 7452 89
imp 7453 89
all 7454
imp 7455 89
imp 7456 89
all 7457
imp 7458 89
= 716 1200
imp 7460 89
all 7461
imp 7462 89
imp 7463 89
imp 1198 7464
imp 7465 89
imp 7466 436
imp 7467 89
imp 7468 89
imp 321 7469
imp 7470 89
imp 7471 89
all 7472
imp 7473 89
imp 7474 89
all 7475
imp 7476 89
imp 1192 7477
all 7478
imp 7479 89
imp 1188 7480
imp 7481 89
imp 7482 89
imp 356 7483
imp 7484 89
imp 7485 89
all 7486
imp 7487 89
imp 7488 89
all 7489
imp 7490 89
imp 7491 436
imp 7492 89
imp 7493 89
imp 321 7494
imp 7495 89
imp 7496 89
all 7497
imp 7498 89
imp 7499 89
all 7500
imp 7501 89
imp 373 7502
all 7503
imp 7504 89
imp 356 7505
imp 7506 89
imp 7507 89
imp 356 7508
imp 7509 89
imp 7510 89
all 7511
imp 7512 89
imp 7513 89
all 7514
imp 7515 89
all 7516
spec 1259 112 2741
spec 7517 17 7518
spec 7459 5 7519
mp 7400 2741 7520
* 1264 374
s 7522
= 7 7523
imp 7524 89
all 7525
imp 7526 89
* 1 7523
+ 7528 5
= 391 7529
imp 7530 89
all 7531
imp 7532 89
imp 7533 89
imp 7527 7534
imp 7535 89
imp 7536 436
imp 7537 89
imp 7538 89
imp 321 7539
imp 7540 89
imp 7541 89
all 7542
imp 7543 89
imp 7544 89
all 7545
imp 7546 89
imp 373 7547
all 7548
imp 7549 89
imp 356 7550
imp 7551 89
imp 7552 89
imp 356 7553
imp 7554 89
imp 7555 89
all 7556
imp 7557 89
imp 7558 89
all 7559
imp 7560 89
= 602 1272
imp 7562 89
all 7563
imp 7564 89
imp 7565 89
imp 1270 7566
imp 7567 89
imp 7568 436
imp 7569 89
imp 7570 89
imp 321 7571
imp 7572 89
imp 7573 89
all 7574
imp 7575 89
imp 7576 89
all 7577
imp 7578 89
imp 373 7579
all 7580
imp 7581 89
imp 356 7582
imp 7583 89
imp 7584 89
imp 356 7585
imp 7586 89
imp 7587 89
all 7588
imp 7589 89
imp 7590 89
all 7591
imp 7592 89
all 7593
spec 1306 112 2741
spec 7594 17 7595
spec 7561 5 7596
mp 7411 2741 7597
add0 0
law 7599
refl 7412
law 7601
subst 7413 7412 0 7600 7602
imp 373 2105
all 7604
imp 7605 89
imp 369 7606
imp 7607 89
imp 7608 89
imp 356 7609
imp 7610 89
imp 7611 89
all 7612
imp 7613 89
imp 7614 89
all 7615
imp 7616 89
imp 7617 191
imp 395 1844
all 7619
imp 7620 89
imp 390 7621
imp 7622 89
imp 7623 89
imp 356 7624
imp 7625 89
imp 7626 89
all 7627
imp 7628 89
imp 7629 89
all 7630
imp 7631 89
imp 7632 436
imp 7633 89
imp 7634 89
imp 321 7635
imp 7636 89
imp 7637 89
all 7638
imp 7639 89
imp 7640 89
all 7641
imp 7642 89
imp 373 7643
all 7644
imp 7645 89
imp 369 7646
imp 7647 89
imp 7648 89
imp 356 7649
imp 7650 89
imp 7651 89
all 7652
imp 7653 89
imp 7654 89
all 7655
imp 7656 89
imp 7657 191
all 7658
= 723 503
imp 7660 89
all 7661
imp 7662 89
imp 7663 89
imp 501 7664
imp 7665 89
imp 7666 436
imp 7667 89
imp 7668 89
imp 321 7669
imp 7670 89
imp 7671 89
all 7672
imp 7673 89
imp 7674 89
all 7675
imp 7676 89
imp 395 7677
all 7678
imp 7679 89
imp 390 7680
imp 7681 89
imp 7682 89
imp 356 7683
imp 7684 89
imp 7685 89
all 7686
imp 7687 89
imp 7688 89
all 7689
imp 7690 89
imp 7691 436
imp 7692 89
imp 7693 89
imp 321 7694
imp 7695 89
imp 7696 89
all 7697
imp 7698 89
imp 7699 89
all 7700
imp 7701 89
imp 373 7702
all 7703
imp 7704 89
imp 369 7705
imp 7706 89
imp 7707 89
imp 356 7708
imp 7709 89
imp 7710 89
all 7711
imp 7712 89
imp 7713 89
all 7714
imp 7715 89
imp 7716 191
all 7717
all 7718
spec 564 112 2741
spec 7719 17 7720
spec 7659 6 7721
spec 7618 1 7722
mp 7336 7723 2741
subst 104 0 7412 7603 7724
mp 7413 7598 7725
intro 7726
mp 7416 7521 7727
intro 7728
mp 7419 7420 7729
intro 7730
mp 7388 7389 7731
intro 7732
intro 7733
gen 7734
mp 7363 7364 7735
imp 3860 743
all 7737
imp 7738 89
imp 3856 7739
imp 7740 89
imp 7741 89
imp 356 7742
imp 7743 89
imp 7744 89
all 7745
imp 7746 89
imp 7747 89
all 7748
imp 7749 89
imp 7750 436
imp 7751 89
imp 7752 89
imp 321 7753
imp 7754 89
imp 7755 89
all 7756
imp 7757 89
imp 7758 89
all 7759
imp 7760 89
imp 694 7761
all 7762
imp 7763 89
imp 689 7764
imp 7765 89
imp 7766 89
imp 356 7767
imp 7768 89
imp 7769 89
all 7770
imp 7771 89
imp 7772 89
all 7773
imp 7774 89
= 357 5909
imp 7776 89
all 7777
imp 7778 89
+ 5914 112
= 17 7780
imp 7781 89
all 7782
imp 7783 89
imp 7784 89
imp 7779 7785
imp 7786 89
imp 5926 832
all 7788
imp 7789 89
imp 7787 7790
imp 7791 89
imp 7792 89
imp 356 7793
imp 7794 89
imp 7795 89
all 7796
imp 7797 89
imp 7798 89
all 7799
imp 7800 89
imp 7801 848
imp 7802 89
imp 7803 89
imp 7775 7804
imp 7805 89
imp 7806 89
all 7807
imp 7808 89
imp 7809 89
all 7810
s 1799
* 7812 5
s 7813
= 357 7814
imp 7815 89
all 7816
imp 7817 89
* 1 7814
+ 7819 112
= 17 7820
imp 7821 89
all 7822
imp 7823 89
imp 7824 89
imp 7818 7825
imp 7826 89
= 7 696
imp 7828 89
all 7829
imp 7830 89
imp 7831 1844
all 7832
imp 7833 89
imp 7827 7834
imp 7835 89
imp 7836 89
imp 356 7837
imp 7838 89
imp 7839 89
all 7840
imp 7841 89
imp 7842 89
all 7843
imp 7844 89
imp 7845 436
imp 7846 89
imp 7847 89
imp 321 7848
imp 7849 89
imp 7850 89
all 7851
imp 7852 89
imp 7853 89
all 7854
imp 7855 89
imp 1958 7856
all 7857
imp 7858 89
imp 5283 7859
imp 7860 89
imp 7861 89
imp 356 7862
imp 7863 89
imp 7864 89
all 7865
imp 7866 89
imp 7867 89
all 7868
imp 7869 89
imp 3945 3886
all 7871
imp 7872 89
imp 3941 7873
imp 7874 89
imp 7875 89
imp 356 7876
imp 7877 89
imp 7878 89
all 7879
imp 7880 89
imp 7881 89
all 7882
imp 7883 89
imp 7884 436
imp 7885 89
imp 7886 89
imp 321 7887
imp 7888 89
imp 7889 89
all 7890
imp 7891 89
imp 7892 89
all 7893
imp 7894 89
imp 802 7895
all 7896
imp 7897 89
imp 2888 7898
imp 7899 89
imp 7900 89
imp 356 7901
imp 7902 89
imp 7903 89
all 7904
imp 7905 89
imp 7906 89
all 7907
imp 7908 89
* 1351 695
s 7910
= 7 7911
imp 7912 89
all 7913
imp 7914 89
* 1 7911
+ 7916 5
= 401 7917
imp 7918 89
all 7919
imp 7920 89
imp 7921 89
imp 7915 7922
imp 7923 89
imp 7924 436
imp 7925 89
imp 7926 89
imp 321 7927
imp 7928 89
imp 7929 89
all 7930
imp 7931 89
imp 7932 89
all 7933
imp 7934 89
imp 5960 7935
all 7936
imp 7937 89
imp 5956 7938
imp 7939 89
imp 7940 89
imp 356 7941
imp 7942 89
imp 7943 89
all 7944
imp 7945 89
imp 7946 89
all 7947
imp 7948 89
imp 7949 848
imp 7950 89
imp 7951 89
imp 7909 7952
imp 7953 89
imp 7954 89
all 7955
imp 7956 89
imp 7957 89
all 7958
imp 7959 89
imp 7870 7960
imp 585 7761
all 7962
imp 7963 89
imp 581 7964
imp 7965 89
imp 7966 89
imp 356 7967
imp 7968 89
imp 7969 89
all 7970
imp 7971 89
imp 7972 89
all 7973
imp 7974 89
imp 4163 3971
all 7976
imp 7977 89
imp 4159 7978
imp 7979 89
imp 7980 89
imp 356 7981
imp 7982 89
imp 7983 89
all 7984
imp 7985 89
imp 7986 89
all 7987
imp 7988 89
imp 7989 436
imp 7990 89
imp 7991 89
imp 321 7992
imp 7993 89
imp 7994 89
all 7995
imp 7996 89
imp 7997 89
all 7998
imp 7999 89
imp 694 8000
all 8001
imp 8002 89
imp 689 8003
imp 8004 89
imp 8005 89
imp 356 8006
imp 8007 89
imp 8008 89
all 8009
imp 8010 89
imp 8011 89
all 8012
imp 8013 89
* 806 401
s 8015
= 7 8016
imp 8017 89
all 8018
imp 8019 89
* 1 8016
+ 8021 5
= 408 8022
imp 8023 89
all 8024
imp 8025 89
imp 8026 89
imp 8020 8027
imp 8028 89
imp 8029 436
imp 8030 89
imp 8031 89
imp 321 8032
imp 8033 89
imp 8034 89
all 8035
imp 8036 89
imp 8037 89
all 8038
imp 8039 89
imp 7297 8040
all 8041
imp 8042 89
imp 7293 8043
imp 8044 89
imp 8045 89
imp 356 8046
imp 8047 89
imp 8048 89
all 8049
imp 8050 89
imp 8051 89
all 8052
imp 8053 89
imp 8054 848
imp 8055 89
imp 8056 89
imp 8014 8057
imp 8058 89
imp 8059 89
all 8060
imp 8061 89
imp 8062 89
all 8063
imp 8064 89
imp 7975 8065
all 8066
imp 606 3886
all 8068
imp 8069 89
imp 601 8070
imp 8071 89
imp 8072 89
imp 356 8073
imp 8074 89
imp 8075 89
all 8076
imp 8077 89
imp 8078 89
all 8079
imp 8080 89
imp 8081 436
imp 8082 89
imp 8083 89
imp 321 8084
imp 8085 89
imp 8086 89
all 8087
imp 8088 89
imp 8089 89
all 8090
imp 8091 89
imp 585 8092
all 8093
imp 8094 89
imp 581 8095
imp 8096 89
imp 8097 89
imp 356 8098
imp 8099 89
imp 8100 89
all 8101
imp 8102 89
imp 8103 89
all 8104
imp 8105 89
imp 715 3732
all 8107
imp 8108 89
imp 711 8109
imp 8110 89
imp 8111 89
imp 356 8112
imp 8113 89
imp 8114 89
all 8115
imp 8116 89
imp 8117 89
all 8118
imp 8119 89
imp 8120 436
imp 8121 89
imp 8122 89
imp 321 8123
imp 8124 89
imp 8125 89
all 8126
imp 8127 89
imp 8128 89
all 8129
imp 8130 89
imp 694 8131
all 8132
imp 8133 89
imp 689 8134
imp 8135 89
imp 8136 89
imp 356 8137
imp 8138 89
imp 8139 89
all 8140
imp 8141 89
imp 8142 89
all 8143
imp 8144 89
* 806 408
s 8146
= 7 8147
imp 8148 89
all 8149
imp 8150 89
* 1 8147
+ 8152 5
= 613 8153
imp 8154 89
all 8155
imp 8156 89
imp 8157 89
imp 8151 8158
imp 8159 89
imp 8160 436
imp 8161 89
imp 8162 89
imp 321 8163
imp 8164 89
imp 8165 89
all 8166
imp 8167 89
imp 8168 89
all 8169
imp 8170 89
imp 802 8171
all 8172
imp 8173 89
imp 798 8174
imp 8175 89
imp 8176 89
imp 356 8177
imp 8178 89
imp 8179 89
all 8180
imp 8181 89
imp 8182 89
all 8183
imp 8184 89
imp 8185 848
imp 8186 89
imp 8187 89
imp 8145 8188
imp 8189 89
imp 8190 89
all 8191
imp 8192 89
imp 8193 89
all 8194
imp 8195 89
imp 8106 8196
all 8197
all 8198
= 3098 615
imp 8200 89
all 8201
imp 8202 89
imp 8203 89
imp 612 8204
imp 8205 89
imp 8206 436
imp 8207 89
imp 8208 89
imp 321 8209
imp 8210 89
imp 8211 89
all 8212
imp 8213 89
imp 8214 89
all 8215
imp 8216 89
imp 606 8217
all 8218
imp 8219 89
imp 601 8220
imp 8221 89
imp 8222 89
imp 356 8223
imp 8224 89
imp 8225 89
all 8226
imp 8227 89
imp 8228 89
all 8229
imp 8230 89
imp 8231 436
imp 8232 89
imp 8233 89
imp 321 8234
imp 8235 89
imp 8236 89
all 8237
imp 8238 89
imp 8239 89
all 8240
imp 8241 89
imp 585 8242
all 8243
imp 8244 89
imp 581 8245
imp 8246 89
imp 8247 89
imp 356 8248
imp 8249 89
imp 8250 89
all 8251
imp 8252 89
imp 8253 89
all 8254
imp 8255 89
= 3412 725
imp 8257 89
all 8258
imp 8259 89
imp 8260 89
imp 722 8261
imp 8262 89
imp 8263 436
imp 8264 89
imp 8265 89
imp 321 8266
imp 8267 89
imp 8268 89
all 8269
imp 8270 89
imp 8271 89
all 8272
imp 8273 89
imp 715 8274
all 8275
imp 8276 89
imp 711 8277
imp 8278 89
imp 8279 89
imp 356 8280
imp 8281 89
imp 8282 89
all 8283
imp 8284 89
imp 8285 89
all 8286
imp 8287 89
imp 8288 436
imp 8289 89
imp 8290 89
imp 321 8291
imp 8292 89
imp 8293 89
all 8294
imp 8295 89
imp 8296 89
all 8297
imp 8298 89
imp 694 8299
all 8300
imp 8301 89
imp 689 8302
imp 8303 89
imp 8304 89
imp 356 8305
imp 8306 89
imp 8307 89
all 8308
imp 8309 89
imp 8310 89
all 8311
imp 8312 89
= 716 814
imp 8314 89
all 8315
imp 8316 89
imp 8317 89
imp 812 8318
imp 8319 89
imp 8320 436
imp 8321 89
imp 8322 89
imp 321 8323
imp 8324 89
imp 8325 89
all 8326
imp 8327 89
imp 8328 89
all 8329
imp 8330 89
imp 802 8331
all 8332
imp 8333 89
imp 798 8334
imp 8335 89
imp 8336 89
imp 356 8337
imp 8338 89
imp 8339 89
all 8340
imp 8341 89
imp 8342 89
all 8343
imp 8344 89
imp 8345 848
imp 8346 89
imp 8347 89
imp 8313 8348
imp 8349 89
imp 8350 89
all 8351
imp 8352 89
imp 8353 89
all 8354
imp 8355 89
imp 8256 8356
all 8357
all 8358
all 8359
spec 864 127 2741
spec 8360 112 8361
spec 8199 168 8362
spec 8067 5 8363
spec 7961 1 8364
mp 7236 8365 2741
= 224 5909
imp 8367 89
all 8368
imp 8369 89
+ 5914 127
= 17 8371
imp 8372 89
all 8373
imp 8374 89
imp 8375 89
imp 8370 8376
imp 8377 89
imp 2908 3886
all 8379
imp 8380 89
imp 2904 8381
imp 8382 89
imp 8383 89
imp 356 8384
imp 8385 89
imp 8386 89
all 8387
imp 8388 89
imp 8389 89
all 8390
imp 8391 89
imp 8392 436
imp 8393 89
imp 8394 89
imp 321 8395
imp 8396 89
imp 8397 89
all 8398
imp 8399 89
imp 8400 89
all 8401
imp 8402 89
imp 5926 8403
all 8404
imp 8405 89
imp 8378 8406
imp 8407 89
imp 8408 89
imp 356 8409
imp 8410 89
imp 8411 89
all 8412
imp 8413 89
imp 8414 89
all 8415
imp 8416 89
imp 7787 5929
imp 8418 89
imp 8419 89
imp 356 8420
imp 8421 89
imp 8422 89
all 8423
imp 8424 89
imp 8425 89
all 8426
imp 8427 89
imp 8428 3015
imp 8429 89
imp 8430 89
imp 8417 8431
imp 8432 89
imp 8433 89
all 8434
imp 8435 89
imp 8436 89
all 8437
imp 8438 89
= 224 5943
imp 8440 89
all 8441
imp 8442 89
+ 5948 127
= 17 8444
imp 8445 89
all 8446
imp 8447 89
imp 8448 89
imp 8443 8449
imp 8450 89
imp 3091 3971
all 8452
imp 8453 89
imp 3087 8454
imp 8455 89
imp 8456 89
imp 356 8457
imp 8458 89
imp 8459 89
all 8460
imp 8461 89
imp 8462 89
all 8463
imp 8464 89
imp 8465 436
imp 8466 89
imp 8467 89
imp 321 8468
imp 8469 89
imp 8470 89
all 8471
imp 8472 89
imp 8473 89
all 8474
imp 8475 89
imp 5960 8476
all 8477
imp 8478 89
imp 8451 8479
imp 8480 89
imp 8481 89
imp 356 8482
imp 8483 89
imp 8484 89
all 8485
imp 8486 89
imp 8487 89
all 8488
imp 8489 89
imp 5974 3817
imp 8491 89
imp 8492 89
imp 8490 8493
imp 8494 89
imp 8495 89
all 8496
imp 8497 89
imp 8498 89
all 8499
imp 8500 89
+ 112 602
* 8502 8502
+ 8503 112
s 8504
* 8505 401
s 8506
= 7 8507
imp 8508 89
all 8509
imp 8510 89
* 1 8507
+ 8512 5
= 408 8513
imp 8514 89
all 8515
imp 8516 89
imp 8517 89
imp 8511 8518
imp 8519 89
imp 8520 436
imp 8521 89
imp 8522 89
imp 321 8523
imp 8524 89
imp 8525 89
all 8526
imp 8527 89
imp 8528 89
all 8529
imp 8530 89
imp 395 8531
all 8532
imp 8533 89
imp 5863 8534
imp 8535 89
imp 8536 89
imp 356 8537
imp 8538 89
imp 8539 89
all 8540
imp 8541 89
imp 8542 89
all 8543
imp 8544 89
imp 8545 5581
imp 8546 89
imp 8547 89
all 8548
imp 8549 89
imp 8550 89
all 8551
+ 112 695
* 8553 8553
+ 8554 112
s 8555
* 8556 408
s 8557
= 7 8558
imp 8559 89
all 8560
imp 8561 89
* 1 8558
+ 8563 5
= 613 8564
imp 8565 89
all 8566
imp 8567 89
imp 8568 89
imp 8562 8569
imp 8570 89
imp 8571 436
imp 8572 89
imp 8573 89
imp 321 8574
imp 8575 89
imp 8576 89
all 8577
imp 8578 89
imp 8579 89
all 8580
imp 8581 89
imp 606 8582
all 8583
imp 8584 89
imp 3706 8585
imp 8586 89
imp 8587 89
imp 356 8588
imp 8589 89
imp 8590 89
all 8591
imp 8592 89
imp 8593 89
all 8594
imp 8595 89
imp 5896 848
imp 8597 89
imp 8598 89
imp 8596 8599
imp 8600 89
imp 8601 89
all 8602
imp 8603 89
imp 8604 89
all 8605
imp 8606 89
imp 7949 8607
imp 585 8531
all 8609
imp 8610 89
imp 581 8611
imp 8612 89
imp 8613 89
imp 356 8614
imp 8615 89
imp 8616 89
all 8617
imp 8618 89
imp 8619 89
all 8620
imp 8621 89
+ 112 401
* 8623 8623
+ 8624 112
s 8625
* 8626 613
s 8627
= 7 8628
imp 8629 89
all 8630
imp 8631 89
* 1 8628
+ 8633 5
= 716 8634
imp 8635 89
all 8636
imp 8637 89
imp 8638 89
imp 8632 8639
imp 8640 89
imp 8641 436
imp 8642 89
imp 8643 89
imp 321 8644
imp 8645 89
imp 8646 89
all 8647
imp 8648 89
imp 8649 89
all 8650
imp 8651 89
imp 694 8652
all 8653
imp 8654 89
imp 689 8655
imp 8656 89
imp 8657 89
imp 356 8658
imp 8659 89
imp 8660 89
all 8661
imp 8662 89
imp 8663 89
all 8664
imp 8665 89
+ 127 396
* 8667 8667
+ 8668 127
s 8669
* 8670 391
s 8671
= 7 8672
imp 8673 89
all 8674
imp 8675 89
* 1 8672
+ 8677 5
= 602 8678
imp 8679 89
all 8680
imp 8681 89
imp 8682 89
imp 8676 8683
imp 8684 89
imp 8685 848
imp 8686 89
imp 8687 89
imp 8666 8688
imp 8689 89
imp 8690 89
all 8691
imp 8692 89
imp 8693 89
all 8694
imp 8695 89
imp 8622 8696
all 8697
imp 585 633
all 8699
imp 8700 89
imp 581 8701
imp 8702 89
imp 8703 89
imp 356 8704
imp 8705 89
imp 8706 89
all 8707
imp 8708 89
imp 8709 89
all 8710
imp 8711 89
* 1351 716
s 8713
= 7 8714
imp 8715 89
all 8716
imp 8717 89
* 1 8714
+ 8719 5
= 723 8720
imp 8721 89
all 8722
imp 8723 89
imp 8724 89
imp 8718 8725
imp 8726 89
imp 8727 436
imp 8728 89
imp 8729 89
imp 321 8730
imp 8731 89
imp 8732 89
all 8733
imp 8734 89
imp 8735 89
all 8736
imp 8737 89
imp 694 8738
all 8739
imp 8740 89
imp 689 8741
imp 8742 89
imp 8743 89
imp 356 8744
imp 8745 89
imp 8746 89
all 8747
imp 8748 89
imp 8749 89
all 8750
imp 8751 89
* 1395 602
s 8753
= 7 8754
imp 8755 89
all 8756
imp 8757 89
* 1 8754
+ 8759 5
= 695 8760
imp 8761 89
all 8762
imp 8763 89
imp 8764 89
imp 8758 8765
imp 8766 89
imp 8767 848
imp 8768 89
imp 8769 89
imp 8752 8770
imp 8771 89
imp 8772 89
all 8773
imp 8774 89
imp 8775 89
all 8776
imp 8777 89
imp 8712 8778
all 8779
all 8780
= 716 1315
imp 8782 89
all 8783
imp 8784 89
imp 8785 89
imp 1313 8786
imp 8787 89
imp 8788 436
imp 8789 89
imp 8790 89
imp 321 8791
imp 8792 89
imp 8793 89
all 8794
imp 8795 89
imp 8796 89
all 8797
imp 8798 89
imp 585 8799
all 8800
imp 8801 89
imp 581 8802
imp 8803 89
imp 8804 89
imp 356 8805
imp 8806 89
imp 8807 89
all 8808
imp 8809 89
imp 8810 89
all 8811
imp 8812 89
= 2680 1359
imp 8814 89
all 8815
imp 8816 89
imp 8817 89
imp 1357 8818
imp 8819 89
imp 8820 436
imp 8821 89
imp 8822 89
imp 321 8823
imp 8824 89
imp 8825 89
all 8826
imp 8827 89
imp 8828 89
all 8829
imp 8830 89
imp 694 8831
all 8832
imp 8833 89
imp 689 8834
imp 8835 89
imp 8836 89
imp 356 8837
imp 8838 89
imp 8839 89
all 8840
imp 8841 89
imp 8842 89
all 8843
imp 8844 89
= 401 1403
imp 8846 89
all 8847
imp 8848 89
imp 8849 89
imp 1401 8850
imp 8851 89
imp 8852 848
imp 8853 89
imp 8854 89
imp 8845 8855
imp 8856 89
imp 8857 89
all 8858
imp 8859 89
imp 8860 89
all 8861
imp 8862 89
imp 8813 8863
all 8864
all 8865
all 8866
spec 1426 673 2741
spec 8867 225 8868
spec 8781 112 8869
spec 8698 127 8870
spec 8608 1 8871
mp 7801 8872 2741
= 224 7280
imp 8874 89
all 8875
imp 8876 89
+ 7285 127
= 17 8878
imp 8879 89
all 8880
imp 8881 89
imp 8882 89
imp 8877 8883
imp 8884 89
imp 3247 3732
all 8886
imp 8887 89
imp 3243 8888
imp 8889 89
imp 8890 89
imp 356 8891
imp 8892 89
imp 8893 89
all 8894
imp 8895 89
imp 8896 89
all 8897
imp 8898 89
imp 8899 436
imp 8900 89
imp 8901 89
imp 321 8902
imp 8903 89
imp 8904 89
all 8905
imp 8906 89
imp 8907 89
all 8908
imp 8909 89
imp 7297 8910
all 8911
imp 8912 89
imp 8885 8913
imp 8914 89
imp 8915 89
imp 356 8916
imp 8917 89
imp 8918 89
all 8919
imp 8920 89
imp 8921 89
all 8922
imp 8923 89
imp 7297 5630
all 8925
imp 8926 89
imp 7293 8927
imp 8928 89
imp 8929 89
imp 356 8930
imp 8931 89
imp 8932 89
all 8933
imp 8934 89
imp 8935 89
all 8936
imp 8937 89
imp 8938 6606
imp 8939 89
imp 8940 89
imp 8924 8941
imp 8942 89
imp 8943 89
all 8944
imp 8945 89
imp 8946 89
all 8947
imp 8948 89
= 224 2063
imp 8950 89
all 8951
imp 8952 89
+ 2068 127
= 17 8954
imp 8955 89
all 8956
imp 8957 89
imp 8958 89
imp 8953 8959
imp 8960 89
imp 4222 4048
all 8962
imp 8963 89
imp 4218 8964
imp 8965 89
imp 8966 89
imp 356 8967
imp 8968 89
imp 8969 89
all 8970
imp 8971 89
imp 8972 89
all 8973
imp 8974 89
imp 8975 436
imp 8976 89
imp 8977 89
imp 321 8978
imp 8979 89
imp 8980 89
all 8981
imp 8982 89
imp 8983 89
all 8984
imp 8985 89
imp 2080 8986
all 8987
imp 8988 89
imp 8961 8989
imp 8990 89
imp 8991 89
imp 356 8992
imp 8993 89
imp 8994 89
all 8995
imp 8996 89
imp 8997 89
all 8998
imp 8999 89
imp 2080 6000
all 9001
imp 9002 89
imp 2076 9003
imp 9004 89
imp 9005 89
imp 356 9006
imp 9007 89
imp 9008 89
all 9009
imp 9010 89
imp 9011 89
all 9012
imp 9013 89
imp 9014 6619
imp 9015 89
imp 9016 89
imp 9000 9017
imp 9018 89
imp 9019 89
all 9020
imp 9021 89
imp 9022 89
all 9023
imp 9024 89
imp 606 8986
all 9026
imp 9027 89
imp 3706 9028
imp 9029 89
imp 9030 89
imp 356 9031
imp 9032 89
imp 9033 89
all 9034
imp 9035 89
imp 9036 89
all 9037
imp 9038 89
imp 6289 6606
imp 9040 89
imp 9041 89
imp 9039 9042
imp 9043 89
imp 9044 89
all 9045
imp 9046 89
imp 9047 89
all 9048
= 4684 1175
imp 9050 89
all 9051
imp 9052 89
+ 1180 673
= 17 9054
imp 9055 89
all 9056
imp 9057 89
imp 9058 89
imp 9053 9059
imp 9060 89
imp 1192 8000
all 9062
imp 9063 89
imp 9061 9064
imp 9065 89
imp 9066 89
imp 356 9067
imp 9068 89
imp 9069 89
all 9070
imp 9071 89
imp 9072 89
all 9073
imp 9074 89
s 3228
* 9076 5
s 9077
= 357 9078
imp 9079 89
all 9080
imp 9081 89
* 1 9078
+ 9083 112
= 17 9084
imp 9085 89
all 9086
imp 9087 89
imp 9088 89
imp 9082 9089
imp 9090 89
= 7 4203
imp 9092 89
all 9093
imp 9094 89
imp 9095 3732
all 9096
imp 9097 89
imp 9091 9098
imp 9099 89
imp 9100 89
imp 356 9101
imp 9102 89
imp 9103 89
all 9104
imp 9105 89
imp 9106 89
all 9107
imp 9108 89
imp 9109 436
imp 9110 89
imp 9111 89
imp 321 9112
imp 9113 89
imp 9114 89
all 9115
imp 9116 89
imp 9117 89
all 9118
imp 9119 89
imp 395 9120
all 9121
imp 9122 89
imp 390 9123
imp 9124 89
imp 9125 89
imp 356 9126
imp 9127 89
imp 9128 89
all 9129
imp 9130 89
imp 9131 89
all 9132
imp 9133 89
imp 4796 4248
all 9135
imp 9136 89
imp 4792 9137
imp 9138 89
imp 9139 89
imp 356 9140
imp 9141 89
imp 9142 89
all 9143
imp 9144 89
imp 9145 89
all 9146
imp 9147 89
imp 9148 436
imp 9149 89
imp 9150 89
imp 321 9151
imp 9152 89
imp 9153 89
all 9154
imp 9155 89
imp 9156 89
all 9157
imp 9158 89
imp 1818 9159
all 9160
imp 9161 89
imp 4022 9162
imp 9163 89
imp 9164 89
imp 356 9165
imp 9166 89
imp 9167 89
all 9168
imp 9169 89
imp 9170 89
all 9171
imp 9172 89
imp 6316 848
imp 9174 89
imp 9175 89
imp 9173 9176
imp 9177 89
imp 9178 89
all 9179
imp 9180 89
imp 9181 89
all 9182
imp 9183 89
imp 9134 9184
spec 9185 112 2741
mp 9075 9186 2741
= 224 7814
imp 9188 89
all 9189
imp 9190 89
+ 7819 127
= 17 9192
imp 9193 89
all 9194
imp 9195 89
imp 9196 89
imp 9191 9197
imp 9198 89
imp 7831 9159
all 9200
imp 9201 89
imp 9199 9202
imp 9203 89
imp 9204 89
imp 356 9205
imp 9206 89
imp 9207 89
all 9208
imp 9209 89
imp 9210 89
all 9211
imp 9212 89
imp 7831 6085
all 9214
imp 9215 89
imp 7827 9216
imp 9217 89
imp 9218 89
imp 356 9219
imp 9220 89
imp 9221 89
all 9222
imp 9223 89
imp 9224 89
all 9225
imp 9226 89
= 690 8
imp 9228 89
imp 9227 9229
imp 9230 89
imp 9231 89
imp 9213 9232
imp 9233 89
imp 9234 89
all 9235
imp 9236 89
imp 9237 89
all 9238
imp 9239 89
= 224 3843
imp 9241 89
all 9242
imp 9243 89
+ 3848 127
= 17 9245
imp 9246 89
all 9247
imp 9248 89
imp 9249 89
imp 9244 9250
imp 9251 89
s 2680
* 9253 5
s 9254
= 357 9255
imp 9256 89
all 9257
imp 9258 89
* 1 9255
+ 9260 112
= 17 9261
imp 9262 89
all 9263
imp 9264 89
imp 9265 89
imp 9259 9266
imp 9267 89
= 7 3098
imp 9269 89
all 9270
imp 9271 89
imp 9272 4410
all 9273
imp 9274 89
imp 9268 9275
imp 9276 89
imp 9277 89
imp 356 9278
imp 9279 89
imp 9280 89
all 9281
imp 9282 89
imp 9283 89
all 9284
imp 9285 89
imp 9286 436
imp 9287 89
imp 9288 89
imp 321 9289
imp 9290 89
imp 9291 89
all 9292
imp 9293 89
imp 9294 89
all 9295
imp 9296 89
imp 3860 9297
all 9298
imp 9299 89
imp 9252 9300
imp 9301 89
imp 9302 89
imp 356 9303
imp 9304 89
imp 9305 89
all 9306
imp 9307 89
imp 9308 89
all 9309
imp 9310 89
+ 716 112
* 9312 9312
+ 9313 716
s 9314
* 9315 723
s 9316
= 7 9317
imp 9318 89
all 9319
imp 9320 89
* 1 9317
+ 9322 5
= 2680 9323
imp 9324 89
all 9325
imp 9326 89
imp 9327 89
imp 9321 9328
imp 9329 89
imp 9330 436
imp 9331 89
imp 9332 89
imp 321 9333
imp 9334 89
imp 9335 89
all 9336
imp 9337 89
imp 9338 89
all 9339
imp 9340 89
imp 3860 9341
all 9342
imp 9343 89
imp 3856 9344
imp 9345 89
imp 9346 89
imp 356 9347
imp 9348 89
imp 9349 89
all 9350
imp 9351 89
imp 9352 89
all 9353
imp 9354 89
= 396 8
imp 9356 89
imp 9355 9357
imp 9358 89
imp 9359 89
imp 9311 9360
imp 9361 89
imp 9362 89
all 9363
imp 9364 89
imp 9365 89
all 9366
imp 9367 89
+ 225 690
s 9369
+ 9370 1
= 9371 7814
imp 9372 89
all 9373
imp 9374 89
+ 7819 9369
= 17 9376
imp 9377 89
all 9378
imp 9379 89
imp 9380 89
imp 9375 9381
imp 9382 89
imp 9383 9202
imp 9384 89
imp 9385 89
imp 356 9386
imp 9387 89
imp 9388 89
all 9389
imp 9390 89
imp 9391 89
all 9392
imp 9393 89
+ 17 127
+ 9395 1
= 690 9396
imp 9397 89
imp 9227 9398
imp 9399 89
imp 9400 89
imp 9394 9401
imp 9402 89
imp 9403 89
all 9404
imp 9405 89
+ 5 112
spec 9366 9407 2741
+ 127 673
s 9409
+ 9410 1
= 9411 2063
imp 9412 89
all 9413
imp 9414 89
+ 2068 9409
= 17 9416
imp 9417 89
all 9418
imp 9419 89
imp 9420 89
imp 9415 9421
imp 9422 89
imp 9423 8989
imp 9424 89
imp 9425 89
imp 356 9426
imp 9427 89
imp 9428 89
all 9429
imp 9430 89
imp 9431 89
all 9432
imp 9433 89
+ 112 225
s 9435
+ 9436 1
= 9437 2063
imp 9438 89
all 9439
imp 9440 89
+ 2068 9435
= 17 9442
imp 9443 89
all 9444
imp 9445 89
imp 9446 89
imp 9441 9447
imp 9448 89
imp 9449 9003
imp 9450 89
imp 9451 89
imp 356 9452
imp 9453 89
imp 9454 89
all 9455
imp 9456 89
imp 9457 89
all 9458
imp 9459 89
+ 9407 42
= 673 9461
imp 9462 89
imp 9460 9463
imp 9464 89
imp 9465 89
imp 9434 9466
imp 9467 89
spec 9404 42 2741
imp 1818 8652
all 9470
imp 9471 89
imp 4922 9472
imp 9473 89
imp 9474 89
imp 356 9475
imp 9476 89
imp 9477 89
all 9478
imp 9479 89
imp 9480 89
all 9481
imp 9482 89
= 3828 1801
imp 9484 89
all 9485
imp 9486 89
+ 1806 225
= 17 9488
imp 9489 89
all 9490
imp 9491 89
imp 9492 89
imp 9487 9493
imp 9494 89
imp 9495 9162
imp 9496 89
imp 9497 89
imp 356 9498
imp 9499 89
imp 9500 89
all 9501
imp 9502 89
imp 9503 89
all 9504
imp 9505 89
+ 112 408
* 9507 9507
+ 9508 112
s 9509
* 9510 716
s 9511
= 7 9512
imp 9513 89
all 9514
imp 9515 89
* 1 9512
+ 9517 5
= 723 9518
imp 9519 89
all 9520
imp 9521 89
imp 9522 89
imp 9516 9523
imp 9524 89
imp 9525 436
imp 9526 89
imp 9527 89
imp 321 9528
imp 9529 89
imp 9530 89
all 9531
imp 9532 89
imp 9533 89
all 9534
imp 9535 89
imp 715 9536
all 9537
imp 9538 89
imp 711 9539
imp 9540 89
imp 9541 89
imp 356 9542
imp 9543 89
imp 9544 89
all 9545
imp 9546 89
imp 9547 89
all 9548
imp 9549 89
+ 225 112
s 9551
+ 9552 1
= 9553 7814
imp 9554 89
all 9555
imp 9556 89
+ 7819 9551
= 17 9558
imp 9559 89
all 9560
imp 9561 89
imp 9562 89
imp 9557 9563
imp 9564 89
imp 9565 9202
imp 9566 89
imp 9567 89
imp 356 9568
imp 9569 89
imp 9570 89
all 9571
imp 9572 89
imp 9573 89
all 9574
imp 9575 89
imp 9550 9576
imp 9506 9577
imp 715 9297
all 9579
imp 9580 89
imp 4948 9581
imp 9582 89
imp 9583 89
imp 356 9584
imp 9585 89
imp 9586 89
all 9587
imp 9588 89
imp 9589 89
all 9590
imp 9591 89
+ 112 613
* 9593 9593
+ 9594 112
s 9595
* 9596 723
s 9597
= 7 9598
imp 9599 89
all 9600
imp 9601 89
* 1 9598
+ 9603 5
= 2680 9604
imp 9605 89
all 9606
imp 9607 89
imp 9608 89
imp 9602 9609
imp 9610 89
imp 9611 436
imp 9612 89
imp 9613 89
imp 321 9614
imp 9615 89
imp 9616 89
all 9617
imp 9618 89
imp 9619 89
all 9620
imp 9621 89
imp 2908 9622
all 9623
imp 9624 89
imp 2904 9625
imp 9626 89
imp 9627 89
imp 356 9628
imp 9629 89
imp 9630 89
all 9631
imp 9632 89
imp 9633 89
all 9634
imp 9635 89
= 1938 3843
imp 9637 89
all 9638
imp 9639 89
+ 3848 1936
= 17 9641
imp 9642 89
all 9643
imp 9644 89
imp 9645 89
imp 9640 9646
imp 9647 89
imp 9648 9300
imp 9649 89
imp 9650 89
imp 356 9651
imp 9652 89
imp 9653 89
all 9654
imp 9655 89
imp 9656 89
all 9657
imp 9658 89
imp 9636 9659
imp 9592 9660
all 9661
s 3098
* 9663 5
s 9664
= 357 9665
imp 9666 89
all 9667
imp 9668 89
* 1 9665
+ 9670 112
= 17 9671
imp 9672 89
all 9673
imp 9674 89
imp 9675 89
imp 9669 9676
imp 9677 89
= 7 3254
imp 9679 89
all 9680
imp 9681 89
* 495 4390
s 9683
= 7 9684
imp 9685 89
all 9686
imp 9687 89
* 1 9684
+ 9689 5
= 4561 9690
imp 9691 89
all 9692
imp 9693 89
imp 9694 89
imp 9688 9695
imp 9696 89
imp 9697 436
imp 9698 89
imp 9699 89
imp 321 9700
imp 9701 89
imp 9702 89
all 9703
imp 9704 89
imp 9705 89
all 9706
imp 9707 89
imp 9682 9708
all 9709
imp 9710 89
imp 9678 9711
imp 9712 89
imp 9713 89
imp 356 9714
imp 9715 89
imp 9716 89
all 9717
imp 9718 89
imp 9719 89
all 9720
imp 9721 89
imp 9722 436
imp 9723 89
imp 9724 89
imp 321 9725
imp 9726 89
imp 9727 89
all 9728
imp 9729 89
imp 9730 89
all 9731
imp 9732 89
imp 1798 9733
all 9734
imp 9735 89
imp 1794 9736
imp 9737 89
imp 9738 89
imp 356 9739
imp 9740 89
imp 9741 89
all 9742
imp 9743 89
imp 9744 89
all 9745
imp 9746 89
imp 1958 9733
all 9748
imp 9749 89
imp 1954 9750
imp 9751 89
imp 9752 89
imp 356 9753
imp 9754 89
imp 9755 89
all 9756
imp 9757 89
imp 9758 89
all 9759
imp 9760 89
imp 8465 9761
imp 9747 9762
all 9763
all 9764
* 495 4561
s 9766
= 7 9767
imp 9768 89
all 9769
imp 9770 89
v n25
* 1 9767
+ 9773 5
= 9772 9774
imp 9775 89
all 9776
imp 9777 89
imp 9778 89
imp 9771 9779
imp 9780 89
imp 9781 436
imp 9782 89
imp 9783 89
imp 321 9784
imp 9785 89
imp 9786 89
all 9787
imp 9788 89
imp 9789 89
all 9790
imp 9791 89
imp 1818 9792
all 9793
imp 9794 89
imp 1814 9795
imp 9796 89
imp 9797 89
imp 356 9798
imp 9799 89
imp 9800 89
all 9801
imp 9802 89
imp 9803 89
all 9804
imp 9805 89
imp 9806 436
imp 9807 89
imp 9808 89
imp 321 9809
imp 9810 89
imp 9811 89
all 9812
imp 9813 89
imp 9814 89
all 9815
imp 9816 89
imp 1798 9817
all 9818
imp 9819 89
imp 1794 9820
imp 9821 89
imp 9822 89
imp 356 9823
imp 9824 89
imp 9825 89
all 9826
imp 9827 89
imp 9828 89
all 9829
imp 9830 89
imp 694 3732
all 9832
imp 9833 89
imp 1895 9834
imp 9835 89
imp 9836 89
imp 356 9837
imp 9838 89
imp 9839 89
all 9840
imp 9841 89
imp 9842 89
all 9843
imp 9844 89
imp 1958 9817
all 9846
imp 9847 89
imp 1954 9848
imp 9849 89
imp 9850 89
imp 356 9851
imp 9852 89
imp 9853 89
all 9854
imp 9855 89
imp 9856 89
all 9857
imp 9858 89
imp 9845 9859
imp 9831 9860
all 9861
all 9862
all 9863
v n26
= 9865 1826
imp 9866 89
all 9867
imp 9868 89
imp 9869 89
imp 1824 9870
imp 9871 89
imp 9872 436
imp 9873 89
imp 9874 89
imp 321 9875
imp 9876 89
imp 9877 89
all 9878
imp 9879 89
imp 9880 89
all 9881
imp 9882 89
imp 1818 9883
all 9884
imp 9885 89
imp 1814 9886
imp 9887 89
imp 9888 89
imp 356 9889
imp 9890 89
imp 9891 89
all 9892
imp 9893 89
imp 9894 89
all 9895
imp 9896 89
imp 9897 436
imp 9898 89
imp 9899 89
imp 321 9900
imp 9901 89
imp 9902 89
all 9903
imp 9904 89
imp 9905 89
all 9906
imp 9907 89
imp 1798 9908
all 9909
imp 9910 89
imp 1794 9911
imp 9912 89
imp 9913 89
imp 356 9914
imp 9915 89
imp 9916 89
all 9917
imp 9918 89
imp 9919 89
all 9920
imp 9921 89
= 3412 1903
imp 9923 89
all 9924
imp 9925 89
imp 9926 89
imp 1901 9927
imp 9928 89
imp 9929 436
imp 9930 89
imp 9931 89
imp 321 9932
imp 9933 89
imp 9934 89
all 9935
imp 9936 89
imp 9937 89
all 9938
imp 9939 89
imp 694 9940
all 9941
imp 9942 89
imp 1895 9943
imp 9944 89
imp 9945 89
imp 356 9946
imp 9947 89
imp 9948 89
all 9949
imp 9950 89
imp 9951 89
all 9952
imp 9953 89
imp 1958 9908
all 9955
imp 9956 89
imp 1954 9957
imp 9958 89
imp 9959 89
imp 356 9960
imp 9961 89
imp 9962 89
all 9963
imp 9964 89
imp 9965 89
all 9966
imp 9967 89
imp 9954 9968
imp 9922 9969
all 9970
all 9971
all 9972
all 9973
spec 1979 391 2741
spec 9974 374 9975
spec 9864 396 9976
spec 9765 690 9977
spec 9662 5 9978
spec 9578 112 9979
mp 9039 9980 2741
mp 9483 9981 2741
mp 9434 2741 9982
= 357 6020
imp 9984 89
all 9985
imp 9986 89
+ 6025 112
= 602 9988
imp 9989 89
all 9990
imp 9991 89
imp 9992 89
imp 9987 9993
imp 9994 89
= 1938 7814
imp 9996 89
all 9997
imp 9998 89
+ 7819 1936
= 17 10000
imp 10001 89
all 10002
imp 10003 89
imp 10004 89
imp 9999 10005
imp 10006 89
imp 10007 9216
imp 10008 89
imp 10009 89
imp 356 10010
imp 10011 89
imp 10012 89
all 10013
imp 10014 89
imp 10015 89
all 10016
imp 10017 89
imp 6381 10018
imp 6305 10019
imp 715 9341
all 10021
imp 10022 89
imp 4948 10023
imp 10024 89
imp 10025 89
imp 356 10026
imp 10027 89
imp 10028 89
all 10029
imp 10030 89
imp 10031 89
all 10032
imp 10033 89
+ 602 391
* 10035 10035
+ 10036 602
s 10037
* 10038 695
s 10039
= 7 10040
imp 10041 89
all 10042
imp 10043 89
* 1 10040
+ 10045 5
= 401 10046
imp 10047 89
all 10048
imp 10049 89
imp 10050 89
imp 10044 10051
imp 10052 89
imp 9648 9344
imp 10054 89
imp 10055 89
imp 356 10056
imp 10057 89
imp 10058 89
all 10059
imp 10060 89
imp 10061 89
all 10062
imp 10063 89
imp 10053 10064
imp 10034 10065
all 10066
+ 723 112
* 10068 10068
+ 10069 723
s 10070
* 10071 2680
s 10072
= 7 10073
imp 10074 89
all 10075
imp 10076 89
* 1 10073
+ 10078 5
= 3098 10079
imp 10080 89
all 10081
imp 10082 89
imp 10083 89
imp 10077 10084
imp 10085 89
imp 10086 436
imp 10087 89
imp 10088 89
imp 321 10089
imp 10090 89
imp 10091 89
all 10092
imp 10093 89
imp 10094 89
all 10095
imp 10096 89
imp 1798 10097
all 10098
imp 10099 89
imp 1794 10100
imp 10101 89
imp 10102 89
imp 356 10103
imp 10104 89
imp 10105 89
all 10106
imp 10107 89
imp 10108 89
all 10109
imp 10110 89
imp 1958 10097
all 10112
imp 10113 89
imp 1954 10114
imp 10115 89
imp 10116 89
imp 356 10117
imp 10118 89
imp 10119 89
all 10120
imp 10121 89
imp 10122 89
all 10123
imp 10124 89
imp 5534 10125
imp 10111 10126
all 10127
all 10128
* 1110 3098
s 10130
= 7 10131
imp 10132 89
all 10133
imp 10134 89
* 1 10131
+ 10136 5
= 3254 10137
imp 10138 89
all 10139
imp 10140 89
imp 10141 89
imp 10135 10142
imp 10143 89
imp 10144 436
imp 10145 89
imp 10146 89
imp 321 10147
imp 10148 89
imp 10149 89
all 10150
imp 10151 89
imp 10152 89
all 10153
imp 10154 89
imp 1798 10155
all 10156
imp 10157 89
imp 1794 10158
imp 10159 89
imp 10160 89
imp 356 10161
imp 10162 89
imp 10163 89
all 10164
imp 10165 89
imp 10166 89
all 10167
imp 10168 89
* 2023 408
s 10170
= 7 10171
imp 10172 89
all 10173
imp 10174 89
* 1 10171
+ 10176 5
= 613 10177
imp 10178 89
all 10179
imp 10180 89
imp 10181 89
imp 10175 10182
imp 10183 89
imp 1958 10155
all 10185
imp 10186 89
imp 1954 10187
imp 10188 89
imp 10189 89
imp 356 10190
imp 10191 89
imp 10192 89
all 10193
imp 10194 89
imp 10195 89
all 10196
imp 10197 89
imp 10184 10198
imp 10169 10199
all 10200
all 10201
all 10202
= 3412 1988
imp 10204 89
all 10205
imp 10206 89
imp 10207 89
imp 1986 10208
imp 10209 89
imp 10210 436
imp 10211 89
imp 10212 89
imp 321 10213
imp 10214 89
imp 10215 89
all 10216
imp 10217 89
imp 10218 89
all 10219
imp 10220 89
imp 1798 10221
all 10222
imp 10223 89
imp 1794 10224
imp 10225 89
imp 10226 89
imp 356 10227
imp 10228 89
imp 10229 89
all 10230
imp 10231 89
imp 10232 89
all 10233
imp 10234 89
= 716 2031
imp 10236 89
all 10237
imp 10238 89
imp 10239 89
imp 2029 10240
imp 10241 89
imp 1958 10221
all 10243
imp 10244 89
imp 1954 10245
imp 10246 89
imp 10247 89
imp 356 10248
imp 10249 89
imp 10250 89
all 10251
imp 10252 89
imp 10253 89
all 10254
imp 10255 89
imp 10242 10256
imp 10235 10257
all 10258
all 10259
all 10260
all 10261
spec 2059 391 2741
spec 10262 374 10263
spec 10203 396 10264
spec 10129 690 10265
spec 10067 1 10266
spec 10020 17 10267
mp 6289 10268 2741
mp 9995 10269 2741
mp 9460 2741 10270
= 690 1
+ 1 225
+ 9395 9407
= 10273 10274
= 1 673
refl 225
law 10277
subst 10276 225 8 2741 10278
= 19 10274
subst 4677 127 4675 2741 4679
+ 18 1936
= 10282 1
+ 17 112
+ 5 10284
+ 1 10285
= 1 10274
= 10274 1
+ 1 10284
+ 5 10289
+ 112 8
+ 5 113
= 10291 10292
all 10293
spec 34 5 2741
spec 10294 1 10295
spec 32 10284 10296
+ 112 42
+ 5 10298
+ 127 9407
+ 17 10300
= 10301 25
= 10300 1
+ 1 4675
+ 5 1936
= 10305 8
+ 1 127
= 128 10307
spec 15 112 2741
spec 10308 17 10309
refl 10304
law 10311
subst 10306 4675 10284 10310 10312
+ 127 8
+ 5 128
= 10314 10315
+ 225 8
+ 225 1
+ 5 10318
= 10317 10319
all 10320
spec 34 112 2741
spec 10321 1 10322
spec 10316 17 10323
subst 10303 10304 10289 10313 10324
refl 10299
law 10326
subst 10302 10298 10289 10325 10327
+ 17 128
= 9396 10329
= 159 10291
all 10331
spec 23 5 2741
spec 10332 112 10333
spec 10330 42 10334
subst 10288 10299 10290 10328 10335
subst 10288 10290 10286 10297 10336
refl 9461
law 10338
subst 10287 9461 10286 10337 10339
+ 13 10284
+ 5 17
+ 10342 1
= 10343 31
spec 23 1 2741
spec 22 5 10345
spec 10344 10284 10346
+ 13 4675
+ 10342 1936
= 10349 10343
refl 10348
law 10351
subst 10350 4675 10284 10310 10352
+ 1 1936
= 10282 10354
= 25 42
spec 15 5 2741
spec 10356 1 10357
+ 8 4675
refl 10359
law 10360
subst 10355 8 13 10358 10361
subst 10283 10348 10341 10353 10362
subst 10283 10341 10286 10347 10363
subst 10283 10286 9461 10340 10364
subst 10280 4675 127 10281 10365
subst 10275 8 225 10279 10366
subst 10272 2281 9461 10367 2741
mp 9462 10271 10368
intro 10369
mp 9465 9983 10370
intro 10371
mp 9468 9469 10372
intro 10373
mp 9406 9408 10374
intro 10375
intro 10376
mp 6605 2741 2741
intro 10378
intro 10379
mp 9040 2741 10380
intro 10381
dne 10382
mp 6605 10377 10383
intro 10384
mp 6289 2741 2741
intro 10386
intro 10387
mp 9040 2741 10388
intro 10389
dne 10390
mp 6289 10385 10391
intro 10392
mp 9041 2741 2741
intro 10394
intro 10395
mp 9043 2741 10396
intro 10397
dne 10398
mp 9041 10393 10399
intro 10400
mp 9039 2741 2741
intro 10402
intro 10403
mp 9043 2741 10404
intro 10405
dne 10406
mp 9039 10401 10407
intro 10408
mp 9044 10409 2741
mp 9368 2741 10410
intro 10411
gen 10412
mp 9046 2741 10413
intro 10414
dne 10415
mp 9240 2741 10416
intro 10417
gen 10418
mp 9049 9187 10419
intro 10420
dne 10421
intro 10422
mp 847 2741 2741
intro 10424
intro 10425
mp 5579 2741 10426
intro 10427
dne 10428
mp 847 10423 10429
intro 10430
mp 5579 2741 7001
intro 10432
dne 10433
mp 5578 10431 10434
intro 10435
mp 5580 2741 2741
intro 10437
intro 10438
mp 8546 2741 10439
intro 10440
dne 10441
mp 5580 10436 10442
intro 10443
mp 8545 2741 2741
intro 10445
intro 10446
mp 8546 2741 10447
intro 10448
dne 10449
mp 8545 10444 10450
intro 10451
mp 8547 10452 2741
mp 9025 2741 10453
intro 10454
gen 10455
mp 8549 2741 10456
intro 10457
dne 10458
mp 8949 2741 10459
intro 10460
gen 10461
mp 8552 8873 10462
intro 10463
dne 10464
intro 10465
mp 7802 2741 10426
intro 10467
dne 10468
mp 847 10466 10469
intro 10470
mp 7801 2741 2741
intro 10472
intro 10473
mp 7802 2741 10474
intro 10475
dne 10476
mp 7801 10471 10477
intro 10478
mp 7803 2741 2741
intro 10480
intro 10481
mp 7805 2741 10482
intro 10483
dne 10484
mp 7803 10479 10485
intro 10486
mp 7775 2741 2741
intro 10488
intro 10489
mp 7805 2741 10490
intro 10491
dne 10492
mp 7775 10487 10493
intro 10494
mp 7806 10495 2741
mp 8501 2741 10496
intro 10497
gen 10498
mp 7808 2741 10499
intro 10500
dne 10501
mp 8439 2741 10502
intro 10503
gen 10504
mp 7811 8366 10505
intro 10506
dne 10507
intro 10508
gen 10509
intro 10510
gen 10511
mp 7277 7736 10512
gen 10513
gen 10514
gen 10515
mp 2180 7222 10516
intro 10517
s 2281
+ 10519 1
= 10520 3028
imp 10521 89
all 10522
imp 10523 89
+ 3033 2281
= 17 10525
imp 10526 89
all 10527
imp 10528 89
imp 10529 89
imp 10524 10530
imp 10531 89
imp 10532 5508
imp 10533 89
imp 10534 89
imp 356 10535
imp 10536 89
imp 10537 89
all 10538
imp 10539 89
imp 10540 89
all 10541
imp 10542 89
s 5477
+ 10544 1
= 10545 5909
imp 10546 89
all 10547
imp 10548 89
+ 5914 5477
= 17 10550
imp 10551 89
all 10552
imp 10553 89
imp 10554 89
imp 10549 10555
imp 10556 89
imp 10557 5929
imp 10558 89
imp 10559 89
imp 356 10560
imp 10561 89
imp 10562 89
all 10563
imp 10564 89
imp 10565 89
all 10566
imp 10567 89
= 169 375
imp 10569 89
all 10570
imp 10571 89
= 7 1551
imp 10573 89
all 10574
imp 10575 89
* 1 1551
+ 10577 5
= 673 10578
imp 10579 89
all 10580
imp 10581 89
imp 10582 89
imp 10576 10583
imp 10584 89
imp 10585 292
imp 10572 10586
all 10587
all 10588
imp 10589 89
imp 10557 10590
imp 10591 89
imp 10592 89
all 10593
imp 10594 89
imp 10595 89
all 10596
= 169 586
imp 10598 89
all 10599
imp 10600 89
imp 1681 292
imp 10601 10602
all 10603
all 10604
imp 10605 89
imp 5956 10606
imp 10607 89
imp 10608 89
all 10609
imp 10610 89
imp 10611 89
all 10612
imp 10613 89
= 374 1755
imp 10615 89
all 10616
imp 10617 89
imp 10618 89
imp 1753 10619
imp 10620 89
imp 10621 292
imp 1747 10622
all 10623
all 10624
imp 10625 89
imp 928 10626
imp 10627 89
imp 10628 89
all 10629
imp 10630 89
imp 10631 89
all 10632
imp 10633 89
all 10634
all 10635
spec 1778 5 2741
spec 10636 1 10637
spec 1776 223 10638
spec 10614 4675 10639
s 5560
+ 10641 1
= 10642 5943
imp 10643 89
all 10644
imp 10645 89
+ 5948 5560
= 17 10647
imp 10648 89
all 10649
imp 10650 89
imp 10651 89
imp 10646 10652
imp 10653 89
imp 10654 5963
imp 10655 89
imp 10656 89
imp 356 10657
imp 10658 89
imp 10659 89
all 10660
imp 10661 89
imp 10662 89
all 10663
imp 10664 89
s 5878
+ 10666 1
= 10667 7280
imp 10668 89
all 10669
imp 10670 89
+ 7285 5878
= 17 10672
imp 10673 89
all 10674
imp 10675 89
imp 10676 89
imp 10671 10677
imp 10678 89
imp 10679 8927
imp 10680 89
imp 10681 89
imp 356 10682
imp 10683 89
imp 10684 89
all 10685
imp 10686 89
imp 10687 89
all 10688
imp 10689 89
= 112 349
imp 10691 89
all 10692
imp 10693 89
imp 10694 89
imp 347 10695
imp 10696 89
= 112 10647
imp 10698 89
all 10699
imp 10700 89
imp 10701 89
imp 10646 10702
imp 10703 89
= 673 428
imp 10705 89
all 10706
imp 10707 89
imp 10708 89
imp 426 10709
imp 10710 89
imp 10711 89
imp 5534 10712
imp 10713 89
imp 10714 89
imp 7153 10715
imp 10716 89
imp 10717 89
all 10718
imp 10719 89
imp 10720 89
all 10721
imp 10722 89
imp 5960 10723
all 10724
imp 10725 89
imp 10704 10726
imp 10727 89
imp 10728 89
imp 10697 10729
imp 10730 89
imp 10731 89
all 10732
imp 10733 89
spec 10688 5 2741
spec 10732 1 2741
= 341 783
imp 10737 89
all 10738
imp 10739 89
= 341 1173
imp 10741 89
all 10742
imp 10743 89
* 51 127
s 10745
= 7 10746
imp 10747 89
all 10748
imp 10749 89
* 1 10746
+ 10751 5
= 225 10752
imp 10753 89
all 10754
imp 10755 89
imp 10756 89
imp 10750 10757
imp 10758 89
imp 10759 7117
imp 10744 10760
spec 10588 0 2741
spec 10761 0 10762
spec 1171 673 2741
mp 10740 10763 10764
mp 6732 10765 2741
mp 356 2741 10766
mp 10557 2741 2741
= 1 690
imp 10769 89
imp 5451 6763
imp 10771 89
imp 10772 89
imp 6747 10773
imp 10774 89
imp 10775 89
all 10776
imp 10777 89
imp 10778 89
all 10779
imp 5534 6816
imp 10781 89
imp 10782 89
imp 6800 10783
imp 10784 89
imp 10785 89
all 10786
imp 10787 89
imp 10788 89
all 10789
imp 10790 89
imp 1192 10791
spec 10792 1 2741
mp 802 10793 2741
* 223 225
s 10795
= 169 10796
imp 10797 89
all 10798
imp 10799 89
* 1 10796
+ 10801 17
= 673 10802
imp 10803 89
all 10804
imp 10805 89
imp 10806 89
imp 10800 10807
imp 10808 89
+ 695 127
* 10810 10810
+ 10811 695
s 10812
* 10813 401
s 10814
= 7 10815
imp 10816 89
all 10817
imp 10818 89
* 1 10815
+ 10820 5
= 408 10821
imp 10822 89
all 10823
imp 10824 89
imp 10825 89
imp 10819 10826
imp 10827 89
* 566 225
s 10829
= 419 10830
imp 10831 89
all 10832
imp 10833 89
* 1 10830
+ 10835 18
= 673 10836
imp 10837 89
all 10838
imp 10839 89
imp 10840 89
imp 10834 10841
imp 10842 89
imp 10843 89
imp 10828 10844
imp 10845 89
imp 10846 89
imp 10809 10847
imp 10848 89
imp 10849 89
all 10850
imp 10851 89
imp 10852 89
all 10853
imp 10854 89
* 226 673
s 10856
= 169 10857
imp 10858 89
all 10859
imp 10860 89
* 1 10857
+ 10862 17
= 690 10863
imp 10864 89
all 10865
imp 10866 89
imp 10867 89
imp 10861 10868
imp 10869 89
+ 401 225
* 10871 10871
+ 10872 401
s 10873
* 10874 408
s 10875
= 7 10876
imp 10877 89
all 10878
imp 10879 89
* 1 10876
+ 10881 5
= 613 10882
imp 10883 89
all 10884
imp 10885 89
imp 10886 89
imp 10880 10887
imp 10888 89
* 1939 673
s 10890
= 419 10891
imp 10892 89
all 10893
imp 10894 89
* 1 10891
+ 10896 18
= 690 10897
imp 10898 89
all 10899
imp 10900 89
imp 10901 89
imp 10895 10902
imp 10903 89
imp 10904 89
imp 10889 10905
imp 10906 89
imp 10907 89
imp 10870 10908
imp 10909 89
imp 10910 89
all 10911
imp 10912 89
imp 10913 89
all 10914
imp 10915 89
= 357 10796
imp 10917 89
all 10918
imp 10919 89
+ 10801 112
= 673 10921
imp 10922 89
all 10923
imp 10924 89
imp 10925 89
imp 10920 10926
imp 10927 89
s 135
+ 10929 1
= 10930 10830
imp 10931 89
all 10932
imp 10933 89
+ 10835 135
= 673 10935
imp 10936 89
all 10937
imp 10938 89
imp 10939 89
imp 10934 10940
imp 10941 89
imp 10942 89
imp 10828 10943
imp 10944 89
imp 10945 89
imp 10928 10946
imp 10947 89
imp 10948 89
all 10949
imp 10950 89
spec 10914 5 2741
spec 10949 1 2741
= 357 586
imp 10954 89
all 10955
imp 10956 89
= 224 1799
imp 10958 89
all 10959
imp 10960 89
* 223 690
s 10962
= 7 10963
imp 10964 89
all 10965
imp 10966 89
* 1 10963
+ 10968 5
= 396 10969
imp 10970 89
all 10971
imp 10972 89
imp 10973 89
imp 10967 10974
imp 10975 89
= 7 10796
imp 10977 89
all 10978
imp 10979 89
+ 10801 5
= 673 10981
imp 10982 89
all 10983
imp 10984 89
imp 10985 89
imp 10980 10986
imp 10987 89
imp 10976 10988
imp 10961 10989
= 169 696
imp 10991 89
all 10992
imp 10993 89
* 168 396
s 10995
= 7 10996
imp 10997 89
all 10998
imp 10999 89
* 1 10996
+ 11001 5
= 374 11002
imp 11003 89
all 11004
imp 11005 89
imp 11006 89
imp 11000 11007
imp 11008 89
imp 11009 1681
imp 10994 11010
all 11011
spec 11012 17 2741
spec 10990 5 11013
mp 10957 11014 2741
mp 6747 11015 2741
mp 321 2741 11016
mp 5451 2741 2741
+ 420 1
= 11019 586
imp 11020 89
all 11021
imp 11022 89
+ 566 1
= 11024 1799
imp 11025 89
all 11026
imp 11027 89
* 566 690
s 11029
= 7 11030
imp 11031 89
all 11032
imp 11033 89
* 1 11030
+ 11035 5
= 396 11036
imp 11037 89
all 11038
imp 11039 89
imp 11040 89
imp 11034 11041
imp 11042 89
= 7 10830
imp 11044 89
all 11045
imp 11046 89
+ 10835 5
= 673 11048
imp 11049 89
all 11050
imp 11051 89
imp 11052 89
imp 11047 11053
imp 11054 89
imp 11043 11055
imp 11028 11056
spec 11012 168 2741
spec 11057 8 11058
= 357 391
imp 11060 89
all 11061
imp 11062 89
= 224 5
imp 11064 89
all 11065
imp 11066 89
= 11024 6
imp 11068 89
all 11069
imp 11070 89
imp 11067 11071
spec 175 168 2741
spec 11072 374 11073
mp 11063 11074 2741
mp 11023 11059 11075
mp 6762 11076 2741
mp 435 11018 11077
intro 11078
mp 5453 11017 11079
intro 11080
mp 5456 10953 11081
intro 11082
mp 10951 10952 11083
intro 11084
intro 11085
mp 6762 2741 2741
intro 11087
intro 11088
mp 10771 2741 11089
intro 11090
dne 11091
mp 6762 11086 11092
intro 11093
intro 11018
intro 11095
mp 10771 2741 11096
intro 11097
dne 11098
mp 5451 11094 11099
intro 11100
mp 10772 2741 2741
intro 11102
intro 11103
mp 10774 2741 11104
intro 11105
dne 11106
mp 10772 11101 11107
intro 11108
mp 6747 2741 2741
intro 11110
intro 11111
mp 10774 2741 11112
intro 11113
dne 11114
mp 6747 11109 11115
intro 11116
mp 10775 11117 2741
mp 10916 2741 11118
intro 11119
gen 11120
mp 10777 2741 11121
intro 11122
dne 11123
mp 10855 2741 11124
intro 11125
gen 11126
mp 10780 10794 11127
intro 11128
dne 11129
intro 11130
= 8 396
imp 11132 89
all 11133
imp 11134 89
spec 210 1 2741
spec 209 690 11136
spec 1458 1 2741
spec 1457 690 11138
mp 5926 11139 2741
mp 11135 11137 11140
mp 10770 11141 2741
mp 802 11131 11142
mp 5462 2741 11143
intro 11144
= 169 1554
imp 11146 89
all 11147
imp 11148 89
* 1 1554
+ 11150 17
= 673 11151
imp 11152 89
all 11153
imp 11154 89
imp 11155 89
imp 11149 11156
imp 11157 89
* 420 225
s 11159
= 419 11160
imp 11161 89
all 11162
imp 11163 89
* 1 11160
+ 11165 18
= 673 11166
imp 11167 89
all 11168
imp 11169 89
imp 11170 89
imp 11164 11171
imp 11172 89
imp 11173 89
imp 5534 11174
imp 11175 89
imp 11176 89
imp 11158 11177
imp 11178 89
imp 11179 89
all 11180
imp 11181 89
imp 11182 89
all 11183
imp 11184 89
subst 2598 1 690 2741 2748
+ 1173 1
* 375 112
s 11188
= 11187 11189
imp 11190 89
all 11191
imp 11192 89
* 1 11189
+ 11194 396
= 127 11195
imp 11196 89
all 11197
imp 11198 89
imp 11199 89
imp 11193 11200
imp 11201 89
+ 396 5
s 11203
+ 11204 1
* 7278 112
s 11206
= 11205 11207
imp 11208 89
all 11209
imp 11210 89
* 1 11207
+ 11212 11203
= 127 11213
imp 11214 89
all 11215
imp 11216 89
imp 11217 89
imp 11211 11218
imp 11219 89
imp 11220 89
imp 6381 11221
imp 11222 89
imp 11223 89
imp 11202 11224
imp 11225 89
imp 11226 89
all 11227
imp 11228 89
* 586 127
s 11230
= 169 11231
imp 11232 89
all 11233
imp 11234 89
* 1 11231
+ 11236 17
= 225 11237
imp 11238 89
all 11239
imp 11240 89
imp 11241 89
imp 11235 11242
imp 11243 89
* 2061 127
s 11245
= 419 11246
imp 11247 89
all 11248
imp 11249 89
* 1 11246
+ 11251 18
= 225 11252
imp 11253 89
all 11254
imp 11255 89
imp 11256 89
imp 11250 11257
imp 11258 89
imp 11259 89
imp 10053 11260
imp 11261 89
imp 11262 89
imp 11244 11263
imp 11264 89
imp 11265 89
all 11266
imp 11267 89
imp 11268 89
spec 11269 673 2741
* 1173 17
s 11271
= 4711 11272
imp 11273 89
all 11274
imp 11275 89
* 1 11272
+ 11277 690
= 112 11278
imp 11279 89
all 11280
imp 11281 89
imp 11282 89
imp 11276 11283
imp 11284 89
= 4684 6020
imp 11286 89
all 11287
imp 11288 89
+ 6025 673
= 602 11290
imp 11291 89
all 11292
imp 11293 89
imp 11294 89
imp 11289 11295
imp 11296 89
* 5941 17
s 11298
= 10642 11299
imp 11300 89
all 11301
imp 11302 89
* 1 11299
+ 11304 5560
= 112 11305
imp 11306 89
all 11307
imp 11308 89
imp 11309 89
imp 11303 11310
imp 11311 89
imp 11312 89
imp 11297 11313
imp 11314 89
imp 11315 89
imp 11285 11316
imp 11317 89
spec 11227 225 2741
* 1173 127
s 11320
= 4711 11321
imp 11322 89
all 11323
imp 11324 89
* 1 11321
+ 11326 690
= 225 11327
imp 11328 89
all 11329
imp 11330 89
imp 11331 89
imp 11325 11332
imp 11333 89
= 11187 1173
imp 11335 89
all 11336
imp 11337 89
+ 375 1
= 11339 375
imp 11340 89
all 11341
imp 11342 89
* 375 225
s 11344
= 7 11345
imp 11346 89
all 11347
imp 11348 89
* 1 11345
+ 11350 5
= 673 11351
imp 11352 89
all 11353
imp 11354 89
imp 11355 89
imp 11349 11356
imp 11357 89
= 7 11189
imp 11359 89
all 11360
imp 11361 89
+ 11194 5
= 127 11363
imp 11364 89
all 11365
imp 11366 89
imp 11367 89
imp 11362 11368
imp 11369 89
imp 11358 11370
imp 11343 11371
= 225 1722
imp 11373 89
all 11374
imp 11375 89
imp 11376 89
imp 1720 11377
imp 11378 89
imp 1681 11379
imp 10601 11380
all 11381
spec 11382 690 2741
spec 11372 673 11383
spec 92 783 2741
mp 11338 11384 11385
mp 11334 11386 2741
mp 11285 2741 11387
mp 11297 2741 2741
mp 11312 11389 2741
intro 11390
mp 11315 11388 11391
intro 11392
mp 11318 11319 11393
intro 11394
mp 11229 11270 11395
intro 11396
subst 11185 690 1 11186 11397
mp 5462 2741 11398
intro 11399
mp 10770 11145 11400
intro 11401
dne 11402
intro 11403
gen 11404
mp 5928 10768 11405
intro 11406
mp 10559 10767 11407
intro 11408
mp 10562 10736 11409
intro 11410
mp 10734 10735 11411
intro 11412
intro 11413
mp 10589 2741 2741
intro 11415
intro 11416
mp 10591 2741 11417
intro 11418
dne 11419
mp 10589 11414 11420
intro 11421
intro 10768
intro 11423
mp 10591 2741 11424
intro 11425
dne 11426
mp 10557 11422 11427
intro 11428
mp 10592 11429 2741
mp 10690 2741 11430
intro 11431
gen 11432
mp 10594 2741 11433
intro 11434
dne 11435
mp 10665 2741 11436
intro 11437
gen 11438
mp 10597 10640 11439
intro 11440
dne 11441
intro 11442
mp 2008 2741 2741
intro 11444
intro 11445
mp 2010 2741 11446
intro 11447
dne 11448
mp 2008 11443 11449
intro 11450
mp 1794 2741 2741
intro 11452
intro 11453
mp 2010 2741 11454
intro 11455
dne 11456
mp 1794 11451 11457
intro 11458
mp 2011 2741 2741
intro 11460
intro 11461
mp 2013 2741 11462
intro 11463
dne 11464
mp 2011 11459 11465
intro 11466
mp 2013 2741 7062
intro 11468
dne 11469
mp 356 11467 11470
intro 11471
mp 2014 11472 2741
mp 10568 2741 11473
intro 11474
gen 11475
mp 2016 2741 11476
intro 11477
dne 11478
mp 10543 2741 11479
intro 11480
gen 11481
mp 2019 2741 11482
intro 11483
dne 11484
intro 11485
intro 11486
gen 11487
gen 11488
gen 11489
gen 11490
gen 11491
gen 11492
mp 2060 10518 11493
intro 11494
imp 10532 7251
imp 11496 89
imp 11497 89
imp 356 11498
imp 11499 89
imp 11500 89
all 11501
imp 11502 89
imp 11503 89
all 11504
imp 11505 89
imp 10557 8406
imp 11507 89
imp 11508 89
imp 356 11509
imp 11510 89
imp 11511 89
all 11512
imp 11513 89
imp 11514 89
all 11515
imp 11516 89
imp 10654 8479
imp 11518 89
imp 11519 89
imp 356 11520
imp 11521 89
imp 11522 89
all 11523
imp 11524 89
imp 11525 89
all 11526
imp 11527 89
imp 10679 8913
imp 11529 89
imp 11530 89
imp 356 11531
imp 11532 89
imp 11533 89
all 11534
imp 11535 89
imp 11536 89
all 11537
imp 11538 89
imp 8465 10712
imp 11540 89
imp 11541 89
imp 7153 11542
imp 11543 89
imp 11544 89
all 11545
imp 11546 89
imp 11547 89
all 11548
imp 11549 89
imp 5960 11550
all 11551
imp 11552 89
imp 10704 11553
imp 11554 89
imp 11555 89
imp 10697 11556
imp 11557 89
imp 11558 89
all 11559
imp 11560 89
spec 11537 5 2741
spec 11559 1 2741
imp 8392 6763
imp 11564 89
imp 11565 89
imp 6747 11566
imp 11567 89
imp 11568 89
all 11569
imp 11570 89
imp 11571 89
all 11572
imp 8465 6816
imp 11574 89
imp 11575 89
imp 6800 11576
imp 11577 89
imp 11578 89
all 11579
imp 11580 89
imp 11581 89
all 11582
imp 11583 89
imp 1192 11584
spec 11585 1 2741
mp 802 11586 2741
* 806 2680
s 11588
= 7 11589
imp 11590 89
all 11591
imp 11592 89
* 1 11589
+ 11594 5
= 3098 11595
imp 11596 89
all 11597
imp 11598 89
imp 11599 89
imp 11593 11600
imp 11601 89
imp 11602 436
imp 11603 89
imp 11604 89
imp 321 11605
imp 11606 89
imp 11607 89
all 11608
imp 11609 89
imp 11610 89
all 11611
imp 11612 89
imp 3091 11613
all 11614
imp 11615 89
imp 3087 11616
imp 11617 89
imp 11618 89
imp 356 11619
imp 11620 89
imp 11621 89
all 11622
imp 11623 89
imp 11624 89
all 11625
imp 11626 89
imp 11627 10844
imp 11628 89
imp 11629 89
imp 10809 11630
imp 11631 89
imp 11632 89
all 11633
imp 11634 89
imp 11635 89
all 11636
imp 11637 89
* 1351 3098
s 11639
= 7 11640
imp 11641 89
all 11642
imp 11643 89
* 1 11640
+ 11645 5
= 3254 11646
imp 11647 89
all 11648
imp 11649 89
imp 11650 89
imp 11644 11651
imp 11652 89
imp 11653 436
imp 11654 89
imp 11655 89
imp 321 11656
imp 11657 89
imp 11658 89
all 11659
imp 11660 89
imp 11661 89
all 11662
imp 11663 89
imp 3247 11664
all 11665
imp 11666 89
imp 3243 11667
imp 11668 89
imp 11669 89
imp 356 11670
imp 11671 89
imp 11672 89
all 11673
imp 11674 89
imp 11675 89
all 11676
imp 11677 89
imp 11678 10905
imp 11679 89
imp 11680 89
imp 10870 11681
imp 11682 89
imp 11683 89
all 11684
imp 11685 89
imp 11686 89
all 11687
imp 11688 89
imp 11627 10943
imp 11690 89
imp 11691 89
imp 10928 11692
imp 11693 89
imp 11694 89
all 11695
imp 11696 89
spec 11687 5 2741
spec 11695 1 2741
mp 8392 2741 2741
mp 435 11700 11077
intro 11701
mp 8394 11017 11702
intro 11703
mp 8397 11699 11704
intro 11705
mp 11697 11698 11706
intro 11707
intro 11708
mp 11564 2741 11089
intro 11710
dne 11711
mp 6762 11709 11712
intro 11713
intro 11700
intro 11715
mp 11564 2741 11716
intro 11717
dne 11718
mp 8392 11714 11719
intro 11720
mp 11565 2741 2741
intro 11722
intro 11723
mp 11567 2741 11724
intro 11725
dne 11726
mp 11565 11721 11727
intro 11728
mp 11567 2741 11112
intro 11730
dne 11731
mp 6747 11729 11732
intro 11733
mp 11568 11734 2741
mp 11689 2741 11735
intro 11736
gen 11737
mp 11570 2741 11738
intro 11739
dne 11740
mp 11638 2741 11741
intro 11742
gen 11743
mp 11573 11587 11744
intro 11745
dne 11746
intro 11747
mp 802 11748 11142
mp 8403 2741 11749
intro 11750
imp 8465 11174
imp 11752 89
imp 11753 89
imp 11158 11754
imp 11755 89
imp 11756 89
all 11757
imp 11758 89
imp 11759 89
all 11760
imp 11761 89
imp 9550 11221
imp 11763 89
imp 11764 89
imp 11202 11765
imp 11766 89
imp 11767 89
all 11768
imp 11769 89
imp 9636 11260
imp 11771 89
imp 11772 89
imp 11244 11773
imp 11774 89
imp 11775 89
all 11776
imp 11777 89
imp 11778 89
spec 11779 673 2741
= 11187 1801
imp 11781 89
all 11782
imp 11783 89
+ 1806 396
= 17 11785
imp 11786 89
all 11787
imp 11788 89
imp 11789 89
imp 11784 11790
imp 11791 89
imp 11792 9472
imp 11793 89
imp 11794 89
imp 356 11795
imp 11796 89
imp 11797 89
all 11798
imp 11799 89
imp 11800 89
all 11801
imp 11802 89
imp 11803 11313
imp 11804 89
imp 11805 89
imp 11285 11806
imp 11807 89
spec 11768 225 2741
mp 11803 2741 2741
mp 11312 11810 2741
intro 11811
mp 11805 11388 11812
intro 11813
mp 11808 11809 11814
intro 11815
mp 11770 11780 11816
intro 11817
subst 11762 690 1 11186 11818
mp 8403 2741 11819
intro 11820
mp 10770 11751 11821
intro 11822
dne 11823
intro 11824
gen 11825
mp 8405 10768 11826
intro 11827
mp 11508 10767 11828
intro 11829
mp 11511 11563 11830
intro 11831
mp 11561 11562 11832
intro 11833
intro 11834
mp 10589 11835 11420
intro 11836
mp 10557 11837 11427
intro 11838
mp 10592 11839 2741
mp 11539 2741 11840
intro 11841
gen 11842
mp 10594 2741 11843
intro 11844
dne 11845
mp 11528 2741 11846
intro 11847
gen 11848
mp 10597 10640 11849
intro 11850
dne 11851
intro 11852
mp 1871 2741 2741
intro 11854
intro 11855
mp 1873 2741 11856
intro 11857
dne 11858
mp 1871 11853 11859
intro 11860
mp 1873 2741 11454
intro 11862
dne 11863
mp 1794 11861 11864
intro 11865
mp 1874 2741 2741
intro 11867
intro 11868
mp 1876 2741 11869
intro 11870
dne 11871
mp 1874 11866 11872
intro 11873
mp 1876 2741 7062
intro 11875
dne 11876
mp 356 11874 11877
intro 11878
mp 1877 11879 2741
mp 11517 2741 11880
intro 11881
gen 11882
mp 1879 2741 11883
intro 11884
dne 11885
mp 11506 2741 11886
intro 11887
gen 11888
mp 1882 2741 11889
intro 11890
dne 11891
intro 11892
intro 11893
gen 11894
gen 11895
gen 11896
gen 11897
gen 11898
gen 11899
mp 1980 11495 11900
intro 11901
imp 1538 1474
imp 1435 11903
all 11904
+ 225 17
+ 11906 1
= 11907 5
imp 11908 89
all 11909
imp 11910 89
imp 11911 89
imp 11905 11912
imp 11913 89
imp 11914 89
imp 1435 11915
imp 11916 89
imp 11917 89
all 11918
+ 1261 1
= 11920 5
imp 11921 89
all 11922
imp 11923 89
imp 11924 89
imp 1477 11925
imp 11926 89
imp 11927 89
imp 1435 11928
imp 11929 89
imp 11930 89
all 11931
imp 11932 89
spec 1487 113 2741
spec 11933 5 11934
= 169 690
imp 11936 89
all 11937
imp 11938 89
imp 11009 292
imp 11939 11940
all 11941
all 11942
imp 11943 89
imp 1794 11944
imp 11945 89
imp 11946 89
all 11947
imp 11948 89
imp 11949 89
all 11950
imp 11951 89
imp 1762 1729
imp 1747 11953
all 11954
all 11955
imp 11956 89
all 11957
= 10318 5
imp 11959 89
all 11960
imp 11961 89
= 8 225
imp 11963 89
all 11964
imp 11965 89
imp 11966 1474
imp 1435 11967
all 11968
+ 673 1
= 11970 5
imp 11971 89
all 11972
imp 11973 89
imp 11009 1729
imp 11939 11975
all 11976
all 11977
imp 11978 89
all 11979
imp 11980 89
imp 11974 11981
imp 11969 11982
imp 1435 11983
= 6830 5
imp 11985 89
all 11986
imp 11987 89
* 168 374
s 11989
= 7 11990
imp 11991 89
all 11992
imp 11993 89
* 1 11990
+ 11995 5
= 391 11996
imp 11997 89
all 11998
imp 11999 89
imp 12000 89
imp 11994 12001
imp 12002 89
imp 12003 1729
imp 1666 12004
all 12005
all 12006
imp 12007 89
all 12008
imp 12009 89
imp 11988 12010
imp 1477 12011
imp 1435 12012
all 12013
= 602 1674
imp 12015 89
all 12016
imp 12017 89
imp 12018 89
imp 1672 12019
imp 12020 89
imp 12021 1729
imp 1666 12022
all 12023
all 12024
imp 12025 89
all 12026
imp 12027 89
imp 6843 12028
imp 1477 12029
imp 1435 12030
all 12031
all 12032
spec 1742 127 2741
spec 12033 112 12034
spec 12014 17 12035
spec 11984 1 12036
mp 1435 12037 2741
mp 11905 12038 2741
= 10318 11906
imp 12040 89
all 12041
imp 12042 89
= 11970 1261
imp 12044 89
all 12045
imp 12046 89
imp 11924 11974
imp 12047 12048
= 6830 17
imp 12050 89
all 12051
imp 12052 89
imp 108 11988
imp 12053 12054
all 12055
+ 127 5
spec 125 127 2741
spec 12056 12057 12058
spec 12049 1 12059
= 12057 12057
spec 12041 5 2741
refl 12057
law 12063
mp 12061 12062 12064
intro 12065
mp 12043 12060 12066
mp 11911 12067 2741
mp 11962 12039 12068
= 3828 676
imp 12070 89
all 12071
imp 12072 89
+ 681 225
= 17 12074
imp 12075 89
all 12076
imp 12077 89
imp 12078 89
imp 12073 12079
imp 12080 89
imp 12003 292
imp 6838 12082
all 12083
all 12084
imp 12085 89
imp 12081 12086
imp 12087 89
imp 12088 89
all 12089
imp 12090 89
imp 12091 89
all 12092
imp 12093 89
* 226 112
s 12095
= 224 12096
imp 12097 89
all 12098
imp 12099 89
* 1 12096
+ 12101 127
= 5 12102
imp 12103 89
all 12104
imp 12105 89
imp 12106 89
imp 12100 12107
imp 12108 89
= 127 10578
imp 12110 89
all 12111
imp 12112 89
imp 12113 89
imp 10576 12114
imp 12115 89
= 112 10578
imp 12117 89
all 12118
imp 12119 89
imp 12120 89
imp 10576 12121
imp 12122 89
imp 12116 12123
imp 11939 12124
all 12125
all 12126
imp 12127 89
imp 12109 12128
imp 12129 89
imp 12130 89
all 12131
imp 11966 1586
imp 1435 12133
all 12134
= 8 673
imp 12136 89
all 12137
imp 12138 89
imp 12139 1652
imp 1435 12140
all 12141
* 674 127
s 12143
= 169 12144
imp 12145 89
all 12146
imp 12147 89
* 1 12144
+ 12149 17
= 5 12150
imp 12151 89
all 12152
imp 12153 89
imp 12154 89
imp 12148 12155
imp 12156 89
= 225 1674
imp 12158 89
all 12159
imp 12160 89
imp 12161 89
imp 1672 12162
imp 12163 89
imp 12164 1688
imp 6838 12165
all 12166
all 12167
imp 12168 89
imp 12157 12169
imp 12170 89
imp 12171 89
all 12172
imp 12173 89
imp 1470 12174
imp 12142 12175
imp 1648 12176
imp 1470 1542
imp 1435 12178
all 12179
= 5 11151
imp 12181 89
all 12182
imp 12183 89
imp 12184 89
imp 11149 12185
imp 12186 89
= 673 1755
imp 12188 89
all 12189
imp 12190 89
imp 12191 89
imp 1753 12192
imp 12193 89
= 112 1755
imp 12195 89
all 12196
imp 12197 89
imp 12198 89
imp 1753 12199
imp 12200 89
imp 12194 12201
imp 1666 12202
all 12203
all 12204
imp 12205 89
imp 12187 12206
imp 12207 89
imp 12208 89
all 12209
imp 12210 89
imp 1538 12211
imp 12180 12212
imp 1534 12213
all 12214
spec 1704 1 2741
spec 1703 5 12216
spec 12215 112 12217
spec 12177 17 12218
mp 1431 12219 2741
mp 12135 12220 2741
= 11920 17
imp 12222 89
all 12223
imp 12224 89
= 113 1261
imp 12226 89
all 12227
imp 12228 89
+ 690 127
= 128 12230
imp 12231 89
all 12232
imp 12233 89
+ 12230 1
= 12235 5
imp 12236 89
all 12237
imp 12238 89
imp 12239 1714
imp 12234 12240
= 10318 17
imp 12242 89
all 12243
imp 12244 89
imp 108 11962
imp 12245 12246
all 12247
spec 125 17 2741
spec 12248 11906 12249
spec 12241 5 12250
+ 17 225
= 12252 11906
spec 12227 225 2741
= 113 4681
spec 15 17 2741
spec 12255 225 12256
mp 12253 12254 12257
intro 12258
mp 12229 12251 12259
mp 12225 12260 2741
mp 117 12221 12261
= 4684 785
imp 12263 89
all 12264
imp 12265 89
+ 790 673
= 17 12267
imp 12268 89
all 12269
imp 12270 89
imp 12271 89
imp 12266 12272
imp 12273 89
= 169 374
imp 12275 89
all 12276
imp 12277 89
* 168 391
s 12279
= 7 12280
imp 12281 89
all 12282
imp 12283 89
* 1 12280
+ 12285 5
= 602 12286
imp 12287 89
all 12288
imp 12289 89
imp 12290 89
imp 12284 12291
imp 12292 89
imp 12293 292
imp 12278 12294
all 12295
all 12296
imp 12297 89
imp 12274 12298
imp 12299 89
imp 12300 89
all 12301
imp 12302 89
imp 12303 89
all 12304
imp 12305 89
spec 12304 1 2741
imp 11009 12123
imp 11939 12308
all 12309
all 12310
imp 12311 89
imp 12109 12312
imp 12313 89
spec 12089 17 2741
mp 12109 2741 2741
= 357 396
imp 12317 89
all 12318
imp 12319 89
= 225 6952
imp 12321 89
all 12322
imp 12323 89
imp 12324 89
imp 6951 12325
imp 12326 89
= 127 6952
imp 12328 89
all 12329
imp 12330 89
imp 12331 89
imp 6951 12332
imp 12333 89
imp 12327 12334
imp 12320 12335
= 225 1755
imp 12337 89
all 12338
imp 12339 89
imp 12340 89
imp 1753 12341
imp 12342 89
imp 12194 12343
imp 12278 12344
all 12345
spec 12346 5 2741
spec 12336 1 12347
mp 11939 12348 2741
* 246 374
s 12350
= 7 12351
imp 12352 89
all 12353
imp 12354 89
* 1 12351
+ 12356 5
= 391 12357
imp 12358 89
all 12359
imp 12360 89
imp 12361 89
imp 12355 12362
imp 12363 89
imp 12364 12327
imp 12320 12365
imp 12293 12194
imp 12278 12367
all 12368
spec 12369 5 2741
spec 12366 1 12370
mp 11939 12371 2741
mp 11009 12372 2741
mp 12116 12349 12373
intro 12374
intro 12375
gen 12376
gen 12377
mp 12311 12316 12378
intro 12379
mp 12314 12315 12380
intro 12381
mp 12091 12307 12382
intro 12383
intro 12384
mp 12127 2741 2741
intro 12386
intro 12387
mp 12129 2741 12388
intro 12389
dne 12390
mp 12127 12385 12391
intro 12392
intro 12316
intro 12394
mp 12129 2741 12395
intro 12396
dne 12397
mp 12109 12393 12398
intro 12399
mp 12130 12400 2741
mp 12306 2741 12401
intro 12402
gen 12403
mp 12132 12262 12404
intro 12405
dne 12406
mp 12094 2741 12407
intro 12408
gen 12409
mp 11958 12069 12410
intro 12411
dne 12412
intro 12413
mp 11911 2741 2741
intro 12415
intro 12416
mp 11913 2741 12417
intro 12418
dne 12419
mp 11911 12414 12420
intro 12421
mp 11905 2741 2741
intro 12423
intro 12424
mp 11913 2741 12425
intro 12426
dne 12427
mp 11905 12422 12428
intro 12429
mp 11914 2741 2741
intro 12431
intro 12432
mp 11916 2741 12433
intro 12434
dne 12435
mp 11914 12430 12436
intro 12437
mp 1435 2741 2741
intro 12439
intro 12440
mp 11916 2741 12441
intro 12442
dne 12443
mp 1435 12438 12444
intro 12445
mp 11917 12446 2741
mp 11952 2741 12447
intro 12448
gen 12449
mp 11919 11935 12450
intro 12451
dne 12452
gen 12453
gen 12454
gen 12455
gen 12456
mp 1779 11902 12457
intro 12458
= 169 127
imp 12460 89
all 12461
imp 12462 89
imp 1762 12123
imp 12463 12464
all 12465
all 12466
imp 12467 89
all 12468
imp 12469 89
imp 1470 12470
all 12471
= 25 17
imp 12473 89
all 12474
imp 12475 89
spec 12471 5 2741
spec 92 5 2741
mp 12476 12477 12478
intro 12479
= 169 223
imp 12481 89
all 12482
imp 12483 89
imp 12484 12464
all 12485
all 12486
imp 12487 89
all 12488
imp 12489 89
imp 1593 12490
imp 12471 12491
all 12492
= 2 17
imp 12494 89
all 12495
imp 12496 89
= 169 0
imp 12498 89
all 12499
imp 12500 89
imp 12501 1730
all 12502
all 12503
imp 12504 89
all 12505
imp 12506 89
imp 12497 12507
ind 12471
= 0 285
imp 12510 89
all 12511
imp 12512 89
imp 12513 89
imp 283 12514
imp 12515 89
imp 10585 12516
imp 12501 12517
all 12518
all 12519
spec 12505 0 2741
= 169 17
imp 12522 89
all 12523
imp 12524 89
spec 181 5 2741
= 357 0
imp 12527 89
all 12528
imp 12529 89
imp 97 6853
imp 12530 12531
= 224 17
imp 12533 89
all 12534
imp 12535 89
imp 108 11067
imp 12536 12537
all 12538
spec 125 6 2741
spec 12539 0 12540
spec 12532 5 12541
mp 12501 12542 2741
spec 97 5 2741
mp 12497 12543 12544
mp 12525 12526 12545
intro 12546
dne 12547
intro 12548
intro 12549
gen 12550
gen 12551
mp 12520 12521 12552
intro 12553
intro 12554
mp 12508 12509 12555
mp 1470 2741 2741
= 169 226
imp 12558 89
all 12559
imp 12560 89
imp 11009 1688
imp 12561 12562
all 12563
all 12564
imp 12565 89
all 12566
imp 12567 89
imp 6959 89
all 12569
imp 1762 89
all 12571
imp 12572 89
= 374 285
imp 12574 89
all 12575
imp 12576 89
imp 12577 89
imp 283 12578
imp 12579 89
imp 12580 89
all 12581
imp 12582 89
all 12583
spec 1510 225 2741
spec 12584 127 12585
spec 12573 5 12586
= 169 674
imp 12588 89
all 12589
imp 12590 89
imp 12003 12201
imp 12591 12592
all 12593
all 12594
imp 12595 89
all 12596
imp 12597 89
= 5 10802
imp 12599 89
all 12600
imp 12601 89
imp 12602 89
imp 10800 12603
imp 12604 89
imp 12343 12201
imp 1747 12606
all 12607
all 12608
imp 12609 89
imp 12605 12610
imp 12611 89
imp 12612 89
all 12613
= 341 225
imp 12615 89
all 12616
imp 12617 89
= 59 673
imp 12619 89
all 12620
imp 12621 89
imp 11966 12622
imp 1435 12623
all 12624
= 5 10863
imp 12626 89
all 12627
imp 12628 89
imp 12629 89
imp 10861 12630
imp 12631 89
= 673 11002
imp 12633 89
all 12634
imp 12635 89
imp 12636 89
imp 11000 12637
imp 12638 89
= 112 11002
imp 12640 89
all 12641
imp 12642 89
imp 12643 89
imp 11000 12644
imp 12645 89
imp 12639 12646
imp 11939 12647
all 12648
all 12649
imp 12650 89
imp 12632 12651
imp 12652 89
imp 12653 89
all 12654
imp 12655 89
imp 11966 12656
imp 12625 12657
imp 12618 12658
= 341 673
imp 12660 89
all 12661
imp 12662 89
= 59 690
imp 12664 89
all 12665
imp 12666 89
imp 1470 12667
imp 1435 12668
all 12669
= 5 6793
imp 12671 89
all 12672
imp 12673 89
imp 12674 89
imp 6791 12675
imp 12676 89
= 690 11996
imp 12678 89
all 12679
imp 12680 89
imp 12681 89
imp 11994 12682
imp 12683 89
= 112 11996
imp 12685 89
all 12686
imp 12687 89
imp 12688 89
imp 11994 12689
imp 12690 89
imp 12684 12691
imp 1666 12692
all 12693
all 12694
imp 12695 89
imp 12677 12696
imp 12697 89
imp 12698 89
all 12699
imp 12700 89
imp 12139 12701
imp 12670 12702
imp 12663 12703
all 12704
= 396 1674
imp 12706 89
all 12707
imp 12708 89
imp 12709 89
imp 1672 12710
imp 12711 89
imp 12712 1688
imp 1666 12713
all 12714
all 12715
imp 12716 89
imp 1662 12717
imp 12718 89
imp 12719 89
all 12720
imp 12721 89
imp 1470 12722
imp 1655 12723
imp 1648 12724
all 12725
all 12726
spec 1704 5 2741
spec 12727 112 12728
spec 12705 17 12729
spec 12659 1 12730
mp 1534 12731 2741
= 8 690
imp 12733 89
all 12734
imp 12735 89
imp 12736 12622
imp 1435 12737
spec 12738 1 2741
mp 1435 12739 2741
= 128 673
imp 12741 89
all 12742
imp 12743 89
= 25 225
imp 12745 89
all 12746
imp 12747 89
imp 11962 108
imp 12748 12749
spec 125 1 2741
spec 124 112 12751
spec 12750 225 12752
mp 1538 12753 2741
mp 12744 12754 2741
mp 12139 12740 12755
intro 12756
intro 12757
gen 12758
mp 1545 12732 12759
= 6830 127
imp 12761 89
all 12762
imp 12763 89
= 25 396
imp 12765 89
all 12766
imp 12767 89
imp 6843 108
imp 12768 12769
spec 124 673 12751
spec 12770 112 12771
imp 10976 11135
= 8 374
imp 12774 89
all 12775
imp 12776 89
imp 11009 12777
all 12778
= 391 285
imp 12780 89
all 12781
imp 12782 89
imp 12783 89
imp 283 12784
imp 12785 89
= 8 391
imp 12787 89
all 12788
imp 12789 89
imp 12786 12790
all 12791
all 12792
spec 1709 673 2741
spec 12793 225 12794
spec 12779 17 12795
spec 12773 1 12796
mp 6959 12797 2741
mp 12736 12772 12798
mp 12764 12799 2741
mp 1538 12760 12800
= 169 783
imp 12802 89
all 12803
imp 12804 89
imp 12293 12646
imp 12805 12806
all 12807
all 12808
imp 12809 89
all 12810
imp 12811 89
spec 12810 1 2741
= 5 225
imp 12814 89
= 357 690
imp 12816 89
all 12817
imp 12818 89
* 246 396
s 12820
= 7 12821
imp 12822 89
all 12823
imp 12824 89
* 1 12821
+ 12826 5
= 673 12827
imp 12828 89
all 12829
imp 12830 89
imp 12831 89
imp 12825 12832
imp 12833 89
= 127 12827
imp 12835 89
all 12836
imp 12837 89
imp 12838 89
imp 12825 12839
imp 12840 89
imp 12834 12841
imp 12819 12842
= 225 11996
imp 12844 89
all 12845
imp 12846 89
imp 12847 89
imp 11994 12848
imp 12849 89
imp 12684 12850
imp 6838 12851
all 12852
spec 12853 5 2741
spec 12843 1 12854
mp 1747 12855 2741
* 246 391
s 12857
= 7 12858
imp 12859 89
all 12860
imp 12861 89
* 1 12858
+ 12863 5
= 602 12864
imp 12865 89
all 12866
imp 12867 89
imp 12868 89
imp 12862 12869
imp 12870 89
imp 12871 12834
imp 12819 12872
* 168 602
s 12874
= 7 12875
imp 12876 89
all 12877
imp 12878 89
* 1 12875
+ 12880 5
= 695 12881
imp 12882 89
all 12883
imp 12884 89
imp 12885 89
imp 12879 12886
imp 12887 89
imp 12888 12684
imp 6838 12889
all 12890
spec 12891 5 2741
spec 12873 1 12892
mp 1747 12893 2741
mp 12003 12894 2741
mp 12343 12856 12895
intro 12896
= 25 673
imp 12898 89
all 12899
imp 12900 89
imp 2597 89
imp 12902 6853
imp 121 12903
spec 210 5 2741
spec 12904 225 12905
= 357 6
imp 12907 89
all 12908
imp 12909 89
imp 12910 121
spec 1458 5 2741
spec 12911 225 12912
mp 12591 12913 2741
mp 12901 12906 12914
mp 12815 12915 2741
mp 1747 12897 12916
mp 12201 2741 12917
intro 12918
* 6 396
s 12920
= 169 12921
imp 12922 89
all 12923
imp 12924 89
* 1 12921
+ 12926 17
= 127 12927
imp 12928 89
all 12929
imp 12930 89
imp 12931 89
imp 12925 12932
imp 12933 89
= 1 17
refl 5
law 12936
subst 12935 5 225 2741 12937
* 674 374
s 12939
= 7 12940
imp 12941 89
all 12942
imp 12943 89
* 1 12940
+ 12945 5
= 391 12946
imp 12947 89
all 12948
imp 12949 89
imp 12950 89
imp 12944 12951
imp 12952 89
* 783 396
s 12954
= 7 12955
imp 12956 89
all 12957
imp 12958 89
* 1 12955
+ 12960 5
= 127 12961
imp 12962 89
all 12963
imp 12964 89
imp 12965 89
imp 12959 12966
imp 12967 89
= 224 12940
imp 12969 89
all 12970
imp 12971 89
+ 12945 127
= 391 12973
imp 12974 89
all 12975
imp 12976 89
imp 12977 89
imp 12972 12978
imp 12979 89
* 783 391
s 12981
= 3828 12982
imp 12983 89
all 12984
imp 12985 89
* 1 12982
+ 12987 225
= 602 12988
imp 12989 89
all 12990
imp 12991 89
imp 12992 89
imp 12986 12993
imp 12994 89
= 7 12982
imp 12996 89
all 12997
imp 12998 89
+ 12987 5
= 602 13000
imp 13001 89
all 13002
imp 13003 89
imp 13004 89
imp 12999 13005
imp 13006 89
imp 13007 4774
imp 12995 13008
* 1173 602
s 13010
= 169 13011
imp 13012 89
all 13013
imp 13014 89
* 1 13011
+ 13016 17
= 695 13017
imp 13018 89
all 13019
imp 13020 89
imp 13021 89
imp 13015 13022
imp 13023 89
= 7 13011
imp 13025 89
all 13026
imp 13027 89
+ 13016 5
= 695 13029
imp 13030 89
all 13031
imp 13032 89
imp 13033 89
imp 13028 13034
imp 13035 89
imp 13036 104
imp 13024 13037
all 13038
spec 6415 225 6436
spec 13039 112 13040
spec 13009 1 13041
mp 12980 13042 2741
mp 12953 13043 2741
subst 12968 112 1 13044 2741
intro 13045
* 6 391
s 13047
= 169 13048
imp 13049 89
all 13050
imp 13051 89
* 1 13048
+ 13053 17
= 602 13054
imp 13055 89
all 13056
imp 13057 89
imp 13058 89
imp 13052 13059
imp 13060 89
subst 10276 225 5 12938 10278
subst 13061 5 225 13062 2741
mp 12953 13046 13063
subst 12934 225 5 12938 13064
mp 12201 2741 13065
intro 13066
mp 12815 12919 13067
intro 13068
dne 13069
intro 13070
intro 13071
gen 13072
gen 13073
mp 12595 12813 13074
intro 13075
intro 13076
mp 12609 2741 2741
intro 13078
intro 13079
mp 12611 2741 13080
intro 13081
dne 13082
mp 12609 13077 13083
intro 13084
mp 12605 2741 2741
intro 13086
intro 13087
mp 12611 2741 13088
intro 13089
dne 13090
mp 12605 13085 13091
intro 13092
mp 12612 13093 2741
mp 12812 2741 13094
intro 13095
gen 13096
mp 12614 12801 13097
intro 13098
dne 13099
mp 12598 2741 13100
intro 13101
gen 13102
mp 12570 12587 13103
intro 13104
dne 13105
mp 12568 2741 13106
intro 13107
gen 13108
mp 12469 12557 13109
intro 13110
dne 13111
intro 13112
= 25 168
imp 13114 89
all 13115
imp 13116 89
imp 186 108
imp 13117 13118
spec 124 193 12751
spec 13119 17 13120
spec 102 1 2741
mp 102 13121 13122
mp 1593 13123 2741
mp 1470 13113 13124
intro 13125
intro 13126
gen 13127
mp 12493 12556 13128
mp 12472 12480 13129
intro 13130
intro 13131
intro 13132
gen 13133
gen 13134
gen 13135
gen 13136
mp 1743 12459 13137
intro 13138
mp 289 2741 2741
intro 13140
intro 13141
mp 291 2741 13142
intro 13143
dne 13144
+ 5 284
= 13146 127
spec 12746 284 2741
* 5 308
+ 17 13149
= 13150 1
subst 4677 127 285 2741 4679
spec 10356 284 10357
subst 13151 285 127 13152 13153
mp 13147 13148 13154
intro 13155
mp 12748 2741 13156
intro 13157
gen 13158
mp 288 13145 13159
intro 13160
dne 13161
intro 13162
gen 13163
gen 13164
gen 13165
gen 13166
mp 1710 13139 13167
intro 13168
= 7 127
imp 13170 89
all 13171
imp 13172 89
* 6 225
s 13174
* 13175 1
* 10796 17
s 13177
= 13176 13178
imp 13179 89
all 13180
imp 13181 89
imp 13173 13182
all 13183
imp 13184 89
all 13185
imp 204 1542
imp 1435 13187
all 13188
* 6 673
s 13190
* 13191 1
* 6734 17
s 13193
= 13192 13194
imp 13195 89
all 13196
imp 13197 89
imp 1593 13198
all 13199
imp 13200 89
all 13201
imp 13202 89
imp 13189 13203
imp 1534 13204
spec 1610 17 2741
spec 13205 5 13206
mp 1648 13207 2741
mp 1655 13208 2741
= 5 10921
imp 13210 89
all 13211
imp 13212 89
imp 13213 89
imp 10920 13214
imp 13215 89
imp 1762 12201
imp 1747 13217
all 13218
all 13219
imp 13220 89
imp 13216 13221
imp 13222 89
imp 13223 89
all 13224
imp 13225 89
* 308 5
s 13227
* 307 225
+ 13229 17
* 13228 13230
+ 225 13231
= 13232 314
imp 13233 89
all 13234
imp 13235 89
imp 13236 89
imp 312 13237
imp 13238 89
* 10857 112
s 13240
* 10856 690
+ 13242 127
* 13241 13243
+ 690 13244
= 13245 1674
imp 13246 89
all 13247
imp 13248 89
imp 13249 89
imp 1672 13250
imp 13251 89
imp 1681 13252
imp 1666 13253
all 13254
all 13255
imp 13256 89
imp 13239 13257
imp 13258 89
s 293
* 278 127
+ 13261 5
* 13260 13262
+ 127 13263
spec 13224 13264 2741
= 25 307
imp 13266 89
all 13267
imp 13268 89
imp 121 12910
spec 175 5 2741
spec 13270 278 13271
= 128 307
imp 13273 89
all 13274
imp 13275 89
= 25 127
imp 13277 89
all 13278
imp 13279 89
= 113 225
imp 13281 89
all 13282
imp 13283 89
imp 11962 121
imp 13284 13285
= 128 17
imp 13287 89
all 13288
imp 13289 89
imp 108 1714
imp 13290 13291
all 13292
spec 125 5 2741
spec 13293 112 13294
spec 13286 278 13295
mp 13280 13296 2741
+ 10745 1
= 13298 307
imp 13299 89
all 13300
imp 13301 89
= 128 10745
imp 13303 89
all 13304
imp 13305 89
* 51 225
= 10318 13307
imp 13308 89
all 13309
imp 13310 89
+ 13307 1
= 13312 5
imp 13313 89
all 13314
imp 13315 89
imp 13316 11962
imp 13311 13317
= 11970 17
imp 13319 89
all 13320
imp 13321 89
imp 108 11974
imp 13322 13323
all 13324
spec 125 112 2741
spec 13325 6718 13326
spec 13318 278 13327
= 112 6718
imp 4774 11962
spec 110 112 2741
spec 13330 6718 13331
= 1 10745
spec 56 112 2741
refl 6718
law 13335
subst 13333 6718 112 13334 13336
mp 13329 13332 13337
mp 13306 13328 13338
= 128 127
imp 13340 89
all 13341
imp 13342 89
= 341 246
imp 13344 89
all 13345
imp 13346 89
= 341 223
imp 13348 89
all 13349
imp 13350 89
= 13312 231
imp 13352 89
all 13353
imp 13354 89
imp 11962 13355
imp 13351 13356
= 341 226
imp 13358 89
all 13359
imp 13360 89
+ 7091 1
= 13362 1780
imp 13363 89
all 13364
imp 13365 89
imp 108 13366
imp 13361 13367
all 13368
= 13362 148
imp 13370 89
all 13371
imp 13372 89
imp 108 13373
imp 1648 13374
all 13375
all 13376
spec 157 51 2741
spec 13377 168 13378
spec 13369 112 13379
spec 13357 112 13380
spec 1171 17 2741
mp 13347 13381 13382
spec 92 112 2741
mp 13343 13383 13384
mp 13302 13339 13385
mp 13276 13297 13386
mp 13269 13272 13387
mp 312 2741 13388
* 1 13262
+ 13390 127
* 13391 279
+ 13392 5
= 13264 13393
spec 13234 13391 2741
s 1625
* 13396 13230
+ 225 13397
* 1 13230
+ 13399 225
* 13400 308
+ 13401 17
= 13398 13402
* 10796 1
s 13404
* 10795 673
+ 13406 5
* 13405 13407
+ 673 13408
* 1 13407
+ 13410 673
* 13411 10796
+ 13412 5
= 13409 13413
all 13414
* 10857 1
s 13416
* 10856 17
+ 13418 5
* 13417 13419
+ 17 13420
* 1 13419
+ 13422 17
* 13423 10857
+ 13424 5
= 13421 13425
all 13426
all 13427
spec 1623 278 2741
spec 13428 127 13429
spec 13415 5 13430
spec 13403 1 13431
mp 13394 13395 13432
intro 13433
mp 13236 13389 13434
intro 13435
mp 13239 2741 13436
* 1668 1
= 13438 13244
imp 13439 89
all 13440
imp 13441 89
* 6787 1
= 13443 5
imp 13444 89
all 13445
imp 13446 89
= 11203 6793
imp 13448 89
all 13449
imp 13450 89
imp 13451 89
imp 6791 13452
imp 13453 89
imp 13447 13454
imp 6800 13455
+ 13406 112
* 13178 13457
* 223 396
s 13459
= 169 13460
imp 13461 89
all 13462
imp 13463 89
* 1 13460
+ 13465 17
= 374 13466
imp 13467 89
all 13468
imp 13469 89
imp 13470 89
imp 13464 13471
imp 13472 89
* 13460 1
= 13474 5
imp 13475 89
all 13476
imp 13477 89
+ 374 5
= 13479 13466
imp 13480 89
all 13481
imp 13482 89
imp 13483 89
imp 13464 13484
imp 13485 89
imp 13478 13486
imp 13473 13487
all 13488
= 169 12351
imp 13490 89
all 13491
imp 13492 89
+ 12356 17
= 391 13494
imp 13495 89
all 13496
imp 13497 89
imp 13498 89
imp 13493 13499
imp 13500 89
* 12351 1
= 13502 5
imp 13503 89
all 13504
imp 13505 89
+ 391 5
= 13507 13494
imp 13508 89
all 13509
imp 13510 89
imp 13511 89
imp 13493 13512
imp 13513 89
imp 13506 13514
imp 13501 13515
all 13516
all 13517
= 602 314
imp 13519 89
all 13520
imp 13521 89
imp 13522 89
imp 312 13523
imp 13524 89
+ 602 5
= 13526 314
imp 13527 89
all 13528
imp 13529 89
imp 13530 89
imp 312 13531
imp 13532 89
imp 1629 13533
imp 13525 13534
all 13535
all 13536
all 13537
spec 1643 673 2741
spec 13538 225 13539
spec 13518 5 13540
spec 13489 1 13541
spec 13456 13458 13542
mp 1681 13543 2741
= 13438 13241
imp 13545 89
all 13546
imp 13547 89
* 674 690
s 13549
* 13550 127
s 13551
= 13443 13552
imp 13553 89
all 13554
imp 13555 89
* 13552 5
= 13443 13557
imp 13558 89
all 13559
imp 13560 89
imp 13556 13561
= 13474 17
imp 13563 89
all 13564
imp 13565 89
= 13474 69
imp 13567 89
all 13568
imp 13569 89
imp 13566 13570
all 13571
spec 1455 13175 2741
spec 13572 13178 13573
spec 13562 13457 13574
* 6 690
s 13576
* 13577 1
= 13578 13552
imp 13579 89
all 13580
imp 13581 89
imp 1798 13582
spec 13583 5 2741
mp 1666 13584 2741
mp 13548 13575 13585
mp 13442 13544 13586
intro 13587
intro 13588
gen 13589
gen 13590
mp 13256 13437 13591
intro 13592
mp 13259 13265 13593
intro 13594
mp 13226 2741 13595
intro 13596
gen 13597
mp 13186 13209 13598
intro 13599
dne 13600
intro 13601
intro 13602
intro 13603
gen 13604
gen 13605
gen 13606
gen 13607
mp 1705 13169 13608
intro 13609
mp 312 2741 2741
intro 13611
intro 13612
mp 320 2741 13613
intro 13614
dne 13615
mp 312 2741 13616
mp 318 2741 2741
intro 13618
intro 13619
mp 320 2741 13620
intro 13621
dne 13622
+ 673 17
= 13624 10921
imp 13625 89
all 13626
imp 13627 89
= 13404 17
imp 13629 89
all 13630
+ 10862 127
= 2181 13632
imp 13633 89
all 13634
imp 13635 89
* 8 10796
+ 13637 112
= 13624 13638
spec 13634 8 2741
* 18 10857
+ 13641 127
= 4681 13642
* 5 10796
+ 13644 112
refl 673
law 13646
subst 10769 673 13645 2741 13647
* 17 10857
+ 13649 127
+ 13650 1
= 13651 13642
* 10857 5
= 1 13653
refl 13404
law 13655
subst 13654 13404 17 2741 13656
subst 4887 17 13404 13657 5150
+ 13650 13653
= 13659 1
* 127 225
* 1 13661
* 1 225
* 5 13661
* 5 225
+ 13665 112
+ 13664 13666
+ 5 13667
+ 13663 13668
+ 13662 13669
+ 1 13670
= 1 13642
= 13642 1
+ 13664 13665
+ 5 13674
+ 13663 13675
+ 13662 13676
+ 1 13677
+ 13678 112
* 225 673
* 5 13680
* 5 673
* 17 13680
* 17 673
+ 13683 13684
+ 17 13685
+ 13682 13686
+ 13681 13687
+ 5 13688
+ 13689 127
= 13690 1
+ 13677 112
+ 1 13692
+ 13688 127
+ 5 13694
= 13695 8
= 13694 1
+ 13676 112
+ 13662 13698
+ 13687 127
+ 13681 13700
+ 13681 1
= 13701 13702
= 13700 1
+ 13675 112
+ 13663 13705
+ 13686 127
+ 13682 13707
+ 13682 1
= 13708 13709
= 13707 1
+ 13674 112
+ 5 13712
+ 13685 127
+ 17 13714
= 13715 25
+ 13685 1
+ 13684 1
+ 13683 13718
= 13717 13719
* 673 690
* 112 13721
+ 13722 5
+ 13723 1
+ 13722 8
= 13724 13725
all 13726
spec 23 13664 2741
spec 13727 13665 13728
spec 13720 112 13729
refl 13713
law 13731
subst 13716 13712 13667 13730 13732
+ 13686 1
+ 17 13717
= 13734 13735
spec 10332 13674 10333
spec 13736 112 13737
subst 13711 13713 13668 13733 13738
refl 13706
law 13740
subst 13710 13705 13668 13739 13741
+ 13687 1
+ 13682 13734
= 13743 13744
* 17 690
+ 13746 5
+ 13747 1
+ 13746 8
= 13748 13749
all 13750
spec 23 13663 2741
spec 13751 13675 13752
spec 13745 112 13753
subst 13704 13706 13669 13742 13754
refl 13699
law 13756
subst 13703 13698 13669 13755 13757
+ 13688 1
+ 13681 13743
= 13759 13760
* 17 13721
+ 13762 5
+ 13763 1
+ 13762 8
= 13764 13765
all 13766
spec 23 13662 2741
spec 13767 13676 13768
spec 13761 112 13769
subst 13697 13699 13670 13758 13770
refl 13693
law 13772
subst 13696 13692 13670 13771 13773
+ 13689 1
+ 5 13759
= 13775 13776
spec 22 13677 10345
spec 13777 112 13778
subst 13691 13693 13671 13774 13779
= 13642 10307
= 13641 1
+ 13661 225
+ 51 13783
* 13 13784
+ 13680 673
+ 51 13786
* 10342 13787
= 13788 1
+ 13662 13663
+ 1 13790
+ 13791 13675
+ 13681 13682
+ 5 13793
+ 13794 13686
= 13795 1
+ 13790 13675
+ 1 13797
+ 13793 13686
+ 5 13799
= 13800 8
+ 13793 1
+ 13681 13709
= 13802 13803
spec 13767 13663 13768
spec 13804 13675 13805
refl 13798
law 13807
subst 13801 13797 13677 13806 13808
+ 13794 1
+ 5 13802
= 13810 13811
spec 22 13790 10345
spec 13812 13675 13813
subst 13796 13798 13678 13809 13814
* 1 13784
* 5 13784
+ 13816 13817
* 5 13787
* 17 13787
+ 13819 13820
= 13821 1
+ 13791 13817
+ 13794 13820
= 13824 13810
= 13820 1
* 5 51
* 5 13783
+ 13827 13828
* 17 51
* 17 13786
+ 13830 13831
= 13832 1
+ 5 13828
+ 17 13831
= 13835 25
+ 13680 1
* 17 13837
+ 13683 70
= 13838 13839
* 112 8
+ 148 1444
= 13841 13842
all 13843
spec 74 5 2741
spec 13844 13661 13845
spec 13840 225 13846
refl 13834
law 13848
subst 13836 13828 13674 13847 13849
+ 1 13831
= 13832 13851
spec 53 5 2741
refl 13829
law 13854
subst 13852 13827 5 13853 13855
subst 13833 13834 13675 13850 13856
* 17 341
+ 13830 70
= 13858 13859
spec 13844 51 13845
spec 13860 13783 13861
subst 13826 13829 13675 13857 13862
refl 13823
law 13864
subst 13825 13817 13675 13863 13865
+ 1 13820
= 13821 13867
= 13819 1
* 1 13783
+ 52 13870
* 5 13786
+ 13827 13872
= 13873 1
+ 1 13870
+ 5 13872
= 13876 8
* 5 13837
+ 13681 59
= 13878 13879
spec 74 1 2741
spec 73 13661 13881
spec 13880 225 13882
refl 13875
law 13884
subst 13877 13870 13790 13883 13885
+ 1 13872
= 13873 13887
spec 53 1 2741
refl 13871
law 13890
subst 13888 52 1 13889 13891
subst 13874 13875 13791 13886 13892
* 5 341
+ 13827 59
= 13894 13895
spec 73 51 13881
spec 13896 13783 13897
subst 13869 13871 13791 13893 13898
refl 13818
law 13900
subst 13868 13816 13791 13899 13901
subst 13822 13823 13792 13866 13902
* 10342 1
+ 59 70
= 13904 13905
spec 80 1 2741
spec 79 5 13907
spec 13906 13784 13908
subst 13789 13818 13792 13903 13909
subst 13789 13792 13678 13815 13910
* 13 10796
* 10342 10857
= 13913 13904
= 10857 1
+ 13783 51
+ 13786 51
= 13917 1
+ 51 225
+ 13661 13919
+ 13680 341
+ 51 13837
= 13921 13922
+ 13721 8
+ 13721 1
+ 5 13925
= 13924 13926
all 13927
spec 34 13661 2741
spec 13928 51 13929
spec 13923 225 13930
+ 225 51
+ 13661 13932
+ 673 51
+ 13680 13934
= 13935 13837
+ 1 673
= 11970 13937
spec 15 225 2741
spec 13938 51 13939
refl 13933
law 13941
subst 13936 13932 13919 13940 13942
+ 13786 1
+ 13680 11970
= 13944 13945
+ 13721 5
+ 13947 1
= 13948 13924
all 13949
spec 23 13661 2741
spec 13950 225 13951
spec 13946 51 13952
subst 13918 13933 13920 13943 13953
subst 13918 13920 13784 13931 13954
s 13783
= 1 13917
+ 13783 0
s 13958
+ 13786 0
s 13960
= 13961 193
add0 13783
law 13963
refl 13959
law 13965
subst 13962 13958 13783 13964 13966
addS 13783 0
law 13968
subst 13918 13959 13956 13967 13969
refl 13916
law 13971
subst 13957 13916 13956 13970 13972
= 10857 193
= 10856 1
+ 51 127
* 13976 225
* 13919 673
= 13978 1
+ 225 13661
spec 13938 13661 13939
+ 13307 13661
* 51 673
+ 13983 13680
+ 1 13680
= 13984 13985
spec 56 225 2741
refl 13982
law 13988
subst 13986 13307 225 13987 13989
* 13919 1
* 225 1
+ 55 13992
= 13991 13993
+ 51 5
* 13995 1
+ 55 59
= 13996 13997
all 13998
spec 80 51 2741
spec 13999 127 14000
spec 13994 225 14001
subst 13979 13982 13980 13990 14002
subst 13979 13980 13783 13981 14003
* 1 673
= 10856 14005
= 226 1
+ 127 51
= 10318 10273
spec 15 127 2741
spec 14009 51 14010
= 1 13932
= 13932 1
+ 127 0
s 14014
+ 225 0
s 14016
= 14017 193
add0 127
law 14019
refl 14015
law 14021
subst 14018 14014 127 14020 14022
addS 127 0
law 14024
subst 14013 14015 223 14023 14025
refl 14008
law 14027
subst 14012 14008 223 14026 14028
subst 14007 14008 13976 14011 14029
refl 10795
law 14031
subst 14006 223 13976 14030 14032
subst 13975 13977 13783 14004 14033
refl 10796
law 14035
subst 13974 10795 13783 14034 14036
subst 13915 13956 13916 13973 14037
subst 13915 13916 13784 13955 14038
refl 13912
law 14040
subst 13914 10796 13784 14039 14041
= 13641 10862
refl 13637
law 14044
subst 14043 8 13 10358 14045
subst 13782 13912 13785 14042 14046
subst 13782 13785 13678 13911 14047
refl 13638
law 14049
subst 13781 13637 13678 14048 14050
subst 13673 13679 13671 13780 14051
subst 13672 13638 13671 14052 14050
+ 13668 13791
+ 13684 127
+ 13683 14055
+ 17 14056
+ 14057 13794
= 14058 1
+ 13663 13667
+ 13662 14060
+ 1 14061
+ 5 14062
+ 13682 14056
+ 13681 14064
+ 5 14065
+ 17 14066
= 14067 1
+ 5 14061
+ 1 14069
+ 17 14065
+ 5 14071
= 14072 8
= 14071 1
+ 5 14060
+ 13662 14075
+ 17 14064
+ 13681 14077
= 14078 13702
+ 17 13709
+ 13682 25
= 14080 14081
spec 10294 13663 10295
spec 14082 13667 14083
refl 14076
law 14085
subst 14079 14075 13669 14084 14086
+ 17 13702
+ 13681 25
= 14088 14089
spec 10294 13662 10295
spec 14090 14060 14091
subst 14074 14076 13670 14087 14092
refl 14070
law 14094
subst 14073 14069 13670 14093 14095
spec 32 14061 10296
subst 14068 14070 13671 14096 14097
+ 13667 13791
+ 5 14099
+ 14056 13794
+ 17 14101
= 14102 25
= 14101 1
+ 13663 13666
+ 13662 14105
+ 1 14106
+ 13664 14107
+ 13682 14055
+ 13681 14109
+ 5 14110
+ 13683 14111
= 14112 1
+ 13664 14106
+ 1 14114
+ 13683 14110
+ 5 14116
= 14117 8
= 14116 1
+ 13664 14105
+ 13662 14120
+ 13683 14109
+ 13681 14122
= 14123 13702
+ 13683 13709
+ 13683 1
+ 13682 14126
= 14125 14127
+ 13722 1
+ 5 14129
= 13725 14130
all 14131
spec 34 13664 2741
spec 14132 13663 14133
spec 14128 13666 14134
refl 14121
law 14136
subst 14124 14120 14060 14135 14137
+ 13683 13702
+ 13681 14126
= 14139 14140
spec 14132 13662 14133
spec 14141 14105 14142
subst 14119 14121 14061 14138 14143
refl 14115
law 14145
subst 14118 14114 14061 14144 14146
+ 13683 8
+ 5 14126
= 14148 14149
spec 14132 1 14133
spec 14150 14106 14151
subst 14113 14115 14062 14147 14152
+ 13666 13791
+ 13664 14154
+ 14055 13794
+ 13683 14156
= 14157 14126
= 14156 1
+ 13663 112
+ 13662 14160
+ 1 14161
+ 13665 14162
+ 13682 127
+ 13681 14164
+ 5 14165
+ 13684 14166
= 14167 1
+ 13665 14161
+ 1 14169
+ 13684 14165
+ 5 14171
= 14172 8
= 14171 1
+ 13665 14160
+ 13662 14175
+ 13684 14164
+ 13681 14177
= 14178 13702
+ 13684 13709
+ 13682 13718
= 14180 14181
* 112 690
+ 14183 8
+ 14183 1
+ 5 14185
= 14184 14186
all 14187
spec 34 13665 2741
spec 14188 13663 14189
spec 14182 112 14190
refl 14176
law 14192
subst 14179 14175 14105 14191 14193
+ 13684 13702
+ 13681 13718
= 14195 14196
spec 14188 13662 14189
spec 14197 14160 14198
subst 14174 14176 14106 14194 14199
refl 14170
law 14201
subst 14173 14169 14106 14200 14202
+ 13684 8
+ 5 13718
= 14204 14205
spec 14188 1 14189
spec 14206 14161 14207
subst 14168 14170 14107 14203 14208
+ 112 13791
+ 13665 14210
+ 127 13794
+ 13684 14212
= 14213 13718
= 14212 1
+ 112 13790
+ 1 14216
+ 127 13793
+ 5 14218
= 14219 8
= 14218 1
+ 112 13663
+ 13662 14222
+ 127 13682
+ 13681 14224
= 14225 13702
spec 10308 13663 10309
refl 14223
law 14228
subst 14226 14222 14160 14227 14229
+ 127 13702
+ 13681 128
= 14231 14232
spec 10321 13662 10322
spec 14233 13663 14234
subst 14221 14223 14161 14230 14235
refl 14217
law 14237
subst 14220 14216 14161 14236 14238
spec 10316 13790 10323
subst 14215 14217 14162 14239 14240
refl 14211
law 14242
subst 14214 14210 14162 14241 14243
+ 14055 1
+ 13684 128
= 14245 14246
+ 14183 5
+ 14248 1
= 14249 14184
all 14250
spec 23 13665 2741
spec 14251 112 14252
spec 14247 13791 14253
subst 14159 14211 14163 14244 14254
subst 14159 14163 14107 14209 14255
refl 14155
law 14257
subst 14158 14154 14107 14256 14258
+ 14056 1
+ 13683 14245
= 14260 14261
spec 13727 13666 13728
spec 14262 13791 14263
subst 14104 14155 14108 14259 14264
subst 14104 14108 14062 14153 14265
refl 14100
law 14267
subst 14103 14099 14062 14266 14268
+ 14057 1
+ 17 14260
= 14270 14271
spec 10332 13667 10333
spec 14272 13791 14273
subst 14059 14100 14063 14269 14274
subst 14059 14063 13671 14098 14275
+ 13668 13404
+ 14057 13653
= 14278 14270
= 13653 1
* 13784 1
* 13787 5
= 14282 1
* 13783 1
+ 55 14284
* 13786 5
+ 342 14286
= 14287 1
+ 1 14284
+ 5 14286
= 14290 8
= 14286 1
* 13661 1
+ 14293 13992
* 13680 5
* 673 5
+ 14295 14296
= 14297 1
+ 13662 13992
+ 13681 14296
= 14300 13702
* 673 1
= 14302 14005
spec 66 225 2741
spec 14303 1 14304
refl 14299
law 14306
subst 14301 13992 13663 14305 14307
+ 1 14296
= 14297 14309
= 14295 1
* 127 13663
* 225 13682
= 14313 1
* 1 127
* 14315 225
* 13665 1
* 5 13992
= 14317 14318
spec 86 1 2741
spec 85 127 14320
spec 14319 225 14321
* 127 1
* 14323 225
* 225 5
* 14325 673
= 14326 14005
= 13992 13663
spec 66 127 2741
spec 14328 1 14329
refl 14324
law 14331
subst 14327 14323 14315 14330 14332
= 1 14326
* 14325 1
* 225 59
= 14335 14336
* 14296 1
* 673 59
= 14338 14339
all 14340
spec 86 127 2741
spec 14341 1 14342
spec 14337 225 14343
subst 14334 14324 14312 14344 14332
subst 14314 14324 14316 14333 14345
subst 14314 14316 13662 14322 14346
* 127 13992
* 225 14296
= 14349 13992
refl 14348
law 14351
subst 14350 13992 13663 14305 14352
* 13680 1
* 225 14302
= 14354 14355
spec 14341 225 14342
spec 14356 1 14357
subst 14311 14348 14312 14353 14358
subst 14311 14312 13662 14347 14359
refl 14294
law 14361
subst 14310 14293 13662 14360 14362
subst 14298 14299 13790 14308 14363
* 13786 1
+ 14354 14302
= 14365 14366
* 13947 1
* 13721 1
+ 14369 59
= 14368 14370
all 14371
spec 80 13661 2741
spec 14372 225 14373
spec 14367 1 14374
subst 14292 14294 13790 14364 14375
refl 14289
law 14377
subst 14291 14284 13790 14376 14378
+ 1 14286
= 14287 14380
spec 56 1 2741
refl 14285
law 14383
subst 14381 55 1 14382 14384
subst 14288 14289 13791 14379 14385
* 13787 1
+ 55 14365
= 14387 14388
spec 13999 13783 14000
spec 14389 1 14390
subst 14283 14285 13791 14386 14391
= 13653 64
subst 14393 10796 13784 14039 13656
subst 14280 14281 13791 14392 14394
refl 14277
law 14396
subst 14279 13404 13791 14395 14397
+ 1 13653
= 13659 14399
= 13650 1
= 13650 10307
= 13649 1
= 13649 70
refl 13644
law 14405
subst 14404 10796 13784 14039 14406
subst 14403 13817 13675 13863 14407
refl 13645
law 14409
subst 14402 13644 13675 14408 14410
subst 14401 13705 13668 13739 14411
+ 13645 13404
refl 14413
law 14414
subst 14400 13645 13668 14412 14415
subst 13660 14277 14054 14398 14416
subst 13660 14054 13671 14276 14417
subst 13660 13671 13638 14053 14418
subst 13652 13404 17 13658 14419
subst 13643 13645 673 13648 14420
mp 13639 13640 14421
intro 14422
mp 13636 2741 14423
intro 14424
gen 14425
mp 13631 2741 14426
intro 14427
dne 14428
mp 13628 2741 14429
intro 14430
gen 14431
mp 317 13623 14432
intro 14433
dne 14434
mp 1634 13617 14435
intro 14436
intro 14437
intro 14438
gen 14439
gen 14440
gen 14441
gen 14442
gen 14443
mp 1644 13610 14444
intro 14445
* 127 112
+ 14447 17
* 915 14448
+ 112 14449
= 14450 1
* 5 112
* 1 14452
* 17 112
* 1 14454
* 112 112
* 17 14456
* 1 14457
+ 17 14454
+ 5 14459
+ 14458 14460
+ 14455 14461
+ 14453 14462
+ 64 14463
* 5 14448
+ 14465 112
* 14466 223
+ 14467 17
= 1 14468
= 14468 1
+ 14458 14459
+ 14455 14471
+ 14453 14472
+ 64 14473
+ 14474 5
* 5 17
* 17 127
* 5 14477
* 112 127
* 5 14479
* 127 127
* 112 14481
* 5 14482
+ 112 14479
+ 14483 14484
+ 14480 14485
+ 14478 14486
+ 14476 14487
+ 14488 17
= 14489 1
+ 14473 5
+ 64 14491
+ 14487 17
+ 14476 14493
+ 14476 1
= 14494 14495
= 14493 1
+ 14472 5
+ 14453 14498
+ 14486 17
+ 14478 14500
+ 14478 1
= 14501 14502
= 14500 1
+ 14471 5
+ 14455 14505
+ 14485 17
+ 14480 14507
+ 14480 1
= 14508 14509
= 14507 1
+ 14459 5
+ 14458 14512
+ 14484 17
+ 14483 14514
+ 14483 1
= 14515 14516
= 14514 1
+ 5 14454
+ 17 14519
+ 112 25
+ 17 113
= 14521 14522
all 10316
spec 34 17 2741
spec 14524 5 14525
spec 14523 14454 14526
+ 14454 5
+ 17 14528
+ 14479 17
+ 112 14530
= 14531 113
+ 14479 1
+ 1 14479
= 14533 14534
spec 15 14454 2741
spec 14535 5 14536
refl 14529
law 14538
subst 14532 14528 14519 14537 14539
+ 14484 1
+ 112 14533
= 14541 14542
+ 12057 1
= 14544 10314
all 14545
spec 23 17 2741
spec 14546 14454 14547
spec 14543 5 14548
subst 14518 14529 14520 14540 14549
subst 14518 14520 14460 14527 14550
refl 14513
law 14552
subst 14517 14512 14460 14551 14553
+ 14485 1
+ 14483 14541
= 14555 14556
* 225 225
* 127 14558
* 17 14559
+ 14560 5
+ 14561 1
+ 14560 8
= 14562 14563
all 14564
spec 23 14458 2741
spec 14565 14459 14566
spec 14557 5 14567
subst 14511 14513 14461 14554 14568
refl 14506
law 14570
subst 14510 14505 14461 14569 14571
+ 14486 1
+ 14480 14555
= 14573 14574
* 17 13661
+ 14576 5
+ 14577 1
+ 14576 8
= 14578 14579
all 14580
spec 23 14455 2741
spec 14581 14471 14582
spec 14575 5 14583
subst 14504 14506 14462 14572 14584
refl 14499
law 14586
subst 14503 14498 14462 14585 14587
+ 14487 1
+ 14478 14573
= 14589 14590
* 112 225
* 17 14592
+ 14593 5
+ 14594 1
+ 14593 8
= 14595 14596
all 14597
spec 23 14453 2741
spec 14598 14472 14599
spec 14591 5 14600
subst 14497 14499 14463 14588 14601
refl 14492
law 14603
subst 14496 14491 14463 14602 14604
+ 14488 1
+ 14476 14589
= 14606 14607
+ 14528 1
+ 14454 8
= 14609 14610
all 14611
spec 23 64 2741
spec 14612 14473 14613
spec 14608 5 14614
subst 14490 14492 14464 14605 14615
= 14468 42
= 14467 1
+ 14455 17
+ 64 14619
+ 51 112
* 14620 14621
+ 14480 112
+ 14476 14623
* 14624 13976
= 14625 1
+ 64 14453
+ 14627 14472
+ 14476 14478
+ 14629 1
+ 14476 14502
= 14630 14631
spec 14612 14453 14613
spec 14632 14472 14633
* 64 14621
* 14619 14621
+ 14635 14636
* 14476 13976
* 14623 13976
+ 14638 14639
= 14640 1
+ 14627 14636
+ 14629 14639
= 14643 14630
= 14639 1
+ 14455 14458
+ 14646 14459
+ 14480 14483
+ 14648 1
+ 14480 14516
= 14649 14650
spec 14581 14458 14582
spec 14651 14459 14652
* 14455 14621
* 17 14621
+ 14654 14655
* 14480 13976
* 112 13976
+ 14657 14658
= 14659 1
+ 14646 14655
+ 14648 14658
= 14662 14649
= 14658 1
+ 13830 14454
* 112 51
+ 14666 14479
= 14667 14534
spec 53 17 2741
refl 14665
law 14670
subst 14668 13830 17 14669 14671
* 112 341
+ 14666 1444
= 14673 14674
* 127 8
* 127 5
+ 14677 14323
= 14676 14678
all 14679
spec 74 17 2741
spec 14680 51 14681
spec 14675 112 14682
subst 14664 14665 14459 14672 14683
refl 14661
law 14685
subst 14663 14655 14459 14684 14686
+ 1 14658
= 14659 14688
= 14657 1
* 14455 51
* 14455 112
+ 14691 14692
* 14480 51
* 14480 127
+ 14694 14695
= 14696 1
+ 14455 14692
+ 14480 14695
= 14699 14509
= 14695 1
* 14454 112
* 1 14702
* 14479 127
* 5 14704
= 14705 59
* 14479 1
* 112 14323
= 14707 14708
* 14677 1
* 127 59
= 14710 14711
all 14712
spec 86 17 2741
spec 14713 112 14714
spec 14709 112 14715
refl 14703
law 14717
subst 14706 14702 14457 14716 14718
* 14480 1
* 5 14707
= 14720 14721
spec 85 14454 14320
spec 14722 112 14723
subst 14701 14703 14458 14719 14724
refl 14698
law 14726
subst 14700 14692 14458 14725 14727
+ 1 14695
= 14696 14729
spec 53 14455 2741
refl 14693
law 14732
subst 14730 14691 14455 14731 14733
subst 14697 14698 14646 14728 14734
* 14480 341
+ 14694 14720
= 14736 14737
* 14576 8
* 14576 5
* 14576 1
+ 14740 14741
= 14739 14742
all 14743
spec 74 14455 2741
spec 14744 51 14745
spec 14738 112 14746
subst 14690 14693 14646 14735 14747
refl 14656
law 14749
subst 14689 14654 14646 14748 14750
subst 14660 14661 14647 14687 14751
* 14623 1
+ 14720 1444
= 14753 14754
* 14577 1
+ 14741 59
= 14756 14757
all 14758
spec 80 14455 2741
spec 14759 17 14760
spec 14755 14621 14761
subst 14645 14656 14647 14752 14762
subst 14645 14647 14472 14653 14763
refl 14642
law 14765
subst 14644 14636 14472 14764 14766
+ 1 14639
= 14640 14768
= 14638 1
* 64 51
* 64 112
+ 14771 14772
* 14476 51
* 14476 127
+ 14774 14775
= 14776 1
+ 64 14772
+ 14476 14775
= 14779 14495
* 14476 1
* 5 70
= 14781 14782
spec 85 5 14320
spec 14783 112 14784
refl 14778
law 14786
subst 14780 14772 14453 14785 14787
+ 1 14775
= 14776 14789
spec 53 64 2741
refl 14773
law 14792
subst 14790 14771 64 14791 14793
subst 14777 14778 14627 14788 14794
* 14476 341
+ 14774 14781
= 14796 14797
* 14454 8
* 14454 5
* 14454 1
+ 14800 14801
= 14799 14802
all 14803
spec 74 64 2741
spec 14804 51 14805
spec 14798 112 14806
subst 14770 14773 14627 14795 14807
refl 14637
law 14809
subst 14769 14635 14627 14808 14810
subst 14641 14642 14628 14767 14811
* 14624 1
+ 14781 14753
= 14813 14814
* 14528 1
+ 14801 59
= 14816 14817
all 14818
spec 80 64 2741
spec 14819 14619 14820
spec 14815 14621 14821
subst 14626 14637 14628 14812 14822
subst 14626 14628 14474 14634 14823
* 14620 246
* 14624 223
= 14826 14813
= 223 1
+ 112 51
spec 10308 51 10309
= 1 14008
= 14008 1
+ 112 0
s 14833
= 14015 193
add0 112
law 14836
refl 14834
law 14838
subst 14835 14833 112 14837 14839
addS 112 0
law 14841
subst 14832 14834 246 14840 14842
refl 14829
law 14844
subst 14831 14829 246 14843 14845
subst 14828 14829 14621 14830 14846
refl 14825
law 14848
subst 14827 246 14621 14847 14849
* 1 223
= 14467 14851
= 14466 1
+ 64 14455
+ 14854 17
+ 14476 14480
+ 14856 1
+ 14476 14509
= 14857 14858
spec 14612 14455 14613
spec 14859 17 14860
= 14466 4681
= 14465 1
* 1 14519
* 5 25
+ 14476 59
= 14865 14866
spec 73 5 13881
spec 14867 14454 14868
= 14465 59
= 14448 1
= 14448 42
= 14323 14315
spec 66 112 2741
spec 14873 17 14874
refl 1613
law 14876
subst 14872 1523 14454 14875 14877
subst 14871 14528 14519 14537 14878
refl 1616
law 14880
subst 14870 1613 14519 14879 14881
subst 14863 14864 14854 14869 14882
refl 1617
law 14884
subst 14862 1616 14854 14883 14885
subst 14853 14855 14620 14861 14886
refl 1618
law 14888
subst 14852 1617 14620 14887 14889
subst 14618 14825 14622 14850 14890
subst 14618 14622 14474 14824 14891
refl 1619
law 14893
subst 14617 1618 14474 14892 14894
subst 14470 14475 14464 14616 14895
subst 14469 1619 14464 14896 14894
+ 14458 14519
+ 14455 14898
+ 14453 14899
+ 64 14900
+ 17 14901
+ 17 14479
+ 14483 14903
+ 14480 14904
+ 14478 14905
+ 14476 14906
+ 112 14907
= 14908 1
+ 17 14900
+ 64 14910
+ 112 14906
+ 14476 14912
= 14913 14495
= 14912 1
+ 17 14899
+ 14453 14916
+ 112 14905
+ 14478 14918
= 14919 14502
= 14918 1
+ 17 14898
+ 14455 14922
+ 112 14904
+ 14480 14924
= 14925 14509
= 14924 1
+ 14458 14520
+ 112 14903
+ 14483 14929
= 14930 14516
refl 14928
law 14932
subst 14931 14520 14460 14527 14933
+ 112 14516
+ 14483 113
= 14935 14936
spec 14524 14458 14525
spec 14937 14519 14938
subst 14927 14928 14461 14934 14939
refl 14923
law 14941
subst 14926 14922 14461 14940 14942
+ 112 14509
+ 14480 113
= 14944 14945
spec 14524 14455 14525
spec 14946 14898 14947
subst 14921 14923 14462 14943 14948
refl 14917
law 14950
subst 14920 14916 14462 14949 14951
+ 112 14502
+ 14478 113
= 14953 14954
spec 14524 14453 14525
spec 14955 14899 14956
subst 14915 14917 14463 14952 14957
refl 14911
law 14959
subst 14914 14910 14463 14958 14960
+ 112 14495
+ 14476 113
= 14962 14963
spec 14524 64 14525
spec 14964 14900 14965
subst 14909 14911 14464 14961 14966
= 14450 113
= 14449 1
* 1 112
+ 1 14970
+ 51 14971
* 14972 14519
* 5 127
+ 5 14974
+ 51 14975
* 14976 14903
= 14977 1
+ 14453 14646
+ 64 14979
+ 14519 14980
+ 14478 14648
+ 14476 14982
+ 14903 14983
= 14984 1
+ 14458 14454
+ 14455 14986
+ 14453 14987
+ 64 14988
+ 5 14989
+ 14483 14479
+ 14480 14991
+ 14478 14992
+ 14476 14993
+ 17 14994
= 14995 1
+ 5 14988
+ 64 14997
+ 17 14993
+ 14476 14999
= 15000 14495
= 14999 1
+ 5 14987
+ 14453 15003
+ 17 14992
+ 14478 15005
= 15006 14502
= 15005 1
+ 5 14986
+ 14455 15009
+ 17 14991
+ 14480 15011
= 15012 14509
+ 17 14516
+ 14483 25
= 15014 15015
spec 10294 14458 10295
spec 15016 14454 15017
refl 15010
law 15019
subst 15013 15009 14898 15018 15020
+ 17 14509
+ 14480 25
= 15022 15023
spec 10294 14455 10295
spec 15024 14986 15025
subst 15008 15010 14899 15021 15026
refl 15004
law 15028
subst 15007 15003 14899 15027 15029
+ 17 14502
+ 14478 25
= 15031 15032
spec 10294 14453 10295
spec 15033 14987 15034
subst 15002 15004 14900 15030 15035
refl 14998
law 15037
subst 15001 14997 14900 15036 15038
+ 17 14495
+ 14476 25
= 15040 15041
spec 10294 64 10295
spec 15042 14988 15043
subst 14996 14998 14901 15039 15044
+ 14454 14980
+ 5 15046
+ 14479 14983
+ 17 15048
= 15049 25
= 15048 1
+ 14454 14979
+ 64 15052
+ 14479 14982
+ 14476 15054
= 15055 14495
= 15054 1
+ 14454 14646
+ 14453 15058
+ 14479 14648
+ 14478 15060
= 15061 14502
= 15060 1
+ 14454 14458
+ 14455 15064
+ 14479 14483
+ 14480 15066
= 15067 14509
spec 14535 14458 14536
refl 15065
law 15070
subst 15068 15064 14986 15069 15071
+ 14479 14509
+ 14480 14533
= 15073 15074
+ 13661 8
+ 13661 1
+ 5 15077
= 15076 15078
all 15079
spec 34 14454 2741
spec 15080 14455 15081
spec 15075 14458 15082
subst 15063 15065 14987 15072 15083
refl 15059
law 15085
subst 15062 15058 14987 15084 15086
+ 14479 14502
+ 14478 14533
= 15088 15089
spec 15080 14453 15081
spec 15090 14646 15091
subst 15057 15059 14988 15087 15092
refl 15053
law 15094
subst 15056 15052 14988 15093 15095
+ 14479 14495
+ 14476 14533
= 15097 15098
spec 15080 64 15081
spec 15099 14979 15100
subst 15051 15053 14989 15096 15101
refl 15047
law 15103
subst 15050 15046 14989 15102 15104
+ 14903 1
+ 17 14533
= 15106 15107
spec 10332 14454 10333
spec 15108 14980 15109
subst 14985 15047 14990 15105 15110
subst 14985 14990 14901 15045 15111
* 51 14519
* 14971 14519
+ 15113 15114
* 51 14903
* 14975 14903
+ 15116 15117
= 15118 1
+ 14519 15114
+ 14903 15117
= 15121 15106
= 15117 1
+ 14453 14458
+ 14854 15124
+ 14478 14483
+ 14856 15126
= 15127 1
+ 14455 15124
+ 64 15129
+ 14480 15126
+ 14476 15131
= 15132 14495
+ 14480 14502
+ 14478 14509
= 15134 15135
+ 14576 1
+ 5 15137
= 14579 15138
all 15139
spec 34 14455 2741
spec 15140 14453 15141
spec 15136 14458 15142
refl 15130
law 15144
subst 15133 15129 14979 15143 15145
spec 14859 15124 14860
subst 15128 15130 14980 15146 15147
* 14970 14519
+ 14864 15149
* 5 14903
* 14974 14903
+ 15151 15152
= 15153 1
+ 14854 15149
+ 14856 15152
= 15156 14857
= 15152 1
* 14970 5
* 14970 14454
+ 15159 15160
* 14974 17
* 14974 14479
+ 15162 15163
= 15164 1
+ 14453 15160
+ 14478 15163
= 15167 14502
= 15163 1
* 112 14454
* 1 15170
* 127 14479
* 5 15172
= 15173 59
= 15172 1
* 1523 112
* 14447 127
= 15177 14315
refl 15176
law 15179
subst 15178 1523 14454 14875 15180
= 1 15177
* 14447 1
* 127 1444
= 15183 15184
all 14337
spec 86 112 2741
spec 15186 17 15187
spec 15185 112 15188
subst 15182 15176 15170 15189 15180
subst 15175 15176 14702 15181 15190
subst 15175 14702 14457 14716 15191
refl 15171
law 15193
subst 15174 15170 14457 15192 15194
* 14974 1
* 5 14323
= 15196 15197
spec 85 112 14320
spec 15198 14454 15199
subst 15169 15171 14458 15195 15200
refl 15166
law 15202
subst 15168 15160 14458 15201 15203
+ 1 15163
= 15164 15205
= 15162 1
* 1 148
* 5 146
= 15209 59
spec 14873 5 14874
refl 15208
law 15212
subst 15210 148 14452 15211 15213
spec 15198 5 15199
subst 15207 15208 14453 15214 15215
refl 15161
law 15217
subst 15206 15159 14453 15216 15218
subst 15165 15166 15124 15204 15219
* 14974 25
+ 15162 15196
= 15221 15222
* 17 225
* 15224 8
* 15224 5
* 15224 1
+ 15226 15227
= 15225 15228
all 15229
spec 74 14970 2741
spec 15230 5 15231
spec 15223 14454 15232
subst 15158 15161 15124 15220 15233
refl 15155
law 15235
subst 15157 15149 15124 15234 15236
+ 1 15152
= 15153 15238
refl 15150
law 15240
subst 15239 14864 14854 14869 15241
subst 15154 15155 15125 15237 15242
* 14975 1
+ 59 15196
= 15244 15245
spec 79 14970 13907
spec 15246 14519 15247
subst 15123 15150 15125 15243 15248
subst 15123 15125 14980 15148 15249
refl 15120
law 15251
subst 15122 15114 14980 15250 15252
+ 1 15117
= 15118 15254
= 15116 1
* 51 14454
+ 342 15257
* 51 14479
+ 7091 15259
= 15260 1
+ 5 15257
+ 17 15259
= 15263 25
spec 56 14454 2741
refl 15262
law 15266
subst 15264 15257 14454 15265 15267
+ 1 15259
= 15260 15269
spec 56 5 2741
refl 15258
law 15272
subst 15270 342 5 15271 15273
subst 15261 15262 14519 15268 15274
* 51 25
+ 7091 55
= 15276 15277
* 51 8
+ 342 55
= 15279 15280
all 15281
spec 74 51 2741
spec 15282 5 15283
spec 15278 14454 15284
subst 15256 15258 14519 15275 15285
refl 15115
law 15287
subst 15255 15113 14519 15286 15288
subst 15119 15120 14981 15253 15289
* 14976 1
+ 55 15244
= 15291 15292
spec 13999 14971 14000
spec 15293 14519 15294
subst 14978 15115 14981 15290 15295
subst 14978 14981 14901 15112 15296
* 14972 1613
* 14976 14448
= 15299 15291
refl 15298
law 15301
subst 15300 1613 14519 14879 15302
* 1 14448
= 14449 15304
= 915 1
+ 14971 51
+ 14975 51
= 15308 1
+ 51 14970
+ 1 15310
+ 5 341
+ 51 8
= 15312 15313
spec 34 1 2741
spec 33 51 15315
spec 15314 14970 15316
+ 14970 51
+ 1 15318
+ 14974 51
+ 5 15320
= 15321 8
+ 14974 1
+ 1 14974
= 15323 15324
spec 15 14970 2741
spec 15325 51 15326
refl 15319
law 15328
subst 15322 15318 15310 15327 15329
+ 14975 1
+ 5 15323
= 15331 15332
spec 22 14970 10345
spec 15333 51 15334
subst 15309 15319 15311 15330 15335
subst 15309 15311 14972 15317 15336
s 14971
= 1 15308
+ 14971 0
s 15340
+ 14975 0
s 15342
= 15343 193
add0 14971
law 15345
refl 15341
law 15347
subst 15344 15340 14971 15346 15348
addS 14971 0
law 15350
subst 15309 15341 15338 15349 15351
refl 15307
law 15353
subst 15339 15307 15338 15352 15354
= 915 193
= 231 1
* 14621 1
* 13976 5
= 15359 1
+ 55 1444
+ 342 14677
= 15362 1
+ 1 1444
+ 5 14677
= 15365 8
spec 14873 1 14874
refl 15364
law 15368
subst 15366 1444 14970 15367 15369
+ 1 14677
= 15362 15371
refl 15361
law 15373
subst 15372 55 1 14382 15374
subst 15363 15364 14971 15370 15375
* 13976 1
+ 55 14323
= 15377 15378
spec 13999 112 14000
spec 15379 1 15380
subst 15360 15361 14971 15376 15381
= 231 64
refl 251
law 15384
subst 15383 246 14621 14847 15385
subst 15357 15358 14971 15382 15386
refl 1612
law 15388
subst 15356 251 14971 15387 15389
subst 15306 15338 15307 15355 15390
subst 15306 15307 14972 15337 15391
refl 1614
law 15393
subst 15305 1612 14972 15392 15394
subst 14969 15298 14973 15303 15395
subst 14969 14973 14901 15297 15396
refl 1615
law 15398
subst 14968 1614 14901 15397 15399
subst 14451 14902 14464 14967 15400
subst 14451 14464 1619 14897 15401
gen 15402
gen 15403
gen 15404
gen 15405
mp 1624 14446 15406
intro 15407
imp 1593 13182
all 15409
imp 15410 89
all 15411
imp 15412 89
imp 204 15413
all 15414
spec 15414 1 2741
spec 92 1 2741
mp 92 15416 15417
intro 15418
imp 263 13182
all 15420
imp 15421 89
all 15422
imp 15423 89
imp 219 15424
imp 15414 15425
all 15426
imp 373 1602
all 15428
imp 15429 89
all 15430
imp 15431 89
imp 97 15432
ind 15414
* 6 112
s 15435
* 15436 1
* 279 0
s 15438
= 15437 15439
imp 15440 89
all 15441
imp 15442 89
imp 373 15443
all 15444
spec 15430 0 2741
spec 181 1 2741
imp 97 186
imp 12501 15448
spec 6856 0 6857
spec 15449 1 15450
mp 373 15451 2741
spec 97 1 2741
mp 97 15452 15453
mp 180 15447 15454
intro 15455
dne 15456
intro 15457
gen 15458
mp 15445 15446 15459
intro 15460
intro 15461
mp 15433 15434 15462
spec 13119 5 13120
mp 102 15464 13122
mp 219 15465 2741
mp 204 2741 15466
= 7 223
imp 15468 89
all 15469
imp 15470 89
* 10857 17
s 15472
= 13192 15473
imp 15474 89
all 15475
imp 15476 89
imp 15471 15477
all 15478
imp 15479 89
all 15480
imp 15481 89
* 1554 5
= 15483 13405
imp 15484 89
all 15485
imp 15486 89
imp 15487 89
all 15488
= 169 112
imp 15490 89
all 15491
imp 15492 89
= 113 112
imp 15494 89
all 15495
imp 15496 89
* 1668 5
= 15498 13417
imp 15499 89
all 15500
imp 15501 89
imp 15502 89
all 15503
imp 15504 89
imp 13173 15505
imp 13343 15506
imp 12625 15507
imp 12618 15508
imp 12139 12667
imp 1435 15510
all 15511
* 1749 5
s 13443
= 15513 15514
imp 15515 89
all 15516
imp 15517 89
imp 15518 89
all 15519
imp 15520 89
imp 219 15521
imp 12748 15522
imp 15512 15523
imp 12663 15524
all 15525
= 341 690
imp 15527 89
all 15528
imp 15529 89
= 59 396
imp 15531 89
all 15532
imp 15533 89
imp 1538 15534
imp 1435 15535
all 15536
* 10996 5
* 12821 1
s 15539
= 15538 15540
imp 15541 89
all 15542
imp 15543 89
imp 15544 89
all 15545
imp 15546 89
imp 219 15547
imp 1549 15548
imp 15537 15549
imp 15530 15550
all 15551
all 15552
spec 1570 112 2741
spec 15553 17 15554
spec 15526 17 15555
spec 15509 5 15556
mp 1534 15557 2741
mp 1545 15558 2741
spec 92 17 2741
mp 15497 15559 15560
mp 15493 15561 2741
* 13550 17
s 15563
= 13578 15564
imp 15565 89
all 15566
imp 15567 89
imp 585 15568
all 15569
imp 15570 89
all 15571
imp 15572 89
* 12921 1
* 12955 17
s 15575
= 15574 15576
imp 15577 89
all 15578
imp 15579 89
imp 1958 15580
all 15581
imp 15582 89
all 15583
imp 15584 89
* 127 15564
+ 15586 17
* 13550 15587
s 15588
= 13578 15589
imp 15590 89
all 15591
imp 15592 89
imp 585 15593
all 15594
* 17 13405
+ 15596 1
spec 15583 15597 2741
* 10996 1
= 15599 5
imp 15600 89
all 15601
imp 15602 89
s 13653
* 13241 15604
* 112 15604
+ 15606 5
* 10857 15607
s 15608
= 1 15589
* 13550 1
s 15611
* 127 15612
+ 15613 1
* 13550 15614
s 15615
* 13552 15612
= 15616 15617
* 12955 1
s 15619
* 5 15620
+ 15621 1
* 12955 15622
s 15623
* 12955 5
s 15625
* 15626 15620
= 15624 15627
all 15628
spec 1581 10857 2741
spec 15629 112 15630
spec 15618 5 15631
refl 15609
law 15633
subst 15610 15609 15605 15632 15634
imp 4683 89
* 13552 15564
= 13578 15637
imp 15638 89
all 15639
imp 15640 89
* 12955 225
s 15642
= 15599 15643
imp 15644 89
all 15645
imp 15646 89
* 15643 5
= 15599 15648
imp 15649 89
all 15650
imp 15651 89
imp 15647 15652
= 13502 17
imp 15654 89
all 15655
imp 15656 89
= 13502 69
imp 15658 89
all 15659
imp 15660 89
imp 15657 15661
all 15662
* 193 673
s 15664
spec 1455 15665 2741
spec 15663 13241 15666
spec 15653 15604 15667
= 15574 15643
imp 15669 89
all 15670
imp 15671 89
imp 1798 15672
spec 15673 1 2741
spec 209 127 11136
spec 1457 127 11138
mp 585 15676 2741
mp 11966 15675 15677
mp 15636 15678 2741
mp 932 15674 15679
mp 13582 15668 15680
mp 15641 2741 15681
intro 15682
* 12955 112
s 15684
* 15643 15685
= 15574 15686
imp 15687 89
all 15688
imp 15689 89
subst 2598 1 127 2741 2748
* 674 396
s 15692
* 15693 1
= 15694 5
imp 15695 89
all 15696
imp 15697 89
* 15604 13241
= 1 15637
* 13552 1
* 1 13552
= 15701 15702
spec 66 13241 2741
spec 15703 15604 15704
refl 15605
law 15706
subst 15700 15605 15699 15705 15707
* 226 690
s 15709
* 15710 1
= 15711 15564
imp 15712 89
all 15713
imp 15714 89
= 15694 15685
imp 15716 89
all 15717
imp 15718 89
* 15685 5
= 15694 15720
imp 15721 89
all 15722
imp 15723 89
imp 15719 15724
* 783 374
s 15726
* 15727 1
= 15728 17
imp 15729 89
all 15730
imp 15731 89
= 15728 69
imp 15733 89
all 15734
imp 15735 89
imp 15732 15736
all 15737
* 223 673
s 15739
spec 1455 15740 2741
spec 15738 15604 15741
spec 15725 13241 15742
* 15740 17
= 15744 15604
spec 15713 17 2741
mp 15745 15746 2741
intro 15747
mp 15715 15743 15748
subst 15698 15699 15605 15708 15749
subst 15690 127 1 15691 15750
mp 15641 2741 15751
intro 15752
mp 15636 15683 15753
intro 15754
dne 15755
subst 15603 15605 15609 15635 15756
intro 15757
gen 15758
mp 15595 15598 15759
intro 15760
mp 15585 2741 15761
intro 15762
gen 15763
mp 15486 2741 15764
intro 15765
dne 15766
mp 15573 2741 15767
intro 15768
gen 15769
mp 15489 15562 15770
intro 15771
dne 15772
mp 15482 2741 15773
intro 15774
gen 15775
mp 15412 15467 15776
intro 15777
dne 15778
intro 15779
intro 15780
gen 15781
mp 15427 15463 15782
mp 15415 15419 15783
intro 15784
intro 15785
gen 15786
gen 15787
mp 1611 15408 15788
intro 15789
s 148
* 17 15791
+ 15792 5
* 112 15793
s 15794
= 15795 1
* 17 17
* 5 15797
* 1 15798
* 1 17
+ 15800 14476
+ 15799 15801
+ 51 15802
s 1523
* 15804 15791
= 1 15805
= 15805 1
+ 51 14476
+ 51 15800
* 15808 15809
+ 51 14454
+ 51 14452
* 15811 15812
= 15813 1
+ 15799 14476
+ 15809 15815
* 5 14457
+ 15817 14454
+ 15812 15818
= 15819 1
+ 15800 15815
+ 51 15821
+ 14452 15818
+ 51 15823
= 15824 341
+ 15817 1
+ 14452 15826
+ 14452 1
+ 15817 15828
= 15827 15829
+ 14477 8
+ 14477 1
+ 5 15832
= 15831 15833
all 15834
spec 34 15800 2741
spec 15835 15799 15836
spec 15830 14476 15837
refl 15822
law 15839
subst 15825 15821 15802 15838 15840
+ 15812 1
+ 51 15828
= 15842 15843
+ 13995 1
= 15845 15313
all 15846
spec 23 51 2741
spec 15847 15800 15848
spec 15844 15815 15849
subst 15820 15822 15803 15841 15850
* 51 15809
* 14476 15809
+ 15852 15853
* 51 15812
* 14454 15812
+ 15855 15856
= 15857 1
+ 15809 15853
+ 15812 15856
= 15860 15842
= 15856 1
+ 14476 15799
+ 14454 1
+ 1 14454
= 15864 15865
spec 15 14476 2741
spec 15866 15799 15867
* 14476 15800
+ 14774 15869
* 14454 51
* 14454 14452
+ 15871 15872
= 15873 1
+ 14476 15869
+ 14454 15872
= 15876 15864
= 15872 1
* 1 15797
* 5 15879
* 5 14456
* 17 15881
= 15882 1
* 64 15797
spec 14783 15797 14784
* 59 15797
* 69 14456
* 1 14456
= 15887 15888
= 70 15800
spec 66 5 2741
spec 15890 1 15891
refl 15886
law 15893
subst 15889 59 64 15892 15894
= 1 15887
* 148 1
* 112 59
= 15897 15898
all 15899
spec 86 5 2741
spec 15900 1 15901
spec 84 15797 15902
subst 15896 15886 15880 15903 15894
subst 15883 15886 15884 15895 15904
subst 15883 15884 15799 15885 15905
* 17 15800
* 5 15907
* 112 14452
* 17 15909
= 15910 70
= 15909 1
* 15800 17
* 14452 1
* 5 1444
= 15914 15915
spec 85 17 14320
spec 15916 17 15917
* 70 17
* 148 112
= 15920 14970
= 1444 14970
spec 66 17 2741
spec 15922 1 15923
refl 15919
law 15925
subst 15921 70 15800 15924 15926
= 1 15920
spec 14713 1 14714
spec 15899 17 15929
subst 15928 15919 15907 15930 15926
subst 15912 15919 15913 15927 15931
subst 15912 15913 15879 15918 15932
refl 15908
law 15934
subst 15911 15907 15879 15933 15935
* 17 1444
= 14801 15937
spec 15900 17 15901
spec 15938 15800 15939
subst 15878 15908 15880 15936 15940
subst 15878 15880 15799 15906 15941
refl 15875
law 15943
subst 15877 15869 15799 15942 15944
+ 1 15872
= 15873 15946
spec 53 14476 2741
refl 15870
law 15949
subst 15947 14774 14476 15948 15950
subst 15874 15875 15863 15945 15951
* 14454 341
+ 15871 14801
= 15953 15954
* 14479 8
* 14479 5
+ 15957 14707
= 15956 15958
all 15959
spec 74 14476 2741
spec 15960 51 15961
spec 15955 15800 15962
subst 15862 15870 15863 15952 15963
subst 15862 15863 15815 15868 15964
refl 15859
law 15966
subst 15861 15853 15815 15965 15967
+ 1 15856
= 15857 15969
= 15855 1
* 51 51
* 51 15800
+ 15972 15973
* 51 14452
+ 15972 15975
= 15976 1
+ 51 15973
+ 51 15975
= 15979 341
spec 56 15800 2741
refl 15978
law 15982
subst 15980 15973 15800 15981 15983
+ 1 15975
= 15976 15985
spec 56 51 2741
refl 15974
law 15988
subst 15986 15972 51 15987 15989
subst 15977 15978 15809 15984 15990
* 51 341
+ 15972 55
= 15992 15993
spec 15282 51 15283
spec 15994 15800 15995
subst 15971 15974 15809 15991 15996
refl 15854
law 15998
subst 15970 15852 15809 15997 15999
subst 15858 15859 15816 15968 16000
* 15811 1
+ 55 14801
= 16002 16003
spec 13999 14476 14000
spec 16004 15809 16005
subst 15814 15854 15816 16001 16006
subst 15814 15816 15803 15851 16007
* 15808 1572
* 15811 15791
= 16010 16002
= 15791 1
+ 15800 51
+ 1 14452
= 15828 16014
spec 15 15800 2741
spec 16015 51 16016
s 15800
+ 14452 51
= 1 16019
= 16019 1
+ 15800 0
s 16022
+ 14452 0
s 16024
= 16025 193
add0 15800
law 16027
refl 16023
law 16029
subst 16026 16022 15800 16028 16030
addS 15800 0
law 16032
subst 16021 16023 16018 16031 16033
refl 16013
law 16035
subst 16020 16013 16018 16034 16036
= 15791 193
refl 1572
law 16039
subst 16038 70 15800 15924 16040
subst 16012 16018 16013 16037 16041
subst 16012 16013 15809 16017 16042
refl 16009
law 16044
subst 16011 1572 15809 16043 16045
* 1 15791
= 15805 16047
= 15804 1
+ 14476 51
spec 15866 51 15867
s 14476
+ 14454 51
= 1 16053
= 16053 1
+ 14476 0
s 16056
+ 14454 0
s 16058
= 16059 193
add0 14476
law 16061
refl 16057
law 16063
subst 16060 16056 14476 16062 16064
addS 14476 0
law 16066
subst 16055 16057 16052 16065 16067
refl 16050
law 16069
subst 16054 16050 16052 16068 16070
= 15804 193
spec 15922 5 15923
refl 1577
law 16074
subst 16072 69 14476 16073 16075
subst 16049 16052 16050 16071 16076
subst 16049 16050 15808 16051 16077
refl 1578
law 16079
subst 16048 1577 15808 16078 16080
subst 15807 16009 15810 16046 16081
subst 15807 15810 15803 16008 16082
subst 15806 1578 15803 16083 16080
+ 15802 51
+ 14452 14454
+ 15817 16086
+ 16087 51
= 16088 1
+ 51 15801
+ 15799 16090
+ 15817 341
+ 51 15826
= 16092 16093
* 17 14482
+ 16095 8
+ 16095 1
+ 5 16097
= 16096 16098
all 16099
spec 34 15799 2741
spec 16100 51 16101
spec 16094 15801 16102
+ 15801 51
+ 15799 16104
+ 16086 51
+ 15817 16106
= 16107 15826
= 16106 1
+ 15800 15808
+ 14452 341
= 16111 15843
spec 15835 51 15836
spec 16112 14476 16113
+ 15800 16050
+ 14452 16053
= 16116 15828
refl 16115
law 16118
subst 16117 16050 15808 16051 16119
+ 16086 1
+ 14452 15864
= 16121 16122
+ 14477 5
+ 16124 1
= 16125 15831
all 16126
spec 23 15800 2741
spec 16127 14476 16128
spec 16123 51 16129
subst 16109 16115 16110 16120 16130
subst 16109 16110 16090 16114 16131
refl 16105
law 16133
subst 16108 16104 16090 16132 16134
+ 16087 1
+ 15817 16121
= 16136 16137
+ 16095 5
+ 16139 1
= 16140 16096
all 16141
spec 23 15799 2741
spec 16142 15801 16143
spec 16138 51 16144
subst 16089 16105 16091 16135 16145
subst 16089 16091 15803 16103 16146
s 15802
= 1 16088
+ 15802 0
s 16150
+ 16087 0
s 16152
= 16153 193
add0 15802
law 16155
refl 16151
law 16157
subst 16154 16150 15802 16156 16158
addS 15802 0
law 16160
subst 16089 16151 16148 16159 16161
refl 16085
law 16163
subst 16149 16085 16148 16162 16164
= 15795 193
= 15794 1
* 1 14476
+ 16168 5
+ 1 16169
* 17 16170
* 5 14454
+ 16172 17
+ 5 16173
* 112 16174
= 16175 1
* 17 16169
+ 70 16177
* 112 16173
+ 148 16179
= 16180 1
+ 15800 16177
+ 14452 16179
= 16183 15828
= 16179 1
* 17 16168
+ 16186 69
* 112 16172
+ 16188 1523
= 16189 1
+ 15799 69
+ 15817 1523
= 16192 15826
refl 16191
law 16194
subst 16193 69 14476 16073 16195
+ 1 1523
= 16189 16197
= 16188 1
* 17 14476
* 1 16200
* 5 15170
= 16202 59
= 15170 1
* 14476 17
spec 15938 17 15939
* 69 17
= 15176 14970
refl 16207
law 16209
subst 16208 69 14476 16073 16210
= 1 15176
* 1523 1
* 112 70
= 16213 16214
spec 14713 5 14714
spec 16215 17 16216
subst 16212 16207 16200 16217 16210
subst 16204 16207 16205 16211 16218
subst 16204 16205 15798 16206 16219
refl 16201
law 16221
subst 16203 16200 15798 16220 16222
* 15800 14476
spec 15916 14476 15917
* 70 14476
* 148 14454
= 16227 14455
refl 16226
law 16229
subst 16228 70 15800 15924 16230
= 1 16227
spec 15899 14476 15929
subst 16232 16226 16186 16233 16230
subst 16199 16226 16224 16231 16234
subst 16199 16224 16201 16225 16235
subst 16199 16201 15799 16223 16236
refl 16187
law 16238
subst 16198 16186 15799 16237 16239
subst 16190 16191 15815 16196 16240
+ 16172 1
* 112 16242
+ 16188 1444
= 16243 16244
spec 14680 16168 14681
spec 16245 5 16246
subst 16185 16187 15815 16241 16247
refl 16182
law 16249
subst 16184 16177 15815 16248 16250
+ 1 16179
= 16180 16252
refl 16178
law 16254
subst 16253 70 15800 15924 16255
subst 16181 16182 15821 16251 16256
spec 14680 1 14681
spec 13843 16169 16258
subst 16176 16178 15821 16257 16259
subst 16176 15821 15802 15838 16260
= 15794 1444
= 15793 1
+ 16169 1
+ 16173 5
= 16265 1
+ 16168 13
+ 16172 8
+ 5 16242
= 16268 16269
* 17 14479
+ 16271 8
+ 16271 1
+ 5 16273
= 16272 16274
all 16275
spec 34 16168 2741
spec 16276 1 16277
spec 16270 5 16278
+ 16168 8
+ 16172 18
= 16281 16242
refl 16280
law 16283
subst 16282 8 13 10358 16284
+ 16173 1
+ 16172 25
= 16286 16287
+ 16271 5
+ 16289 1
= 16290 16272
all 16291
spec 23 16168 2741
spec 16292 5 16293
spec 16288 1 16294
subst 16266 16280 16267 16285 16295
subst 16266 16267 16170 16279 16296
= 15793 13
= 15792 1
* 5 15809
* 17 15812
= 16301 1
+ 5 16168
spec 10356 16168 10357
* 5 15800
+ 13827 16305
* 17 14452
+ 13830 16307
= 16308 1
+ 5 16305
+ 17 16307
= 16311 25
= 16307 1
* 64 17
spec 14783 17 14784
* 59 17
* 69 112
= 16317 14970
refl 16316
law 16319
subst 16318 59 64 15892 16320
= 1 16317
spec 84 17 15902
subst 16322 16316 16305 16323 16320
subst 16313 16316 16314 16321 16324
subst 16313 16314 16168 16315 16325
refl 16310
law 16327
subst 16312 16305 16168 16326 16328
+ 1 16307
= 16308 16330
refl 16306
law 16332
subst 16331 13827 5 13853 16333
subst 16309 16310 16303 16329 16334
spec 13860 15800 13861
subst 16302 16306 16303 16335 16336
subst 16302 16303 16169 16304 16337
= 15792 70
refl 1573
law 16340
subst 16339 1572 15809 16043 16341
subst 16299 16300 16169 16338 16342
refl 1574
law 16344
subst 16298 1573 16169 16343 16345
subst 16263 16264 16170 16297 16346
refl 1575
law 16348
subst 16262 1574 16170 16347 16349
subst 16167 16171 15802 16261 16350
refl 1576
law 16352
subst 16166 1575 15802 16351 16353
subst 15796 16148 16085 16165 16354
subst 15796 16085 15803 16147 16355
subst 15796 15803 1578 16084 16356
gen 16357
gen 16358
gen 16359
mp 1582 15790 16360
intro 16361
* 6734 5
* 15740 1
s 16364
= 16363 16365
imp 16366 89
all 16367
imp 16368 89
imp 16369 89
all 16370
imp 16371 89
= 58 225
imp 16373 89
all 16374
spec 12624 193 2741
spec 1171 1 2741
mp 1171 16376 16377
= 113 127
imp 16379 89
all 16380
imp 16381 89
imp 1714 186
imp 12463 16383
spec 6856 17 6857
spec 16384 112 16385
+ 193 5
= 16387 17
spec 1591 5 2741
+ 6 17
= 16390 1
+ 51 13
+ 168 5
= 1 16393
= 16393 1
+ 51 17
+ 16396 5
= 16397 1
+ 51 18
= 16399 341
refl 15313
law 16401
subst 16400 8 13 10358 16402
+ 16396 1
+ 51 25
= 16404 16405
spec 15847 5 15848
spec 16406 1 16407
subst 16398 15313 16392 16403 16408
= 16393 13
= 168 1
+ 5 51
spec 10356 51 10357
+ 17 51
= 1 16414
= 16414 1
+ 5 0
s 16417
+ 17 0
s 16419
= 16420 193
add0 5
law 16422
refl 16418
law 16424
subst 16421 16417 5 16423 16425
addS 5 0
law 16427
subst 16416 16418 6 16426 16428
refl 16412
law 16430
subst 16415 16412 6 16429 16431
subst 16411 16412 13995 16413 16432
refl 7
law 16434
subst 16410 6 13995 16433 16435
subst 16395 15845 16392 16409 16436
subst 16394 7 16392 16437 16435
+ 341 5
spec 15847 1 15848
spec 15846 5 16440
= 16390 42
= 6 1
+ 1 51
spec 15 1 2741
spec 14 51 16445
= 1 16412
= 16412 1
+ 1 0
s 16449
= 16418 193
add0 1
law 16452
refl 16450
law 16454
subst 16451 16449 1 16453 16455
addS 1 0
law 16457
subst 16448 16450 193 16456 16458
refl 16444
law 16460
subst 16447 16444 193 16459 16461
subst 16443 16444 341 16446 16462
refl 16387
law 16464
subst 16442 193 341 16463 16465
subst 16391 16439 16392 16441 16466
subst 16391 16392 7 16438 16467
subst 16391 7 17 2741 16468
mp 16388 16389 16469
intro 16470
mp 1593 16386 16471
mp 16382 16472 2741
mp 13173 16378 16473
* 10963 5
s 15711
= 16475 16476
imp 16477 89
all 16478
imp 16479 89
imp 16480 89
all 16481
imp 16482 89
* 6734 1
* 6733 6733
* 6733 16485
s 16486
= 16484 16487
imp 16488 89
all 16489
= 341 6733
imp 16491 89
all 16492
imp 16493 89
spec 1521 1550 2741
= 341 231
imp 16496 89
all 16497
imp 16498 89
imp 1435 16499
imp 13351 16500
spec 1442 168 2741
spec 16501 225 16502
mp 13347 16503 13382
mp 12663 16504 2741
mp 16494 16495 16505
* 226 396
s 16507
* 16508 5
s 15694
= 16509 16510
imp 16511 89
all 16512
imp 16513 89
imp 16514 89
all 16515
imp 16516 89
* 223 17
* 223 10962
* 16518 16519
+ 16520 5
* 10963 16521
= 16522 16476
imp 16523 89
all 16524
imp 16525 89
* 246 5
* 246 6733
* 16527 16528
+ 16529 1
spec 16515 16530 2741
* 6734 16530
* 15740 16529
s 16533
= 16532 16534
spec 16524 16529 2741
= 16522 1
* 6734 16529
+ 16538 16484
* 10963 16520
+ 16540 16475
= 16541 1
+ 16538 16487
* 10962 10962
* 10962 16544
s 16545
+ 16540 16546
= 16547 1
* 1667 16529
s 16549
+ 16538 16550
* 6786 16520
s 16552
+ 16540 16553
= 16554 1
+ 6734 1667
* 16556 16529
s 16557
+ 10963 6786
* 16559 16520
s 16560
* 1 16520
s 16562
= 16561 16563
= 1 15710
= 15710 1
+ 246 168
* 16567 673
s 16568
+ 223 246
* 16570 690
s 16571
= 16572 1
+ 6733 1667
s 16574
= 1 16559
+ 10963 1
+ 10962 1
s 16578
= 16577 16579
spec 11 6733 2741
spec 16580 1667 16581
refl 16556
law 16583
subst 16576 16556 16575 16582 16584
= 16572 193
* 16570 1
+ 234 251
= 16587 16588
+ 226 5
* 16590 1
* 226 1
+ 16592 59
= 16591 16593
all 16594
spec 80 246 2741
spec 16595 168 16596
spec 16589 673 16597
refl 16569
law 16599
subst 16586 16568 16574 16598 16600
subst 16573 16575 16556 16585 16601
* 1 690
s 16603
= 15710 16604
+ 246 17
s 16606
= 1 16570
addS 246 17
law 16609
refl 16567
law 16611
subst 16608 16567 16607 16610 16612
= 226 193
+ 223 112
= 1 16615
refl 16606
law 16617
subst 16616 16606 127 2741 16618
refl 223
law 16620
subst 16614 127 16606 16619 16621
subst 14007 16607 16567 16613 16622
refl 15740
law 16624
subst 16605 223 16567 16623 16625
subst 16566 16569 16556 16602 16626
subst 16565 15740 16556 16627 16625
refl 16558
law 16629
subst 16564 16556 15740 16628 16630
+ 16538 16549
s 16632
+ 16540 16552
s 16634
= 16635 193
= 1 16560
* 16559 1
* 10963 1
* 6786 1
+ 16639 16640
= 16638 16641
+ 16508 5
* 16643 1
* 16508 1
+ 16645 59
= 16644 16646
all 16647
spec 80 6734 2741
spec 16648 1667 16649
spec 16642 16529 16650
refl 16557
law 16652
subst 16637 16557 16632 16651 16653
refl 16633
law 16655
subst 16636 16632 16557 16654 16656
addS 16538 16549
law 16658
subst 16555 16633 16558 16657 16659
subst 16555 16558 16534 16631 16660
+ 16540 193
= 16547 16662
= 1 16552
= 16552 1
* 168 16527
* 673 16528
* 16666 16667
* 690 16519
* 1 16669
= 16670 16545
* 246 16518
= 1 16672
= 16672 1
* 168 5
* 246 16675
* 246 17
* 223 16677
= 16678 234
refl 16676
law 16680
subst 16679 16675 673 2741 16681
+ 16172 14452
+ 14476 16683
+ 5 16684
= 1 16678
= 16678 1
+ 5 14476
* 14621 16688
* 13976 14459
= 16690 1
+ 16688 16683
+ 14459 1
+ 17 15864
= 16693 16694
spec 10332 14476 10333
spec 16695 16683 16696
* 51 16688
* 112 16688
+ 16698 16699
* 51 14459
* 127 14459
+ 16701 16702
= 16703 1
+ 16688 16699
+ 14459 16702
= 16706 16693
= 16702 1
+ 14452 16172
+ 1 14477
= 15832 16710
spec 15 14452 2741
spec 16711 16172 16712
* 112 14476
+ 148 16714
* 127 14454
+ 146 16716
= 16717 1
+ 14452 16714
+ 14477 16716
= 16720 15832
= 16716 1
* 5 1523
* 17 14447
= 16724 70
refl 16723
law 16726
subst 16725 1523 14454 14875 16727
* 14452 17
* 14477 1
* 17 14323
= 16730 16731
spec 15900 112 15901
spec 16732 17 16733
* 148 17
* 146 112
= 16736 14970
refl 16735
law 16738
subst 16737 148 14452 15211 16739
= 1 16736
* 146 1
* 127 70
= 16742 16743
spec 15186 5 15187
spec 16744 17 16745
subst 16741 16735 16714 16746 16739
subst 16722 16735 16729 16740 16747
subst 16722 16729 16723 16734 16748
subst 16722 16723 16172 16728 16749
refl 16719
law 16751
subst 16721 16714 16172 16750 16752
+ 1 16716
= 16717 16754
refl 16715
law 16756
subst 16755 148 14452 15211 16757
subst 16718 16719 16709 16753 16758
* 127 25
+ 146 14323
= 16760 16761
* 225 8
+ 14325 13992
= 16763 16764
all 16765
spec 74 112 2741
spec 16766 5 16767
spec 16762 14476 16768
subst 16708 16715 16709 16759 16769
subst 16708 16709 16683 16713 16770
refl 16705
law 16772
subst 16707 16699 16683 16771 16773
+ 1 16702
= 16703 16775
= 16701 1
* 51 14476
+ 342 16778
+ 7091 15257
= 16780 1
+ 5 16778
+ 17 15257
= 16783 25
spec 56 14476 2741
refl 16782
law 16786
subst 16784 16778 14476 16785 16787
+ 1 15257
= 16780 16789
refl 16779
law 16791
subst 16790 342 5 15271 16792
subst 16781 16782 16688 16788 16793
spec 15278 14476 15284
subst 16777 16779 16688 16794 16795
refl 16700
law 16797
subst 16776 16698 16688 16796 16798
subst 16704 16705 16692 16774 16799
spec 15379 16688 15380
subst 16691 16700 16692 16800 16801
subst 16691 16692 16685 16697 16802
* 14621 16675
* 13976 16677
= 16805 15377
= 16677 1
* 16396 5
* 14621 17
= 16809 1
+ 342 69
+ 7091 1523
= 16812 1
+ 5 69
+ 17 1523
= 16815 25
refl 16814
law 16817
subst 16816 69 14476 16073 16818
= 16812 16197
refl 16811
law 16821
subst 16820 342 5 15271 16822
subst 16813 16814 16688 16819 16823
= 15358 15361
spec 13999 17 14000
spec 16825 5 16826
subst 16810 16811 16688 16824 16827
= 16677 15800
= 246 1
spec 12255 51 12256
= 1 14829
= 14829 1
= 14834 193
add0 17
law 16835
refl 16420
law 16837
subst 16834 16419 17 16836 16838
addS 17 0
law 16840
subst 16833 16420 168 16839 16841
refl 16414
law 16843
subst 16832 16414 168 16842 16844
subst 16830 16414 16396 16831 16845
refl 16675
law 16847
subst 16829 168 16396 16846 16848
subst 16807 16808 16688 16828 16849
refl 16804
law 16851
subst 16806 16675 16688 16850 16852
* 1 16677
= 16678 16854
subst 16855 246 14621 14847 16681
subst 16687 16804 16689 16853 16856
subst 16687 16689 16685 16803 16857
subst 16686 16676 16685 16858 16681
+ 5 14452
* 16396 16860
+ 17 14477
* 14621 16862
= 16863 1
+ 14476 16172
+ 16860 16865
+ 14454 16271
+ 16862 16867
= 16868 1
+ 14452 16865
+ 5 16870
+ 14477 16867
+ 17 16872
= 16873 25
= 16872 1
+ 14476 16709
+ 14477 16271
+ 14454 16877
= 16878 15864
refl 16876
law 16880
subst 16879 16709 16683 16713 16881
+ 14477 15864
+ 14454 15832
= 16883 16884
+ 14592 8
+ 14592 1
+ 5 16887
= 16886 16888
all 16889
spec 34 14452 2741
spec 16890 14476 16891
spec 16885 16172 16892
subst 16875 16876 16684 16882 16893
refl 16871
law 16895
subst 16874 16870 16684 16894 16896
+ 16862 1
+ 17 15832
= 16898 16899
spec 10332 14452 10333
spec 16900 16865 16901
subst 16869 16871 16685 16897 16902
* 51 16860
* 17 16860
+ 16904 16905
* 51 16862
* 112 16862
+ 16907 16908
= 16909 1
+ 16860 16905
+ 16862 16908
= 16912 16898
= 16908 1
+ 69 16307
* 112 14477
+ 1523 16916
= 16917 1
+ 14476 16307
+ 14454 16916
= 16920 15864
= 16916 1
* 14476 112
spec 15938 112 15939
* 1523 127
= 16925 14315
refl 16317
law 16927
subst 16926 69 14476 16073 16928
= 1 16925
spec 16215 112 16216
subst 16930 16317 16307 16931 16928
subst 16922 16317 16923 16929 16932
subst 16922 16923 16172 16924 16933
refl 16919
law 16935
subst 16921 16307 16172 16934 16936
+ 1 16916
= 16917 16938
refl 16915
law 16940
subst 16939 69 14476 16073 16941
subst 16918 16919 16865 16937 16942
* 112 25
+ 1523 1444
= 16944 16945
spec 14680 5 14681
spec 16946 14452 16947
subst 16914 16915 16865 16943 16948
refl 16911
law 16950
subst 16913 16905 16865 16949 16951
+ 1 16908
= 16909 16953
= 16907 1
+ 342 15975
* 51 14477
+ 7091 16957
= 16958 1
+ 5 15975
+ 17 16957
= 16961 25
spec 56 14452 2741
refl 16960
law 16964
subst 16962 15975 14452 16963 16965
+ 1 16957
= 16958 16967
refl 16956
law 16969
subst 16968 342 5 15271 16970
subst 16959 16960 16860 16966 16971
spec 15278 14452 15284
subst 16955 16956 16860 16972 16973
refl 16906
law 16975
subst 16954 16904 16860 16974 16976
subst 16910 16911 16866 16952 16977
spec 16825 16860 16826
subst 16864 16906 16866 16978 16979
subst 16864 16866 16685 16903 16980
* 16396 16527
* 14621 16518
= 16983 15358
= 16518 1
* 14621 5
* 13976 17
= 16987 1
+ 342 148
+ 7091 146
= 16990 1
+ 5 148
+ 17 146
= 16993 25
refl 16992
law 16995
subst 16994 148 14452 15211 16996
+ 1 146
= 16990 16998
refl 16989
law 17000
subst 16999 342 5 15271 17001
subst 16991 16992 16860 16997 17002
spec 15379 5 15380
subst 16988 16989 16860 17003 17004
= 16518 15800
refl 16527
law 17007
subst 17006 246 14621 14847 17008
subst 16985 16986 16860 17005 17009
refl 16982
law 17011
subst 16984 16527 16860 17010 17012
* 1 16518
= 16672 17014
refl 16666
law 17016
subst 17015 168 16396 16846 17017
subst 16674 16982 16861 17013 17018
subst 16674 16861 16685 16981 17019
subst 16674 16685 16676 16859 17020
subst 16674 16676 6733 16682 17021
subst 16673 16666 6733 17022 17017
* 10962 1
= 17024 16545
= 1 16669
= 16669 1
* 673 246
* 17028 6733
* 690 223
* 17030 10962
* 1 10962
= 17031 17032
* 690 1
= 17034 16603
spec 66 673 2741
spec 17035 246 17036
refl 17029
law 17038
subst 17033 17028 6733 17037 17039
= 1 17031
* 17030 1
* 690 234
= 17042 17043
* 396 5
* 17045 1
* 396 59
= 17046 17047
all 17048
spec 86 673 2741
spec 17049 246 17050
spec 17044 6733 17051
subst 17041 17029 16667 17052 17039
subst 17027 17029 16485 17040 17053
refl 16667
law 17055
subst 17026 16667 16485 17054 17056
refl 16486
law 17058
subst 17025 16485 16667 17057 17059
subst 16671 6733 16666 17023 17060
* 16518 1
* 6786 17062
* 16672 17034
= 17063 17064
* 13459 59
* 396 1
* 231 17067
= 17066 17068
all 17069
* 226 17
* 17071 59
* 1780 70
= 17072 17073
all 17074
all 17075
spec 1529 168 2741
spec 17076 673 17077
spec 17070 16527 17078
spec 17065 16528 17079
subst 16665 16668 16486 17061 17080
refl 16549
law 17082
subst 16664 16549 16486 17081 17083
refl 16543
law 17085
subst 16663 16486 16549 17084 17086
subst 16548 16551 16534 16661 17087
+ 16540 1
= 16541 17089
refl 16539
law 17091
subst 17090 16484 16487 2741 17092
subst 16542 16543 16534 17088 17093
+ 16520 1
* 10963 17095
+ 16540 16639
= 17096 17097
* 16508 8
+ 16509 16645
= 17099 17100
all 17101
spec 74 6734 2741
spec 17102 16529 17103
spec 17098 1 17104
subst 16537 16539 16534 17094 17105
mp 16535 16536 17106
intro 17107
mp 16526 16531 17108
intro 17109
mp 16517 2741 17110
intro 17111
gen 17112
mp 16490 16506 17113
intro 17114
dne 17115
mp 16483 2741 17116
intro 17117
gen 17118
mp 16375 16474 17119
intro 17120
dne 17121
mp 16372 2741 17122
intro 17123
gen 17124
mp 218 2741 17125
intro 17126
dne 17127
intro 17128
intro 17129
intro 17130
intro 17131
gen 17132
gen 17133
gen 17134
gen 17135
mp 1571 16362 17136
intro 17137
* 14447 69
= 17139 1
* 112 83
* 112 69
* 127 17142
= 17143 1
* 112 14782
* 146 148
= 1 17146
spec 16744 70 16745
refl 1525
law 17149
subst 17147 1525 17145 17148 17150
= 17143 14323
= 17142 1
* 17 148
= 1 17154
= 17154 1
= 17154 70
refl 14782
law 17158
subst 17157 70 15800 15924 17159
subst 17156 16305 16168 16326 17160
subst 17155 14782 16168 17161 17159
* 17 64
= 16714 1
* 1 69
= 16723 59
refl 17165
law 17167
subst 17166 69 14476 16073 17168
* 15800 5
spec 15916 5 15917
* 70 5
= 16735 15800
refl 17172
law 17174
subst 17173 70 15800 15924 17175
= 1 16735
spec 15899 5 15929
subst 17177 17172 17163 17178 17175
subst 17164 17172 17170 17176 17179
subst 17164 17170 17165 17171 17180
subst 17164 17165 16168 17169 17181
= 17142 1444
refl 83
law 17184
subst 17183 59 64 15892 17185
subst 17153 17163 16168 17182 17186
subst 17153 16168 14782 17162 17187
refl 17141
law 17189
subst 17152 83 14782 17188 17190
subst 17144 17145 1525 17151 17191
spec 15185 59 15188
subst 17140 17141 1525 17192 17193
gen 17194
gen 17195
gen 17196
gen 17197
mp 1530 17138 17198
intro 17199
spec 1512 1 2741
mp 1435 17201 2741
* 168 1
* 17 15797
s 17204
= 17203 17205
imp 17206 89
all 17207
imp 17208 89
s 59
* 6 17210
= 17211 1516
spec 17207 17210 2741
s 64
* 193 17214
* 1 1
* 1 17216
s 17217
= 17215 17218
subst 12935 5 193 2741 12937
s 6
* 6 5
s 17222
* 17221 17223
= 17224 1
+ 17216 17217
+ 17216 17226
+ 17216 17227
+ 1 17228
+ 1 17229
+ 1 17230
+ 51 17231
+ 51 17232
* 193 193
* 193 17234
s 17235
* 6 6
* 6 17237
s 17238
= 1 17239
= 17239 1
+ 17232 51
+ 1514 1515
+ 1514 17243
+ 1514 17244
+ 5 17245
+ 5 17246
+ 5 17247
+ 51 17248
+ 17249 51
= 17250 1
+ 17231 51
+ 51 17252
+ 17248 51
+ 51 17254
= 17255 341
= 17254 1
+ 51 17230
+ 1 17258
spec 15314 17230 15316
+ 17230 51
+ 1 17261
+ 17247 51
+ 5 17263
= 17264 8
= 17263 1
+ 51 17229
+ 1 17267
spec 15314 17229 15316
+ 17229 51
+ 1 17270
+ 17246 51
+ 5 17272
= 17273 8
= 17272 1
+ 51 17228
+ 1 17276
spec 15314 17228 15316
+ 17228 51
+ 1 17279
+ 17245 51
+ 5 17281
= 17282 8
= 17281 1
+ 51 17227
+ 17216 17285
+ 1514 341
+ 1514 1
+ 51 17288
= 17287 17289
+ 15797 8
+ 15797 1
+ 5 17292
= 17291 17293
all 17294
spec 34 17216 2741
spec 17295 51 17296
spec 17290 17227 17297
+ 17227 51
+ 17216 17299
+ 17244 51
+ 1514 17301
= 17302 17288
= 17301 1
+ 51 17226
+ 17216 17305
spec 17290 17226 17297
+ 17226 51
+ 17216 17308
+ 17243 51
+ 1514 17310
= 17311 17288
= 17310 1
+ 51 17217
+ 17216 17314
spec 17290 17217 17297
+ 17217 51
+ 17216 17317
+ 1515 51
+ 1514 17319
= 17320 17288
+ 1515 1
+ 1 1515
= 17322 17323
spec 15 17217 2741
spec 17324 51 17325
refl 17318
law 17327
subst 17321 17317 17314 17326 17328
+ 17243 1
+ 1514 17322
= 17330 17331
+ 15797 5
+ 17333 1
= 17334 17291
all 17335
spec 23 17216 2741
spec 17336 17217 17337
spec 17332 51 17338
subst 17313 17318 17315 17329 17339
subst 17313 17315 17305 17316 17340
refl 17309
law 17342
subst 17312 17308 17305 17341 17343
+ 17244 1
+ 1514 17330
= 17345 17346
spec 17336 17226 17337
spec 17347 51 17348
subst 17304 17309 17306 17344 17349
subst 17304 17306 17285 17307 17350
refl 17300
law 17352
subst 17303 17299 17285 17351 17353
+ 17245 1
+ 1514 17345
= 17355 17356
spec 17336 17227 17337
spec 17357 51 17358
subst 17284 17300 17286 17354 17359
subst 17284 17286 17276 17298 17360
refl 17280
law 17362
subst 17283 17279 17276 17361 17363
+ 17246 1
+ 5 17355
= 17365 17366
spec 22 17228 10345
spec 17367 51 17368
subst 17275 17280 17277 17364 17369
subst 17275 17277 17267 17278 17370
refl 17271
law 17372
subst 17274 17270 17267 17371 17373
+ 17247 1
+ 5 17365
= 17375 17376
spec 22 17229 10345
spec 17377 51 17378
subst 17266 17271 17268 17374 17379
subst 17266 17268 17258 17269 17380
refl 17262
law 17382
subst 17265 17261 17258 17381 17383
+ 17248 1
+ 5 17375
= 17385 17386
spec 22 17230 10345
spec 17387 51 17388
subst 17257 17262 17259 17384 17389
subst 17257 17259 17232 17260 17390
refl 17253
law 17392
subst 17256 17252 17232 17391 17393
+ 17249 1
+ 51 17385
= 17395 17396
spec 15847 17231 15848
spec 17397 51 17398
subst 17251 17253 17233 17394 17399
s 17232
= 1 17250
+ 17232 0
s 17403
+ 17249 0
s 17405
= 17406 193
add0 17232
law 17408
refl 17404
law 17410
subst 17407 17403 17232 17409 17411
addS 17232 0
law 17413
subst 17251 17404 17401 17412 17414
refl 17242
law 17416
subst 17402 17242 17401 17415 17417
= 17239 193
= 17238 1
+ 1 17216
+ 1 17421
+ 51 17422
* 341 17423
+ 5 1514
+ 5 17425
+ 51 17426
* 13995 17427
= 17428 1
+ 1 17227
+ 17423 17430
+ 5 17244
+ 17427 17432
= 17433 1
+ 17422 17430
+ 51 17435
+ 17426 17432
+ 51 17437
= 17438 341
= 17437 1
+ 17421 17430
+ 1 17441
+ 17425 17432
+ 5 17443
= 17444 8
= 17443 1
+ 17216 17430
+ 1 17447
+ 1514 17432
+ 5 17449
= 17450 8
+ 1514 8
+ 5 17288
= 17452 17453
spec 17295 1 17296
spec 17454 17227 17455
refl 17448
law 17457
subst 17451 17447 17229 17456 17458
+ 17425 1
= 17460 17453
spec 22 17216 10345
spec 17461 17430 17462
subst 17446 17448 17230 17459 17463
refl 17442
law 17465
subst 17445 17441 17230 17464 17466
+ 17426 1
+ 5 17460
= 17468 17469
spec 22 17421 10345
spec 17470 17430 17471
subst 17440 17442 17231 17467 17472
refl 17436
law 17474
subst 17439 17435 17231 17473 17475
+ 17427 1
+ 51 17468
= 17477 17478
spec 15847 17422 15848
spec 17479 17430 17480
subst 17434 17436 17232 17476 17481
* 51 17423
* 1 17423
+ 17483 17484
* 51 17427
* 5 17427
+ 17486 17487
= 17488 1
+ 17423 17484
+ 17427 17487
= 17491 17477
= 17487 1
* 1 17422
+ 52 17494
* 5 17426
+ 13827 17496
= 17497 1
+ 1 17494
+ 5 17496
= 17500 8
= 17496 1
* 1 17421
+ 17216 17503
* 5 17425
+ 1514 17505
= 17506 17288
* 5 8
+ 1514 59
= 17508 17509
spec 73 1 13881
spec 17510 17216 17511
refl 17504
law 17513
subst 17507 17503 17226 17512 17514
spec 17510 17421 17511
subst 17502 17504 17227 17515 17516
refl 17499
law 17518
subst 17501 17494 17227 17517 17519
+ 1 17496
= 17497 17521
refl 17495
law 17523
subst 17522 52 1 13889 17524
subst 17498 17499 17430 17520 17525
spec 13896 17422 13897
subst 17493 17495 17430 17526 17527
refl 17490
law 17529
subst 17492 17484 17430 17528 17530
+ 1 17487
= 17488 17532
= 17486 1
* 51 17422
+ 15972 17535
* 51 17426
+ 15972 17537
= 17538 1
+ 51 17535
+ 51 17537
= 17541 341
= 17537 1
* 51 17421
+ 55 17544
* 51 17425
+ 342 17546
= 17547 1
+ 1 17544
+ 5 17546
= 17550 8
= 17546 1
* 51 17216
+ 55 17553
* 51 1514
+ 342 17555
= 17556 1
+ 1 17553
+ 5 17555
= 17559 8
spec 56 17216 2741
refl 17558
law 17562
subst 17560 17553 17216 17561 17563
+ 1 17555
= 17556 17565
refl 17554
law 17567
subst 17566 55 1 14382 17568
subst 17557 17558 17421 17564 17569
spec 15282 1 15283
spec 15281 17216 17571
subst 17552 17554 17421 17570 17572
refl 17549
law 17574
subst 17551 17544 17421 17573 17575
+ 1 17546
= 17547 17577
refl 17545
law 17579
subst 17578 55 1 14382 17580
subst 17548 17549 17422 17576 17581
spec 15281 17421 17571
subst 17543 17545 17422 17582 17583
refl 17540
law 17585
subst 17542 17535 17422 17584 17586
+ 1 17537
= 17538 17588
refl 17536
law 17590
subst 17589 15972 51 15987 17591
subst 17539 17540 17423 17587 17592
spec 15994 17422 15995
subst 17534 17536 17423 17593 17594
refl 17485
law 17596
subst 17533 17483 17423 17595 17597
subst 17489 17490 17431 17531 17598
spec 13999 1 14000
spec 13998 17423 17600
subst 17429 17485 17431 17599 17601
subst 17429 17431 17232 17482 17602
* 341 17234
* 13995 17237
= 17605 13996
= 17237 1
* 341 341
* 13995 13995
= 17609 1
+ 341 17421
spec 15846 17421 16440
* 1 341
+ 15992 17613
* 51 13995
* 5 13995
+ 17615 17616
= 17617 1
+ 341 17613
+ 13995 17616
= 17620 15845
= 17616 1
+ 52 17216
+ 13827 1514
+ 1 1514
= 17624 17625
refl 17623
law 17627
subst 17626 52 1 13889 17628
spec 13896 1 13897
subst 17622 17623 17421 17629 17630
refl 17619
law 17632
subst 17621 17613 17421 17631 17633
+ 1 17616
= 17617 17635
= 17615 1
+ 15972 342
= 17638 1
+ 51 55
+ 51 342
= 17641 341
refl 17640
law 17643
subst 17642 55 1 14382 17644
+ 1 342
= 17638 17646
refl 15993
law 17648
subst 17647 15972 51 15987 17649
subst 17639 17640 341 17645 17650
spec 15994 1 15995
subst 17637 15993 341 17651 17652
refl 17614
law 17654
subst 17636 15992 341 17653 17655
subst 17618 17619 17611 17634 17656
spec 13998 341 17600
subst 17610 17614 17611 17657 17658
subst 17610 17611 17423 17612 17659
* 341 193
* 13995 6
= 17662 13996
refl 17661
law 17664
subst 17663 193 341 16463 17665
* 1 6
= 17237 17667
refl 17234
law 17669
subst 17668 193 341 16463 17670
subst 17607 17661 17608 17666 17671
subst 17607 17608 17423 17660 17672
refl 17604
law 17674
subst 17606 17234 17423 17673 17675
* 1 17237
= 17238 17677
refl 17235
law 17679
subst 17678 193 341 16463 17680
subst 17420 17604 17424 17676 17681
subst 17420 17424 17232 17603 17682
refl 17236
law 17684
subst 17419 17235 17232 17683 17685
subst 17241 17401 17242 17418 17686
subst 17241 17242 17233 17400 17687
subst 17240 17236 17233 17688 17685
+ 51 341
+ 51 17421
* 17690 17691
+ 51 13995
+ 51 17425
* 17693 17694
= 17695 1
+ 1 17430
+ 51 17697
+ 17691 17698
+ 5 17432
+ 51 17700
+ 17694 17701
= 17702 1
+ 17421 17698
+ 51 17704
+ 17425 17701
+ 51 17706
= 17707 341
= 17706 1
+ 17216 17698
+ 1 17710
+ 1514 17701
+ 5 17712
= 17713 8
= 17712 1
+ 17216 17697
+ 51 17716
+ 1514 17700
+ 51 17718
= 17719 341
= 17718 1
spec 17454 17430 17455
subst 17721 17448 17230 17459 17722
refl 17717
law 17724
subst 17720 17716 17230 17723 17725
spec 17290 17697 17297
subst 17715 17717 17258 17726 17727
refl 17711
law 17729
subst 17714 17710 17258 17728 17730
spec 17461 17698 17462
subst 17709 17711 17259 17731 17732
subst 17709 17259 17232 17260 17733
refl 17705
law 17735
subst 17708 17704 17232 17734 17736
+ 17694 1
+ 51 17460
= 17738 17739
spec 15847 17421 15848
spec 17740 17698 17741
subst 17703 17705 17233 17737 17742
* 51 17691
* 341 17691
+ 17744 17745
* 51 17694
* 13995 17694
+ 17747 17748
= 17749 1
+ 17691 17745
+ 17694 17748
= 17752 17738
= 17748 1
+ 1 17226
+ 17691 17755
+ 5 17243
+ 17694 17757
= 17758 1
+ 17421 17755
+ 51 17760
+ 17425 17757
+ 51 17762
= 17763 341
= 17762 1
+ 17216 17755
+ 1 17766
+ 1514 17757
+ 5 17768
= 17769 8
spec 17454 17226 17455
refl 17767
law 17772
subst 17770 17766 17430 17771 17773
spec 17461 17755 17462
subst 17765 17767 17697 17774 17775
refl 17761
law 17777
subst 17764 17760 17697 17776 17778
spec 17740 17755 17741
subst 17759 17761 17698 17779 17780
* 1 17691
+ 17744 17782
* 5 17694
+ 17747 17784
= 17785 1
+ 17691 17782
+ 17694 17784
= 17788 17738
= 17784 1
+ 52 17503
+ 13827 17505
= 17792 1
+ 1 17503
+ 5 17505
= 17795 8
refl 17794
law 17797
subst 17796 17503 17226 17512 17798
+ 1 17505
= 17792 17800
refl 17791
law 17802
subst 17801 52 1 13889 17803
subst 17793 17794 17755 17799 17804
spec 13896 17421 13897
subst 17790 17791 17755 17805 17806
refl 17787
law 17808
subst 17789 17782 17755 17807 17809
+ 1 17784
= 17785 17811
= 17747 1
+ 15972 17544
+ 15972 17546
= 17815 1
+ 51 17544
+ 51 17546
= 17818 341
refl 17817
law 17820
subst 17819 17544 17421 17573 17821
= 17815 17577
refl 17814
law 17824
subst 17823 15972 51 15987 17825
subst 17816 17817 17691 17822 17826
spec 15994 17421 15995
subst 17813 17814 17691 17827 17828
refl 17783
law 17830
subst 17812 17744 17691 17829 17831
subst 17786 17787 17756 17810 17832
spec 13998 17691 17600
subst 17754 17783 17756 17833 17834
subst 17754 17756 17698 17781 17835
refl 17751
law 17837
subst 17753 17745 17698 17836 17838
+ 1 17748
= 17749 17840
refl 17746
law 17842
subst 17841 17744 17691 17829 17843
subst 17750 17751 17699 17839 17844
* 17693 1
+ 55 13996
= 17846 17847
spec 13999 341 14000
spec 17848 17691 17849
subst 17696 17746 17699 17845 17850
subst 17696 17699 17233 17743 17851
* 193 1
s 17853
* 17690 17854
* 17693 17223
= 17856 17846
= 17223 1
+ 17421 51
+ 17425 51
= 17860 1
+ 51 17216
+ 1 17862
spec 15314 17216 15316
+ 17216 51
+ 1 17865
+ 1514 51
+ 5 17867
= 17868 8
= 17288 17625
spec 15 17216 2741
spec 17870 51 17871
refl 17866
law 17873
subst 17869 17865 17862 17872 17874
spec 17461 51 17462
subst 17861 17866 17863 17875 17876
subst 17861 17863 17691 17864 17877
s 17421
= 1 17860
+ 17421 0
s 17881
+ 17425 0
s 17883
= 17884 193
add0 17421
law 17886
refl 17882
law 17888
subst 17885 17881 17421 17887 17889
addS 17421 0
law 17891
subst 17861 17882 17879 17890 17892
refl 17859
law 17894
subst 17880 17859 17879 17893 17895
= 17223 193
= 17222 1
* 341 1
* 13995 5
= 17900 1
+ 55 17216
+ 342 1514
= 17903 17625
refl 17902
law 17905
subst 17904 55 1 14382 17906
spec 13998 1 17600
subst 17901 17902 17421 17907 17908
= 17222 64
refl 17853
law 17911
subst 17910 193 341 16463 17912
subst 17898 17899 17421 17909 17913
refl 17854
law 17915
subst 17897 17853 17421 17914 17916
subst 17858 17879 17859 17896 17917
subst 17858 17859 17691 17878 17918
refl 17855
law 17920
subst 17857 17854 17691 17919 17921
* 1 17223
= 17224 17923
s 193
= 17221 1
+ 341 51
+ 13995 51
= 17928 1
+ 51 16444
+ 51 16412
= 17931 341
refl 17930
law 17933
subst 17932 16444 341 16446 17934
spec 15846 51 16440
subst 17929 17930 17690 17935 17936
s 341
= 1 17928
+ 341 0
s 17940
+ 13995 0
s 17942
= 17943 193
add0 341
law 17945
refl 17941
law 17947
subst 17944 17940 341 17946 17948
addS 341 0
law 17950
subst 17929 17941 17938 17949 17951
refl 17927
law 17953
subst 17939 17927 17938 17952 17954
= 17221 193
refl 17925
law 17957
subst 17956 193 341 16463 17958
subst 17926 17938 17927 17955 17959
subst 17926 17927 17690 17937 17960
* 17925 17854
refl 17962
law 17963
subst 17924 17925 17690 17961 17964
subst 17225 17855 17692 17922 17965
subst 17225 17692 17233 17852 17966
subst 17225 17233 17236 17689 17967
subst 17219 193 5 17220 17968
mp 17212 17213 17969
intro 17970
mp 17209 2741 17971
intro 17972
gen 17973
mp 196 17202 17974
intro 17975
dne 17976
intro 17977
gen 17978
mp 1522 17200 17979
intro 17980
spec 198 1 2741
= 0 1
imp 17983 89
imp 1435 17984
spec 189 0 2741
spec 17985 1 17986
mp 1435 17987 2741
subst 2598 1 0 2741 2748
mp 17983 17988 17989
intro 17990
mp 192 17982 17991
intro 17992
gen 17993
mp 1513 17981 17994
intro 17995
imp 301 89
all 17997
+ 1625 5
= 17999 17
imp 18000 89
all 18001
imp 18002 89
imp 18003 89
imp 325 18004
imp 18005 89
imp 18006 89
all 18007
imp 18008 89
* 193 5
spec 1499 18010 2741
spec 18009 17 18011
imp 333 89
all 18013
imp 18014 89
spec 18013 1 2741
= 17999 225
imp 18017 89
all 18018
imp 18019 89
imp 18020 89
imp 325 18021
imp 18022 89
imp 18023 333
* 1551 1
+ 18025 5
= 18026 673
imp 18027 89
all 18028
imp 18029 89
imp 18030 89
imp 10576 18031
imp 18032 89
imp 18033 10585
all 18034
= 294 690
imp 18036 89
all 18037
imp 18038 89
imp 18039 89
imp 283 18040
imp 18041 89
= 690 285
imp 18043 89
all 18044
imp 18045 89
imp 18046 89
imp 283 18047
imp 18048 89
imp 18042 18049
all 18050
all 18051
spec 1504 112 2741
spec 18052 17 18053
spec 18035 5 18054
spec 18024 1 18055
mp 301 18056 2741
mp 292 18016 18057
intro 18058
mp 18015 2741 18059
intro 18060
gen 18061
mp 17998 18012 18062
intro 18063
dne 18064
gen 18065
gen 18066
gen 18067
mp 1511 17996 18068
intro 18069
mp 283 2741 2741
intro 18071
intro 18072
mp 300 2741 18073
intro 18074
dne 18075
mp 283 2741 18076
mp 298 2741 2741
intro 18078
intro 18079
mp 300 2741 18080
intro 18081
dne 18082
spec 316 1 2741
+ 13227 17
= 18085 42
= 1625 313
spec 66 279 2741
spec 18087 1 18088
refl 294
law 18090
subst 18086 293 284 18089 18091
= 1 18085
subst 18093 294 127 2741 18091
subst 6915 294 285 18092 18094
mp 286 18084 18095
intro 18096
mp 318 2741 18097
intro 18098
gen 18099
mp 297 18083 18100
intro 18101
dne 18102
mp 289 18077 18103
intro 18104
intro 18105
gen 18106
gen 18107
gen 18108
gen 18109
mp 1505 18070 18110
intro 18111
= 264 168
imp 18113 89
all 18114
imp 18115 89
imp 18116 89
imp 263 18117
imp 18118 89
imp 18119 89
all 18120
imp 18121 89
imp 1498 18122
all 18123
= 7 168
imp 18125 89
all 18126
imp 18127 89
+ 17203 5
= 18129 0
imp 18130 89
all 18131
imp 18132 89
imp 18133 89
imp 18128 18134
imp 18135 89
imp 18136 89
all 18137
imp 18138 89
ind 1498
+ 58 0
= 18141 0
imp 18142 89
all 18143
imp 18144 89
imp 18145 89
imp 1171 18146
imp 18147 89
spec 18137 0 2741
mp 1171 2741 16377
* 193 0
+ 18151 0
= 18152 0
spec 18143 0 2741
* 6 0
+ 18155 0
= 18156 1
mul0 193
law 18158
add0 18151
law 18160
subst 18157 18151 0 18159 18161
mp 18153 18154 18162
intro 18163
mp 18145 18150 18164
intro 18165
mp 18148 18149 18166
intro 18167
mp 18139 18140 18168
+ 234 5
= 18170 246
imp 18171 89
all 18172
imp 18173 89
imp 18174 89
imp 15471 18175
imp 18176 89
imp 18177 89
all 18178
imp 18179 89
mp 1492 2741 2741
intro 18181
intro 18182
mp 1494 2741 18183
intro 18184
dne 18185
+ 16592 5
= 18187 223
imp 18188 89
all 18189
imp 18190 89
imp 18191 89
imp 585 18192
imp 18193 89
imp 18194 89
all 18195
imp 18196 89
= 6 246
imp 18198 89
s 168
+ 18200 1
= 18201 223
imp 18202 89
all 18203
imp 18204 89
+ 234 168
= 18206 246
imp 18207 89
all 18208
imp 18209 89
imp 18210 89
imp 18205 18211
imp 18212 89
spec 18195 6 2741
imp 16411 89
= 11019 5
imp 18216 89
all 18217
imp 18218 89
imp 18215 18219
imp 6853 18220
spec 210 6 2741
spec 18221 246 18222
mp 12484 18223 2741
mp 18199 18224 2741
mp 18205 2741 18225
+ 251 6
= 18227 168
spec 18208 1 2741
+ 231 168
= 18230 1
s 264
+ 231 17
s 18233
= 18234 193
refl 18232
law 18236
subst 18235 264 17 2741 18237
addS 251 5
law 18239
subst 18231 18232 168 18238 18240
mp 18228 18229 18241
intro 18242
mp 18210 18226 18243
intro 18244
mp 18213 18214 18245
intro 18246
mp 18197 2741 18247
intro 18248
+ 234 0
= 18250 246
imp 18251 89
all 18252
imp 18253 89
imp 18254 89
imp 13351 18255
imp 18256 89
spec 18195 0 2741
spec 1171 112 2741
mp 13351 2741 18259
* 246 193
+ 18261 0
= 18262 168
spec 18252 193 2741
* 223 6
+ 18265 0
= 18266 1
+ 251 246
+ 231 223
= 18269 1
+ 64 1
+ 64 168
= 18271 18272
= 1 223
= 1 168
refl 6
law 18276
subst 18275 6 246 2741 18277
refl 246
law 18279
subst 18274 246 6 18278 18280
+ 58 6
refl 18282
law 18283
subst 18273 6 246 18281 18284
subst 18270 18227 168 18241 18285
mulS 246 1
law 18287
add0 18261
law 18289
subst 18267 18261 18268 18288 18290
subst 18267 18268 168 18286 18291
mp 18263 18264 18292
intro 18293
mp 18254 18260 18294
intro 18295
mp 18257 18258 18296
intro 18297
mp 18197 2741 18298
intro 18299
mp 18199 18249 18300
intro 18301
dne 18302
mp 18197 2741 18303
intro 18304
gen 18305
mp 1491 18186 18306
intro 18307
dne 18308
intro 18309
mp 263 2741 2741
intro 18311
intro 18312
mp 1494 2741 18313
intro 18314
dne 18315
mp 263 18310 18316
mp 18180 2741 18317
intro 18318
gen 18319
mp 1497 2741 18320
intro 18321
dne 18322
intro 18323
gen 18324
mp 18124 18169 18325
gen 18326
mp 1500 18112 18327
intro 18328
= 8 246
imp 18330 89
all 18331
imp 18332 89
imp 18333 1474
imp 1435 18334
all 18335
imp 18336 1478
imp 18337 89
imp 18338 89
imp 1435 18339
imp 18340 89
imp 18341 89
all 18342
imp 18343 89
imp 1486 18344
all 18345
= 8 0
imp 18347 89
all 18348
imp 18349 89
imp 18350 1474
imp 1435 18351
all 18352
imp 18353 200
imp 18354 89
imp 18355 89
imp 1435 18356
imp 18357 89
imp 18358 89
all 18359
imp 18360 89
ind 1486
= 59 168
imp 18363 89
all 18364
imp 18365 89
imp 18350 18366
imp 1435 18367
all 18368
imp 102 89
imp 18369 18370
imp 18371 89
imp 18372 89
imp 1171 18373
imp 18374 89
spec 18359 193 2741
= 341 0
imp 18377 89
all 18378
imp 18379 89
spec 181 0 2741
imp 108 1435
imp 1431 18382
all 18383
spec 125 51 2741
spec 18384 1 18385
spec 18383 0 18386
mp 1435 18387 2741
mp 18350 18388 2741
mp 18380 18381 18389
intro 18390
dne 18391
intro 18392
intro 18393
gen 18394
mp 18369 2741 18395
mp 102 18396 13122
intro 18397
mp 18372 18150 18398
intro 18399
mp 18375 18376 18400
intro 18401
mp 18361 18362 18402
= 8 223
imp 18404 89
all 18405
imp 18406 89
imp 18407 1474
imp 1435 18408
all 18409
imp 1714 89
imp 18410 18411
imp 18412 89
imp 18413 89
imp 1435 18414
imp 18415 89
imp 18416 89
all 18417
imp 18418 89
* 5 168
= 341 18420
imp 18421 89
all 18422
imp 18423 89
* 17 246
= 59 18425
imp 18426 89
all 18427
imp 18428 89
imp 18333 18429
imp 1435 18430
all 18431
= 113 18420
imp 18433 89
all 18434
imp 18435 89
imp 18436 89
imp 18432 18437
imp 18438 89
imp 18439 89
imp 18424 18440
imp 18441 89
spec 18417 17667 2741
= 341 168
imp 18444 89
all 18445
imp 18446 89
spec 1442 1 2741
spec 1441 6 18448
mp 1435 18449 2741
spec 1171 5 2741
mp 18447 18450 18451
mp 18424 2741 18452
imp 18275 89
= 70 112
imp 18455 89
all 18456
imp 18457 89
= 70 148
imp 18459 89
all 18460
imp 18461 89
imp 18458 18462
spec 1455 1 2741
spec 1454 5 18464
spec 18463 168 18465
imp 1538 1586
imp 1435 18467
spec 18468 1 2741
mp 1435 18469 2741
spec 1457 17 11138
spec 209 168 11136
mp 18333 18472 2741
mp 18454 18473 2741
mp 263 18471 18474
mp 1470 18470 18475
mp 1474 18466 18476
mp 18429 2741 18477
intro 18478
= 64 18420
spec 18427 5 2741
= 15800 18425
subst 2598 1 168 2741 2748
* 1 246
= 251 18484
spec 66 168 2741
spec 18485 5 18486
subst 18482 168 1 18483 18487
mp 18480 18481 18488
intro 18489
mp 18429 2741 18490
intro 18491
mp 18454 18479 18492
intro 18493
dne 18494
intro 18495
intro 18496
gen 18497
mp 18432 2741 18498
= 8 18420
imp 18500 89
all 18501
imp 18502 89
spec 12248 1 12249
spec 13292 17667 18504
mp 121 18505 2741
spec 1465 1 2741
spec 1464 6 18507
mp 18447 18508 18451
mp 18503 18506 18509
mp 18436 18499 18510
intro 18511
mp 18439 18453 18512
intro 18513
mp 18442 18443 18514
intro 18515
intro 18516
mp 121 2741 2741
intro 18518
intro 18519
mp 1479 2741 18520
intro 18521
dne 18522
mp 121 18517 18523
intro 18524
mp 1477 2741 2741
intro 18526
intro 18527
mp 1479 2741 18528
intro 18529
dne 18530
mp 1477 18525 18531
intro 18532
mp 1480 2741 2741
intro 18534
intro 18535
mp 1482 2741 18536
intro 18537
dne 18538
mp 1480 18533 18539
intro 18540
mp 1482 2741 12441
intro 18542
dne 18543
mp 1435 18541 18544
intro 18545
mp 1483 18546 2741
mp 18419 2741 18547
intro 18548
gen 18549
mp 1485 2741 18550
intro 18551
dne 18552
intro 18553
gen 18554
mp 18346 18403 18555
gen 18556
mp 1488 18329 18557
intro 18558
+ 13830 1
= 18560 69
imp 18561 89
all 18562
imp 18563 89
= 25 13830
imp 18565 89
all 18566
imp 18567 89
= 113 14666
imp 18569 89
all 18570
imp 18571 89
+ 14666 1
= 18573 5
imp 18574 89
all 18575
imp 18576 89
imp 18577 121
imp 18572 18578
spec 13293 13827 13294
spec 18579 59 18580
= 5 13827
imp 2597 121
spec 110 5 2741
spec 18583 13827 18584
= 1 13830
refl 13827
law 18587
subst 18586 13827 5 13853 18588
mp 18582 18585 18589
mp 18568 18581 18590
= 18573 148
imp 18592 89
all 18593
imp 18594 89
imp 1435 18595
imp 15497 18596
= 147 14677
imp 18598 89
all 18599
imp 18600 89
imp 108 18601
imp 13343 18602
all 18603
= 10318 112
imp 18605 89
all 18606
imp 18607 89
* 225 17
+ 18609 1
= 18610 148
imp 18611 89
all 18612
imp 18613 89
imp 108 18614
imp 18608 18615
all 18616
all 18617
spec 157 5 2741
spec 18618 5 18619
spec 18604 51 18620
spec 18597 1 18621
mp 12476 18622 12478
mp 1435 18623 2741
mp 18564 18591 18624
intro 18625
gen 18626
gen 18627
mp 1466 18559 18628
intro 18629
+ 16414 1
= 18631 16412
imp 18632 89
all 18633
imp 18634 89
= 14544 18
imp 18636 89
all 18637
imp 18638 89
imp 18639 13290
all 18640
spec 166 5 2741
spec 18641 1 18642
spec 164 51 18643
= 169 16412
imp 18645 89
all 18646
imp 18647 89
= 18631 168
imp 18649 89
all 18650
imp 18651 89
+ 14829 1
= 18653 246
imp 18654 89
all 18655
imp 18656 89
= 18653 5
imp 18658 89
all 18659
imp 18660 89
imp 6853 18661
imp 18657 18662
+ 14008 1
= 18664 17
imp 18665 89
all 18666
imp 18667 89
= 18664 5
imp 18669 89
all 18670
imp 18671 89
imp 108 18672
imp 18668 18673
all 18674
spec 125 16412 2741
spec 18675 6 18676
spec 18663 16444 18677
= 16412 6
imp 16416 18661
spec 110 16412 2741
spec 18680 6 18681
subst 18275 6 13995 16433 18277
subst 16416 13995 6 18683 16413
mp 18679 18682 18684
mp 18652 18678 18685
= 7 16412
imp 18687 89
all 18688
imp 18689 89
= 357 168
imp 18691 89
all 18692
imp 18693 89
imp 186 6853
imp 18694 18695
spec 12539 193 12540
spec 18696 16444 18697
mp 173 18698 2741
= 193 16444
imp 16443 186
spec 110 193 2741
spec 18701 16444 18702
subst 16447 16444 341 16446 16461
subst 16443 341 16444 18704 16463
mp 18700 18703 18705
mp 18690 18699 18706
mp 18648 18686 18707
mp 18635 18644 18708
intro 18709
gen 18710
gen 18711
mp 1459 18630 18712
intro 18713
= 14323 1523
imp 18715 89
all 18716
imp 18717 89
* 112 64
= 18719 69
spec 18716 64 2741
* 127 14476
= 18722 1
* 1444 5
* 14677 17
= 18725 15800
refl 18724
law 18727
subst 18726 1444 17 2741 18728
= 1 18725
spec 15186 1 15187
spec 14712 5 18731
subst 18730 18724 18719 18732 18728
subst 18723 18724 69 18729 18733
mp 18720 18721 18734
intro 18735
mp 18718 2741 18736
intro 18737
gen 18738
mp 1447 2741 18739
intro 18740
dne 18741
intro 18742
gen 18743
gen 18744
gen 18745
mp 1456 18714 18746
intro 18747
+ 15972 1
= 18749 69
imp 18750 89
all 18751
imp 18752 89
= 341 15972
imp 18754 89
all 18755
imp 18756 89
= 18749 5
imp 18758 89
all 18759
imp 18760 89
imp 18761 1435
imp 18757 18762
spec 18384 15972 18385
spec 18763 59 18764
= 51 15972
= 51 1
imp 18767 1435
spec 110 51 2741
spec 18768 15972 18769
= 1 15972
refl 15972
law 18772
subst 18771 15972 51 15987 18773
mp 18766 18770 18774
mp 18757 18765 18775
= 18749 148
imp 18777 89
all 18778
imp 18779 89
imp 1435 18780
imp 1648 18781
= 13362 14677
imp 18783 89
all 18784
imp 18785 89
imp 108 18786
imp 1534 18787
all 18788
spec 13377 5 13378
spec 18789 51 18790
spec 18782 1 18791
mp 1431 18792 2741
mp 1435 18793 2741
mp 18753 18776 18794
intro 18795
intro 18796
gen 18797
gen 18798
mp 1443 18748 18799
intro 18800
* 8505 695
s 18802
= 7 18803
imp 18804 89
all 18805
imp 18806 89
* 1 18803
+ 18808 5
= 401 18809
imp 18810 89
all 18811
imp 18812 89
imp 18813 89
imp 18807 18814
imp 18815 89
imp 18816 436
imp 18817 89
imp 18818 89
imp 321 18819
imp 18820 89
imp 18821 89
all 18822
imp 18823 89
imp 18824 89
all 18825
imp 18826 89
imp 802 18827
all 18828
imp 18829 89
imp 2888 18830
imp 18831 89
imp 18832 89
imp 356 18833
imp 18834 89
imp 18835 89
all 18836
imp 18837 89
imp 18838 89
all 18839
imp 18840 89
+ 225 673
* 18842 18842
+ 18843 225
s 18844
* 18845 690
s 18846
= 7 18847
imp 18848 89
all 18849
imp 18850 89
* 1 18847
+ 18852 5
= 396 18853
imp 18854 89
all 18855
imp 18856 89
imp 18857 89
imp 18851 18858
imp 18859 89
imp 18860 3015
imp 18861 89
imp 18862 89
imp 18841 18863
imp 18864 89
imp 18865 89
all 18866
imp 18867 89
imp 18868 89
all 18869
imp 18870 89
* 8556 401
s 18872
= 7 18873
imp 18874 89
all 18875
imp 18876 89
* 1 18873
+ 18878 5
= 408 18879
imp 18880 89
all 18881
imp 18882 89
imp 18883 89
imp 18877 18884
imp 18885 89
imp 18886 436
imp 18887 89
imp 18888 89
imp 321 18889
imp 18890 89
imp 18891 89
all 18892
imp 18893 89
imp 18894 89
all 18895
imp 18896 89
imp 1192 18897
all 18898
imp 18899 89
imp 3071 18900
imp 18901 89
imp 18902 89
imp 356 18903
imp 18904 89
imp 18905 89
all 18906
imp 18907 89
imp 18908 89
all 18909
imp 18910 89
+ 673 690
* 18912 18912
+ 18913 673
s 18914
* 18915 396
s 18916
= 7 18917
imp 18918 89
all 18919
imp 18920 89
* 1 18917
+ 18922 5
= 374 18923
imp 18924 89
all 18925
imp 18926 89
imp 18927 89
imp 18921 18928
imp 18929 89
imp 18930 3817
imp 18931 89
imp 18932 89
imp 18911 18933
imp 18934 89
imp 18935 89
all 18936
imp 18937 89
imp 18938 89
all 18939
imp 18940 89
imp 18930 6587
imp 18942 89
imp 18943 89
imp 6571 18944
imp 18945 89
imp 18946 89
all 18947
imp 18948 89
imp 18949 89
all 18950
spec 1334 112 2741
mp 6601 18952 6603
* 8626 408
s 18954
= 7 18955
imp 18956 89
all 18957
imp 18958 89
* 1 18955
+ 18960 5
= 613 18961
imp 18962 89
all 18963
imp 18964 89
imp 18965 89
imp 18959 18966
imp 18967 89
imp 18968 436
imp 18969 89
imp 18970 89
imp 321 18971
imp 18972 89
imp 18973 89
all 18974
imp 18975 89
imp 18976 89
all 18977
imp 18978 89
imp 395 18979
all 18980
imp 18981 89
imp 5863 18982
imp 18983 89
imp 18984 89
imp 356 18985
imp 18986 89
imp 18987 89
all 18988
imp 18989 89
imp 18990 89
all 18991
imp 18992 89
+ 690 396
* 18994 18994
+ 18995 690
s 18996
* 18997 374
s 18998
= 7 18999
imp 19000 89
all 19001
imp 19002 89
* 1 18999
+ 19004 5
= 391 19005
imp 19006 89
all 19007
imp 19008 89
imp 19009 89
imp 19003 19010
imp 19011 89
imp 19012 6606
imp 19013 89
imp 19014 89
imp 18993 19015
imp 19016 89
imp 19017 89
all 19018
imp 19019 89
imp 19020 89
all 19021
imp 19022 89
* 9510 613
s 19024
= 7 19025
imp 19026 89
all 19027
imp 19028 89
* 1 19025
+ 19030 5
= 716 19031
imp 19032 89
all 19033
imp 19034 89
imp 19035 89
imp 19029 19036
imp 19037 89
imp 19038 436
imp 19039 89
imp 19040 89
imp 321 19041
imp 19042 89
imp 19043 89
all 19044
imp 19045 89
imp 19046 89
all 19047
imp 19048 89
imp 606 19049
all 19050
imp 19051 89
imp 3706 19052
imp 19053 89
imp 19054 89
imp 356 19055
imp 19056 89
imp 19057 89
all 19058
imp 19059 89
imp 19060 89
all 19061
imp 19062 89
+ 396 374
* 19064 19064
+ 19065 396
s 19066
* 19067 391
s 19068
= 7 19069
imp 19070 89
all 19071
imp 19072 89
* 1 19069
+ 19074 5
= 602 19075
imp 19076 89
all 19077
imp 19078 89
imp 19079 89
imp 19073 19080
imp 19081 89
imp 19082 6619
imp 19083 89
imp 19084 89
imp 19063 19085
imp 19086 89
imp 19087 89
all 19088
imp 19089 89
imp 19090 89
all 19091
imp 19092 89
imp 6642 18982
imp 19094 89
imp 19095 89
imp 356 19096
imp 19097 89
imp 19098 89
all 19099
imp 19100 89
imp 19101 89
all 19102
imp 19103 89
imp 19012 6655
imp 19105 89
imp 19106 89
imp 19104 19107
imp 19108 89
imp 19109 89
all 19110
imp 19111 89
spec 19091 5 2741
spec 19110 1 2741
imp 18816 6694
imp 19115 89
imp 19116 89
imp 6686 19117
imp 19118 89
imp 19119 89
all 19120
imp 19121 89
imp 19122 89
all 19123
imp 19124 89
imp 802 19125
all 19126
imp 19127 89
imp 6679 19128
imp 19129 89
imp 19130 89
imp 6672 19131
imp 19132 89
imp 19133 89
all 19134
imp 19135 89
spec 18909 112 2741
imp 1366 6763
imp 19138 89
imp 19139 89
imp 6747 19140
imp 19141 89
imp 19142 89
all 19143
imp 19144 89
imp 19145 89
all 19146
imp 19147 89
imp 694 19148
all 19149
imp 19150 89
imp 6571 19151
imp 19152 89
imp 19153 89
imp 6732 19154
imp 19155 89
spec 19134 17 2741
imp 18816 6816
imp 19158 89
imp 19159 89
imp 6800 19160
imp 19161 89
imp 19162 89
all 19163
imp 19164 89
imp 19165 89
all 19166
imp 19167 89
imp 5926 19168
spec 19169 1 2741
mp 3045 19170 6862
intro 19171
gen 19172
mp 19150 6785 19173
intro 19174
mp 19153 6784 19175
intro 19176
mp 19156 19157 19177
intro 19178
mp 19136 19137 19179
intro 19180
mp 18911 2741 19181
mp 18930 2741 2741
mp 3816 19183 6982
intro 19184
mp 18932 19182 19185
intro 19186
mp 18935 19114 19187
intro 19188
mp 19112 19113 19189
intro 19190
intro 19191
mp 18942 2741 6994
intro 19193
dne 19194
mp 6586 19192 19195
intro 19196
intro 19183
intro 19198
mp 18942 2741 19199
intro 19200
dne 19201
mp 18930 19197 19202
intro 19203
mp 18943 2741 2741
intro 19205
intro 19206
mp 18945 2741 19207
intro 19208
dne 19209
mp 18943 19204 19210
intro 19211
mp 18945 2741 7016
intro 19213
dne 19214
mp 6571 19212 19215
intro 19216
mp 18946 19217 2741
mp 19093 2741 19218
intro 19219
gen 19220
mp 18948 2741 19221
intro 19222
dne 19223
mp 19023 2741 19224
intro 19225
gen 19226
mp 18951 18953 19227
intro 19228
dne 19229
intro 19230
mp 1335 2741 2741
intro 19232
intro 19233
mp 1337 2741 19234
intro 19235
dne 19236
mp 1335 19231 19237
intro 19238
mp 1337 2741 7046
intro 19240
dne 19241
mp 581 19239 19242
intro 19243
mp 1338 2741 2741
intro 19245
intro 19246
mp 1340 2741 19247
intro 19248
dne 19249
mp 1338 19244 19250
intro 19251
mp 1340 2741 7062
intro 19253
dne 19254
mp 356 19252 19255
intro 19256
mp 1341 19257 2741
mp 18941 2741 19258
intro 19259
gen 19260
mp 1343 2741 19261
intro 19262
dne 19263
mp 18871 2741 19264
intro 19265
gen 19266
mp 1346 2741 19267
intro 19268
dne 19269
intro 19270
gen 19271
gen 19272
gen 19273
gen 19274
gen 19275
mp 1427 18801 19276
intro 19277
= 0 349
imp 19279 89
all 19280
imp 19281 89
imp 19282 89
imp 347 19283
imp 19284 89
= 0 314
imp 19286 89
all 19287
imp 19288 89
imp 19289 89
imp 312 19290
imp 19291 89
* 9551 9551
+ 19293 225
s 19294
* 19295 673
s 19296
= 7 19297
imp 19298 89
all 19299
imp 19300 89
* 1 19297
+ 19302 5
= 690 19303
imp 19304 89
all 19305
imp 19306 89
imp 19307 89
imp 19301 19308
imp 19309 89
= 0 428
imp 19311 89
all 19312
imp 19313 89
imp 19314 89
imp 426 19315
imp 19316 89
imp 19317 89
imp 19310 19318
imp 19319 89
imp 19320 89
imp 19292 19321
imp 19322 89
imp 19323 89
all 19324
imp 19325 89
imp 19326 89
all 19327
imp 19328 89
imp 373 19329
all 19330
imp 19331 89
imp 19285 19332
imp 19333 89
imp 19334 89
imp 19285 19335
imp 19336 89
imp 19337 89
all 19338
imp 19339 89
spec 1302 0 2741
* 51 0
s 19342
= 341 19343
imp 19344 89
all 19345
imp 19346 89
* 1 19343
+ 19348 0
= 0 19349
imp 19350 89
all 19351
imp 19352 89
imp 19353 89
imp 19347 19354
imp 19355 89
* 246 0
s 19357
= 169 19358
imp 19359 89
all 19360
imp 19361 89
* 1 19358
+ 19363 17
= 0 19364
imp 19365 89
all 19366
imp 19367 89
imp 19368 89
imp 19362 19369
imp 19370 89
* 420 0
s 19372
= 419 19373
imp 19374 89
all 19375
imp 19376 89
* 1 19373
+ 19378 18
= 0 19379
imp 19380 89
all 19381
imp 19382 89
imp 19383 89
imp 19377 19384
imp 19385 89
imp 19386 89
imp 2038 19387
imp 19388 89
imp 19389 89
imp 19371 19390
imp 19391 89
imp 19392 89
all 19393
imp 19394 89
imp 19395 89
all 19396
imp 19397 89
imp 373 19398
all 19399
imp 19400 89
imp 19356 19401
imp 19402 89
imp 19403 89
imp 19356 19404
imp 19405 89
spec 19338 0 2741
spec 1171 19342 2741
mp 19347 2741 19408
* 0 19343
+ 19410 0
= 0 19411
spec 19351 0 2741
= 1 19411
= 19411 1
= 19411 16449
= 19410 1
* 0 51
spec 49 51 2741
= 19410 48
= 19343 193
mul0 51
law 19422
refl 19343
law 19424
subst 19421 19342 0 19423 19425
refl 19410
law 19427
subst 19420 19343 51 19426 19428
subst 19417 19418 0 19419 19429
refl 19411
law 19431
subst 19416 19410 0 19430 19432
subst 19415 7412 0 7600 19433
subst 19414 19411 0 19434 19432
mp 19412 19413 19435
intro 19436
mp 19353 19409 19437
intro 19438
mp 19356 2741 19439
mp 19400 19440 15459
intro 19441
mp 19403 19440 19442
intro 19443
mp 19406 19407 19444
intro 19445
mp 19340 19341 19446
intro 19447
gen 19448
gen 19449
gen 19450
mp 1307 19278 19451
intro 19452
* 495 602
s 19454
= 7 19455
imp 19456 89
all 19457
imp 19458 89
* 1 19455
+ 19460 5
= 695 19461
imp 19462 89
all 19463
imp 19464 89
imp 19465 89
imp 19459 19466
imp 19467 89
imp 19468 436
imp 19469 89
imp 19470 89
imp 321 19471
imp 19472 89
imp 19473 89
all 19474
imp 19475 89
imp 19476 89
all 19477
imp 19478 89
imp 802 19479
all 19480
imp 19481 89
imp 798 19482
imp 19483 89
imp 19484 89
imp 356 19485
imp 19486 89
imp 19487 89
all 19488
imp 19489 89
imp 19490 89
all 19491
imp 19492 89
imp 19493 19318
imp 19494 89
imp 19495 89
imp 19292 19496
imp 19497 89
imp 19498 89
all 19499
imp 19500 89
imp 19501 89
all 19502
imp 19503 89
imp 373 19504
all 19505
imp 19506 89
imp 19285 19507
imp 19508 89
imp 19509 89
imp 19285 19510
imp 19511 89
imp 19512 89
all 19513
imp 19514 89
spec 1255 0 2741
imp 1935 19387
imp 19517 89
imp 19518 89
imp 19371 19519
imp 19520 89
imp 19521 89
all 19522
imp 19523 89
imp 19524 89
all 19525
imp 19526 89
imp 373 19527
all 19528
imp 19529 89
imp 19356 19530
imp 19531 89
imp 19532 89
imp 19356 19533
imp 19534 89
spec 19513 0 2741
mp 19529 19440 15459
intro 19537
mp 19532 19440 19538
intro 19539
mp 19535 19536 19540
intro 19541
mp 19515 19516 19542
intro 19543
gen 19544
gen 19545
gen 19546
mp 1260 19453 19547
intro 19548
imp 97 1171
spec 175 0 2741
spec 19550 1 19551
mp 97 19552 15453
gen 19553
mp 1172 19549 19554
intro 19555
imp 3025 89
imp 3201 3817
imp 19558 89
imp 19559 89
imp 3157 19560
imp 19561 89
imp 19562 89
all 19563
imp 19564 89
imp 19565 89
all 19566
imp 19567 89
imp 3201 6587
imp 19569 89
imp 19570 89
imp 6571 19571
imp 19572 89
imp 19573 89
all 19574
imp 19575 89
imp 19576 89
all 19577
spec 1028 112 2741
mp 6601 19579 6603
imp 5863 4699
imp 19581 89
imp 19582 89
imp 356 19583
imp 19584 89
imp 19585 89
all 19586
imp 19587 89
imp 19588 89
all 19589
imp 19590 89
imp 3815 6606
imp 19592 89
imp 19593 89
imp 19591 19594
imp 19595 89
imp 19596 89
all 19597
imp 19598 89
imp 19599 89
all 19600
imp 19601 89
imp 3706 4751
imp 19603 89
imp 19604 89
imp 356 19605
imp 19606 89
imp 19607 89
all 19608
imp 19609 89
imp 19610 89
all 19611
imp 19612 89
imp 4131 6619
imp 19614 89
imp 19615 89
imp 19613 19616
imp 19617 89
imp 19618 89
all 19619
imp 19620 89
imp 19621 89
all 19622
imp 19623 89
imp 6642 4699
imp 19625 89
imp 19626 89
imp 356 19627
imp 19628 89
imp 19629 89
all 19630
imp 19631 89
imp 19632 89
all 19633
imp 19634 89
imp 3815 6655
imp 19636 89
imp 19637 89
imp 19635 19638
imp 19639 89
imp 19640 89
all 19641
imp 19642 89
spec 19622 5 2741
spec 19641 1 2741
imp 2948 6694
imp 19646 89
imp 19647 89
imp 6686 19648
imp 19649 89
imp 19650 89
all 19651
imp 19652 89
imp 19653 89
all 19654
imp 19655 89
imp 802 19656
all 19657
imp 19658 89
imp 6679 19659
imp 19660 89
imp 19661 89
imp 6672 19662
imp 19663 89
imp 19664 89
all 19665
imp 19666 89
spec 3155 112 2741
imp 1081 6763
imp 19669 89
imp 19670 89
imp 6747 19671
imp 19672 89
imp 19673 89
all 19674
imp 19675 89
imp 19676 89
all 19677
imp 19678 89
imp 694 19679
all 19680
imp 19681 89
imp 6571 19682
imp 19683 89
imp 19684 89
imp 6732 19685
imp 19686 89
spec 19665 17 2741
imp 2948 6816
imp 19689 89
imp 19690 89
imp 6800 19691
imp 19692 89
imp 19693 89
all 19694
imp 19695 89
imp 19696 89
all 19697
imp 19698 89
imp 5926 19699
spec 19700 1 2741
mp 3045 19701 6862
intro 19702
gen 19703
mp 19681 6785 19704
intro 19705
mp 19684 6784 19706
intro 19707
mp 19687 19688 19708
intro 19709
mp 19667 19668 19710
intro 19711
mp 3157 2741 19712
mp 3201 2741 2741
mp 3816 19714 6982
intro 19715
mp 19559 19713 19716
intro 19717
mp 19562 19645 19718
intro 19719
mp 19643 19644 19720
intro 19721
intro 19722
mp 19569 2741 6994
intro 19724
dne 19725
mp 6586 19723 19726
intro 19727
intro 19714
intro 19729
mp 19569 2741 19730
intro 19731
dne 19732
mp 3201 19728 19733
intro 19734
mp 19570 2741 2741
intro 19736
intro 19737
mp 19572 2741 19738
intro 19739
dne 19740
mp 19570 19735 19741
intro 19742
mp 19572 2741 7016
intro 19744
dne 19745
mp 6571 19743 19746
intro 19747
mp 19573 19748 2741
mp 19624 2741 19749
intro 19750
gen 19751
mp 19575 2741 19752
intro 19753
dne 19754
mp 19602 2741 19755
intro 19756
gen 19757
mp 19578 19580 19758
intro 19759
dne 19760
intro 19761
mp 1029 2741 2741
intro 19763
intro 19764
mp 1031 2741 19765
intro 19766
dne 19767
mp 1029 19762 19768
intro 19769
mp 1031 2741 7046
intro 19771
dne 19772
mp 581 19770 19773
intro 19774
mp 1032 2741 2741
intro 19776
intro 19777
mp 1034 2741 19778
intro 19779
dne 19780
mp 1032 19775 19781
intro 19782
mp 1034 2741 7062
intro 19784
dne 19785
mp 356 19783 19786
intro 19787
mp 1035 19788 2741
mp 19568 2741 19789
intro 19790
gen 19791
mp 1037 2741 19792
intro 19793
dne 19794
mp 19557 2741 19795
intro 19796
gen 19797
mp 1040 2741 19798
intro 19799
dne 19800
intro 19801
gen 19802
gen 19803
gen 19804
gen 19805
gen 19806
mp 1167 19556 19807
intro 19808
imp 585 957
all 19810
imp 19811 89
imp 581 19812
imp 19813 89
imp 19814 89
imp 356 19815
imp 19816 89
imp 19817 89
all 19818
imp 19819 89
imp 19820 89
all 19821
imp 19822 89
imp 19823 191
all 19824
imp 973 19825
all 19826
imp 373 1218
all 19828
imp 19829 89
imp 369 19830
imp 19831 89
imp 19832 89
imp 356 19833
imp 19834 89
imp 19835 89
all 19836
imp 19837 89
imp 19838 89
all 19839
imp 19840 89
imp 19841 436
imp 19842 89
imp 19843 89
imp 321 19844
imp 19845 89
imp 19846 89
all 19847
imp 19848 89
imp 19849 89
all 19850
imp 19851 89
imp 373 19852
all 19853
imp 19854 89
imp 369 19855
imp 19856 89
imp 19857 89
imp 356 19858
imp 19859 89
imp 19860 89
all 19861
imp 19862 89
imp 19863 89
all 19864
imp 19865 89
imp 19866 191
all 19867
ind 973
imp 373 957
all 19870
imp 19871 89
imp 369 19872
imp 19873 89
imp 19874 89
imp 356 19875
imp 19876 89
imp 19877 89
all 19878
imp 19879 89
imp 19880 89
all 19881
imp 19882 89
imp 19883 191
imp 395 633
all 19885
imp 19886 89
imp 390 19887
imp 19888 89
imp 19889 89
imp 356 19890
imp 19891 89
imp 19892 89
all 19893
imp 19894 89
imp 19895 89
all 19896
imp 19897 89
imp 19898 436
imp 19899 89
imp 19900 89
imp 321 19901
imp 19902 89
imp 19903 89
all 19904
imp 19905 89
imp 19906 89
all 19907
imp 19908 89
imp 373 19909
all 19910
imp 19911 89
imp 369 19912
imp 19913 89
imp 19914 89
imp 356 19915
imp 19916 89
imp 19917 89
all 19918
imp 19919 89
imp 19920 89
all 19921
imp 19922 89
imp 19923 191
all 19924
= 716 503
imp 19926 89
all 19927
imp 19928 89
imp 19929 89
imp 501 19930
imp 19931 89
imp 19932 436
imp 19933 89
imp 19934 89
imp 321 19935
imp 19936 89
imp 19937 89
all 19938
imp 19939 89
imp 19940 89
all 19941
imp 19942 89
imp 395 19943
all 19944
imp 19945 89
imp 390 19946
imp 19947 89
imp 19948 89
imp 356 19949
imp 19950 89
imp 19951 89
all 19952
imp 19953 89
imp 19954 89
all 19955
imp 19956 89
imp 19957 436
imp 19958 89
imp 19959 89
imp 321 19960
imp 19961 89
imp 19962 89
all 19963
imp 19964 89
imp 19965 89
all 19966
imp 19967 89
imp 373 19968
all 19969
imp 19970 89
imp 369 19971
imp 19972 89
imp 19973 89
imp 356 19974
imp 19975 89
imp 19976 89
all 19977
imp 19978 89
imp 19979 89
all 19980
imp 19981 89
imp 19982 191
all 19983
all 19984
spec 564 17 2741
spec 19985 5 19986
spec 19925 0 19987
spec 19884 1 19988
mp 19866 19989 2741
intro 19990
gen 19991
mp 19868 19869 19992
imp 689 2626
imp 19994 89
imp 19995 89
imp 356 19996
imp 19997 89
imp 19998 89
all 19999
imp 20000 89
imp 20001 89
all 20002
imp 20003 89
* 806 391
s 20005
= 7 20006
imp 20007 89
all 20008
imp 20009 89
* 1 20006
+ 20011 5
= 602 20012
imp 20013 89
all 20014
imp 20015 89
imp 20016 89
imp 20010 20017
imp 20018 89
imp 20019 436
imp 20020 89
imp 20021 89
imp 321 20022
imp 20023 89
imp 20024 89
all 20025
imp 20026 89
imp 20027 89
all 20028
imp 20029 89
imp 373 20030
all 20031
imp 20032 89
imp 369 20033
imp 20034 89
imp 20035 89
imp 356 20036
imp 20037 89
imp 20038 89
all 20039
imp 20040 89
imp 20041 89
all 20042
imp 20043 89
imp 20044 848
imp 20045 89
imp 20046 89
imp 20004 20047
imp 20048 89
imp 20049 89
all 20050
imp 20051 89
imp 20052 89
all 20053
imp 1958 2577
all 20055
imp 20056 89
imp 5283 20057
imp 20058 89
imp 20059 89
imp 356 20060
imp 20061 89
imp 20062 89
all 20063
imp 20064 89
imp 20065 89
all 20066
imp 20067 89
imp 802 2663
all 20069
imp 20070 89
imp 2888 20071
imp 20072 89
imp 20073 89
imp 356 20074
imp 20075 89
imp 20076 89
all 20077
imp 20078 89
imp 20079 89
all 20080
imp 20081 89
imp 373 1377
all 20083
imp 20084 89
imp 369 20085
imp 20086 89
imp 20087 89
imp 356 20088
imp 20089 89
imp 20090 89
all 20091
imp 20092 89
imp 20093 89
all 20094
imp 20095 89
imp 20096 848
imp 20097 89
imp 20098 89
imp 20082 20099
imp 20100 89
imp 20101 89
all 20102
imp 20103 89
imp 20104 89
all 20105
imp 20106 89
imp 20068 20107
imp 585 2623
all 20109
imp 20110 89
imp 581 20111
imp 20112 89
imp 20113 89
imp 356 20114
imp 20115 89
imp 20116 89
all 20117
imp 20118 89
imp 20119 89
all 20120
imp 20121 89
imp 373 3886
all 20123
imp 20124 89
imp 369 20125
imp 20126 89
imp 20127 89
imp 356 20128
imp 20129 89
imp 20130 89
all 20131
imp 20132 89
imp 20133 89
all 20134
imp 20135 89
imp 20136 436
imp 20137 89
imp 20138 89
imp 321 20139
imp 20140 89
imp 20141 89
all 20142
imp 20143 89
imp 20144 89
all 20145
imp 20146 89
imp 694 20147
all 20148
imp 20149 89
imp 689 20150
imp 20151 89
imp 20152 89
imp 356 20153
imp 20154 89
imp 20155 89
all 20156
imp 20157 89
imp 20158 89
all 20159
imp 20160 89
* 806 695
s 20162
= 7 20163
imp 20164 89
all 20165
imp 20166 89
* 1 20163
+ 20168 5
= 401 20169
imp 20170 89
all 20171
imp 20172 89
imp 20173 89
imp 20167 20174
imp 20175 89
imp 20176 436
imp 20177 89
imp 20178 89
imp 321 20179
imp 20180 89
imp 20181 89
all 20182
imp 20183 89
imp 20184 89
all 20185
imp 20186 89
imp 373 20187
all 20188
imp 20189 89
imp 369 20190
imp 20191 89
imp 20192 89
imp 356 20193
imp 20194 89
imp 20195 89
all 20196
imp 20197 89
imp 20198 89
all 20199
imp 20200 89
imp 20201 848
imp 20202 89
imp 20203 89
imp 20161 20204
imp 20205 89
imp 20206 89
all 20207
imp 20208 89
imp 20209 89
all 20210
imp 20211 89
imp 20122 20212
all 20213
imp 606 743
all 20215
imp 20216 89
imp 601 20217
imp 20218 89
imp 20219 89
imp 356 20220
imp 20221 89
imp 20222 89
all 20223
imp 20224 89
imp 20225 89
all 20226
imp 20227 89
imp 20228 436
imp 20229 89
imp 20230 89
imp 321 20231
imp 20232 89
imp 20233 89
all 20234
imp 20235 89
imp 20236 89
all 20237
imp 20238 89
imp 585 20239
all 20240
imp 20241 89
imp 581 20242
imp 20243 89
imp 20244 89
imp 356 20245
imp 20246 89
imp 20247 89
all 20248
imp 20249 89
imp 20250 89
all 20251
imp 20252 89
imp 715 3971
all 20254
imp 20255 89
imp 711 20256
imp 20257 89
imp 20258 89
imp 356 20259
imp 20260 89
imp 20261 89
all 20262
imp 20263 89
imp 20264 89
all 20265
imp 20266 89
imp 20267 436
imp 20268 89
imp 20269 89
imp 321 20270
imp 20271 89
imp 20272 89
all 20273
imp 20274 89
imp 20275 89
all 20276
imp 20277 89
imp 694 20278
all 20279
imp 20280 89
imp 689 20281
imp 20282 89
imp 20283 89
imp 356 20284
imp 20285 89
imp 20286 89
all 20287
imp 20288 89
imp 20289 89
all 20290
imp 20291 89
imp 802 8040
all 20293
imp 20294 89
imp 798 20295
imp 20296 89
imp 20297 89
imp 356 20298
imp 20299 89
imp 20300 89
all 20301
imp 20302 89
imp 20303 89
all 20304
imp 20305 89
imp 20306 848
imp 20307 89
imp 20308 89
imp 20292 20309
imp 20310 89
imp 20311 89
all 20312
imp 20313 89
imp 20314 89
all 20315
imp 20316 89
imp 20253 20317
all 20318
all 20319
= 2680 615
imp 20321 89
all 20322
imp 20323 89
imp 20324 89
imp 612 20325
imp 20326 89
imp 20327 436
imp 20328 89
imp 20329 89
imp 321 20330
imp 20331 89
imp 20332 89
all 20333
imp 20334 89
imp 20335 89
all 20336
imp 20337 89
imp 606 20338
all 20339
imp 20340 89
imp 601 20341
imp 20342 89
imp 20343 89
imp 356 20344
imp 20345 89
imp 20346 89
all 20347
imp 20348 89
imp 20349 89
all 20350
imp 20351 89
imp 20352 436
imp 20353 89
imp 20354 89
imp 321 20355
imp 20356 89
imp 20357 89
all 20358
imp 20359 89
imp 20360 89
all 20361
imp 20362 89
imp 585 20363
all 20364
imp 20365 89
imp 581 20366
imp 20367 89
imp 20368 89
imp 356 20369
imp 20370 89
imp 20371 89
all 20372
imp 20373 89
imp 20374 89
all 20375
imp 20376 89
= 3254 725
imp 20378 89
all 20379
imp 20380 89
imp 20381 89
imp 722 20382
imp 20383 89
imp 20384 436
imp 20385 89
imp 20386 89
imp 321 20387
imp 20388 89
imp 20389 89
all 20390
imp 20391 89
imp 20392 89
all 20393
imp 20394 89
imp 715 20395
all 20396
imp 20397 89
imp 711 20398
imp 20399 89
imp 20400 89
imp 356 20401
imp 20402 89
imp 20403 89
all 20404
imp 20405 89
imp 20406 89
all 20407
imp 20408 89
imp 20409 436
imp 20410 89
imp 20411 89
imp 321 20412
imp 20413 89
imp 20414 89
all 20415
imp 20416 89
imp 20417 89
all 20418
imp 20419 89
imp 694 20420
all 20421
imp 20422 89
imp 689 20423
imp 20424 89
imp 20425 89
imp 356 20426
imp 20427 89
imp 20428 89
all 20429
imp 20430 89
imp 20431 89
all 20432
imp 20433 89
= 613 814
imp 20435 89
all 20436
imp 20437 89
imp 20438 89
imp 812 20439
imp 20440 89
imp 20441 436
imp 20442 89
imp 20443 89
imp 321 20444
imp 20445 89
imp 20446 89
all 20447
imp 20448 89
imp 20449 89
all 20450
imp 20451 89
imp 802 20452
all 20453
imp 20454 89
imp 798 20455
imp 20456 89
imp 20457 89
imp 356 20458
imp 20459 89
imp 20460 89
all 20461
imp 20462 89
imp 20463 89
all 20464
imp 20465 89
imp 20466 848
imp 20467 89
imp 20468 89
imp 20434 20469
imp 20470 89
imp 20471 89
all 20472
imp 20473 89
imp 20474 89
all 20475
imp 20476 89
imp 20377 20477
all 20478
all 20479
all 20480
spec 864 112 2741
spec 20481 17 20482
spec 20320 0 20483
spec 20214 5 20484
spec 20108 1 20485
mp 19823 20486 2741
= 25 0
imp 20096 191
* 869 695
s 20490
= 7 20491
imp 20492 89
all 20493
imp 20494 89
* 1 20491
+ 20496 5
= 401 20497
imp 20498 89
all 20499
imp 20500 89
imp 20501 89
imp 20495 20502
imp 20503 89
imp 20504 436
imp 20505 89
imp 20506 89
imp 321 20507
imp 20508 89
imp 20509 89
all 20510
imp 20511 89
imp 20512 89
all 20513
imp 20514 89
imp 373 20515
all 20516
imp 20517 89
imp 369 20518
imp 20519 89
imp 20520 89
imp 356 20521
imp 20522 89
imp 20523 89
all 20524
imp 20525 89
imp 20526 89
all 20527
imp 20528 89
imp 20529 191
all 20530
= 408 877
imp 20532 89
all 20533
imp 20534 89
imp 20535 89
imp 875 20536
imp 20537 89
imp 20538 436
imp 20539 89
imp 20540 89
imp 321 20541
imp 20542 89
imp 20543 89
all 20544
imp 20545 89
imp 20546 89
all 20547
imp 20548 89
imp 373 20549
all 20550
imp 20551 89
imp 369 20552
imp 20553 89
imp 20554 89
imp 356 20555
imp 20556 89
imp 20557 89
all 20558
imp 20559 89
imp 20560 89
all 20561
imp 20562 89
imp 20563 191
all 20564
all 20565
spec 913 225 2741
spec 20566 127 20567
spec 20531 112 20568
spec 20489 1 20569
mp 20044 20570 2741
subst 2598 1 0 20571 2748
= 16419 1
imp 798 20071
imp 20574 89
imp 20575 89
imp 356 20576
imp 20577 89
imp 20578 89
all 20579
imp 20580 89
imp 20581 89
all 20582
imp 20583 89
imp 20584 191
spec 20585 5 2741
mp 20004 20586 2741
subst 20573 5 0 20587 16423
subst 20488 0 1 20572 20588
subst 4934 8 0 20589 2741
intro 20590
mp 20045 2741 10426
intro 20592
dne 20593
mp 847 20591 20594
intro 20595
mp 20044 2741 2741
intro 20597
intro 20598
mp 20045 2741 20599
intro 20600
dne 20601
mp 20044 20596 20602
intro 20603
mp 20046 2741 2741
intro 20605
intro 20606
mp 20048 2741 20607
intro 20608
dne 20609
mp 20046 20604 20610
intro 20611
mp 20004 2741 2741
intro 20613
intro 20614
mp 20048 2741 20615
intro 20616
dne 20617
mp 20004 20612 20618
intro 20619
mp 20049 20620 2741
mp 7090 2741 20621
intro 20622
gen 20623
mp 20051 2741 20624
intro 20625
dne 20626
mp 7089 2741 20627
intro 20628
gen 20629
mp 20054 20487 20630
intro 20631
dne 20632
intro 20633
gen 20634
intro 20635
gen 20636
mp 19827 19993 20637
gen 20638
gen 20639
mp 976 19809 20640
intro 20641
mp 897 2741 2741
intro 20643
intro 20644
mp 899 2741 20645
intro 20646
dne 20647
mp 897 7173 20648
intro 20649
mp 899 2741 7184
intro 20651
dne 20652
mp 369 20650 20653
intro 20654
mp 900 2741 2741
intro 20656
intro 20657
mp 902 2741 20658
intro 20659
dne 20660
mp 900 20655 20661
intro 20662
mp 902 2741 7062
intro 20664
dne 20665
mp 356 20663 20666
intro 20667
mp 903 20668 2741
mp 7090 2741 20669
intro 20670
gen 20671
mp 905 2741 20672
intro 20673
dne 20674
mp 7089 2741 20675
intro 20676
gen 20677
mp 908 2741 20678
intro 20679
dne 20680
intro 20681
gen 20682
gen 20683
gen 20684
gen 20685
mp 914 20642 20686
intro 20687
imp 802 8403
all 20689
imp 20690 89
imp 2888 20691
imp 20692 89
imp 20693 89
imp 356 20694
imp 20695 89
imp 20696 89
all 20697
imp 20698 89
imp 20699 89
all 20700
imp 20701 89
imp 1192 7935
all 20703
imp 20704 89
imp 1188 20705
imp 20706 89
imp 20707 89
imp 356 20708
imp 20709 89
imp 20710 89
all 20711
imp 20712 89
imp 20713 89
all 20714
imp 20715 89
imp 20716 3015
imp 20717 89
imp 20718 89
imp 20702 20719
imp 20720 89
imp 20721 89
all 20722
imp 20723 89
imp 20724 89
all 20725
imp 20726 89
imp 1192 8476
all 20728
imp 20729 89
imp 3071 20730
imp 20731 89
imp 20732 89
imp 356 20733
imp 20734 89
imp 20735 89
all 20736
imp 20737 89
imp 20738 89
all 20739
imp 20740 89
imp 390 8534
imp 20742 89
imp 20743 89
imp 356 20744
imp 20745 89
imp 20746 89
all 20747
imp 20748 89
imp 20749 89
all 20750
imp 20751 89
imp 20752 3817
imp 20753 89
imp 20754 89
imp 20741 20755
imp 20756 89
imp 20757 89
all 20758
imp 20759 89
imp 20760 89
all 20761
imp 20762 89
imp 20752 6587
imp 20764 89
imp 20765 89
imp 6571 20766
imp 20767 89
imp 20768 89
all 20769
imp 20770 89
imp 20771 89
all 20772
spec 659 112 2741
mp 6601 20774 6603
imp 395 8910
all 20776
imp 20777 89
imp 5863 20778
imp 20779 89
imp 20780 89
imp 356 20781
imp 20782 89
imp 20783 89
all 20784
imp 20785 89
imp 20786 89
all 20787
imp 20788 89
imp 601 8585
imp 20790 89
imp 20791 89
imp 356 20792
imp 20793 89
imp 20794 89
all 20795
imp 20796 89
imp 20797 89
all 20798
imp 20799 89
imp 20800 6606
imp 20801 89
imp 20802 89
imp 20789 20803
imp 20804 89
imp 20805 89
all 20806
imp 20807 89
imp 20808 89
all 20809
imp 20810 89
imp 1814 9472
imp 20812 89
imp 20813 89
imp 356 20814
imp 20815 89
imp 20816 89
all 20817
imp 20818 89
imp 20819 89
all 20820
imp 20821 89
imp 20822 6619
imp 20823 89
imp 20824 89
imp 9039 20825
imp 20826 89
imp 20827 89
all 20828
imp 20829 89
imp 20830 89
all 20831
imp 20832 89
imp 6642 20778
imp 20834 89
imp 20835 89
imp 356 20836
imp 20837 89
imp 20838 89
all 20839
imp 20840 89
imp 20841 89
all 20842
imp 20843 89
imp 20800 6655
imp 20845 89
imp 20846 89
imp 20844 20847
imp 20848 89
imp 20849 89
all 20850
imp 20851 89
spec 20831 5 2741
spec 20850 1 2741
imp 8392 6694
imp 20855 89
imp 20856 89
imp 6686 20857
imp 20858 89
imp 20859 89
all 20860
imp 20861 89
imp 20862 89
all 20863
imp 20864 89
imp 802 20865
all 20866
imp 20867 89
imp 6679 20868
imp 20869 89
imp 20870 89
imp 6672 20871
imp 20872 89
imp 20873 89
all 20874
imp 20875 89
spec 20739 112 2741
imp 757 6763
imp 20878 89
imp 20879 89
imp 6747 20880
imp 20881 89
imp 20882 89
all 20883
imp 20884 89
imp 20885 89
all 20886
imp 20887 89
imp 694 20888
all 20889
imp 20890 89
imp 6571 20891
imp 20892 89
imp 20893 89
imp 6732 20894
imp 20895 89
spec 20874 17 2741
imp 8392 6816
imp 20898 89
imp 20899 89
imp 6800 20900
imp 20901 89
imp 20902 89
all 20903
imp 20904 89
imp 20905 89
all 20906
imp 20907 89
imp 5926 20908
spec 20909 1 2741
mp 3045 20910 6862
intro 20911
gen 20912
mp 20890 6785 20913
intro 20914
mp 20893 6784 20915
intro 20916
mp 20896 20897 20917
intro 20918
mp 20876 20877 20919
intro 20920
mp 20741 2741 20921
mp 20752 2741 2741
mp 3816 20923 6982
intro 20924
mp 20754 20922 20925
intro 20926
mp 20757 20854 20927
intro 20928
mp 20852 20853 20929
intro 20930
intro 20931
mp 20764 2741 6994
intro 20933
dne 20934
mp 6586 20932 20935
intro 20936
intro 20923
intro 20938
mp 20764 2741 20939
intro 20940
dne 20941
mp 20752 20937 20942
intro 20943
mp 20765 2741 2741
intro 20945
intro 20946
mp 20767 2741 20947
intro 20948
dne 20949
mp 20765 20944 20950
intro 20951
mp 20767 2741 7016
intro 20953
dne 20954
mp 6571 20952 20955
intro 20956
mp 20768 20957 2741
mp 20833 2741 20958
intro 20959
gen 20960
mp 20770 2741 20961
intro 20962
dne 20963
mp 20811 2741 20964
intro 20965
gen 20966
mp 20773 20775 20967
intro 20968
dne 20969
intro 20970
mp 660 2741 2741
intro 20972
intro 20973
mp 662 2741 20974
intro 20975
dne 20976
mp 660 20971 20977
intro 20978
mp 662 2741 7046
intro 20980
dne 20981
mp 581 20979 20982
intro 20983
mp 663 2741 2741
intro 20985
intro 20986
mp 665 2741 20987
intro 20988
dne 20989
mp 663 20984 20990
intro 20991
mp 665 2741 7062
intro 20993
dne 20994
mp 356 20992 20995
intro 20996
mp 666 20997 2741
mp 20763 2741 20998
intro 20999
gen 21000
mp 668 2741 21001
intro 21002
dne 21003
mp 20727 2741 21004
intro 21005
gen 21006
mp 671 2741 21007
intro 21008
dne 21009
intro 21010
gen 21011
gen 21012
gen 21013
gen 21014
gen 21015
mp 865 20688 21016
intro 21017
mp 548 2741 2741
intro 21019
intro 21020
mp 550 2741 21021
intro 21022
dne 21023
mp 548 7173 21024
intro 21025
mp 550 2741 7184
intro 21027
dne 21028
mp 369 21026 21029
intro 21030
mp 551 2741 2741
intro 21032
intro 21033
mp 553 2741 21034
intro 21035
dne 21036
mp 551 21031 21037
intro 21038
mp 553 2741 7062
intro 21040
dne 21041
mp 356 21039 21042
intro 21043
mp 554 21044 2741
mp 7090 2741 21045
intro 21046
gen 21047
mp 556 2741 21048
intro 21049
dne 21050
mp 7089 2741 21051
intro 21052
gen 21053
mp 559 2741 21054
intro 21055
dne 21056
intro 21057
gen 21058
gen 21059
gen 21060
gen 21061
mp 565 21018 21062
intro 21063
mp 474 2741 2741
intro 21065
intro 21066
mp 476 2741 21067
intro 21068
dne 21069
mp 474 7173 21070
intro 21071
mp 476 2741 7184
intro 21073
dne 21074
mp 369 21072 21075
intro 21076
mp 477 2741 2741
intro 21078
intro 21079
mp 479 2741 21080
intro 21081
dne 21082
mp 477 21077 21083
intro 21084
mp 479 2741 7062
intro 21086
dne 21087
mp 356 21085 21088
intro 21089
mp 480 21090 2741
mp 7090 2741 21091
intro 21092
gen 21093
mp 482 2741 21094
intro 21095
dne 21096
mp 7089 2741 21097
intro 21098
gen 21099
mp 485 2741 21100
intro 21101
dne 21102
intro 21103
gen 21104
gen 21105
gen 21106
gen 21107
mp 491 21064 21108
intro 21109
+ 1625 17
= 21111 225
imp 21112 89
all 21113
imp 21114 89
imp 21115 89
imp 312 21116
imp 21117 89
+ 13404 112
= 21119 673
imp 21120 89
all 21121
imp 21122 89
imp 21123 89
imp 10920 21124
imp 21125 89
+ 13404 5
= 21127 673
imp 21128 89
all 21129
imp 21130 89
imp 21131 89
imp 10980 21132
imp 21133 89
imp 21134 2597
imp 21126 21135
+ 13416 17
= 21137 690
imp 21138 89
all 21139
imp 21140 89
imp 21141 89
imp 10861 21142
imp 21143 89
= 7 10857
imp 21145 89
all 21146
imp 21147 89
+ 13416 5
= 21149 690
imp 21150 89
all 21151
imp 21152 89
imp 21153 89
imp 21148 21154
imp 21155 89
imp 21156 104
imp 21144 21157
all 21158
= 252 396
imp 21160 89
all 21161
imp 21162 89
imp 21163 89
imp 250 21164
imp 21165 89
= 264 396
imp 21167 89
all 21168
imp 21169 89
imp 21170 89
imp 263 21171
imp 21172 89
imp 21173 104
imp 21166 21174
all 21175
all 21176
spec 276 127 2741
spec 21177 278 21178
spec 21159 5 21179
spec 21136 1 21180
imp 10988 21134
+ 13438 5
= 21183 690
imp 21184 89
all 21185
imp 21186 89
imp 21187 89
imp 1672 21188
imp 21189 89
imp 1681 21190
all 21191
= 396 285
imp 21193 89
all 21194
imp 21195 89
imp 21196 89
imp 283 21197
imp 21198 89
= 294 396
imp 21200 89
all 21201
imp 21202 89
imp 21203 89
imp 283 21204
imp 21205 89
imp 21199 21206
all 21207
all 21208
spec 305 127 2741
spec 21209 112 21210
spec 21192 17 21211
spec 21182 5 21212
mp 321 21213 2741
mp 21118 21181 21214
spec 21182 1 21212
mp 333 21216 2741
mp 18023 21215 21217
intro 21218
intro 21219
gen 21220
gen 21221
gen 21222
gen 21223
gen 21224
mp 340 21110 21225
intro 21226
mp 291 2741 18073
intro 21228
dne 21229
mp 283 2741 21230
spec 21113 1 2741
= 18085 1
subst 21233 285 127 13152 18092
mp 295 21232 21234
intro 21235
mp 21115 2741 21236
intro 21237
gen 21238
mp 288 13145 21239
intro 21240
dne 21241
mp 298 21231 21242
intro 21243
intro 21244
gen 21245
gen 21246
gen 21247
gen 21248
mp 306 21227 21249
intro 21250
imp 236 89
all 21252
= 232 18233
= 10307 4681
imp 21255 4672
= 10273 13
= 225 5
imp 21257 21258
all 21259
spec 46 112 2741
spec 21260 17 21261
spec 21256 231 21262
+ 17071 127
= 21264 1
+ 16592 112
+ 17071 112
= 21266 21267
imp 1470 2597
imp 121 21269
spec 214 5 2741
spec 21270 1 21271
= 357 226
imp 21273 89
all 21274
imp 21275 89
= 224 674
imp 21277 89
all 21278
imp 21279 89
+ 1780 112
= 21281 673
+ 16592 127
= 21283 673
imp 21284 204
imp 21282 21285
imp 21280 21286
= 3828 783
imp 21288 89
all 21289
imp 21290 89
+ 675 127
= 21292 690
* 674 1
+ 21294 225
= 21295 690
imp 21296 204
imp 21293 21297
imp 21291 21298
all 21299
= 4684 1173
imp 21301 89
all 21302
imp 21303 89
+ 784 225
= 21305 396
* 783 1
+ 21307 17
= 21308 396
imp 21309 204
imp 21306 21310
imp 21304 21311
all 21312
all 21313
= 224 375
imp 21315 89
all 21316
imp 21317 89
+ 1174 112
= 21319 374
* 1173 1
+ 21321 17
= 21322 374
imp 21323 204
imp 21320 21324
imp 21318 21325
all 21326
all 21327
all 21328
= 232 391
= 235 391
imp 21331 204
imp 21330 21332
imp 230 21333
all 21334
all 21335
all 21336
all 21337
spec 244 225 2741
spec 21338 127 21339
spec 21329 17 21340
spec 21314 112 21341
spec 21300 1 21342
spec 21287 5 21343
mp 21276 21344 2741
mp 236 21345 2741
mp 233 21346 2741
mp 108 21272 21347
= 3828 674
imp 21349 89
all 21350
imp 21351 89
= 21264 673
= 21266 673
imp 21354 1470
imp 21353 21355
imp 21352 21356
= 4684 783
imp 21358 89
all 21359
imp 21360 89
+ 675 225
= 21362 690
+ 21294 127
= 21364 690
imp 21365 204
imp 21363 21366
imp 21361 21367
all 21368
= 4711 1173
imp 21370 89
all 21371
imp 21372 89
+ 784 673
= 21374 396
imp 21375 21310
imp 21373 21376
all 21377
all 21378
spec 21329 112 21340
spec 21379 17 21380
spec 21369 5 21381
spec 21357 1 21382
mp 230 21383 2741
mp 233 21384 2741
mp 236 21385 2741
mp 204 21348 21386
subst 12935 5 1 21387 12937
subst 2598 1 5 21388 2748
refl 18233
law 21390
subst 21268 5 1 21389 21391
= 1 21281
refl 235
law 21394
subst 21393 235 225 2741 21395
subst 4674 235 18233 21392 21396
subst 21265 225 18233 21397 2741
mp 21254 21263 21398
mp 3694 2741 21399
intro 21400
gen 21401
mp 21253 2741 21402
intro 21403
dne 21404
mp 37 2741 21405
intro 21406
gen 21407
mp 255 2741 21408
intro 21409
dne 21410
intro 21411
mp 268 2741 2741
intro 21413
intro 21414
mp 270 2741 21415
intro 21416
dne 21417
mp 268 21412 21418
intro 21419
mp 270 2741 18313
intro 21421
dne 21422
mp 263 21420 21423
intro 21424
mp 271 21425 2741
intro 21426
mp 256 2741 2741
intro 21428
intro 21429
mp 258 2741 21430
intro 21431
dne 21432
mp 256 21427 21433
intro 21434
mp 250 2741 2741
intro 21436
intro 21437
mp 258 2741 21438
intro 21439
dne 21440
mp 250 21435 21441
intro 21442
mp 259 21443 2741
intro 21444
intro 21445
gen 21446
gen 21447
gen 21448
gen 21449
mp 277 21251 21450
intro 21451
s 21264
+ 21453 1
= 21454 21264
imp 21455 89
all 21456
imp 21457 89
spec 181 232 2741
+ 21281 1
= 21460 21264
imp 21461 89
all 21462
imp 21463 89
= 21454 21281
imp 21465 89
all 21466
imp 21467 89
+ 6557 225
s 21469
+ 21470 1
* 674 17
+ 21472 127
= 21471 21473
imp 21474 89
all 21475
imp 21476 89
+ 21473 1
= 21478 5
imp 21479 89
all 21480
imp 21481 89
= 21471 5
imp 21483 89
all 21484
imp 21485 89
imp 21482 21486
imp 21477 21487
* 783 127
+ 21489 673
s 21490
+ 21491 1
= 21492 17
imp 21493 89
all 21494
imp 21495 89
= 21492 5
imp 21497 89
all 21498
imp 21499 89
imp 108 21500
imp 21496 21501
all 21502
s 232
spec 125 21504 2741
spec 21503 235 21505
spec 21488 232 21506
+ 17071 226
+ 21508 1
= 21509 21281
imp 21510 89
all 21511
imp 21512 89
= 21454 21508
imp 21514 89
all 21515
imp 21516 89
+ 6557 674
= 21471 21518
imp 21519 89
all 21520
imp 21521 89
+ 21518 1
= 21523 5
imp 21524 89
all 21525
imp 21526 89
imp 21527 21486
imp 21522 21528
spec 21503 18269 21505
spec 21529 235 21530
+ 17071 223
+ 21532 1
= 21533 21508
imp 21534 89
all 21535
imp 21536 89
= 21454 21532
imp 21538 89
all 21539
imp 21540 89
+ 6557 226
= 21471 21542
imp 21543 89
all 21544
imp 21545 89
+ 21542 1
= 21547 5
imp 21548 89
all 21549
imp 21550 89
imp 21551 21486
imp 21546 21552
+ 231 246
spec 21503 21554 21505
spec 21553 18269 21555
= 21504 21554
= 21453 1
imp 21558 21486
spec 110 21504 2741
spec 21559 21554 21560
= 1 21532
addS 231 112
law 21563
refl 21554
law 21565
subst 21562 21554 21504 21564 21566
mp 21557 21561 21567
mp 21541 21556 21568
+ 17071 1
= 21570 17071
imp 21571 89
all 21572
imp 21573 89
+ 6557 1
= 21575 6557
imp 21576 89
all 21577
imp 21578 89
= 3828 5
imp 21580 89
all 21581
imp 21582 89
+ 6557 5
= 21547 21584
imp 21585 89
all 21586
imp 21587 89
imp 21583 21588
imp 21579 21589
+ 21489 1
= 21591 21489
imp 21592 89
all 21593
imp 21594 89
+ 21489 17
+ 21596 1
+ 21489 5
= 21597 21598
imp 21599 89
all 21600
imp 21601 89
imp 108 21602
imp 21595 21603
all 21604
* 1173 225
+ 21606 1
= 21607 112
imp 21608 89
all 21609
imp 21610 89
+ 21606 17
+ 21612 1
= 21613 135
imp 21614 89
all 21615
imp 21616 89
imp 108 21617
imp 21611 21618
all 21619
all 21620
spec 144 231 2741
spec 21621 231 21622
spec 21605 246 21623
spec 21590 223 21624
spec 92 231 2741
mp 21574 21625 21626
mp 230 21627 2741
mp 21537 21569 21628
mp 21517 21531 21629
+ 1780 1
= 21631 21281
imp 21632 89
all 21633
imp 21634 89
= 21509 1780
imp 21636 89
all 21637
imp 21638 89
= 21523 21472
imp 21640 89
all 21641
imp 21642 89
+ 21472 1
= 21644 5
imp 21645 89
all 21646
imp 21647 89
imp 21648 21527
imp 21643 21649
+ 21489 783
+ 21651 1
= 21652 17
imp 21653 89
all 21654
imp 21655 89
= 21652 5
imp 21657 89
all 21658
imp 21659 89
imp 108 21660
imp 21656 21661
all 21662
spec 125 18269 2741
spec 21663 234 21664
spec 21650 235 21665
* 226 168
+ 21667 1
= 21668 1780
imp 21669 89
all 21670
imp 21671 89
= 21509 21667
imp 21673 89
all 21674
imp 21675 89
* 674 246
= 21523 21677
imp 21678 89
all 21679
imp 21680 89
+ 21677 1
= 21682 5
imp 21683 89
all 21684
imp 21685 89
imp 21686 21527
imp 21681 21687
spec 21663 18265 21664
spec 21688 234 21689
= 18269 18265
= 21508 1
imp 21692 21527
spec 110 18269 2741
spec 21693 18265 21694
= 1 21667
mulS 223 5
law 21697
refl 18265
law 21699
subst 21696 18265 18269 21698 21700
mp 21691 21695 21701
mp 21676 21690 21702
= 3828 226
imp 21704 89
all 21705
imp 21706 89
= 4684 674
imp 21708 89
all 21709
imp 21710 89
= 21682 675
imp 21712 89
all 21713
imp 21714 89
imp 6853 21715
imp 21711 21716
= 4711 783
imp 21718 89
all 21719
imp 21720 89
* 783 17
+ 21722 1
= 21723 784
imp 21724 89
all 21725
imp 21726 89
imp 108 21727
imp 21721 21728
all 21729
= 11187 112
imp 21731 89
all 21732
imp 21733 89
+ 11271 1
= 21735 148
imp 21736 89
all 21737
imp 21738 89
imp 108 21739
imp 21734 21740
all 21741
all 21742
spec 157 223 2741
spec 21743 223 21744
spec 21730 6 21745
spec 21717 1 21746
spec 92 223 2741
mp 21707 21747 21748
mp 186 21749 2741
mp 21672 21703 21750
mp 21639 21666 21751
= 235 235
spec 21633 17 2741
mp 21753 21754 21395
intro 21755
mp 21635 21752 21756
mp 21513 21630 21757
mp 21468 21507 21758
= 235 232
= 21281 1
imp 21761 21482
spec 110 235 2741
spec 21762 232 21763
= 1 21264
refl 232
law 21766
subst 21765 232 225 2741 21767
subst 21761 225 232 21768 2741
mp 21760 21764 21769
mp 21464 21759 21770
mp 21458 21459 21771
intro 21772
imp 204 89
spec 221 1 2741
spec 220 5 21775
mp 21774 21776 2741
mp 186 21773 21777
intro 21778
dne 21779
intro 21780
intro 21781
intro 21782
gen 21783
gen 21784
gen 21785
gen 21786
gen 21787
gen 21788
mp 245 21452 21789
intro 21790
imp 2598 89
spec 209 5 11136
imp 1478 1470
spec 206 5 2741
spec 21794 1 21795
mp 200 21796 2741
mp 204 21793 21797
spec 18583 1 18584
subst 2598 1 5 2741 2748
mp 104 21799 21800
mp 108 2741 21801
intro 21802
mp 21792 21798 21803
intro 21804
gen 21805
gen 21806
mp 222 21791 21807
intro 21808
spec 12539 1 12540
spec 6855 5 21810
spec 12904 1 12905
mp 108 21812 2741
mp 187 21813 2741
mp 186 21811 21814
mp 204 21815 2741
mp 12525 12526 21816
intro 21817
dne 21818
intro 21819
intro 21820
gen 21821
gen 21822
mp 215 21809 21823
intro 21824
mp 192 17982 2741
= 224 112
imp 21827 89
all 21828
imp 21829 89
spec 21828 1 2741
+ 223 5
= 21832 1
= 1 133
refl 135
law 21835
subst 21834 135 17 2741 21836
subst 4887 17 135 21837 5150
= 21832 128
+ 51 4681
+ 112 193
+ 127 6
= 1 21842
= 21842 1
+ 112 341
+ 127 13995
= 21846 1
+ 51 113
+ 51 12057
= 21849 341
spec 10308 1 10309
refl 21848
law 21852
subst 21850 113 4681 21851 21853
+ 127 341
+ 51 128
= 21855 21856
spec 10321 51 10322
spec 21857 1 21858
subst 21847 21848 21840 21854 21859
= 21842 128
refl 21841
law 21862
subst 21861 193 341 16463 21863
subst 21844 21845 21840 21860 21864
subst 21843 21841 21840 21865 21863
+ 14621 1
+ 13976 5
= 21868 1
+ 13976 1
= 21870 21856
spec 15847 112 15848
spec 21871 1 21872
subst 21869 21848 21840 21854 21873
= 21832 13
refl 357
law 21876
subst 21875 246 14621 14847 21877
subst 21833 21867 21840 21874 21878
subst 21833 21840 21841 21866 21879
subst 21839 193 5 17220 21880
subst 21833 135 17 21838 21881
mp 6846 21831 21882
intro 21883
mp 21830 2741 21884
intro 21885
gen 21886
mp 196 21826 21887
intro 21888
dne 21889
mp 6849 2741 21890
intro 21891
= 112 113
= 1 14833
refl 16419
law 21895
subst 21894 16419 17 16836 21896
subst 21893 0 1 17989 21897
subst 4934 25 5 2741 21898
mp 37 2741 21899
intro 21900
dne 21901
mp 6849 2741 21902
intro 21903
mp 192 21892 21904
intro 21905
dne 21906
mp 6849 2741 21907
intro 21908
gen 21909
mp 107 2741 21910
intro 21911
dne 21912
intro 21913
intro 21914
gen 21915
gen 21916
mp 211 21825 21917
intro 21918
imp 186 89
= 8 168
imp 21921 89
all 21922
imp 21923 89
imp 21920 21924
all 21925
imp 206 21926
all 21927
imp 97 89
imp 21929 18350
all 21930
ind 206
mp 97 2741 15453
intro 21933
dne 21934
intro 21935
gen 21936
mp 21931 21932 21937
= 25 246
imp 21939 89
all 21940
imp 21941 89
spec 175 1 2741
spec 174 17 21943
imp 18411 1538
spec 21945 1 2741
= 224 6
imp 21947 89
all 21948
imp 21949 89
imp 1714 21950
spec 175 17 2741
spec 21951 1 21952
mp 121 21953 2741
subst 11067 193 5 17220 21954
mp 6849 2741 21955
intro 21956
mp 1478 21946 21957
mp 1470 21944 21958
subst 18407 193 5 17220 21959
mp 21942 2741 21960
intro 21961
gen 21962
mp 196 21826 21963
intro 21964
dne 21965
mp 21924 2741 21966
intro 21967
spec 97 6 2741
subst 18333 0 1 17989 21969
mp 21924 2741 21970
intro 21971
mp 192 21968 21972
intro 21973
dne 21974
intro 21975
gen 21976
intro 21977
gen 21978
mp 21928 21938 21979
mp 207 21919 21980
intro 21981
= 193 0
imp 21983 89
= 6 193
imp 21985 89
all 21986
imp 21987 89
imp 21984 21988
imp 198 21989
all 21990
= 0 0
imp 21992 89
= 0 193
imp 21994 89
all 21995
imp 21996 89
imp 21993 21997
ind 198
refl 0
law 22000
mp 21992 2741 22001
intro 22002
dne 22003
intro 22004
mp 21998 21999 22005
= 193 193
spec 21986 1 2741
refl 193
law 22009
mp 22007 22008 22010
intro 22011
intro 22012
intro 22013
gen 22014
mp 21991 22006 22015
mp 199 21982 22016
intro 22017
mp 186 21811 2741
spec 110 1 2741
spec 109 5 22020
subst 12935 5 1 2741 12937
mp 2598 22021 22022
mp 204 22019 22023
mp 12525 12526 22024
intro 22025
intro 22026
gen 22027
gen 22028
mp 190 22018 22029
intro 22030
nz 1
law 22032
+ 5 193
= 22034 16417
+ 1 6
= 22036 16449
= 6 0
imp 22037 22038
+ 1 168
= 22040 13
= 168 5
imp 22041 22042
all 22043
spec 46 193 2741
spec 22044 0 22045
spec 22039 5 22046
+ 17 6
= 22048 1
= 1 16419
refl 16417
law 22051
subst 22050 16417 5 16423 22052
subst 16395 5 16417 22053 2741
+ 17 13995
= 22055 1
+ 17 341
= 22057 16405
spec 10294 51 10295
spec 22058 1 22059
subst 22056 15313 16392 16403 22060
= 22048 25
refl 22034
law 22063
subst 22062 193 341 16463 22064
subst 22049 15312 16392 22061 22065
subst 22049 16392 7 16438 22066
subst 22049 7 16417 22054 22067
mp 22035 22047 22068
mp 21983 22033 22069
mp 89 2741 22070
intro 22071
gen 22072
mp 179 2741 22073
intro 22074
dne 22075
intro 22076
gen 22077
mp 182 22031 22078
intro 22079
spec 18692 1 2741
+ 246 5
= 22082 193
= 1 135
refl 25
law 22085
subst 22084 25 5 2741 22086
subst 12935 5 25 22087 12937
= 22082 1
+ 51 42
s 25
= 1 10929
= 10929 1
+ 42 51
+ 9407 51
= 22095 1
+ 1 16396
spec 15314 17 15316
+ 1 16414
+ 5 14829
= 22100 8
refl 22099
law 22102
subst 22101 16414 16396 16831 22103
+ 9407 1
= 22105 10292
spec 22 17 10345
spec 22106 51 22107
subst 22096 22099 22097 22104 22108
subst 22096 22097 22090 22098 22109
s 42
= 1 22095
+ 42 0
s 22113
+ 9407 0
s 22115
= 22116 193
add0 42
law 22118
refl 22114
law 22120
subst 22117 22113 42 22119 22121
addS 42 0
law 22123
subst 22096 22114 22111 22122 22124
refl 22094
law 22126
subst 22112 22094 22111 22125 22127
= 10929 193
spec 12255 1 12256
refl 22091
law 22131
subst 22129 25 42 22130 22132
subst 22093 22111 22094 22128 22133
subst 22093 22094 22090 22110 22134
subst 22092 22091 22090 22135 22132
+ 14621 5
= 22137 1
+ 51 135
= 22139 341
refl 16405
law 22141
subst 22140 25 42 22130 22142
= 21867 21848
spec 15847 17 15848
spec 22144 1 22145
subst 22138 16405 22090 22143 22146
= 22082 13
refl 169
law 22149
subst 22148 168 16396 16846 22150
subst 22089 16404 22090 22147 22151
subst 22089 22090 22091 22136 22152
subst 22083 25 5 22088 22153
mp 170 22081 22154
intro 22155
mp 18694 2741 22156
intro 22157
gen 22158
mp 107 2741 22159
intro 22160
dne 22161
intro 22162
gen 22163
gen 22164
mp 176 22080 22165
intro 22166
spec 130 1 2741
+ 113 5
= 22169 18
= 14544 113
= 12057 112
imp 22171 22172
= 11907 8
= 11906 5
imp 22174 22175
all 22176
spec 40 113 2741
spec 22177 17 22178
spec 22173 5 22179
+ 12057 17
= 22181 1
+ 1 9407
+ 133 5
= 1 22184
= 22184 1
+ 9395 5
= 22187 1
+ 5 4681
spec 32 112 10296
+ 17 12057
= 22191 25
refl 10292
law 22193
subst 22192 113 4681 21851 22194
spec 10330 1 10334
subst 22188 10292 22189 22195 22196
subst 22188 22189 22183 22190 22197
= 22184 13
spec 10308 5 10309
refl 159
law 22201
subst 22199 135 9407 22200 22202
subst 22186 22105 22183 22198 22203
subst 22185 159 22183 22204 22202
+ 4681 5
+ 5 127
+ 22207 17
= 22208 1
+ 1 135
+ 5 133
= 22211 8
refl 22210
law 22213
subst 22212 135 9407 22200 22214
+ 22207 1
= 22216 10315
spec 22 112 10345
spec 22217 5 22218
subst 22209 22210 22183 22215 22219
= 22181 42
refl 22169
law 22222
subst 22221 113 4681 21851 22223
subst 22182 22206 22183 22220 22224
subst 22182 22183 159 22205 22225
subst 22182 159 18 2741 22226
mp 22170 22180 22227
mp 114 22168 22228
intro 22229
mp 132 2741 22230
intro 22231
gen 22232
mp 162 2741 22233
intro 22234
dne 22235
intro 22236
gen 22237
gen 22238
gen 22239
mp 167 22167 22240
intro 22241
* 225 112
+ 22243 1
= 22244 146
imp 22245 89
all 22246
imp 22247 89
* 673 127
+ 22249 1
= 22250 22243
imp 22251 89
all 22252
imp 22253 89
+ 14452 14323
+ 22243 22255
= 22256 146
spec 22252 22255 2741
+ 14477 64
+ 22249 22259
= 22260 14970
= 1 13624
refl 1630
law 22263
subst 22262 1630 127 2741 22264
subst 4677 127 1630 22265 4679
* 13624 5
+ 14477 22267
+ 22249 22268
* 13624 1
= 22269 22270
= 1 12057
refl 113
law 22273
subst 22272 113 17 2741 22274
subst 4887 17 113 22275 5150
= 22269 1
+ 14452 14592
+ 13663 22278
+ 64 22279
* 1630 113
* 13624 12057
= 1 22282
= 22282 1
+ 5 225
* 22285 4681
+ 17 673
* 22287 22207
= 22288 1
+ 64 14452
+ 13663 14592
+ 22290 22291
+ 14476 14477
* 127 673
+ 13682 22294
+ 22293 22295
= 22296 1
+ 14452 22291
+ 64 22298
+ 14477 22295
+ 14476 22300
= 22301 14495
+ 14477 13709
+ 13682 15832
= 22303 22304
spec 16890 13663 16891
spec 22305 14592 22306
refl 22299
law 22308
subst 22302 22298 22279 22307 22309
+ 22293 1
+ 14476 15832
= 22311 22312
spec 14612 14452 14613
spec 22313 22291 22314
subst 22297 22299 22280 22310 22315
* 5 4681
* 225 4681
+ 22317 22318
* 17 22207
* 673 22207
+ 22320 22321
= 22322 1
+ 22290 22318
+ 22293 22321
= 22325 22311
= 22321 1
+ 13992 22243
+ 14296 22249
= 22329 1
+ 13663 22243
+ 13682 22249
= 22332 13709
spec 14303 112 14304
refl 22331
law 22335
subst 22333 22243 14592 22334 22336
+ 1 22249
= 22329 22338
refl 22328
law 22340
subst 22339 13992 13663 14305 22341
subst 22330 22331 22291 22337 22342
* 673 8
+ 14296 14302
= 22344 22345
* 690 8
* 690 5
+ 22348 17034
= 22347 22349
all 22350
spec 74 225 2741
spec 22351 1 22352
spec 22346 112 22353
subst 22327 22328 22291 22343 22354
refl 22324
law 22356
subst 22326 22318 22291 22355 22357
+ 1 22321
= 22322 22359
= 22320 1
+ 59 14452
+ 69 14477
= 22363 16710
refl 22362
law 22365
subst 22364 59 64 15892 22366
spec 13844 1 13845
spec 72 112 22368
subst 22361 22362 22290 22367 22369
refl 22319
law 22371
subst 22360 22317 22290 22370 22372
subst 22323 22324 22292 22358 22373
* 22287 1
+ 70 14302
= 22375 22376
* 135 1
+ 1444 59
= 22378 22379
all 22380
spec 80 5 2741
spec 22381 225 22382
spec 22377 4681 22383
subst 22289 22319 22292 22374 22384
subst 22289 22292 22280 22316 22385
* 22285 113
* 22287 12057
= 22388 22375
refl 22387
law 22390
subst 22389 113 4681 21851 22391
* 1 12057
= 22282 22393
spec 13938 5 13939
refl 22281
law 22396
subst 22394 1630 22285 22395 22397
subst 22284 22387 22286 22392 22398
subst 22284 22286 22280 22386 22399
subst 22283 22281 22280 22400 22397
+ 13663 14452
+ 64 22402
+ 14592 22403
+ 13682 14477
+ 14476 22405
+ 22294 22406
= 22407 1
+ 14592 22402
+ 64 22409
+ 22294 22405
+ 14476 22411
= 22412 14495
= 22411 1
+ 14592 14452
+ 13663 22415
+ 22294 14477
+ 13682 22417
= 22418 13709
+ 22294 1
+ 1 22294
= 22420 22421
spec 15 14592 2741
spec 22422 14452 22423
refl 22416
law 22425
subst 22419 22415 22278 22424 22426
+ 22294 13709
+ 13682 22420
= 22428 22429
* 225 690
+ 22431 8
+ 22431 1
+ 5 22433
= 22432 22434
all 22435
spec 34 14592 2741
spec 22436 13663 22437
spec 22430 14452 22438
subst 22414 22416 22279 22427 22439
refl 22410
law 22441
subst 22413 22409 22279 22440 22442
+ 22294 14495
+ 14476 22420
= 22444 22445
spec 22436 64 22437
spec 22446 22402 22447
subst 22408 22410 22280 22443 22448
* 1630 1
+ 14452 22450
+ 14592 22451
+ 22294 22268
= 22453 22420
= 22268 1
+ 64 13663
+ 14452 22456
+ 14476 13682
+ 14477 22458
= 22459 1
+ 14452 13663
+ 64 22461
+ 14477 13682
+ 14476 22463
= 22464 14495
spec 16711 13663 16712
refl 22462
law 22467
subst 22465 22461 22402 22466 22468
+ 14477 14495
= 22470 22312
spec 16890 64 16891
spec 22471 13663 22472
subst 22460 22462 22403 22469 22473
= 22268 15832
= 22267 1
* 22285 1
* 22287 5
= 22478 1
+ 59 13992
+ 69 14296
= 22481 1
+ 64 13992
+ 14476 14296
= 22484 14495
refl 22483
law 22486
subst 22485 13992 13663 14305 22487
= 22481 14309
refl 22480
law 22490
subst 22489 59 64 15892 22491
subst 22482 22483 22456 22488 22492
spec 22377 1 22383
subst 22479 22480 22456 22493 22494
= 22267 64
refl 22450
law 22497
subst 22496 1630 22285 22395 22498
subst 22476 22477 22456 22495 22499
refl 22451
law 22501
subst 22475 22450 22456 22500 22502
subst 22455 22457 22403 22474 22503
refl 22452
law 22505
subst 22454 22451 22403 22504 22506
+ 1 22268
= 22269 22508
+ 22243 22451
refl 22510
law 22511
subst 22509 22243 14592 22334 22512
subst 22277 22452 22404 22507 22513
subst 22277 22404 22280 22449 22514
subst 22277 22280 22281 22401 22515
subst 22271 113 17 22276 22516
subst 22261 1630 127 22266 22517
mp 22257 22258 22518
intro 22519
mp 22254 2741 22520
intro 22521
gen 22522
mp 116 2741 22523
intro 22524
dne 22525
mp 22248 2741 22526
intro 22527
gen 22528
mp 131 2741 22529
intro 22530
dne 22531
intro 22532
intro 22533
gen 22534
gen 22535
gen 22536
gen 22537
mp 158 22242 22538
intro 22539
+ 9551 1
= 22541 133
imp 22542 89
all 22543
imp 22544 89
+ 673 127
+ 22546 1
= 22547 9551
imp 22548 89
all 22549
imp 22550 89
+ 9551 8
= 22552 133
spec 22549 8 2741
+ 22546 18
= 22555 4681
+ 13624 1
= 22555 22557
= 22555 1
+ 5 9435
+ 1 22560
+ 1630 113
+ 13624 12057
= 1 22563
= 22563 1
+ 22285 4681
+ 22287 22207
= 22567 1
+ 1 9435
+ 5 22569
spec 32 9435 10296
+ 225 4681
+ 5 22572
+ 673 22207
+ 17 22574
= 22575 25
= 22574 1
+ 1 9551
+ 5 22546
= 22579 8
spec 13938 112 13939
refl 22578
law 22582
subst 22580 9551 9435 22581 22583
+ 673 8
+ 5 11970
= 22585 22586
+ 690 8
+ 5 6830
= 22588 22589
all 22590
spec 34 225 2741
spec 22591 1 22592
spec 22587 112 22593
subst 22577 22578 22569 22584 22594
refl 22573
law 22596
subst 22576 22572 22569 22595 22597
+ 22287 1
+ 17 11970
= 22599 22600
spec 10332 225 10333
spec 22601 4681 22602
subst 22568 22573 22570 22598 22603
subst 22568 22570 22561 22571 22604
+ 22285 113
+ 22287 12057
= 22607 22599
refl 22606
law 22609
subst 22608 113 4681 21851 22610
+ 1 12057
= 22563 22612
refl 22562
law 22614
subst 22613 1630 22285 22395 22615
subst 22565 22606 22566 22611 22616
subst 22565 22566 22561 22605 22617
subst 22564 22562 22561 22618 22615
+ 9435 13
+ 9409 10342
= 22621 1
+ 1 22285
+ 112 22623
+ 5 22287
+ 127 22625
= 22626 1
+ 112 22285
+ 1 22628
+ 127 22287
+ 5 22630
= 22631 8
+ 127 25
= 22633 10329
spec 10321 5 10322
spec 22634 225 22635
refl 22629
law 22637
subst 22632 22628 22560 22636 22638
spec 10316 22285 10323
subst 22627 22629 22561 22639 22640
+ 225 13
+ 112 22642
+ 673 10342
+ 127 22644
= 22645 128
= 22644 1
+ 1 1630
+ 5 13624
= 22649 8
refl 22648
law 22651
subst 22650 1630 22285 22395 22652
spec 22587 5 22593
subst 22647 22648 22623 22653 22654
refl 22643
law 22656
subst 22646 22642 22623 22655 22657
+ 9409 1
+ 127 11970
= 22659 22660
+ 1630 1
= 22662 10317
all 22663
spec 23 112 2741
spec 22664 225 22665
spec 22661 13 22666
subst 22622 22643 22624 22658 22667
subst 22622 22624 22561 22641 22668
+ 9435 8
+ 9409 18
= 22671 22659
refl 22670
law 22673
subst 22672 8 13 10358 22674
+ 1 18
= 22555 22676
refl 22552
law 22678
subst 22677 9551 9435 22581 22679
subst 22559 22670 22620 22675 22680
subst 22559 22620 22561 22669 22681
subst 22559 22561 22562 22619 22682
subst 22558 113 17 22276 22683
subst 22556 1630 127 22266 22684
mp 22553 22554 22685
intro 22686
mp 22551 2741 22687
intro 22688
gen 22689
mp 116 2741 22690
intro 22691
dne 22692
mp 22545 2741 22693
intro 22694
gen 22695
mp 131 2741 22696
intro 22697
dne 22698
intro 22699
intro 22700
gen 22701
gen 22702
gen 22703
gen 22704
mp 145 22540 22705
intro 22706
= 10314 17
spec 18606 8 2741
+ 225 18
= 22710 1
= 22710 13
= 1 11906
subst 22713 12057 112 2741 12064
subst 4683 112 12057 22714 4884
+ 1 22207
+ 11906 5
= 1 22717
= 22717 1
+ 12252 5
= 22720 1
+ 5 10307
spec 32 127 10296
+ 17 1630
= 22724 25
spec 14009 1 14010
refl 10315
law 22727
subst 22725 128 10307 22726 22728
+ 12252 1
+ 17 10318
= 22730 22731
spec 10332 127 10333
spec 22732 1 22733
subst 22721 10315 22722 22729 22734
subst 22721 22722 22716 22723 22735
= 22717 13
spec 14009 5 14010
refl 14544
law 22739
subst 22737 12057 22207 22738 22740
subst 22719 22216 22716 22736 22741
subst 22718 14544 22716 22742 22740
+ 127 13
+ 225 10342
= 22745 1
+ 5 11906
= 22747 8
refl 22612
law 22749
subst 22748 12057 22207 22738 22750
all 22587
spec 34 127 2741
spec 22752 1 22753
spec 10320 5 22754
subst 22746 22612 22716 22751 22755
= 22710 10318
refl 10314
law 22758
subst 22757 8 13 10358 22759
subst 22711 22744 22716 22756 22760
subst 22711 22716 14544 22743 22761
subst 22712 12057 112 22715 22762
subst 22711 113 17 22276 22763
mp 22708 22709 22764
intro 22765
mp 18608 2741 22766
intro 22767
gen 22768
mp 116 2741 22769
intro 22770
dne 22771
mp 13290 2741 22772
intro 22773
gen 22774
mp 116 2741 22775
intro 22776
dne 22777
intro 22778
intro 22779
gen 22780
gen 22781
gen 22782
mp 126 22707 22783
intro 22784
= 16417 1
spec 106 0 2741
subst 20573 5 1 2741 16423
mp 22786 22787 22788
intro 22789
intro 22790
gen 22791
gen 22792
mp 111 22785 22793
intro 22794
= 16444 193
spec 100 51 2741
= 1 6
subst 22798 193 341 16463 22010
subst 16448 341 193 22799 16446
mp 22796 22797 22800
intro 22801
gen 22802
mp 103 22795 22803
intro 22804
spec 95 1 2741
spec 3 1 2741
mp 3 22806 22807
intro 22808
gen 22809
mp 98 22805 22810
intro 22811
= 16449 1
spec 90 0 2741
mp 22813 22814 16453
intro 22815
gen 22816
mp 93 22812 22817
intro 22818
* 69 193
* 5 193
* 17 22821
= 22820 22822
imp 84 22823
all 22824
* 59 0
* 1 0
* 5 22827
= 22826 22828
ind 84
* 69 0
= 22831 1
* 5 0
* 17 0
= 22834 70
= 1 22833
mul0 1
law 22837
refl 22827
law 22839
subst 22836 22827 0 22838 22840
refl 22833
law 22842
subst 22835 0 22827 22841 22843
= 1 22834
mul0 5
law 22846
subst 22845 22833 0 22847 22843
subst 17983 22833 22828 22844 22848
mul0 59
law 22850
subst 22832 0 22828 22849 22851
mp 22829 22830 22852
* 1523 6
= 22854 1
+ 82 69
* 1523 5
+ 22857 1523
= 22858 1
+ 83 69
+ 17142 1523
= 22861 1
+ 59 5
* 17 22863
+ 69 17
* 112 22865
= 22866 1444
* 17 6
= 1 22868
mulS 5 1
law 22870
refl 22821
law 22872
subst 22869 22821 22863 22871 22873
refl 22864
law 22875
subst 22867 22863 22821 22874 22876
= 1 22866
+ 69 1
* 112 22879
+ 17142 1444
= 22880 22881
spec 14680 59 14681
spec 22882 5 22883
subst 22878 22864 22860 22884 22876
subst 22862 22864 22822 22877 22885
= 22858 16197
refl 22856
law 22888
subst 22887 82 83 2741 22889
subst 22859 22860 22822 22886 22890
mulS 69 1
law 22892
subst 22855 22856 22822 22891 22893
intro 22894
gen 22895
mp 22825 22853 22896
gen 22897
gen 22898
mp 87 22819 22899
intro 22900
* 4675 5
= 22902 1
* 1 18
* 5 4675
= 22905 1
+ 15800 64
+ 14452 14476
= 22908 1
+ 70 64
+ 148 14476
+ 148 1
= 22911 22912
spec 66 1 2741
spec 65 5 22914
refl 22910
law 22916
subst 22913 64 59 22915 22917
+ 1 14476
= 22908 22919
spec 65 17 22914
refl 22907
law 22922
subst 22920 15800 70 22921 22923
subst 22909 22910 77 22918 22924
* 5 113
+ 14452 59
= 22926 22927
spec 73 17 13881
spec 22928 5 22929
subst 22906 22907 77 22925 22930
* 4675 1
* 1 4675
= 22932 22933
spec 66 18 2741
spec 22934 1 22935
subst 22903 22904 77 22931 22936
gen 22937
gen 22938
gen 22939
mp 81 22901 22940
intro 22941
* 17 22034
* 17 193
+ 69 22944
= 22943 22945
imp 72 22946
all 22947
* 5 16449
+ 59 22833
= 22949 22950
ind 72
* 17 16417
= 22953 1
= 69 1
+ 59 0
+ 69 0
= 22957 22879
refl 22956
law 22959
subst 22958 0 22833 22848 22960
= 1 22957
add0 59
law 22963
subst 22962 22956 59 22964 22960
subst 22955 22956 22950 22961 22965
= 22953 70
refl 22949
law 22968
subst 22967 16449 1 16453 22969
subst 22954 59 22950 22966 22970
mp 22951 22952 22971
* 112 22048
= 22973 1
* 17 9
* 112 418
= 22976 1
+ 68 17
* 112 18
+ 22979 112
= 22980 1
+ 71 17
+ 1523 148
+ 22983 112
= 22984 1
+ 70 17
+ 69 22986
+ 148 112
+ 1523 22988
+ 1523 1
= 22989 22990
* 112 6
= 1 22992
mulS 17 1
law 22994
refl 22944
law 22996
subst 22993 22944 22986 22995 22997
refl 22987
law 22999
subst 22991 22986 22944 22998 23000
+ 22983 1
+ 1523 22912
= 23002 23003
+ 14447 5
+ 23005 1
+ 14447 8
= 23006 23007
all 23008
spec 23 69 2741
spec 23009 70 23010
spec 23004 17 23011
subst 22985 22987 22945 23001 23012
= 22980 4681
refl 22978
law 23015
subst 23014 68 71 2741 23016
subst 22981 22982 22945 23013 23017
mulS 17 8
law 23019
subst 22977 22978 22945 23018 23020
= 22973 1444
addS 5 1
law 23023
refl 22943
law 23025
subst 23022 22034 9 23024 23026
subst 22974 22975 22945 23021 23027
intro 23028
gen 23029
mp 22948 22972 23030
gen 23031
gen 23032
mp 75 22942 23033
intro 23034
= 22821 18010
imp 65 23036
all 23037
= 22827 48
ind 65
= 22833 1
* 0 5
= 1 23042
spec 49 1 2741
refl 48
law 23045
subst 23043 48 0 23044 23046
subst 23041 0 48 23047 22838
mp 23039 23040 23048
= 22868 1
= 22865 1
+ 64 5
* 6 17
= 1 23053
spec 62 1 2741
spec 61 5 23055
refl 18010
law 23057
subst 23054 18010 23052 23056 23058
= 22865 42
refl 22863
law 23061
subst 23060 59 64 2741 23062
subst 23051 23052 18010 23059 23063
subst 23050 22863 18010 23064 22871
intro 23065
gen 23066
mp 23038 23049 23067
gen 23068
mp 67 23035 23069
intro 23070
* 6 193
+ 22821 193
= 23072 23073
imp 61 23074
all 23075
+ 22827 0
= 18151 23077
ind 61
= 18155 1
+ 22833 0
= 1 23081
add0 22827
law 23083
refl 23077
law 23085
subst 23082 23077 22827 23084 23086
subst 17983 22827 23077 23087 22841
subst 23080 0 23077 23088 18159
mp 23078 23079 23089
* 168 6
= 23091 1
+ 16675 168
= 23093 1
+ 60 6
+ 69 5
+ 23096 168
= 23097 1
+ 60 5
s 23099
+ 23096 17
s 23101
= 23102 1
+ 22863 1
s 23104
+ 22865 5
s 23106
= 23107 1
+ 22863 193
+ 22865 6
= 23110 22036
refl 23109
law 23112
subst 23111 22863 22821 22874 23113
= 1 23110
addS 22863 1
law 23116
subst 23115 23109 23105 23117 23113
subst 23108 23109 23073 23114 23118
= 23102 193
+ 23096 1
+ 22879 5
= 23121 23122
+ 1613 1
+ 22990 5
= 23124 23125
all 23126
spec 29 59 2741
spec 23127 1 23128
spec 23123 5 23129
refl 23100
law 23131
subst 23120 23099 23104 23130 23132
subst 23103 23105 23073 23119 23133
addS 60 5
law 23135
subst 23098 23100 23073 23134 23136
= 23093 22040
subst 23138 58 60 2741 18284
subst 23094 23095 23073 23137 23139
mulS 6 1
law 23141
subst 23092 18282 23073 23140 23142
intro 23143
gen 23144
mp 23076 23090 23145
gen 23146
mp 63 23071 23147
intro 23148
* 51 193
= 23150 193
imp 56 23151
all 23152
= 19342 0
ind 56
mp 23154 23155 19423
* 51 6
= 23157 1
+ 55 51
+ 342 51
= 23160 1
+ 55 0
s 23162
+ 342 0
s 23164
= 23165 1
s 55
= 343 193
refl 23167
law 23169
subst 23168 55 1 2741 23170
= 23165 193
add0 55
law 23173
refl 23163
law 23175
subst 23172 23162 55 23174 23176
subst 23166 23167 193 23171 23177
addS 55 0
law 23179
subst 23161 23163 193 23178 23180
mulS 51 1
law 23182
subst 23158 23159 193 23181 23183
intro 23184
gen 23185
mp 23153 23156 23186
mp 57 23149 23187
intro 23188
= 13827 1
+ 22827 1
+ 22833 5
= 23192 1
= 23192 13
refl 23191
law 23195
subst 23194 22827 0 22838 23196
subst 23193 2 1 22807 23197
mulS 1 0
law 23199
subst 23190 23191 1 23198 23200
gen 23201
mp 54 23189 23202
intro 23203
* 0 193
= 23205 0
imp 49 23206
all 23207
* 0 0
= 23209 0
ind 49
mul0 0
law 23212
mp 23210 23211 23213
* 0 6
= 23215 1
+ 48 0
+ 23042 0
= 23218 1
add0 48
law 23220
subst 23219 48 0 2741 23221
mulS 0 1
law 23223
subst 23216 23217 0 23222 23224
intro 23225
gen 23226
mp 23208 23214 23227
mp 50 23204 23228
intro 23229
= 113 25
imp 23231 3694
= 128 8
= 127 5
imp 23233 23234
all 23235
spec 40 17 2741
spec 23236 5 23237
spec 23232 1 23238
= 135 1
= 9407 1
spec 14 5 16445
subst 23241 13 8 23242 2741
subst 23240 42 8 23243 22130
mp 36 23239 23244
intro 23245
gen 23246
gen 23247
gen 23248
mp 47 23230 23249
intro 23250
+ 17 193
= 23252 22034
imp 23253 37
imp 38 23254
all 23255
= 16417 16449
imp 23257 104
ind 38
subst 20573 16449 1 16453 2741
subst 2597 16417 1 23260 22053
intro 23261
mp 23258 23259 23262
= 22091 9
inj 25 8
law 23265
+ 112 6
= 23267 1
subst 23268 22034 9 23024 2741
= 1 23267
addS 17 1
law 23271
refl 23252
law 23273
subst 23270 23252 22091 23272 23274
subst 22093 23252 9 23269 23275
mp 23264 23266 23276
mp 36 2741 23277
intro 23278
intro 23279
gen 23280
mp 23256 23263 23281
gen 23282
gen 23283
mp 41 23251 23284
intro 23285
+ 112 18
= 23287 1
+ 4675 5
= 23289 1
+ 10284 1
= 23291 14522
spec 10332 17 10333
spec 23292 1 23293
= 23289 13
spec 12255 5 12256
refl 19
law 23297
subst 23295 18 10342 23296 23298
subst 23290 10343 31 23294 23299
= 1 23289
+ 4675 1
= 23302 14521
spec 14546 5 14547
spec 23303 1 23304
subst 23301 19 20 23305 23298
subst 23288 19 31 23300 23306
gen 23307
gen 23308
gen 23309
mp 35 23286 23310
intro 23311
+ 17 13
+ 135 17
= 1 23314
spec 14546 1 14547
spec 10331 5 23316
refl 26
law 23318
subst 23315 26 23313 23317 23319
= 23287 113
refl 20
law 23322
subst 23321 8 13 10358 23323
subst 23288 23313 26 23320 23324
subst 23290 20 26 23325 23305
gen 23326
gen 23327
gen 23328
mp 30 23312 23329
intro 23330
+ 18 193
+ 17 22034
= 23332 23333
imp 21 23334
all 23335
+ 8 0
+ 5 16449
= 23337 23338
ind 21
+ 18 0
= 23341 1
= 18 25
= 1 16417
refl 16449
law 23345
subst 23344 16449 1 16453 23346
subst 23343 1 16449 23347 5153
add0 8
law 23349
subst 23342 8 23338 23348 23350
mp 23339 23340 23351
+ 4675 6
= 23353 1
s 19
s 23289
= 23356 1
s 20
s 23287
= 23359 1
+ 17 9
+ 112 418
= 23362 113
= 1 22048
subst 23364 22034 9 23024 22064
refl 23361
law 23366
subst 23363 9 22034 23365 23367
= 1 23362
addS 17 8
law 23370
subst 23369 23361 23358 23371 23367
subst 23360 23361 23333 23368 23372
= 23356 193
refl 23355
law 23375
subst 23374 19 20 2741 23376
subst 23357 23358 23333 23373 23377
addS 18 1
law 23379
subst 23354 23355 23333 23378 23380
intro 23381
gen 23382
mp 23336 23352 23383
gen 23384
gen 23385
mp 24 23331 23386
intro 23387
= 22034 16387
imp 14 23389
all 23390
= 16449 2
ind 14
+ 0 5
= 1 23394
refl 2
law 23396
subst 23395 2 1 22807 23397
subst 22786 1 2 23398 16453
mp 23392 23393 23399
= 418 1
s 13
= 1 16390
spec 11 1 2741
spec 10 5 23404
subst 23403 16387 23402 23405 16465
= 418 193
refl 9
law 23408
subst 23407 8 13 2741 23409
subst 23401 23402 16387 23406 23410
subst 22049 9 16387 23411 23024
intro 23412
gen 23413
mp 23391 23400 23414
gen 23415
mp 16 23388 23416
intro 23417
+ 6 193
s 22034
= 23419 23420
imp 10 23421
all 23422
+ 193 0
= 23424 16450
ind 10
+ 6 0
= 23427 1
subst 21985 1 16449 23347 22010
add0 193
law 23430
subst 23428 193 16450 23429 23431
mp 23425 23426 23432
+ 168 6
= 23434 1
s 7
s 16393
= 23437 1
s 9
s 418
= 23440 193
refl 23439
law 23442
subst 23441 9 22034 23365 23443
= 23437 193
refl 23436
law 23446
subst 23445 7 9 2741 23447
subst 23438 23439 23420 23444 23448
addS 6 1
law 23450
subst 23435 23436 23420 23449 23451
intro 23452
gen 23453
mp 23423 23433 23454
gen 23455
mp 12 23418 23456
intro 23457
+ 0 193
= 23459 193
imp 3 23460
all 23461
= 7412 0
ind 3
mp 23463 23464 7600
+ 0 6
= 23466 1
s 2
s 23394
= 23469 193
refl 23468
law 23471
subst 23470 2 1 2741 23472
addS 0 1
law 23474
subst 23467 23468 193 23473 23475
intro 23476
gen 23477
mp 23462 23465 23478
mp 4 23458 23479"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 7
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 9
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 5
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 3
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 3
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 2
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 7 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 5 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 3 result8
    (link Peanis.Theory.pa target part8.rest 3 result9
    (link Peanis.Theory.pa target part9.rest 2 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n4)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n3) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n2) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n10)) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n2) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (((n8 + n13) * (n8 + n13)) + n8)) * n1))) → False)) → False) → (((∀ n16 : Nat, ((n0 = ((n16 * (Nat.succ ((Nat.succ (((n8 + n13) * (n8 + n13)) + n8)) * n1))) + n15)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ (n14 + n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 + n15))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n2) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n3) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n3) * n12))) + n10)) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n3) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (((n13 + n8) * (n13 + n8)) + n13)) * n1))) → False)) → False) → (((∀ n16 : Nat, ((n0 = ((n16 * (Nat.succ ((Nat.succ (((n13 + n8) * (n13 + n8)) + n13)) * n1))) + n15)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ (n14 + n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 + n15))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n4 = n5))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n4)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n3)) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + 0)))) ∧ (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n2) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n10)))) ∧ (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n13) + n14) = n2)) → (∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) ∧ (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (((n8 + n13) * (n8 + n13)) + n8)) * n1)))) ∧ (∃ n16 : Nat, (n0 = ((n16 * (Nat.succ ((Nat.succ (((n8 + n13) * (n8 + n13)) + n8)) * n1))) + n15)))) ∧ ((∃ n16 : Nat, (((Nat.succ (n14 + n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 + n15))))))))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))))))))))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n2)) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + 0)))) ∧ (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n3) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n3) * n12))) + n10)))) ∧ (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n13) + n14) = n3)) → (∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) ∧ (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (((n13 + n8) * (n13 + n8)) + n13)) * n1)))) ∧ (∃ n16 : Nat, (n0 = ((n16 * (Nat.succ ((Nat.succ (((n13 + n8) * (n13 + n8)) + n13)) * n1))) + n15)))) ∧ ((∃ n16 : Nat, (((Nat.succ (n14 + n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 + n15))))))))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))))))))))))))) → (n4 = n5))))))))) :=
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
