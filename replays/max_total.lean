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


namespace Replay
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n3
v n0
+ 0 1
v n2
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n1
= 1 9
imp 8 10
+ 3 1
= 12 0
imp 13 5
all 14
imp 15 5
= 1 3
imp 16 17
imp 18 5
imp 11 19
imp 20 5
imp 21 5
all 22
imp 23 5
all 24
all 25"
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
v n3
+ 88 1
= 89 17
bot
imp 90 91
all 92
imp 93 91
= 25 5
imp 95 91
all 96
imp 97 91
= 89 5
imp 99 91
all 100
imp 101 91
imp 98 102
imp 94 103
all 104
all 105
all 106
= 7 5
imp 108 91
all 109
imp 110 91
imp 111 91
all 112
= 1 0
imp 114 91
s 1
= 5 116
imp 117 91
all 118
imp 119 91
imp 115 120
all 121
= 5 1
imp 123 91
s 17
+ 125 1
= 126 5
imp 127 91
all 128
imp 129 91
imp 124 130
imp 98 131
all 132
all 133
= 8 17
imp 135 91
all 136
imp 137 91
imp 138 123
imp 98 139
all 140
all 141
imp 98 91
= 1 5
imp 94 144
= 25 88
imp 146 91
all 147
imp 148 91
= 1 17
imp 149 150
imp 151 91
imp 145 152
imp 153 91
imp 154 91
all 155
imp 156 91
hyp
imp 98 123
= 5 5
imp 138 160
imp 161 91
imp 159 162
imp 163 91
spec 155 5 158
mp 98 158 158
intro 166
dne 167
intro 168
mp 159 158 169
refl 5
law 171
intro 172
mp 161 170 173
intro 174
mp 164 165 175
intro 176
mp 157 158 177
intro 178
= 1 1
imp 98 180
imp 138 144
imp 182 91
imp 181 183
imp 184 91
spec 155 1 158
refl 1
law 187
intro 188
mp 181 158 189
spec 141 1 158
spec 140 5 191
mp 138 192 158
mp 98 193 158
intro 194
mp 182 190 195
intro 196
mp 185 186 197
intro 198
mp 157 158 199
intro 200
mp 143 179 201
intro 202
dne 203
gen 204
gen 205
intro 206
= 126 17
imp 208 91
all 209
imp 210 91
spec 112 5 158
s 88
+ 213 1
= 214 17
imp 215 91
all 216
imp 217 91
= 214 5
imp 219 91
all 220
imp 221 91
imp 98 222
imp 218 223
v n4
s 225
+ 226 1
= 227 17
imp 228 91
all 229
imp 230 91
= 227 5
imp 232 91
all 233
imp 234 91
imp 98 235
imp 231 236
all 237
spec 106 6 158
spec 238 1 239
spec 224 5 240
= 17 1
imp 242 91
imp 243 222
imp 102 244
spec 133 5 158
spec 245 1 246
mp 98 247 158
mp 124 248 158
mp 130 241 249
mp 138 250 158
mp 211 212 251
intro 252
dne 253
intro 254
intro 255
gen 256
gen 257
mp 142 207 258
intro 259
spec 121 1 158
mp 115 261 158
= 227 88
imp 263 91
all 264
imp 265 91
spec 264 1 158
+ 226 5
= 268 1
+ 88 5
= 1 88
+ 225 17
= 1 272
refl 270
law 274
subst 273 270 17 158 275
refl 17
law 277
subst 271 17 270 276 278
+ 225 1
= 268 280
subst 150 5 116 158 172
+ 1 88
+ 51 283
+ 88 116
+ 225 6
= 1 286
= 286 1
+ 51 1
+ 88 289
+ 51 5
+ 225 291
= 292 1
+ 51 89
+ 225 5
+ 51 295
= 296 289
+ 1 225
= 280 298
spec 15 88 158
spec 299 1 300
refl 294
law 302
subst 297 89 283 301 303
+ 225 289
+ 51 280
= 305 306
v n5
+ 308 8
+ 308 1
+ 5 310
= 309 311
all 312
spec 34 88 158
spec 313 51 314
spec 307 1 315
subst 293 294 284 304 316
= 286 280
= 6 1
+ 1 51
spec 15 1 158
spec 14 51 321
+ 5 51
= 1 323
= 323 1
+ 1 0
s 326
+ 5 0
s 328
= 329 116
add0 1
law 331
refl 327
law 333
subst 330 326 1 332 334
addS 1 0
law 336
subst 325 327 116 335 337
refl 320
law 339
subst 324 320 116 338 340
subst 319 320 289 322 341
refl 285
law 343
subst 318 116 289 342 344
subst 288 290 284 317 345
subst 287 285 284 346 344
+ 51 88
+ 348 1
+ 51 225
+ 350 5
= 351 1
+ 350 1
= 353 306
+ 291 1
+ 51 8
= 355 356
all 357
spec 23 51 158
spec 358 88 359
spec 354 1 360
subst 352 294 284 304 361
= 268 13
= 226 1
+ 88 51
spec 299 51 300
+ 225 51
= 1 367
= 367 1
+ 88 0
s 370
+ 225 0
s 372
= 373 116
add0 88
law 375
refl 371
law 377
subst 374 370 88 376 378
addS 88 0
law 380
subst 369 371 213 379 381
refl 365
law 383
subst 368 365 213 382 384
subst 364 365 348 366 385
refl 214
law 387
subst 363 213 348 386 388
subst 269 349 284 362 389
subst 269 284 285 347 390
subst 281 116 5 282 391
subst 269 270 17 279 392
mp 215 267 393
intro 394
mp 266 158 395
intro 396
gen 397
mp 119 262 398
intro 399
dne 400
mp 218 158 401
intro 402
= 88 1
= 88 89
subst 144 1 0 158 188
= 1 370
+ 17 0
add0 17
law 409
refl 408
law 411
subst 407 408 17 410 412
subst 405 0 1 406 413
subst 404 25 5 158 414
mp 37 158 415
intro 416
dne 417
mp 218 158 418
intro 419
mp 115 403 420
intro 421
dne 422
mp 218 158 423
intro 424
gen 425
mp 97 158 426
intro 427
dne 428
intro 429
intro 430
gen 431
gen 432
mp 134 260 433
intro 434
= 116 0
imp 436 91
= 6 116
imp 438 91
all 439
imp 440 91
imp 437 441
imp 121 442
all 443
= 0 0
imp 445 91
= 0 116
imp 447 91
all 448
imp 449 91
imp 446 450
ind 121
refl 0
law 453
mp 445 158 454
intro 455
dne 456
intro 457
mp 451 452 458
= 116 116
spec 439 1 158
refl 116
law 462
mp 460 461 463
intro 464
intro 465
intro 466
gen 467
mp 444 459 468
mp 122 435 469
intro 470
nz 1
law 472
+ 5 116
= 474 328
+ 1 6
= 476 326
= 6 0
imp 477 478
+ 1 125
= 480 13
= 125 5
imp 481 482
all 483
spec 46 116 158
spec 484 0 485
spec 479 5 486
+ 17 6
= 488 1
+ 125 5
= 490 1
= 1 408
add0 5
law 493
refl 328
law 495
subst 492 328 5 494 496
subst 491 5 328 497 158
+ 51 13
= 1 490
+ 51 17
+ 501 5
= 502 1
+ 51 18
= 504 289
= 25 42
spec 15 5 158
spec 506 1 507
refl 356
law 509
subst 505 8 13 508 510
+ 501 1
+ 51 25
= 512 513
spec 358 5 359
spec 514 1 515
subst 503 356 499 511 516
= 490 13
= 125 1
spec 506 51 507
+ 17 51
= 1 521
= 521 1
s 408
= 524 116
refl 329
law 526
subst 525 328 5 494 527
addS 5 0
law 529
subst 523 329 6 528 530
refl 323
law 532
subst 522 323 6 531 533
subst 519 323 291 520 534
refl 7
law 536
subst 518 6 291 535 537
subst 491 355 499 517 538
subst 500 7 499 539 537
+ 5 289
+ 17 291
= 542 1
+ 17 289
= 544 513
+ 88 8
+ 5 89
= 546 547
all 548
spec 34 5 158
spec 549 51 550
spec 545 1 551
subst 543 356 499 511 552
= 488 25
refl 474
law 555
subst 554 116 289 342 556
subst 489 541 499 553 557
subst 489 499 7 540 558
subst 489 7 328 498 559
mp 475 487 560
mp 436 473 561
mp 91 158 562
intro 563
gen 564
mp 110 158 565
intro 566
dne 567
intro 568
gen 569
mp 113 471 570
intro 571
= 280 17
imp 573 91
all 574
imp 575 91
= 310 88
imp 577 91
all 578
imp 579 91
+ 225 8
= 581 17
spec 578 8 158
+ 308 18
= 584 1
= 1 295
refl 89
law 587
subst 586 89 17 158 588
subst 271 17 89 589 278
= 584 13
= 1 225
+ 308 17
= 1 593
refl 295
law 595
subst 594 295 88 158 596
refl 88
law 598
subst 592 88 295 597 599
+ 5 225
+ 1 601
+ 295 1
+ 593 5
= 1 604
= 604 1
+ 601 1
+ 17 308
+ 608 5
= 609 1
+ 5 298
spec 549 1 550
spec 32 225 612
+ 5 280
+ 308 5
+ 17 615
= 616 25
+ 1 308
= 310 618
spec 15 225 158
spec 619 1 620
refl 614
law 622
subst 617 280 298 621 623
+ 608 1
+ 17 310
= 625 626
+ 270 1
= 628 546
all 629
spec 23 5 158
spec 630 225 631
spec 627 1 632
subst 610 614 611 624 633
subst 610 611 602 613 634
= 604 13
spec 619 5 620
refl 603
law 638
subst 636 295 601 637 639
subst 606 607 602 635 640
subst 605 603 602 641 639
+ 225 13
+ 5 17
+ 308 644
= 645 1
+ 1 295
+ 5 593
= 648 8
refl 647
law 650
subst 649 295 601 637 651
v n6
+ 653 8
+ 653 1
+ 5 655
= 654 656
all 657
spec 34 225 158
spec 658 1 659
spec 312 5 660
subst 646 647 602 652 661
= 584 310
refl 581
law 664
subst 663 8 13 508 665
subst 585 643 602 662 666
subst 585 602 603 642 667
subst 591 295 88 600 668
subst 585 89 17 590 669
mp 582 583 670
intro 671
mp 580 158 672
intro 673
gen 674
mp 93 158 675
intro 676
dne 677
mp 576 158 678
intro 679
gen 680
mp 93 158 681
intro 682
dne 683
intro 684
intro 685
gen 686
gen 687
gen 688
mp 107 572 689
intro 690
* 69 116
* 5 116
* 17 693
= 692 694
imp 84 695
all 696
* 59 0
* 1 0
* 5 699
= 698 700
ind 84
* 69 0
= 703 1
= 0 1
* 5 0
* 17 0
= 707 70
= 1 706
mul0 1
law 710
refl 699
law 712
subst 709 699 0 711 713
refl 706
law 715
subst 708 0 699 714 716
= 1 707
mul0 5
law 719
subst 718 706 0 720 716
subst 705 706 700 717 721
mul0 59
law 723
subst 704 0 700 722 724
mp 701 702 725
* 88 17
* 727 6
= 728 1
+ 82 69
* 727 5
+ 731 727
= 732 1
+ 83 69
* 88 69
+ 735 727
= 736 1
+ 59 5
* 17 738
+ 69 17
* 88 740
* 88 1
= 741 742
* 17 6
= 1 744
mulS 5 1
law 746
refl 693
law 748
subst 745 693 738 747 749
refl 739
law 751
subst 743 738 693 750 752
= 1 741
+ 69 1
* 88 755
+ 735 742
= 756 757
* 225 8
* 225 5
* 225 1
+ 760 761
= 759 762
all 763
spec 74 17 158
spec 764 59 765
spec 758 5 766
subst 754 739 734 767 752
subst 737 739 694 753 768
+ 1 727
= 732 770
refl 730
law 772
subst 771 82 83 158 773
subst 733 734 694 769 774
mulS 69 1
law 776
subst 729 730 694 775 777
intro 778
gen 779
mp 697 726 780
gen 781
gen 782
mp 87 691 783
intro 784
+ 88 17
* 786 5
= 787 1
* 1 18
* 5 786
= 790 1
* 1 17
+ 792 64
* 5 88
* 5 17
+ 794 795
= 796 1
+ 70 64
* 88 5
+ 799 795
+ 799 1
= 800 801
spec 66 1 158
spec 65 5 803
refl 798
law 805
subst 802 64 59 804 806
+ 1 795
= 796 808
spec 65 17 803
refl 793
law 811
subst 809 792 70 810 812
subst 797 798 77 807 813
* 5 89
+ 794 59
= 815 816
spec 74 1 158
spec 73 17 818
spec 817 5 819
subst 791 793 77 814 820
* 786 1
* 1 786
= 822 823
spec 66 18 158
spec 824 1 825
subst 788 789 77 821 826
gen 827
gen 828
gen 829
mp 81 785 830
intro 831
* 17 474
* 17 116
+ 69 834
= 833 835
imp 72 836
all 837
* 5 326
+ 59 706
= 839 840
ind 72
* 17 328
= 843 1
= 69 1
+ 59 0
+ 69 0
= 847 755
refl 846
law 849
subst 848 0 706 721 850
= 1 847
add0 59
law 853
subst 852 846 59 854 850
subst 845 846 840 851 855
= 843 70
refl 839
law 858
subst 857 326 1 332 859
subst 844 59 840 856 860
mp 841 842 861
* 88 488
= 863 1
* 17 9
s 18
* 88 866
= 867 1
+ 68 17
* 88 18
+ 870 88
= 871 1
+ 71 17
+ 727 799
+ 874 88
= 875 1
+ 70 17
+ 69 877
+ 799 88
+ 727 879
+ 727 1
= 880 881
* 88 6
= 1 883
mulS 17 1
law 885
refl 834
law 887
subst 884 834 877 886 888
refl 878
law 890
subst 882 877 834 889 891
+ 874 1
+ 727 801
= 893 894
* 225 88
+ 896 5
+ 897 1
+ 896 8
= 898 899
all 900
spec 23 69 158
spec 901 70 902
spec 895 17 903
subst 876 878 835 892 904
= 871 283
refl 869
law 907
subst 906 68 71 158 908
subst 872 873 835 905 909
mulS 17 8
law 911
subst 868 869 835 910 912
= 863 742
addS 5 1
law 915
refl 833
law 917
subst 914 474 9 916 918
subst 864 865 835 913 919
intro 920
gen 921
mp 838 862 922
gen 923
gen 924
mp 75 832 925
intro 926
* 116 5
= 693 928
imp 65 929
all 930
= 699 48
ind 65
= 706 1
* 0 5
= 1 935
spec 49 1 158
refl 48
law 938
subst 936 48 0 937 939
subst 934 0 48 940 711
mp 932 933 941
= 744 1
= 740 1
+ 64 5
* 6 17
= 1 946
spec 62 1 158
spec 61 5 948
refl 928
law 950
subst 947 928 945 949 951
= 740 42
refl 738
law 954
subst 953 59 64 158 955
subst 944 945 928 952 956
subst 943 738 928 957 747
intro 958
gen 959
mp 931 942 960
gen 961
mp 67 927 962
intro 963
* 6 116
+ 693 116
= 965 966
imp 61 967
all 968
* 116 0
+ 699 0
= 970 971
ind 61
* 6 0
= 974 1
+ 706 0
= 1 976
add0 699
law 978
refl 971
law 980
subst 977 971 699 979 981
subst 705 699 971 982 714
mul0 116
law 984
subst 975 0 971 983 985
mp 972 973 986
* 125 6
= 988 1
+ 58 6
* 125 5
+ 991 125
= 992 1
+ 60 6
+ 69 5
+ 995 125
= 996 1
+ 60 5
s 998
+ 995 17
s 1000
= 1001 1
+ 738 1
s 1003
+ 740 5
s 1005
= 1006 1
+ 738 116
+ 740 6
= 1009 476
refl 1008
law 1011
subst 1010 738 693 750 1012
= 1 1009
addS 738 1
law 1015
subst 1014 1008 1004 1016 1012
subst 1007 1008 966 1013 1017
= 1001 116
+ 995 1
+ 755 5
= 1020 1021
+ 727 5
+ 1023 1
+ 881 5
= 1024 1025
all 1026
spec 29 59 158
spec 1027 1 1028
spec 1022 5 1029
refl 999
law 1031
subst 1019 998 1003 1030 1032
subst 1002 1004 966 1018 1033
addS 60 5
law 1035
subst 997 999 966 1034 1036
= 992 480
refl 990
law 1039
subst 1038 58 60 158 1040
subst 993 994 966 1037 1041
mulS 6 1
law 1043
subst 989 990 966 1042 1044
intro 1045
gen 1046
mp 969 987 1047
gen 1048
mp 63 964 1049
intro 1050
* 51 116
= 1052 116
imp 56 1053
all 1054
* 51 0
= 1056 0
ind 56
mul0 51
law 1059
mp 1057 1058 1060
* 51 6
= 1062 1
+ 55 51
* 51 5
+ 1065 51
= 1066 1
+ 55 0
s 1068
+ 1065 0
s 1070
= 1071 1
s 55
s 1065
= 1074 116
refl 1073
law 1076
subst 1075 55 1 158 1077
= 1071 116
add0 55
law 1080
refl 1069
law 1082
subst 1079 1068 55 1081 1083
subst 1072 1073 116 1078 1084
addS 55 0
law 1086
subst 1067 1069 116 1085 1087
mulS 51 1
law 1089
subst 1063 1064 116 1088 1090
intro 1091
gen 1092
mp 1055 1061 1093
mp 57 1051 1094
intro 1095
* 5 51
= 1097 1
+ 699 1
+ 706 5
= 1100 1
spec 3 1 158
= 1100 13
refl 1099
law 1104
subst 1103 699 0 711 1105
subst 1101 2 1 1102 1106
mulS 1 0
law 1108
subst 1098 1099 1 1107 1109
gen 1110
mp 54 1096 1111
intro 1112
* 0 116
= 1114 0
imp 49 1115
all 1116
* 0 0
= 1118 0
ind 49
mul0 0
law 1121
mp 1119 1120 1122
* 0 6
= 1124 1
+ 48 0
+ 935 0
= 1127 1
add0 48
law 1129
subst 1128 48 0 158 1130
mulS 0 1
law 1132
subst 1125 1126 0 1131 1133
intro 1134
gen 1135
mp 1117 1123 1136
mp 50 1113 1137
intro 1138
= 89 25
= 88 17
imp 1140 1141
= 280 8
= 225 5
imp 1143 1144
all 1145
spec 40 17 158
spec 1146 5 1147
spec 1142 1 1148
= 270 1
+ 5 88
= 1151 1
spec 14 5 321
subst 1152 13 8 1153 158
= 89 283
spec 15 17 158
spec 1155 1 1156
subst 1150 42 8 1154 1157
mp 36 1149 1158
intro 1159
gen 1160
gen 1161
gen 1162
mp 47 1139 1163
intro 1164
+ 17 116
= 1166 474
imp 1167 37
imp 38 1168
all 1169
= 328 326
imp 1171 123
ind 38
= 408 1
subst 1174 326 1 332 158
subst 242 328 1 1175 497
intro 1176
mp 1172 1173 1177
s 25
= 1179 9
inj 25 8
law 1181
s 270
= 1183 1
+ 88 6
= 1185 1
subst 1186 474 9 916 158
= 1 1185
addS 17 1
law 1189
refl 1166
law 1191
subst 1188 1166 1179 1190 1192
subst 1184 1166 9 1187 1193
mp 1180 1182 1194
mp 36 158 1195
intro 1196
intro 1197
gen 1198
mp 1170 1178 1199
gen 1200
gen 1201
mp 41 1165 1202
intro 1203
+ 88 18
= 1205 1
+ 786 5
= 1207 1
+ 644 1
+ 17 88
+ 1210 1
+ 17 89
= 1211 1212
spec 630 17 631
spec 1213 1 1214
= 1207 13
spec 1155 5 1156
refl 19
law 1218
subst 1216 18 644 1217 1219
subst 1208 1209 31 1215 1220
= 1 1207
+ 786 1
+ 88 25
= 1223 1224
= 603 581
all 1226
spec 23 17 158
spec 1227 5 1228
spec 1225 1 1229
subst 1222 19 20 1230 1219
subst 1206 19 31 1221 1231
gen 1232
gen 1233
gen 1234
mp 35 1204 1235
intro 1236
+ 17 13
+ 270 17
= 1 1239
spec 1227 1 1228
spec 629 5 1241
refl 26
law 1243
subst 1240 26 1238 1242 1244
= 1205 89
refl 20
law 1247
subst 1246 8 13 508 1248
subst 1206 1238 26 1245 1249
subst 1208 20 26 1250 1230
gen 1251
gen 1252
gen 1253
mp 30 1237 1254
intro 1255
+ 18 116
+ 17 474
= 1257 1258
imp 21 1259
all 1260
+ 8 0
+ 5 326
= 1262 1263
ind 21
+ 18 0
= 1266 1
= 18 25
= 1 328
refl 326
law 1270
subst 1269 326 1 332 1271
refl 8
law 1273
subst 1268 1 326 1272 1274
add0 8
law 1276
subst 1267 8 1263 1275 1277
mp 1264 1265 1278
+ 786 6
= 1280 1
s 19
s 1207
= 1283 1
s 20
s 1205
= 1286 1
+ 17 9
+ 88 866
= 1289 89
= 1 488
subst 1291 474 9 916 556
refl 1288
law 1293
subst 1290 9 474 1292 1294
= 1 1289
addS 17 8
law 1297
subst 1296 1288 1285 1298 1294
subst 1287 1288 1258 1295 1299
= 1283 116
refl 1282
law 1302
subst 1301 19 20 158 1303
subst 1284 1285 1258 1300 1304
addS 18 1
law 1306
subst 1281 1282 1258 1305 1307
intro 1308
gen 1309
mp 1261 1279 1310
gen 1311
gen 1312
mp 24 1256 1313
intro 1314
+ 116 5
= 474 1316
imp 14 1317
all 1318
= 326 2
ind 14
= 328 1
+ 0 5
= 1 1323
refl 2
law 1325
subst 1324 2 1 1102 1326
subst 1322 1 2 1327 332
mp 1320 1321 1328
= 866 1
s 13
+ 6 17
= 1 1332
spec 11 1 158
spec 10 5 1334
refl 1316
law 1336
subst 1333 1316 1331 1335 1337
= 866 116
refl 9
law 1340
subst 1339 8 13 158 1341
subst 1330 1331 1316 1338 1342
subst 489 9 1316 1343 916
intro 1344
gen 1345
mp 1319 1329 1346
gen 1347
mp 16 1315 1348
intro 1349
+ 6 116
s 474
= 1351 1352
imp 10 1353
all 1354
+ 116 0
= 1356 327
ind 10
+ 6 0
= 1359 1
subst 438 1 326 1272 463
add0 116
law 1362
subst 1360 116 327 1361 1363
mp 1357 1358 1364
+ 125 6
= 1366 1
s 7
s 490
= 1369 1
s 9
s 866
= 1372 116
refl 1371
law 1374
subst 1373 9 474 1292 1375
= 1369 116
refl 1368
law 1378
subst 1377 7 9 158 1379
subst 1370 1371 1352 1376 1380
addS 6 1
law 1382
subst 1367 1368 1352 1381 1383
intro 1384
gen 1385
mp 1355 1365 1386
gen 1387
mp 12 1350 1388
intro 1389
+ 0 116
= 1391 116
imp 3 1392
all 1393
+ 0 0
= 1395 0
ind 3
add0 0
law 1398
mp 1396 1397 1399
+ 0 6
= 1401 1
s 2
s 1323
= 1404 116
refl 1403
law 1406
subst 1405 2 1 158 1407
addS 0 1
law 1409
subst 1402 1403 116 1408 1410
intro 1411
gen 1412
mp 1394 1400 1413
mp 4 1390 1414"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = n1)) → ((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (n2 = n0)) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = n1)) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) → (n2 = n0)))))) :=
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
