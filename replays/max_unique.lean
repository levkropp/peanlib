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
  peanis_table% "v n4
v n0
+ 0 1
v n3
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n1
v n2
= 9 10
imp 8 11
+ 3 1
= 13 0
imp 14 5
all 15
imp 16 5
= 9 3
imp 17 18
imp 19 5
imp 12 20
imp 21 5
= 1 10
imp 8 23
= 1 3
imp 17 25
imp 26 5
imp 24 27
imp 28 5
= 9 1
imp 29 30
imp 22 31
all 32
all 33
all 34
all 35"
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
* 0 1
= 36 0
all 37
s 0
* 1 39
= 40 1
all 41
* 39 1
= 43 1
all 44
* 6 1
* 5 1
+ 47 1
= 46 48
all 49
all 50
* 1 5
= 47 52
all 53
all 54
* 17 8
* 17 5
* 17 1
+ 57 58
= 56 59
all 60
all 61
all 62
* 18 1
+ 58 47
= 64 65
all 66
all 67
all 68
* 57 1
* 17 47
= 70 71
all 72
all 73
all 74
= 2 5
bot
imp 76 77
all 78
imp 79 77
all 80
= 25 5
imp 82 77
all 83
imp 84 77
s 17
+ 86 1
= 87 6
imp 88 77
all 89
imp 90 77
imp 85 91
all 92
all 93
= 1 0
imp 95 77
s 1
= 5 97
imp 98 77
all 99
imp 100 77
imp 96 101
all 102
imp 85 77
= 8 17
imp 105 77
all 106
imp 107 77
imp 104 108
all 109
all 110
v n4
+ 112 1
v n3
= 113 114
imp 115 77
all 116
imp 117 77
imp 118 77
= 5 1
hyp
= 17 1
= 1 5
+ 114 1
= 124 112
imp 125 77
all 126
imp 127 77
= 1 17
imp 118 129
= 1 114
imp 128 131
imp 132 77
imp 130 133
mp 132 121 121
intro 135
intro 136
mp 134 121 137
intro 138
dne 139
v n5
+ 141 1
= 142 5
imp 143 77
all 144
imp 145 77
imp 146 77
= 8 141
imp 148 77
all 149
imp 150 77
imp 147 151
spec 110 114 121
spec 152 17 153
mp 119 154 121
mp 128 140 155
refl 1
law 157
subst 123 1 114 156 158
= 5 17
imp 118 160
= 5 114
imp 128 162
imp 163 77
imp 161 164
mp 163 121 121
intro 166
intro 167
mp 165 121 168
intro 169
dne 170
mp 128 171 155
subst 122 114 1 159 172
mp 120 121 173
intro 174
mp 130 121 121
intro 176
intro 177
mp 134 121 178
intro 179
dne 180
mp 118 181 121
subst 123 1 17 182 158
mp 161 121 121
intro 184
intro 185
mp 165 121 186
intro 187
dne 188
mp 118 189 121
subst 122 17 1 183 190
mp 120 121 191
intro 192
mp 119 175 193
intro 194
dne 195
intro 196
intro 197
gen 198
gen 199
gen 200
gen 201
intro 202
= 87 5
imp 204 77
all 205
imp 206 77
imp 207 77
= 8 86
imp 209 77
all 210
imp 211 77
imp 208 212
all 213
imp 110 214
all 215
imp 80 77
= 8 0
imp 218 77
all 219
imp 220 77
imp 217 221
all 222
ind 110
spec 80 1 121
mp 80 121 225
intro 226
dne 227
intro 228
gen 229
mp 223 224 230
spec 102 1 121
mp 96 232 121
s 114
= 25 234
imp 235 77
all 236
imp 237 77
s 112
= 8 239
imp 240 77
all 241
imp 242 77
refl 5
law 244
subst 129 5 97 121 245
= 8 114
imp 247 77
all 248
imp 249 77
spec 93 1 121
spec 92 17 251
= 124 5
imp 253 77
all 254
imp 255 77
imp 256 77
= 113 5
imp 258 77
all 259
imp 260 77
imp 261 77
= 8 112
imp 263 77
all 264
imp 265 77
imp 262 266
spec 267 1 121
+ 234 1
= 269 17
imp 270 77
all 271
imp 272 77
+ 239 1
= 274 5
imp 275 77
all 276
imp 277 77
= 274 6
imp 279 77
all 280
imp 281 77
imp 261 282
spec 93 17 121
spec 283 1 284
mp 256 285 121
subst 278 97 5 246 286
mp 273 121 287
intro 288
mp 257 268 289
mp 250 252 290
subst 243 97 5 246 291
mp 238 121 292
intro 293
gen 294
mp 100 233 295
intro 296
dne 297
mp 212 121 298
intro 299
= 8 234
imp 301 77
all 302
imp 303 77
subst 123 1 0 121 158
spec 80 6 121
subst 304 0 1 305 306
mp 212 121 307
intro 308
mp 96 300 309
intro 310
dne 311
intro 312
gen 313
intro 314
gen 315
mp 216 231 316
mp 111 203 317
intro 318
= 97 0
imp 320 77
= 6 97
imp 322 77
all 323
imp 324 77
imp 321 325
imp 102 326
all 327
= 0 0
imp 329 77
= 0 97
imp 331 77
all 332
imp 333 77
imp 330 334
ind 102
refl 0
law 337
mp 329 121 338
intro 339
dne 340
intro 341
mp 335 336 342
= 97 97
spec 323 1 121
refl 97
law 346
mp 344 345 347
intro 348
intro 349
intro 350
gen 351
mp 328 343 352
mp 103 319 353
intro 354
= 269 86
imp 356 77
all 357
imp 358 77
spec 357 1 121
+ 234 5
= 361 97
+ 114 5
= 1 363
refl 25
law 365
subst 364 25 5 121 366
subst 129 5 25 367 245
= 361 1
+ 1 17
+ 39 370
s 25
s 363
= 1 373
= 373 1
+ 370 39
+ 5 114
+ 377 39
= 378 1
+ 39 17
+ 1 380
+ 39 1
+ 5 382
+ 39 8
= 383 384
spec 34 1 121
spec 33 39 386
spec 385 17 387
+ 17 39
+ 1 389
+ 114 39
+ 5 391
= 392 8
+ 1 114
= 124 394
spec 15 17 121
spec 395 39 396
refl 390
law 398
subst 393 389 380 397 399
+ 377 1
+ 5 124
= 401 402
spec 23 1 121
spec 22 17 404
spec 403 39 405
subst 379 390 381 400 406
subst 379 381 371 388 407
s 370
= 1 378
+ 370 0
s 411
+ 377 0
s 413
= 414 97
add0 370
law 416
refl 412
law 418
subst 415 411 370 417 419
addS 370 0
law 421
subst 379 412 409 420 422
refl 376
law 424
subst 410 376 409 423 425
= 373 97
spec 395 1 396
refl 372
law 429
subst 427 25 370 428 430
subst 375 409 376 426 431
subst 375 376 371 408 432
subst 374 372 371 433 430
+ 380 1
+ 39 114
+ 436 5
= 437 1
+ 39 25
+ 39 363
= 440 382
refl 439
law 442
subst 441 25 370 428 443
+ 436 1
+ 39 124
= 445 446
+ 39 5
+ 448 1
= 449 384
all 450
spec 23 39 121
spec 451 17 452
spec 447 1 453
subst 438 439 371 444 454
= 361 13
= 234 1
= 1 391
= 391 1
+ 17 0
s 460
+ 114 0
s 462
= 463 97
add0 17
law 465
refl 461
law 467
subst 464 460 17 466 468
addS 17 0
law 470
subst 459 461 86 469 471
refl 389
law 473
subst 458 389 86 472 474
subst 457 389 380 397 475
refl 87
law 477
subst 456 86 380 476 478
subst 369 435 371 455 479
subst 369 371 372 434 480
subst 362 25 5 368 481
mp 88 360 482
intro 483
mp 359 121 484
intro 485
gen 486
mp 84 121 487
intro 488
dne 489
intro 490
gen 491
gen 492
mp 94 355 493
intro 494
spec 78 1 121
spec 3 1 121
mp 3 496 497
intro 498
gen 499
mp 81 495 500
intro 501
* 57 97
* 5 97
* 17 504
= 503 505
imp 72 506
all 507
* 47 0
* 1 0
* 5 510
= 509 511
ind 72
* 57 0
= 514 1
= 0 1
* 5 0
* 17 0
= 518 58
= 1 517
mul0 1
law 521
refl 510
law 523
subst 520 510 0 522 524
refl 517
law 526
subst 519 0 510 525 527
= 1 518
mul0 5
law 530
subst 529 517 0 531 527
subst 516 517 511 528 532
mul0 47
law 534
subst 515 0 511 533 535
mp 512 513 536
* 114 17
* 538 6
= 539 1
+ 70 57
* 538 5
+ 542 538
= 543 1
+ 71 57
* 114 57
+ 546 538
= 547 1
+ 47 5
* 17 549
+ 57 17
* 114 551
* 114 1
= 552 553
* 17 6
= 1 555
mulS 5 1
law 557
refl 504
law 559
subst 556 504 549 558 560
refl 550
law 562
subst 554 549 504 561 563
= 1 552
+ 57 1
* 114 566
+ 546 553
= 567 568
* 112 8
* 112 5
* 112 1
+ 571 572
= 570 573
all 574
spec 62 17 121
spec 575 47 576
spec 569 5 577
subst 565 550 545 578 563
subst 548 550 505 564 579
+ 1 538
= 543 581
refl 541
law 583
subst 582 70 71 121 584
subst 544 545 505 580 585
mulS 57 1
law 587
subst 540 541 505 586 588
intro 589
gen 590
mp 508 537 591
gen 592
gen 593
mp 75 502 594
intro 595
+ 114 17
* 597 5
= 598 1
* 1 18
* 5 597
= 601 1
* 1 17
+ 603 52
* 5 114
* 5 17
+ 605 606
= 607 1
+ 58 52
* 114 5
+ 610 606
+ 610 1
= 611 612
spec 54 1 121
spec 53 5 614
refl 609
law 616
subst 613 52 47 615 617
+ 1 606
= 607 619
spec 53 17 614
refl 604
law 622
subst 620 603 58 621 623
subst 608 609 65 618 624
* 5 124
+ 605 47
= 626 627
spec 62 1 121
spec 61 17 629
spec 628 5 630
subst 602 604 65 625 631
* 597 1
* 1 597
= 633 634
spec 54 18 121
spec 635 1 636
subst 599 600 65 632 637
gen 638
gen 639
gen 640
mp 69 596 641
intro 642
+ 5 97
* 17 644
* 17 97
+ 57 646
= 645 647
imp 60 648
all 649
+ 1 0
* 5 651
+ 47 517
= 652 653
ind 60
+ 5 0
* 17 656
= 657 1
= 57 1
+ 47 0
+ 57 0
= 661 566
refl 660
law 663
subst 662 0 517 532 664
= 1 661
add0 47
law 667
subst 666 660 47 668 664
subst 659 660 653 665 669
= 657 58
add0 1
law 672
refl 652
law 674
subst 671 651 1 673 675
subst 658 47 653 670 676
mp 654 655 677
+ 17 6
* 114 679
= 680 1
* 17 9
s 18
* 114 683
= 684 1
+ 56 17
* 114 18
+ 687 114
= 688 1
+ 59 17
+ 538 610
+ 691 114
= 692 1
+ 58 17
+ 57 694
+ 610 114
+ 538 696
+ 538 1
= 697 698
* 114 6
= 1 700
mulS 17 1
law 702
refl 646
law 704
subst 701 646 694 703 705
refl 695
law 707
subst 699 694 646 706 708
+ 691 1
+ 538 612
= 710 711
* 112 114
+ 713 5
+ 714 1
+ 713 8
= 715 716
all 717
spec 23 57 121
spec 718 58 719
spec 712 17 720
subst 693 695 647 709 721
= 688 394
refl 686
law 724
subst 723 56 59 121 725
subst 689 690 647 722 726
mulS 17 8
law 728
subst 685 686 647 727 729
= 680 553
addS 5 1
law 732
refl 645
law 734
subst 731 644 9 733 735
subst 681 682 647 730 736
intro 737
gen 738
mp 650 678 739
gen 740
gen 741
mp 63 643 742
intro 743
* 97 5
= 504 745
imp 53 746
all 747
= 510 36
ind 53
= 517 1
* 0 5
= 1 752
spec 37 1 121
refl 36
law 755
subst 753 36 0 754 756
subst 751 0 36 757 522
mp 749 750 758
= 555 1
= 551 1
+ 52 5
* 6 17
= 1 763
spec 50 1 121
spec 49 5 765
refl 745
law 767
subst 764 745 762 766 768
= 551 370
refl 549
law 771
subst 770 47 52 121 772
subst 761 762 745 769 773
subst 760 549 745 774 558
intro 775
gen 776
mp 748 759 777
gen 778
mp 55 744 779
intro 780
* 6 97
+ 504 97
= 782 783
imp 49 784
all 785
* 97 0
+ 510 0
= 787 788
ind 49
* 6 0
= 791 1
+ 517 0
= 1 793
add0 510
law 795
refl 788
law 797
subst 794 788 510 796 798
subst 516 510 788 799 525
mul0 97
law 801
subst 792 0 788 800 802
mp 789 790 803
* 86 6
= 805 1
+ 46 6
* 86 5
+ 808 86
= 809 1
+ 48 6
+ 57 5
+ 812 86
= 813 1
+ 48 5
s 815
+ 812 17
s 817
= 818 1
+ 549 1
s 820
+ 551 5
s 822
= 823 1
+ 549 97
+ 551 6
+ 1 6
= 826 827
refl 825
law 829
subst 828 549 504 561 830
= 1 826
addS 549 1
law 833
subst 832 825 821 834 830
subst 824 825 783 831 835
= 818 97
+ 812 1
+ 566 5
= 838 839
+ 538 5
+ 841 1
+ 698 5
= 842 843
all 844
spec 29 47 121
spec 845 1 846
spec 840 5 847
refl 816
law 849
subst 837 815 820 848 850
subst 819 821 783 836 851
addS 48 5
law 853
subst 814 816 783 852 854
+ 1 86
= 809 856
refl 807
law 858
subst 857 46 48 121 859
subst 810 811 783 855 860
mulS 6 1
law 862
subst 806 807 783 861 863
intro 864
gen 865
mp 786 804 866
gen 867
mp 51 781 868
intro 869
* 39 97
= 871 97
imp 44 872
all 873
* 39 0
= 875 0
ind 44
mul0 39
law 878
mp 876 877 879
* 39 6
= 881 1
+ 43 39
* 39 5
+ 884 39
= 885 1
+ 43 0
s 887
+ 884 0
s 889
= 890 1
s 43
s 884
= 893 97
refl 892
law 895
subst 894 43 1 121 896
= 890 97
add0 43
law 899
refl 888
law 901
subst 898 887 43 900 902
subst 891 892 97 897 903
addS 43 0
law 905
subst 886 888 97 904 906
mulS 39 1
law 908
subst 882 883 97 907 909
intro 910
gen 911
mp 874 880 912
mp 45 870 913
intro 914
* 5 39
= 916 1
+ 510 1
+ 517 5
= 919 1
= 919 13
refl 918
law 922
subst 921 510 0 522 923
subst 920 2 1 497 924
mulS 1 0
law 926
subst 917 918 1 925 927
gen 928
mp 42 915 929
intro 930
* 0 97
= 932 0
imp 37 933
all 934
* 0 0
= 936 0
ind 37
mul0 0
law 939
mp 937 938 940
* 0 6
= 942 1
+ 36 0
+ 752 0
= 945 1
add0 36
law 947
subst 946 36 0 121 948
mulS 0 1
law 950
subst 943 944 0 949 951
intro 952
gen 953
mp 935 941 954
mp 38 931 955
intro 956
+ 114 18
= 958 1
+ 597 5
= 960 1
+ 5 17
+ 962 1
+ 17 114
+ 964 1
+ 17 124
= 965 966
+ 363 1
+ 114 8
= 968 969
all 970
spec 23 5 121
spec 971 17 972
spec 967 1 973
= 960 13
spec 395 5 396
refl 19
law 977
subst 975 18 962 976 978
subst 961 963 31 974 979
= 1 960
+ 597 1
+ 114 25
= 982 983
+ 112 5
+ 985 1
+ 112 8
= 986 987
all 988
spec 23 17 121
spec 989 5 990
spec 984 1 991
subst 981 19 20 992 978
subst 959 19 31 980 993
gen 994
gen 995
gen 996
mp 35 957 997
intro 998
+ 17 13
+ 363 17
= 1 1001
spec 989 1 990
spec 970 5 1003
refl 26
law 1005
subst 1002 26 1000 1004 1006
= 958 124
= 25 370
spec 15 5 121
spec 1009 1 1010
refl 20
law 1012
subst 1008 8 13 1011 1013
subst 959 1000 26 1007 1014
subst 961 20 26 1015 992
gen 1016
gen 1017
gen 1018
mp 30 999 1019
intro 1020
+ 18 97
+ 17 644
= 1022 1023
imp 21 1024
all 1025
+ 8 0
+ 5 651
= 1027 1028
ind 21
+ 18 0
= 1031 1
= 18 25
= 1 656
refl 651
law 1035
subst 1034 651 1 673 1036
refl 8
law 1038
subst 1033 1 651 1037 1039
add0 8
law 1041
subst 1032 8 1028 1040 1042
mp 1029 1030 1043
+ 597 6
= 1045 1
s 19
s 960
= 1048 1
s 20
s 958
= 1051 1
+ 17 9
+ 114 683
= 1054 124
= 1 679
refl 644
law 1057
subst 1056 644 9 733 1058
refl 1053
law 1060
subst 1055 9 644 1059 1061
= 1 1054
addS 17 8
law 1064
subst 1063 1053 1050 1065 1061
subst 1052 1053 1023 1062 1066
= 1048 97
refl 1047
law 1069
subst 1068 19 20 121 1070
subst 1049 1050 1023 1067 1071
addS 18 1
law 1073
subst 1046 1047 1023 1072 1074
intro 1075
gen 1076
mp 1026 1044 1077
gen 1078
gen 1079
mp 24 1021 1080
intro 1081
+ 97 5
= 644 1083
imp 14 1084
all 1085
= 651 2
ind 14
= 656 1
+ 0 5
= 1 1090
refl 2
law 1092
subst 1091 2 1 497 1093
subst 1089 1 2 1094 673
mp 1087 1088 1095
= 679 1
= 683 1
s 13
+ 6 17
= 1 1100
spec 11 1 121
spec 10 5 1102
refl 1083
law 1104
subst 1101 1083 1099 1103 1105
= 683 97
refl 9
law 1108
subst 1107 8 13 121 1109
subst 1098 1099 1083 1106 1110
subst 1097 9 1083 1111 733
intro 1112
gen 1113
mp 1086 1096 1114
gen 1115
mp 16 1082 1116
intro 1117
+ 6 97
s 644
= 1119 1120
imp 10 1121
all 1122
+ 97 0
s 651
= 1124 1125
ind 10
+ 6 0
= 1128 1
subst 322 1 651 1037 347
add0 97
law 1131
subst 1129 97 1125 1130 1132
mp 1126 1127 1133
+ 86 6
= 1135 1
s 7
+ 86 5
s 1138
= 1139 1
s 9
s 683
= 1142 97
refl 1141
law 1144
subst 1143 9 644 1059 1145
= 1139 97
refl 1137
law 1148
subst 1147 7 9 121 1149
subst 1140 1141 1120 1146 1150
addS 6 1
law 1152
subst 1136 1137 1120 1151 1153
intro 1154
gen 1155
mp 1123 1134 1156
gen 1157
mp 12 1118 1158
intro 1159
+ 0 97
= 1161 97
imp 3 1162
all 1163
+ 0 0
= 1165 0
ind 3
add0 0
law 1168
mp 1166 1167 1169
+ 0 6
= 1171 1
s 2
s 1090
= 1174 97
refl 1173
law 1176
subst 1175 2 1 121 1177
addS 0 1
law 1179
subst 1172 1173 97 1178 1180
intro 1181
gen 1182
mp 1164 1170 1183
mp 4 1160 1184"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → (n2 = n1)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → (n2 = n0)) → False)) → False) → ((((((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → (n3 = n1)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → (n3 = n0)) → False)) → False) → (n2 = n3))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, ((n0 + n4) = n1)) → (n2 = n1)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (n2 = n0))) → ((((∃ n4 : Nat, ((n0 + n4) = n1)) → (n3 = n1)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (n3 = n0))) → (n2 = n3))))))) :=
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
