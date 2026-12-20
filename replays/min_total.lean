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
= 1 3
imp 8 9
+ 3 1
= 11 0
imp 12 5
all 13
imp 14 5
v n1
= 1 16
imp 15 17
imp 18 5
imp 10 19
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
= 1 17
imp 94 144
= 25 88
imp 146 91
all 147
imp 148 91
= 1 5
imp 149 150
imp 151 91
imp 145 152
imp 153 91
imp 154 91
all 155
imp 156 91
hyp
imp 98 150
= 1 1
imp 138 160
imp 161 91
imp 159 162
imp 163 91
spec 155 1 158
mp 98 158 158
intro 166
dne 167
intro 168
mp 159 158 169
refl 1
law 171
intro 172
mp 161 170 173
intro 174
mp 164 165 175
intro 176
mp 157 158 177
intro 178
= 5 5
imp 98 180
imp 139 91
imp 181 182
imp 183 91
spec 155 5 158
refl 5
law 186
intro 187
mp 181 158 188
= 8 88
imp 190 91
all 191
imp 192 91
= 17 1
imp 193 194
imp 102 195
spec 141 5 158
spec 196 1 197
mp 98 198 158
mp 138 199 158
intro 200
mp 139 189 201
intro 202
mp 184 185 203
intro 204
mp 157 158 205
intro 206
mp 143 179 207
intro 208
dne 209
gen 210
gen 211
intro 212
= 126 17
imp 214 91
all 215
imp 216 91
spec 112 5 158
s 88
+ 219 1
= 220 17
imp 221 91
all 222
imp 223 91
= 220 5
imp 225 91
all 226
imp 227 91
imp 98 228
imp 224 229
v n4
s 231
+ 232 1
= 233 17
imp 234 91
all 235
imp 236 91
= 233 5
imp 238 91
all 239
imp 240 91
imp 98 241
imp 237 242
all 243
spec 106 6 158
spec 244 1 245
spec 230 5 246
imp 194 91
imp 248 228
imp 102 249
spec 133 5 158
spec 250 1 251
mp 98 252 158
mp 124 253 158
mp 130 247 254
mp 138 255 158
mp 217 218 256
intro 257
dne 258
intro 259
intro 260
gen 261
gen 262
mp 142 213 263
intro 264
spec 121 1 158
mp 115 266 158
= 233 88
imp 268 91
all 269
imp 270 91
spec 269 1 158
+ 232 5
= 273 1
+ 88 5
= 1 88
+ 231 17
= 1 277
refl 275
law 279
subst 278 275 17 158 280
refl 17
law 282
subst 276 17 275 281 283
+ 231 1
= 273 285
subst 144 5 116 158 187
+ 1 88
+ 51 288
+ 88 116
+ 231 6
= 1 291
= 291 1
+ 51 1
+ 88 294
+ 51 5
+ 231 296
= 297 1
+ 51 89
+ 231 5
+ 51 300
= 301 294
+ 1 231
= 285 303
spec 15 88 158
spec 304 1 305
refl 299
law 307
subst 302 89 288 306 308
+ 231 294
+ 51 285
= 310 311
v n5
+ 313 8
+ 313 1
+ 5 315
= 314 316
all 317
spec 34 88 158
spec 318 51 319
spec 312 1 320
subst 298 299 289 309 321
= 291 285
= 6 1
+ 1 51
spec 15 1 158
spec 14 51 326
+ 5 51
= 1 328
= 328 1
+ 1 0
s 331
+ 5 0
s 333
= 334 116
add0 1
law 336
refl 332
law 338
subst 335 331 1 337 339
addS 1 0
law 341
subst 330 332 116 340 342
refl 325
law 344
subst 329 325 116 343 345
subst 324 325 294 327 346
refl 290
law 348
subst 323 116 294 347 349
subst 293 295 289 322 350
subst 292 290 289 351 349
+ 51 88
+ 353 1
+ 51 231
+ 355 5
= 356 1
+ 355 1
= 358 311
+ 296 1
+ 51 8
= 360 361
all 362
spec 23 51 158
spec 363 88 364
spec 359 1 365
subst 357 299 289 309 366
= 273 13
= 232 1
+ 88 51
spec 304 51 305
+ 231 51
= 1 372
= 372 1
+ 88 0
s 375
+ 231 0
s 377
= 378 116
add0 88
law 380
refl 376
law 382
subst 379 375 88 381 383
addS 88 0
law 385
subst 374 376 219 384 386
refl 370
law 388
subst 373 370 219 387 389
subst 369 370 353 371 390
refl 220
law 392
subst 368 219 353 391 393
subst 274 354 289 367 394
subst 274 289 290 352 395
subst 286 116 5 287 396
subst 274 275 17 284 397
mp 221 272 398
intro 399
mp 271 158 400
intro 401
gen 402
mp 119 267 403
intro 404
dne 405
mp 224 158 406
intro 407
= 88 1
= 88 89
subst 150 1 0 158 172
= 1 375
+ 17 0
add0 17
law 414
refl 413
law 416
subst 412 413 17 415 417
subst 410 0 1 411 418
subst 409 25 5 158 419
mp 37 158 420
intro 421
dne 422
mp 224 158 423
intro 424
mp 115 408 425
intro 426
dne 427
mp 224 158 428
intro 429
gen 430
mp 97 158 431
intro 432
dne 433
intro 434
intro 435
gen 436
gen 437
mp 134 265 438
intro 439
= 116 0
imp 441 91
= 6 116
imp 443 91
all 444
imp 445 91
imp 442 446
imp 121 447
all 448
= 0 0
imp 450 91
= 0 116
imp 452 91
all 453
imp 454 91
imp 451 455
ind 121
refl 0
law 458
mp 450 158 459
intro 460
dne 461
intro 462
mp 456 457 463
= 116 116
spec 444 1 158
refl 116
law 467
mp 465 466 468
intro 469
intro 470
intro 471
gen 472
mp 449 464 473
mp 122 440 474
intro 475
nz 1
law 477
+ 5 116
= 479 333
+ 1 6
= 481 331
= 6 0
imp 482 483
+ 1 125
= 485 13
= 125 5
imp 486 487
all 488
spec 46 116 158
spec 489 0 490
spec 484 5 491
+ 17 6
= 493 1
+ 125 5
= 495 1
= 1 413
add0 5
law 498
refl 333
law 500
subst 497 333 5 499 501
subst 496 5 333 502 158
+ 51 13
= 1 495
+ 51 17
+ 506 5
= 507 1
+ 51 18
= 509 294
= 25 42
spec 15 5 158
spec 511 1 512
refl 361
law 514
subst 510 8 13 513 515
+ 506 1
+ 51 25
= 517 518
spec 363 5 364
spec 519 1 520
subst 508 361 504 516 521
= 495 13
= 125 1
spec 511 51 512
+ 17 51
= 1 526
= 526 1
s 413
= 529 116
refl 334
law 531
subst 530 333 5 499 532
addS 5 0
law 534
subst 528 334 6 533 535
refl 328
law 537
subst 527 328 6 536 538
subst 524 328 296 525 539
refl 7
law 541
subst 523 6 296 540 542
subst 496 360 504 522 543
subst 505 7 504 544 542
+ 5 294
+ 17 296
= 547 1
+ 17 294
= 549 518
+ 88 8
+ 5 89
= 551 552
all 553
spec 34 5 158
spec 554 51 555
spec 550 1 556
subst 548 361 504 516 557
= 493 25
refl 479
law 560
subst 559 116 294 347 561
subst 494 546 504 558 562
subst 494 504 7 545 563
subst 494 7 333 503 564
mp 480 492 565
mp 441 478 566
mp 91 158 567
intro 568
gen 569
mp 110 158 570
intro 571
dne 572
intro 573
gen 574
mp 113 476 575
intro 576
= 285 17
imp 578 91
all 579
imp 580 91
= 315 88
imp 582 91
all 583
imp 584 91
+ 231 8
= 586 17
spec 583 8 158
+ 313 18
= 589 1
= 1 300
refl 89
law 592
subst 591 89 17 158 593
subst 276 17 89 594 283
= 589 13
= 1 231
+ 313 17
= 1 598
refl 300
law 600
subst 599 300 88 158 601
refl 88
law 603
subst 597 88 300 602 604
+ 5 231
+ 1 606
+ 300 1
+ 598 5
= 1 609
= 609 1
+ 606 1
+ 17 313
+ 613 5
= 614 1
+ 5 303
spec 554 1 555
spec 32 231 617
+ 5 285
+ 313 5
+ 17 620
= 621 25
+ 1 313
= 315 623
spec 15 231 158
spec 624 1 625
refl 619
law 627
subst 622 285 303 626 628
+ 613 1
+ 17 315
= 630 631
+ 275 1
= 633 551
all 634
spec 23 5 158
spec 635 231 636
spec 632 1 637
subst 615 619 616 629 638
subst 615 616 607 618 639
= 609 13
spec 624 5 625
refl 608
law 643
subst 641 300 606 642 644
subst 611 612 607 640 645
subst 610 608 607 646 644
+ 231 13
+ 5 17
+ 313 649
= 650 1
+ 1 300
+ 5 598
= 653 8
refl 652
law 655
subst 654 300 606 642 656
v n6
+ 658 8
+ 658 1
+ 5 660
= 659 661
all 662
spec 34 231 158
spec 663 1 664
spec 317 5 665
subst 651 652 607 657 666
= 589 315
refl 586
law 669
subst 668 8 13 513 670
subst 590 648 607 667 671
subst 590 607 608 647 672
subst 596 300 88 605 673
subst 590 89 17 595 674
mp 587 588 675
intro 676
mp 585 158 677
intro 678
gen 679
mp 93 158 680
intro 681
dne 682
mp 581 158 683
intro 684
gen 685
mp 93 158 686
intro 687
dne 688
intro 689
intro 690
gen 691
gen 692
gen 693
mp 107 577 694
intro 695
* 69 116
* 5 116
* 17 698
= 697 699
imp 84 700
all 701
* 59 0
* 1 0
* 5 704
= 703 705
ind 84
* 69 0
= 708 1
= 0 1
* 5 0
* 17 0
= 712 70
= 1 711
mul0 1
law 715
refl 704
law 717
subst 714 704 0 716 718
refl 711
law 720
subst 713 0 704 719 721
= 1 712
mul0 5
law 724
subst 723 711 0 725 721
subst 710 711 705 722 726
mul0 59
law 728
subst 709 0 705 727 729
mp 706 707 730
* 88 17
* 732 6
= 733 1
+ 82 69
* 732 5
+ 736 732
= 737 1
+ 83 69
* 88 69
+ 740 732
= 741 1
+ 59 5
* 17 743
+ 69 17
* 88 745
* 88 1
= 746 747
* 17 6
= 1 749
mulS 5 1
law 751
refl 698
law 753
subst 750 698 743 752 754
refl 744
law 756
subst 748 743 698 755 757
= 1 746
+ 69 1
* 88 760
+ 740 747
= 761 762
* 231 8
* 231 5
* 231 1
+ 765 766
= 764 767
all 768
spec 74 17 158
spec 769 59 770
spec 763 5 771
subst 759 744 739 772 757
subst 742 744 699 758 773
+ 1 732
= 737 775
refl 735
law 777
subst 776 82 83 158 778
subst 738 739 699 774 779
mulS 69 1
law 781
subst 734 735 699 780 782
intro 783
gen 784
mp 702 731 785
gen 786
gen 787
mp 87 696 788
intro 789
+ 88 17
* 791 5
= 792 1
* 1 18
* 5 791
= 795 1
* 1 17
+ 797 64
* 5 88
* 5 17
+ 799 800
= 801 1
+ 70 64
* 88 5
+ 804 800
+ 804 1
= 805 806
spec 66 1 158
spec 65 5 808
refl 803
law 810
subst 807 64 59 809 811
+ 1 800
= 801 813
spec 65 17 808
refl 798
law 816
subst 814 797 70 815 817
subst 802 803 77 812 818
* 5 89
+ 799 59
= 820 821
spec 74 1 158
spec 73 17 823
spec 822 5 824
subst 796 798 77 819 825
* 791 1
* 1 791
= 827 828
spec 66 18 158
spec 829 1 830
subst 793 794 77 826 831
gen 832
gen 833
gen 834
mp 81 790 835
intro 836
* 17 479
* 17 116
+ 69 839
= 838 840
imp 72 841
all 842
* 5 331
+ 59 711
= 844 845
ind 72
* 17 333
= 848 1
= 69 1
+ 59 0
+ 69 0
= 852 760
refl 851
law 854
subst 853 0 711 726 855
= 1 852
add0 59
law 858
subst 857 851 59 859 855
subst 850 851 845 856 860
= 848 70
refl 844
law 863
subst 862 331 1 337 864
subst 849 59 845 861 865
mp 846 847 866
* 88 493
= 868 1
* 17 9
s 18
* 88 871
= 872 1
+ 68 17
* 88 18
+ 875 88
= 876 1
+ 71 17
+ 732 804
+ 879 88
= 880 1
+ 70 17
+ 69 882
+ 804 88
+ 732 884
+ 732 1
= 885 886
* 88 6
= 1 888
mulS 17 1
law 890
refl 839
law 892
subst 889 839 882 891 893
refl 883
law 895
subst 887 882 839 894 896
+ 879 1
+ 732 806
= 898 899
* 231 88
+ 901 5
+ 902 1
+ 901 8
= 903 904
all 905
spec 23 69 158
spec 906 70 907
spec 900 17 908
subst 881 883 840 897 909
= 876 288
refl 874
law 912
subst 911 68 71 158 913
subst 877 878 840 910 914
mulS 17 8
law 916
subst 873 874 840 915 917
= 868 747
addS 5 1
law 920
refl 838
law 922
subst 919 479 9 921 923
subst 869 870 840 918 924
intro 925
gen 926
mp 843 867 927
gen 928
gen 929
mp 75 837 930
intro 931
* 116 5
= 698 933
imp 65 934
all 935
= 704 48
ind 65
= 711 1
* 0 5
= 1 940
spec 49 1 158
refl 48
law 943
subst 941 48 0 942 944
subst 939 0 48 945 716
mp 937 938 946
= 749 1
= 745 1
+ 64 5
* 6 17
= 1 951
spec 62 1 158
spec 61 5 953
refl 933
law 955
subst 952 933 950 954 956
= 745 42
refl 743
law 959
subst 958 59 64 158 960
subst 949 950 933 957 961
subst 948 743 933 962 752
intro 963
gen 964
mp 936 947 965
gen 966
mp 67 932 967
intro 968
* 6 116
+ 698 116
= 970 971
imp 61 972
all 973
* 116 0
+ 704 0
= 975 976
ind 61
* 6 0
= 979 1
+ 711 0
= 1 981
add0 704
law 983
refl 976
law 985
subst 982 976 704 984 986
subst 710 704 976 987 719
mul0 116
law 989
subst 980 0 976 988 990
mp 977 978 991
* 125 6
= 993 1
+ 58 6
* 125 5
+ 996 125
= 997 1
+ 60 6
+ 69 5
+ 1000 125
= 1001 1
+ 60 5
s 1003
+ 1000 17
s 1005
= 1006 1
+ 743 1
s 1008
+ 745 5
s 1010
= 1011 1
+ 743 116
+ 745 6
= 1014 481
refl 1013
law 1016
subst 1015 743 698 755 1017
= 1 1014
addS 743 1
law 1020
subst 1019 1013 1009 1021 1017
subst 1012 1013 971 1018 1022
= 1006 116
+ 1000 1
+ 760 5
= 1025 1026
+ 732 5
+ 1028 1
+ 886 5
= 1029 1030
all 1031
spec 29 59 158
spec 1032 1 1033
spec 1027 5 1034
refl 1004
law 1036
subst 1024 1003 1008 1035 1037
subst 1007 1009 971 1023 1038
addS 60 5
law 1040
subst 1002 1004 971 1039 1041
= 997 485
refl 995
law 1044
subst 1043 58 60 158 1045
subst 998 999 971 1042 1046
mulS 6 1
law 1048
subst 994 995 971 1047 1049
intro 1050
gen 1051
mp 974 992 1052
gen 1053
mp 63 969 1054
intro 1055
* 51 116
= 1057 116
imp 56 1058
all 1059
* 51 0
= 1061 0
ind 56
mul0 51
law 1064
mp 1062 1063 1065
* 51 6
= 1067 1
+ 55 51
* 51 5
+ 1070 51
= 1071 1
+ 55 0
s 1073
+ 1070 0
s 1075
= 1076 1
s 55
s 1070
= 1079 116
refl 1078
law 1081
subst 1080 55 1 158 1082
= 1076 116
add0 55
law 1085
refl 1074
law 1087
subst 1084 1073 55 1086 1088
subst 1077 1078 116 1083 1089
addS 55 0
law 1091
subst 1072 1074 116 1090 1092
mulS 51 1
law 1094
subst 1068 1069 116 1093 1095
intro 1096
gen 1097
mp 1060 1066 1098
mp 57 1056 1099
intro 1100
* 5 51
= 1102 1
+ 704 1
+ 711 5
= 1105 1
spec 3 1 158
= 1105 13
refl 1104
law 1109
subst 1108 704 0 716 1110
subst 1106 2 1 1107 1111
mulS 1 0
law 1113
subst 1103 1104 1 1112 1114
gen 1115
mp 54 1101 1116
intro 1117
* 0 116
= 1119 0
imp 49 1120
all 1121
* 0 0
= 1123 0
ind 49
mul0 0
law 1126
mp 1124 1125 1127
* 0 6
= 1129 1
+ 48 0
+ 940 0
= 1132 1
add0 48
law 1134
subst 1133 48 0 158 1135
mulS 0 1
law 1137
subst 1130 1131 0 1136 1138
intro 1139
gen 1140
mp 1122 1128 1141
mp 50 1118 1142
intro 1143
= 89 25
= 88 17
imp 1145 1146
= 285 8
= 231 5
imp 1148 1149
all 1150
spec 40 17 158
spec 1151 5 1152
spec 1147 1 1153
= 275 1
+ 5 88
= 1156 1
spec 14 5 326
subst 1157 13 8 1158 158
= 89 288
spec 15 17 158
spec 1160 1 1161
subst 1155 42 8 1159 1162
mp 36 1154 1163
intro 1164
gen 1165
gen 1166
gen 1167
mp 47 1144 1168
intro 1169
+ 17 116
= 1171 479
imp 1172 37
imp 38 1173
all 1174
= 333 331
imp 1176 123
ind 38
= 413 1
subst 1179 331 1 337 158
subst 194 333 1 1180 502
intro 1181
mp 1177 1178 1182
s 25
= 1184 9
inj 25 8
law 1186
s 275
= 1188 1
+ 88 6
= 1190 1
subst 1191 479 9 921 158
= 1 1190
addS 17 1
law 1194
refl 1171
law 1196
subst 1193 1171 1184 1195 1197
subst 1189 1171 9 1192 1198
mp 1185 1187 1199
mp 36 158 1200
intro 1201
intro 1202
gen 1203
mp 1175 1183 1204
gen 1205
gen 1206
mp 41 1170 1207
intro 1208
+ 88 18
= 1210 1
+ 791 5
= 1212 1
+ 649 1
+ 17 88
+ 1215 1
+ 17 89
= 1216 1217
spec 635 17 636
spec 1218 1 1219
= 1212 13
spec 1160 5 1161
refl 19
law 1223
subst 1221 18 649 1222 1224
subst 1213 1214 31 1220 1225
= 1 1212
+ 791 1
+ 88 25
= 1228 1229
= 608 586
all 1231
spec 23 17 158
spec 1232 5 1233
spec 1230 1 1234
subst 1227 19 20 1235 1224
subst 1211 19 31 1226 1236
gen 1237
gen 1238
gen 1239
mp 35 1209 1240
intro 1241
+ 17 13
+ 275 17
= 1 1244
spec 1232 1 1233
spec 634 5 1246
refl 26
law 1248
subst 1245 26 1243 1247 1249
= 1210 89
refl 20
law 1252
subst 1251 8 13 513 1253
subst 1211 1243 26 1250 1254
subst 1213 20 26 1255 1235
gen 1256
gen 1257
gen 1258
mp 30 1242 1259
intro 1260
+ 18 116
+ 17 479
= 1262 1263
imp 21 1264
all 1265
+ 8 0
+ 5 331
= 1267 1268
ind 21
+ 18 0
= 1271 1
= 18 25
= 1 333
refl 331
law 1275
subst 1274 331 1 337 1276
refl 8
law 1278
subst 1273 1 331 1277 1279
add0 8
law 1281
subst 1272 8 1268 1280 1282
mp 1269 1270 1283
+ 791 6
= 1285 1
s 19
s 1212
= 1288 1
s 20
s 1210
= 1291 1
+ 17 9
+ 88 871
= 1294 89
= 1 493
subst 1296 479 9 921 561
refl 1293
law 1298
subst 1295 9 479 1297 1299
= 1 1294
addS 17 8
law 1302
subst 1301 1293 1290 1303 1299
subst 1292 1293 1263 1300 1304
= 1288 116
refl 1287
law 1307
subst 1306 19 20 158 1308
subst 1289 1290 1263 1305 1309
addS 18 1
law 1311
subst 1286 1287 1263 1310 1312
intro 1313
gen 1314
mp 1266 1284 1315
gen 1316
gen 1317
mp 24 1261 1318
intro 1319
+ 116 5
= 479 1321
imp 14 1322
all 1323
= 331 2
ind 14
= 333 1
+ 0 5
= 1 1328
refl 2
law 1330
subst 1329 2 1 1107 1331
subst 1327 1 2 1332 337
mp 1325 1326 1333
= 871 1
s 13
+ 6 17
= 1 1337
spec 11 1 158
spec 10 5 1339
refl 1321
law 1341
subst 1338 1321 1336 1340 1342
= 871 116
refl 9
law 1345
subst 1344 8 13 158 1346
subst 1335 1336 1321 1343 1347
subst 494 9 1321 1348 921
intro 1349
gen 1350
mp 1324 1334 1351
gen 1352
mp 16 1320 1353
intro 1354
+ 6 116
s 479
= 1356 1357
imp 10 1358
all 1359
+ 116 0
= 1361 332
ind 10
+ 6 0
= 1364 1
subst 443 1 331 1277 468
add0 116
law 1367
subst 1365 116 332 1366 1368
mp 1362 1363 1369
+ 125 6
= 1371 1
s 7
s 495
= 1374 1
s 9
s 871
= 1377 116
refl 1376
law 1379
subst 1378 9 479 1297 1380
= 1374 116
refl 1373
law 1383
subst 1382 7 9 158 1384
subst 1375 1376 1357 1381 1385
addS 6 1
law 1387
subst 1372 1373 1357 1386 1388
intro 1389
gen 1390
mp 1360 1370 1391
gen 1392
mp 12 1355 1393
intro 1394
+ 0 116
= 1396 116
imp 3 1397
all 1398
+ 0 0
= 1400 0
ind 3
add0 0
law 1403
mp 1401 1402 1404
+ 0 6
= 1406 1
s 2
s 1328
= 1409 116
refl 1408
law 1411
subst 1410 2 1 158 1412
addS 0 1
law 1414
subst 1407 1408 116 1413 1415
intro 1416
gen 1417
mp 1399 1405 1418
mp 4 1395 1419"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = n0)) → ((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (n2 = n1)) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = n0)) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) → (n2 = n1)))))) :=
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
