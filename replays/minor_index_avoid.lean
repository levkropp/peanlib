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
  peanis_table% "v n2
s 0
v n0
+ 1 2
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
= 2 10
imp 9 11
+ 4 2
= 13 0
imp 14 6
all 15
imp 16 6
s 10
= 2 18
imp 17 19
imp 20 6
imp 12 21
imp 22 6
= 2 0
imp 24 6
imp 23 25
all 26
all 27
all 28"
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
= 2 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 5 1
= 25 5
imp 95 89
all 96
imp 97 89
imp 94 98
all 99
all 100
v n3
+ 102 1
= 103 17
imp 104 89
all 105
imp 106 89
= 103 5
imp 108 89
all 109
imp 110 89
imp 98 111
imp 107 112
all 113
all 114
all 115
s 17
+ 117 1
= 118 6
imp 119 89
all 120
imp 121 89
imp 98 122
all 123
all 124
= 7 5
imp 126 89
all 127
imp 128 89
imp 129 89
all 130
= 118 5
imp 132 89
all 133
imp 134 89
imp 94 89
imp 135 136
all 137
all 138
= 1 0
imp 140 89
s 1
= 5 142
imp 143 89
all 144
imp 145 89
imp 141 146
all 147
imp 98 89
= 8 17
imp 150 89
all 151
imp 152 89
imp 149 153
all 154
all 155
imp 136 135
imp 98 157
all 158
all 159
= 7 17
imp 161 89
all 162
imp 163 89
imp 149 164
all 165
all 166
imp 135 89
imp 168 153
all 169
all 170
= 118 102
imp 172 89
all 173
imp 174 89
imp 175 89
= 1 17
imp 177 89
hyp
= 17 6
s 102
+ 181 1
= 182 117
imp 183 89
all 184
imp 185 89
v n4
s 187
+ 188 1
= 189 5
imp 190 89
all 191
imp 192 89
= 102 1
imp 194 89
imp 193 195
spec 138 17 179
spec 196 6 197
+ 187 1
= 199 5
imp 200 89
all 201
imp 202 89
= 189 6
imp 204 89
all 205
imp 206 89
imp 203 207
spec 124 17 179
spec 208 5 209
mp 107 210 179
mp 186 198 211
= 1 5
imp 175 213
= 1 6
imp 107 215
imp 216 89
imp 214 217
mp 216 179 179
intro 219
intro 220
mp 218 179 221
intro 222
dne 223
mp 107 224 179
refl 1
law 226
subst 213 1 17 179 227
subst 194 1 6 225 228
mp 180 212 229
intro 230
intro 231
= 182 5
imp 233 89
all 234
imp 235 89
imp 236 89
= 8 102
imp 238 89
all 239
imp 240 89
imp 237 241
spec 170 5 179
spec 242 17 243
mp 176 244 179
mp 107 232 245
mp 178 179 246
intro 247
= 1 102
imp 249 89
mp 214 179 179
intro 251
intro 252
mp 218 179 253
intro 254
dne 255
mp 175 256 179
subst 213 1 5 257 227
= 17 1
imp 259 89
imp 236 260
spec 138 5 179
spec 261 17 262
mp 175 263 179
subst 250 5 1 258 264
mp 178 179 265
intro 266
mp 176 248 267
intro 268
dne 269
intro 270
gen 271
gen 272
gen 273
intro 274
imp 153 89
spec 166 1 179
spec 165 5 277
mp 276 278 179
mp 135 179 279
intro 280
dne 281
intro 282
gen 283
gen 284
mp 171 275 285
intro 286
imp 213 89
spec 159 1 179
spec 158 5 289
imp 111 89
imp 291 241
spec 155 5 179
spec 292 1 293
mp 149 294 179
mp 153 290 295
imp 259 111
spec 100 5 179
spec 297 1 298
subst 213 1 5 179 227
mp 94 299 300
mp 98 179 301
intro 302
mp 288 296 303
intro 304
gen 305
gen 306
mp 167 287 307
intro 308
= 182 17
imp 310 89
all 311
imp 312 89
spec 147 1 179
mp 141 314 179
= 189 102
imp 316 89
all 317
imp 318 89
spec 317 1 179
+ 188 5
= 321 1
+ 102 5
+ 187 17
= 1 324
refl 323
law 326
subst 325 323 17 179 327
refl 17
law 329
subst 249 17 323 328 330
= 321 199
refl 5
law 333
subst 177 5 142 179 334
+ 1 102
+ 51 336
+ 102 142
+ 187 6
= 1 339
= 339 1
+ 51 1
+ 102 342
+ 51 5
+ 187 344
= 345 1
+ 51 103
+ 187 5
+ 51 348
= 349 342
+ 1 187
= 199 351
spec 15 102 179
spec 352 1 353
refl 347
law 355
subst 350 103 336 354 356
+ 187 342
+ 51 199
= 358 359
v n5
+ 361 8
+ 361 1
+ 5 363
= 362 364
all 365
spec 34 102 179
spec 366 51 367
spec 360 1 368
subst 346 347 337 357 369
= 339 199
= 6 1
+ 1 51
spec 15 1 179
spec 14 51 374
+ 5 51
= 1 376
= 376 1
+ 1 0
s 379
+ 5 0
s 381
= 382 142
add0 1
law 384
refl 380
law 386
subst 383 379 1 385 387
addS 1 0
law 389
subst 378 380 142 388 390
refl 373
law 392
subst 377 373 142 391 393
subst 372 373 342 375 394
refl 338
law 396
subst 371 142 342 395 397
subst 341 343 337 370 398
subst 340 338 337 399 397
+ 51 102
+ 401 1
+ 51 187
+ 403 5
= 404 1
+ 403 1
= 406 359
+ 344 1
+ 51 8
= 408 409
all 410
spec 23 51 179
spec 411 102 412
spec 407 1 413
subst 405 347 337 357 414
= 321 13
= 188 1
+ 102 51
spec 352 51 353
+ 187 51
= 1 420
= 420 1
+ 102 0
s 423
+ 187 0
s 425
= 426 142
add0 102
law 428
refl 424
law 430
subst 427 423 102 429 431
addS 102 0
law 433
subst 422 424 181 432 434
refl 418
law 436
subst 421 418 181 435 437
subst 417 418 401 419 438
refl 182
law 440
subst 416 181 401 439 441
subst 322 402 337 415 442
subst 322 337 338 400 443
subst 332 142 5 335 444
subst 322 323 17 331 445
mp 310 320 446
intro 447
mp 319 179 448
intro 449
gen 450
mp 145 315 451
intro 452
dne 453
mp 313 179 454
intro 455
= 102 103
subst 213 1 0 179 227
= 1 423
+ 17 0
add0 17
law 461
refl 460
law 463
subst 459 460 17 462 464
subst 457 0 1 458 465
subst 194 25 5 179 466
mp 37 179 467
intro 468
dne 469
mp 313 179 470
intro 471
mp 141 456 472
intro 473
dne 474
mp 313 179 475
intro 476
gen 477
mp 97 179 478
intro 479
dne 480
intro 481
intro 482
gen 483
gen 484
mp 160 309 485
intro 486
= 8 117
imp 488 89
all 489
imp 490 89
imp 168 491
all 492
imp 155 493
all 494
imp 92 89
= 8 0
imp 497 89
all 498
imp 499 89
imp 496 500
all 501
ind 155
spec 92 1 179
mp 92 179 504
intro 505
dne 506
intro 507
gen 508
mp 502 503 509
= 25 181
imp 511 89
all 512
imp 513 89
= 8 188
imp 515 89
all 516
imp 517 89
spec 124 1 179
spec 123 17 519
imp 203 89
= 8 187
imp 522 89
all 523
imp 524 89
imp 521 525
spec 526 1 179
spec 208 1 209
mp 111 528 179
subst 193 142 5 335 529
mp 313 179 530
intro 531
mp 291 527 532
mp 241 520 533
subst 518 142 5 335 534
mp 514 179 535
intro 536
gen 537
mp 145 315 538
intro 539
dne 540
mp 491 179 541
intro 542
= 8 181
imp 544 89
all 545
imp 546 89
spec 92 6 179
subst 547 0 1 458 548
mp 491 179 549
intro 550
mp 141 543 551
intro 552
dne 553
intro 554
gen 555
intro 556
gen 557
mp 495 510 558
mp 156 487 559
intro 560
= 142 0
imp 562 89
= 6 142
imp 564 89
all 565
imp 566 89
imp 563 567
imp 147 568
all 569
= 0 0
imp 571 89
= 0 142
imp 573 89
all 574
imp 575 89
imp 572 576
ind 147
refl 0
law 579
mp 571 179 580
intro 581
dne 582
intro 583
mp 577 578 584
= 142 142
spec 565 1 179
refl 142
law 588
mp 586 587 589
intro 590
intro 591
intro 592
gen 593
mp 570 585 594
mp 148 561 595
intro 596
= 118 17
imp 598 89
all 599
imp 600 89
spec 130 5 179
imp 98 236
imp 313 603
= 189 17
imp 605 89
all 606
imp 607 89
imp 98 193
imp 608 609
all 610
spec 115 6 179
spec 611 1 612
spec 604 5 613
mp 135 614 179
spec 100 1 179
spec 99 5 616
subst 177 5 1 179 334
mp 213 617 618
mp 153 615 619
mp 601 602 620
intro 621
intro 622
gen 623
gen 624
mp 139 597 625
intro 626
nz 1
law 628
+ 5 142
= 630 381
+ 1 6
= 632 379
= 6 0
imp 633 634
+ 1 117
= 636 13
= 117 5
imp 637 638
all 639
spec 46 142 179
spec 640 0 641
spec 635 5 642
+ 17 6
= 644 1
+ 117 5
= 646 1
= 1 460
add0 5
law 649
refl 381
law 651
subst 648 381 5 650 652
subst 647 5 381 653 179
+ 51 13
= 1 646
+ 51 17
+ 657 5
= 658 1
+ 51 18
= 660 342
= 25 42
spec 15 5 179
spec 662 1 663
refl 409
law 665
subst 661 8 13 664 666
+ 657 1
+ 51 25
= 668 669
spec 411 5 412
spec 670 1 671
subst 659 409 655 667 672
= 646 13
= 117 1
spec 662 51 663
+ 17 51
= 1 677
= 677 1
s 460
= 680 142
refl 382
law 682
subst 681 381 5 650 683
addS 5 0
law 685
subst 679 382 6 684 686
refl 376
law 688
subst 678 376 6 687 689
subst 675 376 344 676 690
refl 7
law 692
subst 674 6 344 691 693
subst 647 408 655 673 694
subst 656 7 655 695 693
+ 5 342
+ 17 344
= 698 1
+ 17 342
= 700 669
+ 102 8
+ 5 103
= 702 703
all 704
spec 34 5 179
spec 705 51 706
spec 701 1 707
subst 699 409 655 667 708
= 644 25
refl 630
law 711
subst 710 142 342 395 712
subst 645 697 655 709 713
subst 645 655 7 696 714
subst 645 7 381 654 715
mp 631 643 716
mp 562 629 717
mp 89 179 718
intro 719
gen 720
mp 128 179 721
intro 722
dne 723
intro 724
gen 725
mp 131 627 726
intro 727
spec 184 1 179
+ 181 5
= 730 142
= 1 323
refl 25
law 733
subst 732 25 5 179 734
subst 177 5 25 735 334
= 730 1
+ 51 42
s 25
s 323
= 1 740
= 740 1
+ 42 51
+ 5 102
+ 744 51
= 745 1
+ 1 657
= 697 409
spec 34 1 179
spec 33 51 749
spec 748 17 750
+ 1 677
+ 5 418
= 753 8
= 103 336
spec 15 17 179
spec 755 51 756
refl 752
law 758
subst 754 677 657 757 759
+ 744 1
= 761 703
spec 23 1 179
spec 22 17 763
spec 762 51 764
subst 746 752 747 760 765
subst 746 747 738 751 766
s 42
= 1 745
+ 42 0
s 770
+ 744 0
s 772
= 773 142
add0 42
law 775
refl 771
law 777
subst 774 770 42 776 778
addS 42 0
law 780
subst 746 771 768 779 781
refl 743
law 783
subst 769 743 768 782 784
= 740 142
spec 755 1 756
refl 739
law 788
subst 786 25 42 787 789
subst 742 768 743 785 790
subst 742 743 738 767 791
subst 741 739 738 792 789
+ 401 5
= 794 1
+ 51 323
= 796 342
refl 669
law 798
subst 797 25 42 787 799
= 402 347
spec 411 17 412
spec 801 1 802
subst 795 669 738 800 803
= 730 13
= 181 1
= 1 418
= 418 1
= 424 142
refl 680
law 810
subst 809 460 17 462 811
addS 17 0
law 813
subst 808 680 117 812 814
refl 677
law 816
subst 807 677 117 815 817
subst 806 677 657 757 818
refl 118
law 820
subst 805 117 657 819 821
subst 737 668 738 804 822
subst 737 738 739 793 823
subst 731 25 5 736 824
mp 119 729 825
intro 826
mp 186 179 827
intro 828
gen 829
mp 97 179 830
intro 831
dne 832
intro 833
gen 834
gen 835
mp 125 728 836
intro 837
= 199 17
imp 839 89
all 840
imp 841 89
= 363 102
imp 843 89
all 844
imp 845 89
+ 187 8
= 847 17
spec 844 8 179
+ 361 18
= 850 1
= 1 348
refl 103
law 853
subst 852 103 17 179 854
subst 249 17 103 855 330
= 850 13
= 1 187
+ 361 17
= 1 859
refl 348
law 861
subst 860 348 102 179 862
refl 102
law 864
subst 858 102 348 863 865
+ 5 187
+ 1 867
+ 348 1
+ 859 5
= 1 870
= 870 1
+ 867 1
+ 17 361
+ 874 5
= 875 1
+ 5 351
spec 705 1 706
spec 32 187 878
+ 5 199
+ 361 5
+ 17 881
= 882 25
+ 1 361
= 363 884
spec 15 187 179
spec 885 1 886
refl 880
law 888
subst 883 199 351 887 889
+ 874 1
+ 17 363
= 891 892
+ 323 1
= 894 702
all 895
spec 23 5 179
spec 896 187 897
spec 893 1 898
subst 876 880 877 890 899
subst 876 877 868 879 900
= 870 13
spec 885 5 886
refl 869
law 904
subst 902 348 867 903 905
subst 872 873 868 901 906
subst 871 869 868 907 905
+ 187 13
+ 5 17
+ 361 910
= 911 1
+ 1 348
+ 5 859
= 914 8
refl 913
law 916
subst 915 348 867 903 917
v n6
+ 919 8
+ 919 1
+ 5 921
= 920 922
all 923
spec 34 187 179
spec 924 1 925
spec 365 5 926
subst 912 913 868 918 927
= 850 363
refl 847
law 930
subst 929 8 13 664 931
subst 851 909 868 928 932
subst 851 868 869 908 933
subst 857 348 102 866 934
subst 851 103 17 856 935
mp 848 849 936
intro 937
mp 846 179 938
intro 939
gen 940
mp 106 179 941
intro 942
dne 943
mp 842 179 944
intro 945
gen 946
mp 106 179 947
intro 948
dne 949
intro 950
intro 951
gen 952
gen 953
gen 954
mp 116 838 955
intro 956
= 381 1
spec 96 0 179
= 460 1
subst 960 5 1 179 650
mp 958 959 961
intro 962
intro 963
gen 964
gen 965
mp 101 957 966
intro 967
spec 90 1 179
spec 3 1 179
mp 3 969 970
intro 971
gen 972
mp 93 968 973
intro 974
* 69 142
* 5 142
* 17 977
= 976 978
imp 84 979
all 980
* 59 0
* 1 0
* 5 983
= 982 984
ind 84
* 69 0
= 987 1
= 0 1
* 5 0
* 17 0
= 991 70
= 1 990
mul0 1
law 994
refl 983
law 996
subst 993 983 0 995 997
refl 990
law 999
subst 992 0 983 998 1000
= 1 991
mul0 5
law 1003
subst 1002 990 0 1004 1000
subst 989 990 984 1001 1005
mul0 59
law 1007
subst 988 0 984 1006 1008
mp 985 986 1009
* 102 17
* 1011 6
= 1012 1
+ 82 69
* 1011 5
+ 1015 1011
= 1016 1
+ 83 69
* 102 69
+ 1019 1011
= 1020 1
+ 59 5
* 17 1022
+ 69 17
* 102 1024
* 102 1
= 1025 1026
* 17 6
= 1 1028
mulS 5 1
law 1030
refl 977
law 1032
subst 1029 977 1022 1031 1033
refl 1023
law 1035
subst 1027 1022 977 1034 1036
= 1 1025
+ 69 1
* 102 1039
+ 1019 1026
= 1040 1041
* 187 8
* 187 5
* 187 1
+ 1044 1045
= 1043 1046
all 1047
spec 74 17 179
spec 1048 59 1049
spec 1042 5 1050
subst 1038 1023 1018 1051 1036
subst 1021 1023 978 1037 1052
+ 1 1011
= 1016 1054
refl 1014
law 1056
subst 1055 82 83 179 1057
subst 1017 1018 978 1053 1058
mulS 69 1
law 1060
subst 1013 1014 978 1059 1061
intro 1062
gen 1063
mp 981 1010 1064
gen 1065
gen 1066
mp 87 975 1067
intro 1068
+ 102 17
* 1070 5
= 1071 1
* 1 18
* 5 1070
= 1074 1
* 1 17
+ 1076 64
* 5 102
* 5 17
+ 1078 1079
= 1080 1
+ 70 64
* 102 5
+ 1083 1079
+ 1083 1
= 1084 1085
spec 66 1 179
spec 65 5 1087
refl 1082
law 1089
subst 1086 64 59 1088 1090
+ 1 1079
= 1080 1092
spec 65 17 1087
refl 1077
law 1095
subst 1093 1076 70 1094 1096
subst 1081 1082 77 1091 1097
* 5 103
+ 1078 59
= 1099 1100
spec 74 1 179
spec 73 17 1102
spec 1101 5 1103
subst 1075 1077 77 1098 1104
* 1070 1
* 1 1070
= 1106 1107
spec 66 18 179
spec 1108 1 1109
subst 1072 1073 77 1105 1110
gen 1111
gen 1112
gen 1113
mp 81 1069 1114
intro 1115
* 17 630
* 17 142
+ 69 1118
= 1117 1119
imp 72 1120
all 1121
* 5 379
+ 59 990
= 1123 1124
ind 72
* 17 381
= 1127 1
= 69 1
+ 59 0
+ 69 0
= 1131 1039
refl 1130
law 1133
subst 1132 0 990 1005 1134
= 1 1131
add0 59
law 1137
subst 1136 1130 59 1138 1134
subst 1129 1130 1124 1135 1139
= 1127 70
refl 1123
law 1142
subst 1141 379 1 385 1143
subst 1128 59 1124 1140 1144
mp 1125 1126 1145
* 102 644
= 1147 1
* 17 9
s 18
* 102 1150
= 1151 1
+ 68 17
* 102 18
+ 1154 102
= 1155 1
+ 71 17
+ 1011 1083
+ 1158 102
= 1159 1
+ 70 17
+ 69 1161
+ 1083 102
+ 1011 1163
+ 1011 1
= 1164 1165
* 102 6
= 1 1167
mulS 17 1
law 1169
refl 1118
law 1171
subst 1168 1118 1161 1170 1172
refl 1162
law 1174
subst 1166 1161 1118 1173 1175
+ 1158 1
+ 1011 1085
= 1177 1178
* 187 102
+ 1180 5
+ 1181 1
+ 1180 8
= 1182 1183
all 1184
spec 23 69 179
spec 1185 70 1186
spec 1179 17 1187
subst 1160 1162 1119 1176 1188
= 1155 336
refl 1153
law 1191
subst 1190 68 71 179 1192
subst 1156 1157 1119 1189 1193
mulS 17 8
law 1195
subst 1152 1153 1119 1194 1196
= 1147 1026
addS 5 1
law 1199
refl 1117
law 1201
subst 1198 630 9 1200 1202
subst 1148 1149 1119 1197 1203
intro 1204
gen 1205
mp 1122 1146 1206
gen 1207
gen 1208
mp 75 1116 1209
intro 1210
* 142 5
= 977 1212
imp 65 1213
all 1214
= 983 48
ind 65
= 990 1
* 0 5
= 1 1219
spec 49 1 179
refl 48
law 1222
subst 1220 48 0 1221 1223
subst 1218 0 48 1224 995
mp 1216 1217 1225
= 1028 1
= 1024 1
+ 64 5
* 6 17
= 1 1230
spec 62 1 179
spec 61 5 1232
refl 1212
law 1234
subst 1231 1212 1229 1233 1235
= 1024 42
refl 1022
law 1238
subst 1237 59 64 179 1239
subst 1228 1229 1212 1236 1240
subst 1227 1022 1212 1241 1031
intro 1242
gen 1243
mp 1215 1226 1244
gen 1245
mp 67 1211 1246
intro 1247
* 6 142
+ 977 142
= 1249 1250
imp 61 1251
all 1252
* 142 0
+ 983 0
= 1254 1255
ind 61
* 6 0
= 1258 1
+ 990 0
= 1 1260
add0 983
law 1262
refl 1255
law 1264
subst 1261 1255 983 1263 1265
subst 989 983 1255 1266 998
mul0 142
law 1268
subst 1259 0 1255 1267 1269
mp 1256 1257 1270
* 117 6
= 1272 1
+ 58 6
* 117 5
+ 1275 117
= 1276 1
+ 60 6
+ 69 5
+ 1279 117
= 1280 1
+ 60 5
s 1282
+ 1279 17
s 1284
= 1285 1
+ 1022 1
s 1287
+ 1024 5
s 1289
= 1290 1
+ 1022 142
+ 1024 6
= 1293 632
refl 1292
law 1295
subst 1294 1022 977 1034 1296
= 1 1293
addS 1022 1
law 1299
subst 1298 1292 1288 1300 1296
subst 1291 1292 1250 1297 1301
= 1285 142
+ 1279 1
+ 1039 5
= 1304 1305
+ 1011 5
+ 1307 1
+ 1165 5
= 1308 1309
all 1310
spec 29 59 179
spec 1311 1 1312
spec 1306 5 1313
refl 1283
law 1315
subst 1303 1282 1287 1314 1316
subst 1286 1288 1250 1302 1317
addS 60 5
law 1319
subst 1281 1283 1250 1318 1320
= 1276 636
refl 1274
law 1323
subst 1322 58 60 179 1324
subst 1277 1278 1250 1321 1325
mulS 6 1
law 1327
subst 1273 1274 1250 1326 1328
intro 1329
gen 1330
mp 1253 1271 1331
gen 1332
mp 63 1248 1333
intro 1334
* 51 142
= 1336 142
imp 56 1337
all 1338
* 51 0
= 1340 0
ind 56
mul0 51
law 1343
mp 1341 1342 1344
* 51 6
= 1346 1
+ 55 51
* 51 5
+ 1349 51
= 1350 1
+ 55 0
s 1352
+ 1349 0
s 1354
= 1355 1
s 55
s 1349
= 1358 142
refl 1357
law 1360
subst 1359 55 1 179 1361
= 1355 142
add0 55
law 1364
refl 1353
law 1366
subst 1363 1352 55 1365 1367
subst 1356 1357 142 1362 1368
addS 55 0
law 1370
subst 1351 1353 142 1369 1371
mulS 51 1
law 1373
subst 1347 1348 142 1372 1374
intro 1375
gen 1376
mp 1339 1345 1377
mp 57 1335 1378
intro 1379
* 5 51
= 1381 1
+ 983 1
+ 990 5
= 1384 1
= 1384 13
refl 1383
law 1387
subst 1386 983 0 995 1388
subst 1385 2 1 970 1389
mulS 1 0
law 1391
subst 1382 1383 1 1390 1392
gen 1393
mp 54 1380 1394
intro 1395
* 0 142
= 1397 0
imp 49 1398
all 1399
* 0 0
= 1401 0
ind 49
mul0 0
law 1404
mp 1402 1403 1405
* 0 6
= 1407 1
+ 48 0
+ 1219 0
= 1410 1
add0 48
law 1412
subst 1411 48 0 179 1413
mulS 0 1
law 1415
subst 1408 1409 0 1414 1416
intro 1417
gen 1418
mp 1400 1406 1419
mp 50 1396 1420
intro 1421
= 103 25
= 102 17
imp 1423 1424
= 199 8
= 187 5
imp 1426 1427
all 1428
spec 40 17 179
spec 1429 5 1430
spec 1425 1 1431
= 323 1
= 744 1
spec 14 5 374
subst 1434 13 8 1435 179
subst 1433 42 8 1436 787
mp 36 1432 1437
intro 1438
gen 1439
gen 1440
gen 1441
mp 47 1422 1442
intro 1443
+ 17 142
= 1445 630
imp 1446 37
imp 38 1447
all 1448
= 381 379
imp 1450 94
ind 38
subst 960 379 1 385 179
subst 259 381 1 1453 653
intro 1454
mp 1451 1452 1455
= 739 9
inj 25 8
law 1458
+ 102 6
= 1460 1
subst 1461 630 9 1200 179
= 1 1460
addS 17 1
law 1464
refl 1445
law 1466
subst 1463 1445 739 1465 1467
subst 742 1445 9 1462 1468
mp 1457 1459 1469
mp 36 179 1470
intro 1471
intro 1472
gen 1473
mp 1449 1456 1474
gen 1475
gen 1476
mp 41 1444 1477
intro 1478
+ 102 18
= 1480 1
+ 1070 5
= 1482 1
+ 910 1
+ 17 102
+ 1485 1
+ 17 103
= 1486 1487
spec 896 17 897
spec 1488 1 1489
= 1482 13
spec 755 5 756
refl 19
law 1493
subst 1491 18 910 1492 1494
subst 1483 1484 31 1490 1495
= 1 1482
+ 1070 1
+ 102 25
= 1498 1499
= 869 847
all 1501
spec 23 17 179
spec 1502 5 1503
spec 1500 1 1504
subst 1497 19 20 1505 1494
subst 1481 19 31 1496 1506
gen 1507
gen 1508
gen 1509
mp 35 1479 1510
intro 1511
+ 17 13
+ 323 17
= 1 1514
spec 1502 1 1503
spec 895 5 1516
refl 26
law 1518
subst 1515 26 1513 1517 1519
= 1480 103
refl 20
law 1522
subst 1521 8 13 664 1523
subst 1481 1513 26 1520 1524
subst 1483 20 26 1525 1505
gen 1526
gen 1527
gen 1528
mp 30 1512 1529
intro 1530
+ 18 142
+ 17 630
= 1532 1533
imp 21 1534
all 1535
+ 8 0
+ 5 379
= 1537 1538
ind 21
+ 18 0
= 1541 1
= 18 25
= 1 381
refl 379
law 1545
subst 1544 379 1 385 1546
refl 8
law 1548
subst 1543 1 379 1547 1549
add0 8
law 1551
subst 1542 8 1538 1550 1552
mp 1539 1540 1553
+ 1070 6
= 1555 1
s 19
s 1482
= 1558 1
s 20
s 1480
= 1561 1
+ 17 9
+ 102 1150
= 1564 103
= 1 644
subst 1566 630 9 1200 712
refl 1563
law 1568
subst 1565 9 630 1567 1569
= 1 1564
addS 17 8
law 1572
subst 1571 1563 1560 1573 1569
subst 1562 1563 1533 1570 1574
= 1558 142
refl 1557
law 1577
subst 1576 19 20 179 1578
subst 1559 1560 1533 1575 1579
addS 18 1
law 1581
subst 1556 1557 1533 1580 1582
intro 1583
gen 1584
mp 1536 1554 1585
gen 1586
gen 1587
mp 24 1531 1588
intro 1589
+ 142 5
= 630 1591
imp 14 1592
all 1593
= 379 2
ind 14
+ 0 5
= 1 1597
refl 2
law 1599
subst 1598 2 1 970 1600
subst 958 1 2 1601 385
mp 1595 1596 1602
= 1150 1
s 13
+ 6 17
= 1 1606
spec 11 1 179
spec 10 5 1608
refl 1591
law 1610
subst 1607 1591 1605 1609 1611
= 1150 142
refl 9
law 1614
subst 1613 8 13 179 1615
subst 1604 1605 1591 1612 1616
subst 645 9 1591 1617 1200
intro 1618
gen 1619
mp 1594 1603 1620
gen 1621
mp 16 1590 1622
intro 1623
+ 6 142
s 630
= 1625 1626
imp 10 1627
all 1628
+ 142 0
= 1630 380
ind 10
+ 6 0
= 1633 1
subst 564 1 379 1547 589
add0 142
law 1636
subst 1634 142 380 1635 1637
mp 1631 1632 1638
+ 117 6
= 1640 1
s 7
s 646
= 1643 1
s 9
s 1150
= 1646 142
refl 1645
law 1648
subst 1647 9 630 1567 1649
= 1643 142
refl 1642
law 1652
subst 1651 7 9 179 1653
subst 1644 1645 1626 1650 1654
addS 6 1
law 1656
subst 1641 1642 1626 1655 1657
intro 1658
gen 1659
mp 1629 1639 1660
gen 1661
mp 12 1624 1662
intro 1663
+ 0 142
= 1665 142
imp 3 1666
all 1667
+ 0 0
= 1669 0
ind 3
add0 0
law 1672
mp 1670 1671 1673
+ 0 6
= 1675 1
s 2
s 1597
= 1678 142
refl 1677
law 1680
subst 1679 2 1 179 1681
addS 0 1
law 1683
subst 1676 1677 142 1682 1684
intro 1685
gen 1686
mp 1668 1674 1687
mp 4 1664 1688"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 3
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 3 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (n2 = n1)) → ((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = (Nat.succ n1))) → False)) → False) → ((n2 = n0) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) → (n2 = n1)) ∧ ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = (Nat.succ n1)))) → ((n2 = n0) → False))))) :=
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
