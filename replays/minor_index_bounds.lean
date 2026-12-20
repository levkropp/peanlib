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
v n1
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n3
s 9
+ 10 1
= 11 0
imp 12 5
all 13
imp 14 5
v n2
= 3 16
imp 15 17
= 2 9
imp 19 5
all 20
imp 21 5
s 16
= 3 23
imp 22 24
imp 25 5
imp 18 26
imp 27 5
= 11 3
imp 29 5
all 30
imp 31 5
+ 23 1
s 3
= 33 34
imp 35 5
all 36
imp 37 5
imp 32 38
imp 38 32
imp 40 5
imp 39 41
imp 42 5
imp 28 43
imp 8 44
all 45
all 46
all 47
all 48"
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
+ 5 25
= 20 26
all 27
all 28
all 29
= 25 8
= 17 5
imp 31 32
all 33
all 34
all 35
= 2 5
bot
imp 37 38
all 39
imp 40 38
all 41
= 8 6
imp 43 38
all 44
imp 45 38
all 46
= 5 1
= 25 5
imp 49 38
all 50
imp 51 38
imp 48 52
all 53
all 54
v n3
+ 56 1
= 57 17
imp 58 38
all 59
imp 60 38
= 57 5
imp 62 38
all 63
imp 64 38
imp 52 65
imp 61 66
all 67
all 68
all 69
+ 56 5
+ 71 1
= 72 18
imp 73 38
all 74
imp 75 38
imp 76 61
all 77
all 78
all 79
s 17
+ 81 1
= 82 6
imp 83 38
all 84
imp 85 38
imp 52 86
all 87
all 88
= 1 0
imp 90 38
s 1
= 5 92
imp 93 38
all 94
imp 95 38
imp 91 96
all 97
imp 52 38
= 8 17
imp 100 38
all 101
imp 102 38
imp 99 103
all 104
all 105
imp 48 38
= 82 5
imp 108 38
all 109
imp 110 38
imp 107 111
imp 52 112
all 113
all 114
= 7 17
imp 116 38
all 117
imp 118 38
imp 99 119
all 120
all 121
imp 111 38
imp 123 103
all 124
all 125
imp 86 52
all 127
all 128
s 56
+ 130 1
v n4
= 131 132
imp 133 38
all 134
imp 135 38
imp 136 38
= 131 5
imp 138 38
all 139
imp 140 38
imp 141 86
imp 86 141
imp 143 38
imp 142 144
imp 145 38
hyp
+ 132 1
= 148 56
imp 149 38
all 150
imp 151 38
= 7 81
imp 153 38
all 154
imp 155 38
= 1 17
= 5 17
imp 136 158
= 5 81
imp 152 160
imp 161 38
imp 159 162
mp 161 147 147
intro 164
intro 165
mp 163 147 166
intro 167
dne 168
mp 152 169 147
refl 5
law 171
subst 157 5 81 170 172
s 132
+ 174 1
= 175 5
imp 176 38
all 177
imp 178 38
s 174
+ 180 1
= 181 6
imp 182 38
all 183
imp 184 38
imp 179 185
spec 88 81 147
spec 186 1 187
mp 141 188 147
subst 156 81 5 173 189
intro 190
mp 142 147 191
s 130
+ 193 1
= 194 6
imp 195 38
all 196
imp 197 38
imp 185 179
spec 128 81 147
spec 199 1 200
subst 156 5 81 170 147
mp 198 201 202
intro 203
mp 143 192 204
intro 205
intro 206
imp 179 38
= 8 132
imp 209 38
all 210
imp 211 38
imp 208 212
spec 125 17 147
spec 213 56 214
mp 137 215 147
mp 152 207 216
mp 146 147 217
intro 218
mp 159 147 147
intro 220
intro 221
mp 163 147 222
intro 223
dne 224
mp 136 225 147
subst 157 5 17 226 172
= 175 17
imp 228 38
all 229
imp 230 38
imp 52 179
imp 231 232
v n5
s 234
+ 235 1
= 236 17
imp 237 38
all 238
imp 239 38
= 236 5
imp 241 38
all 242
imp 243 38
imp 52 244
imp 240 245
all 246
spec 69 81 147
spec 247 1 248
spec 233 92 249
mp 141 250 147
spec 46 1 147
mp 46 251 252
subst 156 17 5 227 253
intro 254
mp 142 147 255
= 148 5
imp 257 38
all 258
imp 259 38
= 175 234
imp 261 38
all 262
imp 263 38
+ 234 1
= 265 5
imp 266 38
all 267
imp 268 38
imp 269 179
imp 264 270
spec 247 56 248
spec 271 1 272
mp 136 273 147
mp 260 274 147
intro 275
mp 143 256 276
intro 277
mp 146 147 278
intro 279
mp 137 219 280
intro 281
dne 282
intro 283
intro 284
gen 285
gen 286
gen 287
gen 288
intro 289
s 0
+ 17 291
+ 292 1
+ 5 291
= 293 294
imp 295 38
all 296
imp 297 38
+ 132 5
+ 299 1
= 300 18
imp 301 38
all 302
imp 303 38
= 148 17
imp 305 38
all 306
imp 307 38
imp 304 308
all 309
spec 79 5 147
spec 310 1 311
spec 77 291 312
= 82 294
imp 314 38
all 315
imp 316 38
= 293 81
imp 318 38
all 319
imp 320 38
+ 56 291
+ 322 1
= 323 130
imp 324 38
all 325
imp 326 38
= 323 5
imp 328 38
all 329
imp 330 38
imp 141 331
imp 327 332
+ 1 291
+ 132 291
+ 335 1
= 336 17
imp 337 38
all 338
imp 339 38
= 336 5
imp 341 38
all 342
imp 343 38
imp 52 344
imp 340 345
all 346
spec 69 294 147
spec 347 6 348
spec 333 334 349
= 294 6
= 292 1
imp 352 331
spec 54 294 147
spec 353 6 354
+ 291 5
= 1 81
= 81 1
+ 1 17
= 25 359
spec 15 5 147
spec 360 291 361
= 1 292
+ 5 0
s 364
+ 17 0
s 366
= 367 92
add0 5
law 369
refl 365
law 371
subst 368 364 5 370 372
addS 5 0
law 374
subst 352 365 6 373 375
refl 294
law 377
subst 363 294 6 376 378
subst 358 294 356 362 379
refl 6
law 381
subst 357 6 356 380 382
subst 352 356 6 383 362
mp 351 355 384
mp 321 350 385
= 7 294
imp 387 38
all 388
imp 389 38
= 131 81
imp 391 38
all 392
imp 393 38
imp 111 141
imp 394 395
all 233
spec 69 6 147
spec 397 92 398
spec 396 334 399
mp 86 400 147
= 92 334
= 6 1
imp 403 111
spec 54 92 147
spec 404 334 405
+ 291 1
= 1 294
spec 15 1 147
spec 14 291 409
refl 334
law 411
subst 408 334 407 410 412
= 294 1
+ 1 0
s 415
= 365 92
add0 1
law 418
refl 416
law 420
subst 417 415 1 419 421
addS 1 0
law 423
subst 414 416 92 422 424
subst 408 334 92 425 412
subst 403 334 407 410 426
subst 403 407 334 413 427
mp 402 406 428
mp 390 401 429
mp 317 386 430
mp 298 313 431
intro 432
gen 433
gen 434
mp 129 290 435
intro 436
imp 103 38
spec 121 1 147
spec 120 5 439
mp 438 440 147
mp 111 147 441
intro 442
dne 443
intro 444
gen 445
gen 446
mp 126 437 447
intro 448
= 1 5
imp 450 38
spec 114 1 147
spec 113 5 452
imp 65 38
= 8 56
imp 455 38
all 456
imp 457 38
imp 454 458
spec 105 5 147
spec 459 1 460
mp 99 461 147
mp 103 453 462
= 17 1
imp 464 65
spec 54 5 147
spec 465 1 466
refl 1
law 468
subst 450 1 5 147 469
mp 48 467 470
mp 52 147 471
intro 472
mp 451 463 473
intro 474
gen 475
gen 476
mp 122 449 477
intro 478
= 131 17
imp 480 38
all 481
imp 482 38
spec 97 1 147
mp 91 484 147
= 175 56
imp 486 38
all 487
imp 488 38
spec 487 1 147
+ 174 5
= 491 1
= 1 56
+ 132 17
= 1 494
refl 71
law 496
subst 495 71 17 147 497
refl 17
law 499
subst 493 17 71 498 500
= 491 148
subst 157 5 92 147 172
+ 1 56
+ 291 504
+ 56 92
+ 132 6
= 1 507
= 507 1
+ 56 407
+ 132 356
= 511 1
+ 291 57
+ 291 299
= 514 407
+ 1 132
= 148 516
spec 15 56 147
spec 517 1 518
refl 513
law 520
subst 515 57 504 519 521
+ 132 407
+ 291 148
= 523 524
+ 234 8
+ 5 265
= 526 527
all 528
spec 29 56 147
spec 529 291 530
spec 525 1 531
subst 512 513 505 522 532
= 507 148
refl 506
law 535
subst 534 92 407 427 536
subst 509 510 505 533 537
subst 508 506 505 538 536
+ 291 56
+ 540 1
+ 291 132
+ 542 5
= 543 1
+ 542 1
= 545 524
+ 356 1
+ 291 8
= 547 548
all 549
spec 23 291 147
spec 550 56 551
spec 546 1 552
subst 544 513 505 522 553
= 491 13
= 174 1
spec 517 291 518
= 1 335
= 335 1
+ 56 0
s 560
+ 132 0
s 562
= 563 92
add0 56
law 565
refl 561
law 567
subst 564 560 56 566 568
addS 56 0
law 570
subst 559 561 130 569 571
refl 322
law 573
subst 558 322 130 572 574
subst 556 322 540 557 575
refl 131
law 577
subst 555 130 540 576 578
subst 492 541 505 554 579
subst 492 505 506 539 580
subst 502 92 5 503 581
subst 492 71 17 501 582
mp 480 490 583
intro 584
mp 489 147 585
intro 586
gen 587
mp 95 485 588
intro 589
dne 590
mp 483 147 591
intro 592
= 56 1
= 56 57
subst 450 1 0 147 469
= 1 560
add0 17
law 598
refl 366
law 600
subst 597 366 17 599 601
subst 595 0 1 596 602
subst 594 25 5 147 603
mp 32 147 604
intro 605
dne 606
mp 483 147 607
intro 608
mp 91 593 609
intro 610
dne 611
mp 483 147 612
intro 613
gen 614
mp 51 147 615
intro 616
dne 617
intro 618
intro 619
gen 620
gen 621
mp 115 479 622
intro 623
= 8 81
imp 625 38
all 626
imp 627 38
imp 123 628
all 629
imp 105 630
all 631
imp 41 38
= 8 0
imp 634 38
all 635
imp 636 38
imp 633 637
all 638
ind 105
spec 41 1 147
mp 41 147 641
intro 642
dne 643
intro 644
gen 645
mp 639 640 646
= 25 130
imp 648 38
all 649
imp 650 38
= 8 174
imp 652 38
all 653
imp 654 38
spec 88 1 147
spec 87 17 656
imp 260 38
imp 658 212
spec 659 1 147
= 175 6
imp 661 38
all 662
imp 663 38
imp 260 664
spec 88 17 147
spec 665 1 666
mp 65 667 147
subst 179 92 5 503 668
mp 483 147 669
intro 670
mp 454 660 671
mp 458 657 672
subst 655 92 5 503 673
mp 651 147 674
intro 675
gen 676
mp 95 485 677
intro 678
dne 679
mp 628 147 680
intro 681
= 8 130
imp 683 38
all 684
imp 685 38
spec 41 6 147
subst 686 0 1 596 687
mp 628 147 688
intro 689
mp 91 682 690
intro 691
dne 692
intro 693
gen 694
intro 695
gen 696
mp 632 647 697
mp 106 624 698
intro 699
= 92 0
imp 701 38
= 6 92
imp 703 38
all 704
imp 705 38
imp 702 706
imp 97 707
all 708
= 0 0
imp 710 38
= 0 92
imp 712 38
all 713
imp 714 38
imp 711 715
ind 97
refl 0
law 718
mp 710 147 719
intro 720
dne 721
intro 722
mp 716 717 723
= 92 92
spec 704 1 147
refl 92
law 727
mp 725 726 728
intro 729
intro 730
intro 731
gen 732
mp 709 724 733
mp 98 700 734
intro 735
spec 392 1 147
+ 130 5
= 738 92
= 1 71
refl 25
law 741
subst 740 25 5 147 742
subst 157 5 25 743 172
= 738 1
+ 291 359
s 25
s 71
= 1 748
= 748 1
+ 359 291
+ 5 56
+ 752 291
= 753 1
+ 291 17
+ 1 755
+ 5 407
= 757 548
spec 29 1 147
spec 28 291 759
spec 758 17 760
+ 1 292
+ 5 322
= 763 8
= 57 504
spec 15 17 147
spec 765 291 766
refl 762
law 768
subst 764 292 755 767 769
+ 752 1
+ 5 57
= 771 772
spec 23 1 147
spec 22 17 774
spec 773 291 775
subst 754 762 756 770 776
subst 754 756 746 761 777
s 359
= 1 753
+ 359 0
s 781
+ 752 0
s 783
= 784 92
add0 359
law 786
refl 782
law 788
subst 785 781 359 787 789
addS 359 0
law 791
subst 754 782 779 790 792
refl 751
law 794
subst 780 751 779 793 795
= 748 92
spec 765 1 766
refl 747
law 799
subst 797 25 359 798 800
subst 750 779 751 796 801
subst 750 751 746 778 802
subst 749 747 746 803 800
+ 755 1
+ 540 5
= 806 1
+ 291 25
+ 291 71
= 809 407
refl 808
law 811
subst 810 25 359 798 812
= 541 513
spec 550 17 551
spec 814 1 815
subst 807 808 746 813 816
= 738 13
= 130 1
= 1 322
= 322 1
= 561 92
refl 367
law 823
subst 822 366 17 599 824
addS 17 0
law 826
subst 821 367 81 825 827
refl 292
law 829
subst 820 292 81 828 830
subst 819 292 755 767 831
refl 82
law 833
subst 818 81 755 832 834
subst 745 805 746 817 835
subst 745 746 747 804 836
subst 739 25 5 744 837
mp 83 737 838
intro 839
mp 394 147 840
intro 841
gen 842
mp 51 147 843
intro 844
dne 845
intro 846
gen 847
gen 848
mp 89 736 849
intro 850
spec 150 1 147
+ 57 5
= 853 18
= 300 57
= 299 56
imp 855 856
+ 234 17
+ 858 1
= 859 8
= 858 5
imp 860 861
all 862
spec 35 57 147
spec 863 17 864
spec 857 5 865
+ 299 17
= 867 1
+ 1 752
+ 494 5
= 1 870
= 870 1
+ 17 132
+ 873 5
= 874 1
+ 5 504
+ 56 8
= 877 772
all 878
spec 29 5 147
spec 879 1 880
spec 27 56 881
+ 17 299
= 883 25
refl 772
law 885
subst 884 57 504 519 886
+ 873 1
+ 17 148
= 888 889
= 72 877
all 891
spec 23 5 147
spec 892 56 893
spec 890 1 894
subst 875 772 876 887 895
subst 875 876 869 882 896
= 870 13
spec 517 5 518
refl 72
law 900
subst 898 71 752 899 901
subst 872 771 869 897 902
subst 871 72 869 903 901
+ 504 5
+ 5 132
+ 906 17
= 907 1
+ 1 71
+ 5 494
= 910 8
refl 909
law 912
subst 911 71 752 899 913
+ 906 1
+ 5 148
= 915 916
spec 22 56 774
spec 917 5 918
subst 908 909 869 914 919
= 867 359
refl 853
law 922
subst 921 57 504 519 923
subst 868 905 869 920 924
subst 868 869 72 904 925
subst 868 72 18 147 926
mp 854 866 927
mp 58 852 928
intro 929
mp 152 147 930
intro 931
gen 932
mp 75 147 933
intro 934
dne 935
intro 936
gen 937
gen 938
gen 939
mp 80 851 940
intro 941
= 265 56
imp 943 38
all 944
imp 945 38
+ 132 8
= 947 17
spec 944 8 147
+ 234 18
= 950 1
= 1 299
refl 57
law 953
subst 952 57 17 147 954
subst 493 17 57 955 500
= 950 13
= 1 132
= 1 858
refl 299
law 960
subst 959 299 56 147 961
refl 56
law 963
subst 958 56 299 962 964
+ 1 906
+ 858 5
= 1 967
= 967 1
+ 17 234
+ 970 5
= 971 1
+ 5 516
spec 27 132 881
+ 234 5
+ 17 975
= 976 25
+ 1 234
= 265 978
spec 15 132 147
spec 979 1 980
refl 916
law 982
subst 977 148 516 981 983
+ 970 1
+ 17 265
= 985 986
spec 892 132 893
spec 987 1 988
subst 972 916 973 984 989
subst 972 973 966 974 990
= 967 13
spec 979 5 980
refl 300
law 994
subst 992 299 906 993 995
subst 969 915 966 991 996
subst 968 300 966 997 995
+ 132 13
+ 5 17
+ 234 1000
= 1001 1
+ 1 299
+ 5 858
= 1004 8
refl 1003
law 1006
subst 1005 299 906 993 1007
v n6
+ 1009 8
+ 1009 1
+ 5 1011
= 1010 1012
all 1013
spec 29 132 147
spec 1014 1 1015
spec 528 5 1016
subst 1002 1003 966 1008 1017
= 950 265
spec 360 1 361
refl 947
law 1021
subst 1019 8 13 1020 1022
subst 951 999 966 1018 1023
subst 951 966 300 998 1024
subst 957 299 56 965 1025
subst 951 57 17 956 1026
mp 948 949 1027
intro 1028
mp 946 147 1029
intro 1030
gen 1031
mp 60 147 1032
intro 1033
dne 1034
mp 308 147 1035
intro 1036
gen 1037
mp 60 147 1038
intro 1039
dne 1040
intro 1041
intro 1042
gen 1043
gen 1044
gen 1045
mp 70 942 1046
intro 1047
= 364 1
spec 50 0 147
= 366 1
subst 1051 5 1 147 370
mp 1049 1050 1052
intro 1053
intro 1054
gen 1055
gen 1056
mp 55 1048 1057
intro 1058
= 334 92
spec 44 291 147
= 1 6
subst 1062 92 407 427 728
subst 414 407 92 1063 410
mp 1060 1061 1064
intro 1065
gen 1066
mp 47 1059 1067
intro 1068
spec 39 1 147
spec 3 1 147
mp 3 1070 1071
intro 1072
gen 1073
mp 42 1069 1074
intro 1075
+ 17 92
+ 5 92
= 1077 1078
imp 1079 32
imp 33 1080
all 1081
= 364 415
imp 1083 48
ind 33
subst 1051 415 1 419 147
= 1 366
refl 364
law 1088
subst 1087 364 5 370 1089
subst 464 364 1 1086 1090
intro 1091
mp 1084 1085 1092
= 747 9
inj 25 8
law 1095
+ 56 6
= 1097 1
addS 5 1
law 1099
subst 1098 1078 9 1100 147
= 1 1097
addS 17 1
law 1103
refl 1077
law 1105
subst 1102 1077 747 1104 1106
subst 750 1077 9 1101 1107
mp 1094 1096 1108
mp 31 147 1109
intro 1110
intro 1111
gen 1112
mp 1082 1093 1113
gen 1114
gen 1115
mp 36 1076 1116
intro 1117
+ 56 18
= 1119 1
+ 56 17
+ 1121 5
= 1122 1
+ 1000 1
+ 17 56
+ 1125 1
+ 17 57
= 1126 1127
spec 892 17 893
spec 1128 1 1129
= 1122 13
spec 765 5 766
refl 19
law 1133
subst 1131 18 1000 1132 1134
subst 1123 1124 26 1130 1135
= 1 1122
+ 1121 1
+ 56 25
= 1138 1139
= 300 947
all 1141
spec 23 17 147
spec 1142 5 1143
spec 1140 1 1144
subst 1137 19 20 1145 1134
subst 1120 19 26 1136 1146
gen 1147
gen 1148
gen 1149
mp 30 1118 1150
intro 1151
+ 18 92
+ 17 1078
= 1153 1154
imp 21 1155
all 1156
+ 8 0
+ 5 415
= 1158 1159
ind 21
+ 18 0
= 1162 1
= 18 25
= 1 364
refl 415
law 1166
subst 1165 415 1 419 1167
refl 8
law 1169
subst 1164 1 415 1168 1170
add0 8
law 1172
subst 1163 8 1159 1171 1173
mp 1160 1161 1174
+ 1121 6
= 1176 1
s 19
s 1122
= 1179 1
s 20
s 1119
= 1182 1
+ 17 9
s 18
+ 56 1185
= 1186 57
+ 17 6
= 1 1188
refl 1078
law 1190
subst 1189 1078 9 1100 1191
refl 1184
law 1193
subst 1187 9 1078 1192 1194
= 1 1186
addS 17 8
law 1197
subst 1196 1184 1181 1198 1194
subst 1183 1184 1154 1195 1199
= 1179 92
refl 1178
law 1202
subst 1201 19 20 147 1203
subst 1180 1181 1154 1200 1204
addS 18 1
law 1206
subst 1177 1178 1154 1205 1207
intro 1208
gen 1209
mp 1157 1175 1210
gen 1211
gen 1212
mp 24 1152 1213
intro 1214
+ 92 5
= 1078 1216
imp 14 1217
all 1218
= 415 2
ind 14
+ 0 5
= 1 1222
refl 2
law 1224
subst 1223 2 1 1071 1225
subst 1049 1 2 1226 419
mp 1220 1221 1227
= 1188 1
= 1185 1
s 13
+ 6 17
= 1 1232
spec 11 1 147
spec 10 5 1234
refl 1216
law 1236
subst 1233 1216 1231 1235 1237
= 1185 92
refl 9
law 1240
subst 1239 8 13 147 1241
subst 1230 1231 1216 1238 1242
subst 1229 9 1216 1243 1100
intro 1244
gen 1245
mp 1219 1228 1246
gen 1247
mp 16 1215 1248
intro 1249
+ 6 92
s 1078
= 1251 1252
imp 10 1253
all 1254
+ 92 0
= 1256 416
ind 10
+ 6 0
= 1259 1
subst 703 1 415 1168 728
add0 92
law 1262
subst 1260 92 416 1261 1263
mp 1257 1258 1264
+ 81 6
= 1266 1
s 7
+ 81 5
s 1269
= 1270 1
s 9
s 1185
= 1273 92
refl 1272
law 1275
subst 1274 9 1078 1192 1276
= 1270 92
refl 1268
law 1279
subst 1278 7 9 147 1280
subst 1271 1272 1252 1277 1281
addS 6 1
law 1283
subst 1267 1268 1252 1282 1284
intro 1285
gen 1286
mp 1255 1265 1287
gen 1288
mp 12 1250 1289
intro 1290
+ 0 92
= 1292 92
imp 3 1293
all 1294
+ 0 0
= 1296 0
ind 3
add0 0
law 1299
mp 1297 1298 1300
+ 0 6
= 1302 1
s 2
s 1222
= 1305 92
refl 1304
law 1307
subst 1306 2 1 147 1308
addS 0 1
law 1310
subst 1303 1304 92 1309 1311
intro 1312
gen 1313
mp 1295 1301 1314
mp 4 1291 1315"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((n0 + n4) = n3) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n0) → False)) → False) → (n2 = n1)) → ((((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → (n2 = (Nat.succ n1))) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (Nat.succ n3)) → False)) → False)) → ((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (Nat.succ n3)) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n3) → False)) → False)) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, ((n0 + n4) = n3)) → ((((∃ n4 : Nat, (((Nat.succ n1) + n4) = n0)) → (n2 = n1)) ∧ ((∃ n4 : Nat, ((n0 + n4) = n1)) → (n2 = (Nat.succ n1)))) → (((∃ n4 : Nat, (((Nat.succ n1) + n4) = n3)) → (∃ n4 : Nat, (((Nat.succ n2) + n4) = (Nat.succ n3)))) ∧ ((∃ n4 : Nat, (((Nat.succ n2) + n4) = (Nat.succ n3))) → (∃ n4 : Nat, (((Nat.succ n1) + n4) = n3)))))))))) :=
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
