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
s 0
v n0
+ 1 2
v n4
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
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
+ 18 2
= 24 4
imp 25 6
all 26
imp 27 6
v n1
= 2 29
imp 28 30
= 13 10
imp 32 6
all 33
imp 34 6
s 29
= 2 36
imp 35 37
imp 38 6
imp 31 39
imp 40 6
= 10 29
imp 41 42
imp 23 43
all 44
all 45
all 46
all 47"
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
= 8 6
imp 94 89
all 95
imp 96 89
all 97
= 5 1
= 25 5
imp 100 89
all 101
imp 102 89
imp 99 103
all 104
all 105
v n3
+ 107 1
= 108 17
imp 109 89
all 110
imp 111 89
= 108 5
imp 113 89
all 114
imp 115 89
imp 103 116
imp 112 117
all 118
all 119
all 120
s 17
+ 122 1
= 123 6
imp 124 89
all 125
imp 126 89
imp 103 127
all 128
all 129
= 7 5
imp 131 89
all 132
imp 133 89
imp 134 89
all 135
= 123 5
imp 137 89
all 138
imp 139 89
imp 99 89
imp 140 141
all 142
all 143
= 1 0
imp 145 89
s 1
= 5 147
imp 148 89
all 149
imp 150 89
imp 146 151
all 152
imp 103 89
= 8 17
imp 155 89
all 156
imp 157 89
imp 154 158
all 159
all 160
imp 141 140
imp 103 162
all 163
all 164
= 7 17
imp 166 89
all 167
imp 168 89
imp 154 169
all 170
all 171
imp 140 89
imp 173 158
all 174
all 175
s 107
+ 177 1
v n4
= 178 179
imp 180 89
all 181
imp 182 89
= 5 122
imp 183 184
= 17 107
= 5 0
imp 186 187
s 179
+ 189 1
= 190 107
imp 191 89
all 192
imp 193 89
= 5 17
imp 194 195
imp 196 89
imp 188 197
imp 198 89
imp 199 89
imp 185 200
imp 201 89
= 1 122
imp 183 203
imp 186 145
= 1 17
imp 194 206
imp 207 89
imp 205 208
imp 209 89
imp 210 89
imp 204 211
imp 212 89
imp 213 99
imp 202 214
all 215
all 216
all 217
all 218
= 123 107
imp 220 89
all 221
imp 222 89
= 1 5
imp 223 224
= 1 6
imp 112 226
imp 227 89
imp 225 228
imp 229 89
= 7 107
imp 231 89
all 232
imp 233 89
= 6 147
imp 234 235
= 6 0
imp 206 237
= 178 5
imp 239 89
all 240
imp 241 89
= 6 1
imp 242 243
imp 244 89
imp 238 245
imp 246 89
imp 247 89
imp 236 248
imp 249 89
imp 230 250
all 251
all 252
all 253
= 122 6
inj 17 5
law 256
= 7 179
imp 258 89
all 259
imp 260 89
imp 261 235
= 1 107
imp 263 237
= 190 5
imp 265 89
all 266
imp 267 89
imp 268 243
imp 269 89
imp 264 270
imp 271 89
imp 272 89
imp 262 273
imp 274 89
= 122 147
imp 261 276
= 122 0
imp 263 278
= 122 1
imp 268 280
imp 281 89
imp 279 282
imp 283 89
imp 284 89
imp 277 285
imp 286 89
v n5
= 123 288
imp 289 89
all 290
imp 291 89
= 177 6
imp 292 293
= 5 179
= 177 0
imp 295 296
s 288
+ 298 1
= 299 17
imp 300 89
all 301
imp 302 89
= 177 5
imp 303 304
imp 305 89
imp 297 306
imp 307 89
imp 308 89
imp 294 309
imp 310 89
imp 292 226
imp 295 145
imp 303 224
imp 314 89
imp 313 315
imp 316 89
imp 317 89
imp 312 318
imp 319 89
= 177 1
imp 320 321
imp 311 322
v n6
= 178 324
imp 325 89
all 326
imp 327 89
imp 328 184
= 17 288
imp 330 187
s 324
+ 332 1
= 333 107
imp 334 89
all 335
imp 336 89
imp 337 195
imp 338 89
imp 331 339
imp 340 89
imp 341 89
imp 329 342
imp 343 89
imp 328 203
imp 330 145
imp 337 206
imp 347 89
imp 346 348
imp 349 89
imp 350 89
imp 345 351
imp 352 89
imp 353 99
imp 344 354
all 355
v n7
= 178 357
imp 358 89
all 359
imp 360 89
imp 361 184
= 17 324
imp 363 187
s 357
+ 365 1
= 366 107
imp 367 89
all 368
imp 369 89
imp 370 195
imp 371 89
imp 364 372
imp 373 89
imp 374 89
imp 362 375
imp 376 89
imp 361 203
imp 363 145
imp 370 206
imp 380 89
imp 379 381
imp 382 89
imp 383 89
imp 378 384
imp 385 89
imp 386 99
imp 377 387
all 388
all 389
hyp
spec 218 107 391
spec 390 1 392
spec 356 122 393
spec 323 6 394
imp 183 206
+ 179 1
= 397 107
imp 398 89
all 399
imp 400 89
imp 401 203
imp 402 89
imp 396 403
imp 404 89
= 190 288
imp 406 89
all 407
imp 408 89
imp 409 263
+ 288 1
= 411 179
imp 412 89
all 413
imp 414 89
= 1 177
imp 415 416
imp 417 89
imp 410 418
imp 419 89
= 7 288
imp 421 89
all 422
imp 423 89
= 177 147
imp 424 425
= 1 179
imp 427 296
= 299 5
imp 429 89
all 430
imp 431 89
imp 432 321
imp 433 89
imp 428 434
imp 435 89
imp 436 89
imp 426 437
imp 438 89
imp 420 439
= 123 324
imp 441 89
all 442
imp 443 89
imp 444 224
+ 324 1
= 446 17
imp 447 89
all 448
imp 449 89
imp 450 226
imp 451 89
imp 445 452
imp 453 89
= 7 324
imp 455 89
all 456
imp 457 89
imp 458 235
= 1 288
imp 460 237
= 333 5
imp 462 89
all 463
imp 464 89
imp 465 243
imp 466 89
imp 461 467
imp 468 89
imp 469 89
imp 459 470
imp 471 89
imp 454 472
all 473
spec 253 107 391
spec 474 17 475
spec 440 1 476
mp 405 477 391
mp 287 395 478
= 123 179
imp 480 89
all 481
imp 482 89
imp 483 224
= 397 17
imp 485 89
all 486
imp 487 89
imp 488 226
imp 489 89
imp 484 490
imp 491 89
= 178 288
imp 493 89
all 494
imp 495 89
imp 496 206
= 411 107
imp 498 89
all 499
imp 500 89
imp 501 203
imp 502 89
imp 497 503
imp 504 89
imp 424 276
imp 427 278
imp 432 280
imp 508 89
imp 507 509
imp 510 89
imp 511 89
imp 506 512
imp 513 89
imp 505 514
spec 474 5 475
spec 515 1 516
mp 492 517 391
mp 275 479 518
mp 255 257 519
intro 520
intro 521
gen 522
gen 523
gen 524
gen 525
intro 526
imp 223 89
= 178 122
imp 529 89
all 530
imp 531 89
mp 227 391 391
intro 533
intro 534
mp 229 391 535
intro 536
dne 537
mp 112 538 391
refl 1
law 540
subst 224 1 6 539 541
= 6 17
imp 543 237
= 6 6
imp 532 545
imp 546 89
imp 544 547
imp 548 89
s 122
+ 550 1
= 551 107
imp 552 89
all 553
imp 554 89
s 6
= 6 556
imp 555 557
= 178 107
imp 559 89
all 560
imp 561 89
spec 135 17 391
= 190 177
imp 564 89
all 565
imp 566 89
imp 242 268
imp 567 568
imp 103 432
imp 303 570
all 571
spec 120 122 391
spec 572 6 573
spec 569 17 574
mp 532 575 391
= 123 550
imp 577 89
all 578
imp 579 89
s 177
= 178 581
imp 582 89
all 583
imp 584 89
+ 581 1
= 586 5
imp 587 89
all 588
imp 589 89
imp 590 242
imp 585 591
= 190 17
imp 593 89
all 594
imp 595 89
imp 103 268
imp 596 597
all 598
spec 120 6 391
spec 599 556 600
spec 592 17 601
spec 97 6 391
mp 580 602 603
mp 555 604 391
mp 223 576 605
mp 562 563 606
intro 607
dne 608
intro 609
mp 558 391 610
= 17 6
= 107 1
imp 613 89
imp 268 614
spec 143 17 391
spec 615 6 616
mp 532 617 391
refl 6
law 619
subst 203 6 17 391 620
mp 612 618 621
intro 622
dne 623
intro 624
mp 544 391 625
intro 620
mp 546 626 627
intro 628
mp 549 611 629
intro 630
subst 287 6 1 542 631
intro 632
= 397 5
imp 634 89
all 635
imp 636 89
= 190 6
imp 638 89
all 639
imp 640 89
imp 637 641
spec 129 17 391
spec 642 5 643
mp 112 644 391
mp 532 633 645
intro 646
imp 242 89
= 8 107
imp 649 89
all 650
imp 651 89
imp 648 652
spec 175 5 391
spec 653 17 654
mp 528 655 391
mp 112 647 656
mp 250 391 657
intro 658
mp 225 391 391
intro 660
intro 661
mp 229 391 662
intro 663
dne 664
mp 223 665 391
subst 224 1 5 666 541
imp 195 237
= 178 17
imp 669 89
all 670
imp 671 89
= 6 5
imp 672 673
imp 674 89
imp 668 675
imp 676 89
imp 223 545
mp 678 391 627
= 17 1
imp 680 89
imp 242 681
spec 143 5 391
spec 682 17 683
mp 223 684 391
mp 195 685 391
intro 686
dne 687
intro 688
mp 668 391 689
= 123 17
imp 691 89
all 692
imp 693 89
spec 135 5 391
imp 637 242
imp 183 696
spec 599 17 600
spec 697 5 698
mp 223 699 391
= 108 177
imp 701 89
all 702
imp 703 89
= 397 189
imp 705 89
all 706
imp 707 89
imp 268 637
imp 708 709
= 411 17
imp 711 89
all 712
imp 713 89
= 411 5
imp 715 89
all 716
imp 717 89
imp 103 718
imp 714 719
all 720
spec 120 17 391
spec 721 122 722
spec 710 5 723
spec 97 17 391
mp 704 724 725
mp 672 726 391
mp 112 700 727
mp 694 695 728
intro 729
dne 730
intro 731
mp 674 690 732
intro 733
mp 677 679 734
intro 735
subst 287 5 1 667 736
mp 250 391 737
intro 738
mp 528 659 739
intro 740
dne 741
intro 742
gen 743
gen 744
gen 745
mp 254 527 746
intro 747
imp 183 89
imp 186 89
mp 194 391 391
subst 224 1 17 751 541
subst 680 17 1 752 751
intro 753
= 107 17
imp 755 89
= 179 1
imp 757 89
imp 758 432
imp 718 759
spec 164 107 391
spec 760 17 761
imp 268 89
= 8 179
imp 764 89
all 765
imp 766 89
imp 763 767
spec 175 17 391
spec 768 107 769
mp 749 770 391
mp 401 762 771
refl 107
law 773
subst 427 107 17 391 774
mp 186 391 775
intro 776
mp 756 772 777
mp 194 754 778
mp 99 391 779
intro 780
mp 186 391 391
subst 224 1 0 782 541
subst 680 0 1 783 782
mp 99 391 784
intro 785
mp 750 781 786
intro 787
dne 788
mp 99 391 789
intro 790
mp 183 391 391
subst 224 1 122 792 541
subst 680 122 1 793 792
mp 99 391 794
intro 795
mp 749 791 796
intro 797
dne 798
intro 799
mp 207 391 391
intro 801
intro 802
mp 209 391 803
intro 804
dne 805
mp 207 800 806
intro 807
mp 205 391 391
intro 809
intro 810
mp 209 391 811
intro 812
dne 813
mp 205 808 814
intro 815
mp 210 391 391
intro 817
intro 818
mp 212 391 819
intro 820
dne 821
mp 210 816 822
intro 823
mp 204 391 391
intro 825
intro 826
mp 212 391 827
intro 828
dne 829
mp 204 824 830
intro 831
mp 213 832 391
intro 833
mp 196 391 391
intro 835
intro 836
mp 198 391 837
intro 838
dne 839
mp 196 834 840
intro 841
mp 188 391 391
intro 843
intro 844
mp 198 391 845
intro 846
dne 847
mp 188 842 848
intro 849
mp 199 391 391
intro 851
intro 852
mp 201 391 853
intro 854
dne 855
mp 199 850 856
intro 857
mp 185 391 391
intro 859
intro 860
mp 201 391 861
intro 862
dne 863
mp 185 858 864
intro 865
mp 202 866 391
intro 867
intro 868
gen 869
gen 870
gen 871
gen 872
mp 219 748 873
intro 874
imp 158 89
spec 171 1 391
spec 170 5 877
mp 876 878 391
mp 140 391 879
intro 880
dne 881
intro 882
gen 883
gen 884
mp 176 875 885
intro 886
imp 224 89
spec 164 1 391
spec 163 5 889
imp 116 89
imp 891 652
spec 160 5 391
spec 892 1 893
mp 154 894 391
mp 158 890 895
imp 680 116
spec 105 5 391
spec 897 1 898
subst 224 1 5 391 541
mp 99 899 900
mp 103 391 901
intro 902
mp 888 896 903
intro 904
gen 905
gen 906
mp 172 887 907
intro 908
spec 152 1 391
mp 146 910 391
spec 192 1 391
+ 189 5
= 913 1
+ 107 5
+ 179 17
= 1 916
refl 915
law 918
subst 917 915 17 391 919
refl 17
law 921
subst 263 17 915 920 922
= 913 397
refl 5
law 925
subst 206 5 147 391 926
+ 1 107
+ 51 928
+ 107 147
+ 179 6
= 1 931
= 931 1
+ 51 1
+ 107 934
+ 51 5
+ 179 936
= 937 1
+ 51 108
+ 179 5
+ 51 940
= 941 934
+ 1 179
= 397 943
spec 15 107 391
spec 944 1 945
refl 939
law 947
subst 942 108 928 946 948
+ 179 934
+ 51 397
= 950 951
+ 288 8
+ 5 411
= 953 954
all 955
spec 34 107 391
spec 956 51 957
spec 952 1 958
subst 938 939 929 949 959
= 931 397
+ 1 51
spec 15 1 391
spec 14 51 963
+ 5 51
= 1 965
= 965 1
+ 1 0
s 968
+ 5 0
s 970
= 971 147
add0 1
law 973
refl 969
law 975
subst 972 968 1 974 976
addS 1 0
law 978
subst 967 969 147 977 979
refl 962
law 981
subst 966 962 147 980 982
subst 243 962 934 964 983
refl 930
law 985
subst 961 147 934 984 986
subst 933 935 929 960 987
subst 932 930 929 988 986
+ 51 107
+ 990 1
+ 51 179
+ 992 5
= 993 1
+ 992 1
= 995 951
+ 936 1
+ 51 8
= 997 998
all 999
spec 23 51 391
spec 1000 107 1001
spec 996 1 1002
subst 994 939 929 949 1003
= 913 13
= 189 1
+ 107 51
spec 944 51 945
+ 179 51
= 1 1009
= 1009 1
+ 107 0
s 1012
+ 179 0
s 1014
= 1015 147
add0 107
law 1017
refl 1013
law 1019
subst 1016 1012 107 1018 1020
addS 107 0
law 1022
subst 1011 1013 177 1021 1023
refl 1007
law 1025
subst 1010 1007 177 1024 1026
subst 1006 1007 990 1008 1027
refl 178
law 1029
subst 1005 177 990 1028 1030
subst 914 991 929 1004 1031
subst 914 929 930 989 1032
subst 924 147 5 927 1033
subst 914 915 17 923 1034
mp 669 912 1035
intro 1036
mp 194 391 1037
intro 1038
gen 1039
mp 150 911 1040
intro 1041
dne 1042
mp 672 391 1043
intro 1044
= 107 108
subst 224 1 0 391 541
= 1 1012
+ 17 0
add0 17
law 1050
refl 1049
law 1052
subst 1048 1049 17 1051 1053
subst 1046 0 1 1047 1054
subst 613 25 5 391 1055
mp 37 391 1056
intro 1057
dne 1058
mp 672 391 1059
intro 1060
mp 146 1045 1061
intro 1062
dne 1063
mp 672 391 1064
intro 1065
gen 1066
mp 102 391 1067
intro 1068
dne 1069
intro 1070
intro 1071
gen 1072
gen 1073
mp 165 909 1074
intro 1075
= 8 122
imp 1077 89
all 1078
imp 1079 89
imp 173 1080
all 1081
imp 160 1082
all 1083
imp 92 89
= 8 0
imp 1086 89
all 1087
imp 1088 89
imp 1085 1089
all 1090
ind 160
spec 92 1 391
mp 92 391 1093
intro 1094
dne 1095
intro 1096
gen 1097
mp 1091 1092 1098
= 25 177
imp 1100 89
all 1101
imp 1102 89
= 8 189
imp 1104 89
all 1105
imp 1106 89
spec 129 1 391
spec 128 17 1108
imp 637 89
imp 1110 767
spec 1111 1 391
spec 642 1 643
mp 116 1113 391
subst 268 147 5 927 1114
mp 672 391 1115
intro 1116
mp 891 1112 1117
mp 652 1109 1118
subst 1107 147 5 927 1119
mp 1103 391 1120
intro 1121
gen 1122
mp 150 911 1123
intro 1124
dne 1125
mp 1080 391 1126
intro 1127
= 8 177
imp 1129 89
all 1130
imp 1131 89
spec 92 6 391
subst 1132 0 1 1047 1133
mp 1080 391 1134
intro 1135
mp 146 1128 1136
intro 1137
dne 1138
intro 1139
gen 1140
intro 1141
gen 1142
mp 1084 1099 1143
mp 161 1076 1144
intro 1145
= 147 0
imp 1147 89
imp 235 89
all 1149
imp 1150 89
imp 1148 1151
imp 152 1152
all 1153
= 0 0
imp 1155 89
= 0 147
imp 1157 89
all 1158
imp 1159 89
imp 1156 1160
ind 152
refl 0
law 1163
mp 1155 391 1164
intro 1165
dne 1166
intro 1167
mp 1161 1162 1168
= 147 147
spec 1149 1 391
refl 147
law 1172
mp 1170 1171 1173
intro 1174
intro 1175
intro 1176
gen 1177
mp 1154 1169 1178
mp 153 1146 1179
intro 1180
imp 103 242
imp 672 1182
spec 599 1 600
spec 1183 5 1184
mp 140 1185 391
spec 105 1 391
spec 104 5 1187
subst 206 5 1 391 926
mp 224 1188 1189
mp 158 1186 1190
mp 694 695 1191
intro 1192
intro 1193
gen 1194
gen 1195
mp 144 1181 1196
intro 1197
nz 1
law 1199
+ 5 147
= 1201 970
+ 1 6
= 1203 968
imp 1204 237
+ 1 122
= 1206 13
= 122 5
imp 1207 1208
all 1209
spec 46 147 391
spec 1210 0 1211
spec 1205 5 1212
+ 17 6
= 1214 1
+ 122 5
= 1216 1
= 1 1049
add0 5
law 1219
refl 970
law 1221
subst 1218 970 5 1220 1222
subst 1217 5 970 1223 391
+ 51 13
= 1 1216
+ 51 17
+ 1227 5
= 1228 1
+ 51 18
= 1230 934
= 25 42
spec 15 5 391
spec 1232 1 1233
refl 998
law 1235
subst 1231 8 13 1234 1236
+ 1227 1
+ 51 25
= 1238 1239
spec 1000 5 1001
spec 1240 1 1241
subst 1229 998 1225 1237 1242
= 1216 13
spec 1232 51 1233
+ 17 51
= 1 1246
= 1246 1
s 1049
= 1249 147
refl 971
law 1251
subst 1250 970 5 1220 1252
addS 5 0
law 1254
subst 1248 971 6 1253 1255
refl 965
law 1257
subst 1247 965 6 1256 1258
subst 280 965 936 1245 1259
refl 7
law 1261
subst 1244 6 936 1260 1262
subst 1217 997 1225 1243 1263
subst 1226 7 1225 1264 1262
+ 5 934
+ 17 936
= 1267 1
+ 17 934
= 1269 1239
+ 107 8
+ 5 108
= 1271 1272
all 1273
spec 34 5 391
spec 1274 51 1275
spec 1270 1 1276
subst 1268 998 1225 1237 1277
= 1214 25
refl 1201
law 1280
subst 1279 147 934 984 1281
subst 1215 1266 1225 1278 1282
subst 1215 1225 7 1265 1283
subst 1215 7 970 1224 1284
mp 1202 1213 1285
mp 1147 1200 1286
mp 89 391 1287
intro 1288
gen 1289
mp 133 391 1290
intro 1291
dne 1292
intro 1293
gen 1294
mp 136 1198 1295
intro 1296
spec 530 1 391
+ 177 5
= 1299 147
= 1 915
refl 25
law 1302
subst 1301 25 5 391 1303
subst 206 5 25 1304 926
= 1299 1
+ 51 42
s 25
s 915
= 1 1309
= 1309 1
+ 42 51
+ 5 107
+ 1313 51
= 1314 1
+ 1 1227
= 1266 998
spec 34 1 391
spec 33 51 1318
spec 1317 17 1319
+ 1 1246
+ 5 1007
= 1322 8
= 108 928
spec 15 17 391
spec 1324 51 1325
refl 1321
law 1327
subst 1323 1246 1227 1326 1328
+ 1313 1
= 1330 1272
spec 23 1 391
spec 22 17 1332
spec 1331 51 1333
subst 1315 1321 1316 1329 1334
subst 1315 1316 1307 1320 1335
s 42
= 1 1314
+ 42 0
s 1339
+ 1313 0
s 1341
= 1342 147
add0 42
law 1344
refl 1340
law 1346
subst 1343 1339 42 1345 1347
addS 42 0
law 1349
subst 1315 1340 1337 1348 1350
refl 1312
law 1352
subst 1338 1312 1337 1351 1353
= 1309 147
spec 1324 1 1325
refl 1308
law 1357
subst 1355 25 42 1356 1358
subst 1311 1337 1312 1354 1359
subst 1311 1312 1307 1336 1360
subst 1310 1308 1307 1361 1358
+ 990 5
= 1363 1
+ 51 915
= 1365 934
refl 1239
law 1367
subst 1366 25 42 1356 1368
= 991 939
spec 1000 17 1001
spec 1370 1 1371
subst 1364 1239 1307 1369 1372
= 1299 13
= 1 1007
= 1007 1
= 1013 147
refl 1249
law 1378
subst 1377 1049 17 1051 1379
addS 17 0
law 1381
subst 1376 1249 122 1380 1382
refl 1246
law 1384
subst 1375 1246 122 1383 1385
subst 321 1246 1227 1326 1386
refl 123
law 1388
subst 1374 122 1227 1387 1389
subst 1306 1238 1307 1373 1390
subst 1306 1307 1308 1362 1391
subst 1300 25 5 1305 1392
mp 124 1298 1393
intro 1394
mp 532 391 1395
intro 1396
gen 1397
mp 102 391 1398
intro 1399
dne 1400
intro 1401
gen 1402
gen 1403
mp 130 1297 1404
intro 1405
+ 179 8
= 1407 17
spec 499 8 391
+ 288 18
= 1410 1
= 1 940
refl 108
law 1413
subst 1412 108 17 391 1414
subst 263 17 108 1415 922
= 1410 13
+ 288 17
= 1 1418
refl 940
law 1420
subst 1419 940 107 391 1421
subst 427 107 940 1422 774
+ 5 179
+ 1 1424
+ 940 1
+ 1418 5
= 1 1427
= 1427 1
+ 1424 1
+ 17 288
+ 1431 5
= 1432 1
+ 5 943
spec 1274 1 1275
spec 32 179 1435
+ 5 397
+ 288 5
+ 17 1438
= 1439 25
+ 1 288
= 411 1441
spec 15 179 391
spec 1442 1 1443
refl 1437
law 1445
subst 1440 397 943 1444 1446
+ 1431 1
+ 17 411
= 1448 1449
+ 915 1
= 1451 1271
all 1452
spec 23 5 391
spec 1453 179 1454
spec 1450 1 1455
subst 1433 1437 1434 1447 1456
subst 1433 1434 1425 1436 1457
= 1427 13
spec 1442 5 1443
refl 1426
law 1461
subst 1459 940 1424 1460 1462
subst 1429 1430 1425 1458 1463
subst 1428 1426 1425 1464 1462
+ 179 13
+ 5 17
+ 288 1467
= 1468 1
+ 1 940
+ 5 1418
= 1471 8
refl 1470
law 1473
subst 1472 940 1424 1460 1474
+ 324 8
+ 5 446
= 1476 1477
all 1478
spec 34 179 391
spec 1479 1 1480
spec 955 5 1481
subst 1469 1470 1425 1475 1482
= 1410 411
refl 1407
law 1485
subst 1484 8 13 1234 1486
subst 1411 1466 1425 1483 1487
subst 1411 1425 1426 1465 1488
subst 1417 940 107 1423 1489
subst 1411 108 17 1416 1490
mp 1408 1409 1491
intro 1492
mp 501 391 1493
intro 1494
gen 1495
mp 111 391 1496
intro 1497
dne 1498
mp 488 391 1499
intro 1500
gen 1501
mp 111 391 1502
intro 1503
dne 1504
intro 1505
intro 1506
gen 1507
gen 1508
gen 1509
mp 121 1406 1510
intro 1511
= 970 1
spec 101 0 391
= 1049 1
subst 1515 5 1 391 1220
mp 1513 1514 1516
intro 1517
intro 1518
gen 1519
gen 1520
mp 106 1512 1521
intro 1522
= 962 147
spec 95 51 391
subst 226 147 934 984 1173
subst 967 934 147 1526 964
mp 1524 1525 1527
intro 1528
gen 1529
mp 98 1523 1530
intro 1531
spec 90 1 391
spec 3 1 391
mp 3 1533 1534
intro 1535
gen 1536
mp 93 1532 1537
intro 1538
* 69 147
* 5 147
* 17 1541
= 1540 1542
imp 84 1543
all 1544
* 59 0
* 1 0
* 5 1547
= 1546 1548
ind 84
* 69 0
= 1551 1
= 0 1
* 5 0
* 17 0
= 1555 70
= 1 1554
mul0 1
law 1558
refl 1547
law 1560
subst 1557 1547 0 1559 1561
refl 1554
law 1563
subst 1556 0 1547 1562 1564
= 1 1555
mul0 5
law 1567
subst 1566 1554 0 1568 1564
subst 1553 1554 1548 1565 1569
mul0 59
law 1571
subst 1552 0 1548 1570 1572
mp 1549 1550 1573
* 107 17
* 1575 6
= 1576 1
+ 82 69
* 1575 5
+ 1579 1575
= 1580 1
+ 83 69
* 107 69
+ 1583 1575
= 1584 1
+ 59 5
* 17 1586
+ 69 17
* 107 1588
* 107 1
= 1589 1590
* 17 6
= 1 1592
mulS 5 1
law 1594
refl 1541
law 1596
subst 1593 1541 1586 1595 1597
refl 1587
law 1599
subst 1591 1586 1541 1598 1600
= 1 1589
+ 69 1
* 107 1603
+ 1583 1590
= 1604 1605
* 179 8
* 179 5
* 179 1
+ 1608 1609
= 1607 1610
all 1611
spec 74 17 391
spec 1612 59 1613
spec 1606 5 1614
subst 1602 1587 1582 1615 1600
subst 1585 1587 1542 1601 1616
+ 1 1575
= 1580 1618
refl 1578
law 1620
subst 1619 82 83 391 1621
subst 1581 1582 1542 1617 1622
mulS 69 1
law 1624
subst 1577 1578 1542 1623 1625
intro 1626
gen 1627
mp 1545 1574 1628
gen 1629
gen 1630
mp 87 1539 1631
intro 1632
+ 107 17
* 1634 5
= 1635 1
* 1 18
* 5 1634
= 1638 1
* 1 17
+ 1640 64
* 5 107
* 5 17
+ 1642 1643
= 1644 1
+ 70 64
* 107 5
+ 1647 1643
+ 1647 1
= 1648 1649
spec 66 1 391
spec 65 5 1651
refl 1646
law 1653
subst 1650 64 59 1652 1654
+ 1 1643
= 1644 1656
spec 65 17 1651
refl 1641
law 1659
subst 1657 1640 70 1658 1660
subst 1645 1646 77 1655 1661
* 5 108
+ 1642 59
= 1663 1664
spec 74 1 391
spec 73 17 1666
spec 1665 5 1667
subst 1639 1641 77 1662 1668
* 1634 1
* 1 1634
= 1670 1671
spec 66 18 391
spec 1672 1 1673
subst 1636 1637 77 1669 1674
gen 1675
gen 1676
gen 1677
mp 81 1633 1678
intro 1679
* 17 1201
* 17 147
+ 69 1682
= 1681 1683
imp 72 1684
all 1685
* 5 968
+ 59 1554
= 1687 1688
ind 72
* 17 970
= 1691 1
= 69 1
+ 59 0
+ 69 0
= 1695 1603
refl 1694
law 1697
subst 1696 0 1554 1569 1698
= 1 1695
add0 59
law 1701
subst 1700 1694 59 1702 1698
subst 1693 1694 1688 1699 1703
= 1691 70
refl 1687
law 1706
subst 1705 968 1 974 1707
subst 1692 59 1688 1704 1708
mp 1689 1690 1709
* 107 1214
= 1711 1
* 17 9
s 18
* 107 1714
= 1715 1
+ 68 17
* 107 18
+ 1718 107
= 1719 1
+ 71 17
+ 1575 1647
+ 1722 107
= 1723 1
+ 70 17
+ 69 1725
+ 1647 107
+ 1575 1727
+ 1575 1
= 1728 1729
* 107 6
= 1 1731
mulS 17 1
law 1733
refl 1682
law 1735
subst 1732 1682 1725 1734 1736
refl 1726
law 1738
subst 1730 1725 1682 1737 1739
+ 1722 1
+ 1575 1649
= 1741 1742
* 179 107
+ 1744 5
+ 1745 1
+ 1744 8
= 1746 1747
all 1748
spec 23 69 391
spec 1749 70 1750
spec 1743 17 1751
subst 1724 1726 1683 1740 1752
= 1719 928
refl 1717
law 1755
subst 1754 68 71 391 1756
subst 1720 1721 1683 1753 1757
mulS 17 8
law 1759
subst 1716 1717 1683 1758 1760
= 1711 1590
addS 5 1
law 1763
refl 1681
law 1765
subst 1762 1201 9 1764 1766
subst 1712 1713 1683 1761 1767
intro 1768
gen 1769
mp 1686 1710 1770
gen 1771
gen 1772
mp 75 1680 1773
intro 1774
* 147 5
= 1541 1776
imp 65 1777
all 1778
= 1547 48
ind 65
= 1554 1
* 0 5
= 1 1783
spec 49 1 391
refl 48
law 1786
subst 1784 48 0 1785 1787
subst 1782 0 48 1788 1559
mp 1780 1781 1789
= 1592 1
= 1588 1
+ 64 5
* 6 17
= 1 1794
spec 62 1 391
spec 61 5 1796
refl 1776
law 1798
subst 1795 1776 1793 1797 1799
= 1588 42
refl 1586
law 1802
subst 1801 59 64 391 1803
subst 1792 1793 1776 1800 1804
subst 1791 1586 1776 1805 1595
intro 1806
gen 1807
mp 1779 1790 1808
gen 1809
mp 67 1775 1810
intro 1811
* 6 147
+ 1541 147
= 1813 1814
imp 61 1815
all 1816
* 147 0
+ 1547 0
= 1818 1819
ind 61
* 6 0
= 1822 1
+ 1554 0
= 1 1824
add0 1547
law 1826
refl 1819
law 1828
subst 1825 1819 1547 1827 1829
subst 1553 1547 1819 1830 1562
mul0 147
law 1832
subst 1823 0 1819 1831 1833
mp 1820 1821 1834
* 122 6
= 1836 1
+ 58 6
* 122 5
+ 1839 122
= 1840 1
+ 60 6
+ 69 5
+ 1843 122
= 1844 1
+ 60 5
s 1846
+ 1843 17
s 1848
= 1849 1
+ 1586 1
s 1851
+ 1588 5
s 1853
= 1854 1
+ 1586 147
+ 1588 6
= 1857 1203
refl 1856
law 1859
subst 1858 1586 1541 1598 1860
= 1 1857
addS 1586 1
law 1863
subst 1862 1856 1852 1864 1860
subst 1855 1856 1814 1861 1865
= 1849 147
+ 1843 1
+ 1603 5
= 1868 1869
+ 1575 5
+ 1871 1
+ 1729 5
= 1872 1873
all 1874
spec 29 59 391
spec 1875 1 1876
spec 1870 5 1877
refl 1847
law 1879
subst 1867 1846 1851 1878 1880
subst 1850 1852 1814 1866 1881
addS 60 5
law 1883
subst 1845 1847 1814 1882 1884
= 1840 1206
refl 1838
law 1887
subst 1886 58 60 391 1888
subst 1841 1842 1814 1885 1889
mulS 6 1
law 1891
subst 1837 1838 1814 1890 1892
intro 1893
gen 1894
mp 1817 1835 1895
gen 1896
mp 63 1812 1897
intro 1898
* 51 147
= 1900 147
imp 56 1901
all 1902
* 51 0
= 1904 0
ind 56
mul0 51
law 1907
mp 1905 1906 1908
* 51 6
= 1910 1
+ 55 51
* 51 5
+ 1913 51
= 1914 1
+ 55 0
s 1916
+ 1913 0
s 1918
= 1919 1
s 55
s 1913
= 1922 147
refl 1921
law 1924
subst 1923 55 1 391 1925
= 1919 147
add0 55
law 1928
refl 1917
law 1930
subst 1927 1916 55 1929 1931
subst 1920 1921 147 1926 1932
addS 55 0
law 1934
subst 1915 1917 147 1933 1935
mulS 51 1
law 1937
subst 1911 1912 147 1936 1938
intro 1939
gen 1940
mp 1903 1909 1941
mp 57 1899 1942
intro 1943
* 5 51
= 1945 1
+ 1547 1
+ 1554 5
= 1948 1
= 1948 13
refl 1947
law 1951
subst 1950 1547 0 1559 1952
subst 1949 2 1 1534 1953
mulS 1 0
law 1955
subst 1946 1947 1 1954 1956
gen 1957
mp 54 1944 1958
intro 1959
* 0 147
= 1961 0
imp 49 1962
all 1963
* 0 0
= 1965 0
ind 49
mul0 0
law 1968
mp 1966 1967 1969
* 0 6
= 1971 1
+ 48 0
+ 1783 0
= 1974 1
add0 48
law 1976
subst 1975 48 0 391 1977
mulS 0 1
law 1979
subst 1972 1973 0 1978 1980
intro 1981
gen 1982
mp 1964 1970 1983
mp 50 1960 1984
intro 1985
= 108 25
imp 1987 755
= 397 8
= 179 5
imp 1989 1990
all 1991
spec 40 17 391
spec 1992 5 1993
spec 1988 1 1994
= 915 1
= 1313 1
spec 14 5 963
subst 1997 13 8 1998 391
subst 1996 42 8 1999 1356
mp 36 1995 2000
intro 2001
gen 2002
gen 2003
gen 2004
mp 47 1986 2005
intro 2006
+ 17 147
= 2008 1201
imp 2009 37
imp 38 2010
all 2011
= 970 968
imp 2013 99
ind 38
subst 1515 968 1 974 391
subst 680 970 1 2016 1223
intro 2017
mp 2014 2015 2018
= 1308 9
inj 25 8
law 2021
+ 107 6
= 2023 1
subst 2024 1201 9 1764 391
= 1 2023
addS 17 1
law 2027
refl 2008
law 2029
subst 2026 2008 1308 2028 2030
subst 1311 2008 9 2025 2031
mp 2020 2022 2032
mp 36 391 2033
intro 2034
intro 2035
gen 2036
mp 2012 2019 2037
gen 2038
gen 2039
mp 41 2007 2040
intro 2041
+ 107 18
= 2043 1
+ 1634 5
= 2045 1
+ 1467 1
+ 17 107
+ 2048 1
+ 17 108
= 2049 2050
spec 1453 17 1454
spec 2051 1 2052
= 2045 13
spec 1324 5 1325
refl 19
law 2056
subst 2054 18 1467 2055 2057
subst 2046 2047 31 2053 2058
= 1 2045
+ 1634 1
+ 107 25
= 2061 2062
= 1426 1407
all 2064
spec 23 17 391
spec 2065 5 2066
spec 2063 1 2067
subst 2060 19 20 2068 2057
subst 2044 19 31 2059 2069
gen 2070
gen 2071
gen 2072
mp 35 2042 2073
intro 2074
+ 17 13
+ 915 17
= 1 2077
spec 2065 1 2066
spec 1452 5 2079
refl 26
law 2081
subst 2078 26 2076 2080 2082
= 2043 108
refl 20
law 2085
subst 2084 8 13 1234 2086
subst 2044 2076 26 2083 2087
subst 2046 20 26 2088 2068
gen 2089
gen 2090
gen 2091
mp 30 2075 2092
intro 2093
+ 18 147
+ 17 1201
= 2095 2096
imp 21 2097
all 2098
+ 8 0
+ 5 968
= 2100 2101
ind 21
+ 18 0
= 2104 1
= 18 25
= 1 970
refl 968
law 2108
subst 2107 968 1 974 2109
refl 8
law 2111
subst 2106 1 968 2110 2112
add0 8
law 2114
subst 2105 8 2101 2113 2115
mp 2102 2103 2116
+ 1634 6
= 2118 1
s 19
s 2045
= 2121 1
s 20
s 2043
= 2124 1
+ 17 9
+ 107 1714
= 2127 108
= 1 1214
subst 2129 1201 9 1764 1281
refl 2126
law 2131
subst 2128 9 1201 2130 2132
= 1 2127
addS 17 8
law 2135
subst 2134 2126 2123 2136 2132
subst 2125 2126 2096 2133 2137
= 2121 147
refl 2120
law 2140
subst 2139 19 20 391 2141
subst 2122 2123 2096 2138 2142
addS 18 1
law 2144
subst 2119 2120 2096 2143 2145
intro 2146
gen 2147
mp 2099 2117 2148
gen 2149
gen 2150
mp 24 2094 2151
intro 2152
+ 147 5
= 1201 2154
imp 14 2155
all 2156
= 968 2
ind 14
+ 0 5
= 1 2160
refl 2
law 2162
subst 2161 2 1 1534 2163
subst 1513 1 2 2164 974
mp 2158 2159 2165
= 1714 1
s 13
+ 6 17
= 1 2169
spec 11 1 391
spec 10 5 2171
refl 2154
law 2173
subst 2170 2154 2168 2172 2174
= 1714 147
refl 9
law 2177
subst 2176 8 13 391 2178
subst 2167 2168 2154 2175 2179
subst 1215 9 2154 2180 1764
intro 2181
gen 2182
mp 2157 2166 2183
gen 2184
mp 16 2153 2185
intro 2186
+ 6 147
s 1201
= 2188 2189
imp 10 2190
all 2191
+ 147 0
= 2193 969
ind 10
+ 6 0
= 2196 1
subst 235 1 968 2110 1173
add0 147
law 2199
subst 2197 147 969 2198 2200
mp 2194 2195 2201
+ 122 6
= 2203 1
s 7
s 1216
= 2206 1
s 9
s 1714
= 2209 147
refl 2208
law 2211
subst 2210 9 1201 2130 2212
= 2206 147
refl 2205
law 2215
subst 2214 7 9 391 2216
subst 2207 2208 2189 2213 2217
addS 6 1
law 2219
subst 2204 2205 2189 2218 2220
intro 2221
gen 2222
mp 2192 2202 2223
gen 2224
mp 12 2187 2225
intro 2226
+ 0 147
= 2228 147
imp 3 2229
all 2230
+ 0 0
= 2232 0
ind 3
add0 0
law 2235
mp 2233 2234 2236
+ 0 6
= 2238 1
s 2
s 2160
= 2241 147
refl 2240
law 2243
subst 2242 2 1 391 2244
addS 0 1
law 2246
subst 2239 2240 147 2245 2247
intro 2248
gen 2249
mp 2231 2237 2250
mp 4 2227 2251"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 6
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 6 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n0) → False)) → False) → (n3 = n1)) → ((((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → (n3 = (Nat.succ n1))) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n0) → False)) → False) → (n3 = n2)) → ((((∀ n4 : Nat, (((n0 + n4) = n2) → False)) → False) → (n3 = (Nat.succ n2))) → False)) → False) → (n1 = n2))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n1) + n4) = n0)) → (n3 = n1)) ∧ ((∃ n4 : Nat, ((n0 + n4) = n1)) → (n3 = (Nat.succ n1)))) → ((((∃ n4 : Nat, (((Nat.succ n2) + n4) = n0)) → (n3 = n2)) ∧ ((∃ n4 : Nat, ((n0 + n4) = n2)) → (n3 = (Nat.succ n2)))) → (n1 = n2))))))) :=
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
