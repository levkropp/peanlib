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
  peanis_table% "v n0
v n1
= 0 1
bot
imp 2 3
s 1
+ 5 0
v n3
= 6 7
imp 8 3
all 9
imp 10 3
= 1 0
imp 11 12
+ 7 0
= 14 1
imp 15 3
all 16
imp 17 3
s 0
= 1 19
imp 18 20
imp 21 3
imp 13 22
imp 23 3
imp 24 3
all 25
imp 26 3
imp 4 27
all 28
all 29"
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
+ 1 17
= 37 13
imp 38 32
all 39
all 40
all 41
= 2 5
bot
imp 43 44
all 45
imp 46 44
all 47
= 5 1
= 25 5
imp 50 44
all 51
imp 52 44
imp 49 53
all 54
all 55
v n3
+ 57 1
= 58 17
imp 59 44
all 60
imp 61 44
= 58 5
imp 63 44
all 64
imp 65 44
imp 53 66
imp 62 67
all 68
all 69
all 70
+ 57 5
+ 72 1
= 73 18
imp 74 44
all 75
imp 76 44
imp 77 62
all 78
all 79
all 80
s 17
+ 82 1
= 83 6
imp 84 44
all 85
imp 86 44
imp 53 87
all 88
all 89
= 7 5
imp 91 44
all 92
imp 93 44
imp 94 44
all 95
= 83 5
imp 97 44
all 98
imp 99 44
imp 49 44
imp 100 101
all 102
all 103
= 1 0
imp 105 44
s 1
= 5 107
imp 108 44
all 109
imp 110 44
imp 106 111
all 112
imp 53 44
= 8 17
imp 115 44
all 116
imp 117 44
imp 114 118
all 119
all 120
imp 101 100
imp 53 122
all 123
all 124
= 7 17
imp 126 44
all 127
imp 128 44
imp 114 129
all 130
all 131
imp 100 44
imp 133 118
all 134
all 135
s 0
+ 137 1
= 138 5
imp 139 44
all 140
imp 141 44
imp 142 111
all 143
imp 87 53
all 145
all 146
imp 129 44
= 7 57
imp 149 44
all 150
imp 151 44
imp 152 49
imp 66 108
imp 154 44
imp 153 155
imp 156 44
imp 157 44
all 158
imp 159 44
hyp
spec 143 1 161
= 138 82
imp 163 44
all 164
imp 165 44
s 57
= 138 167
imp 168 44
all 169
imp 170 44
+ 167 1
= 172 5
imp 173 44
all 174
imp 175 44
imp 176 142
imp 171 177
= 138 17
imp 179 44
all 180
imp 181 44
imp 53 142
imp 182 183
all 184
spec 70 137 161
spec 185 6 186
spec 178 1 187
= 2 17
imp 189 44
all 190
imp 191 44
= 138 6
imp 193 44
all 194
imp 195 44
imp 47 196
spec 89 0 161
spec 197 5 198
spec 47 5 161
mp 192 199 200
mp 166 188 201
mp 100 202 161
mp 142 162 203
v n4
= 7 205
imp 206 44
all 207
imp 208 44
= 17 1
imp 209 210
+ 205 1
= 212 5
imp 213 44
all 214
imp 215 44
= 17 107
imp 216 217
imp 218 44
imp 211 219
imp 220 44
imp 221 44
all 222
imp 223 44
spec 222 1 161
= 83 205
imp 226 44
all 227
imp 228 44
= 1 5
imp 229 230
= 212 17
imp 232 44
all 233
imp 234 44
= 1 6
imp 235 236
imp 237 44
imp 231 238
imp 239 44
= 1 17
refl 5
law 242
subst 241 5 107 161 243
= 107 107
imp 66 245
= 107 1
imp 152 247
spec 95 1 161
imp 216 100
imp 229 250
= 172 17
imp 252 44
all 253
imp 254 44
imp 53 176
imp 255 256
all 257
spec 70 107 161
spec 258 17 259
spec 251 1 260
mp 152 261 161
mp 66 262 161
mp 94 249 263
intro 264
dne 265
intro 266
mp 248 161 267
refl 107
law 269
intro 270
mp 246 268 271
intro 272
subst 240 107 5 244 273
mp 157 225 274
intro 275
intro 276
= 172 6
imp 278 44
all 279
imp 280 44
s 205
+ 282 1
= 283 6
imp 284 44
all 285
imp 286 44
imp 287 216
spec 146 17 161
spec 288 1 289
= 283 5
imp 291 44
all 292
imp 293 44
subst 294 5 107 161 161
mp 281 290 295
mp 66 277 296
mp 224 161 297
intro 298
gen 299
mp 110 204 300
intro 301
dne 302
intro 303
imp 210 44
imp 305 176
imp 66 306
spec 124 5 161
spec 307 1 308
spec 135 1 161
spec 134 5 310
mp 148 311 161
mp 53 309 312
subst 241 5 1 161 243
mp 230 161 314
intro 315
mp 101 313 316
mp 100 304 317
mp 160 161 318
intro 319
= 1 1
imp 129 321
= 1 107
imp 53 323
imp 324 44
imp 322 325
imp 326 44
spec 158 1 161
refl 1
law 329
intro 330
mp 322 161 331
= 83 57
imp 333 44
all 334
imp 335 44
imp 66 100
imp 336 337
spec 258 5 259
spec 338 1 339
mp 129 340 161
mp 53 341 161
mp 94 249 342
intro 343
dne 344
intro 345
mp 324 332 346
intro 347
mp 327 328 348
intro 349
mp 160 161 350
intro 351
mp 148 320 352
intro 353
dne 354
intro 355
gen 356
gen 357
intro 358
+ 17 137
+ 360 1
+ 5 137
= 361 362
imp 363 44
all 364
imp 365 44
+ 205 5
+ 367 1
= 368 18
imp 369 44
all 370
imp 371 44
imp 372 235
all 373
spec 80 5 161
spec 374 1 375
spec 78 137 376
= 83 362
imp 378 44
all 379
imp 380 44
= 361 82
imp 382 44
all 383
imp 384 44
+ 57 137
+ 386 1
= 387 167
imp 388 44
all 389
imp 390 44
= 387 5
imp 392 44
all 393
imp 394 44
imp 176 395
imp 391 396
+ 1 137
+ 205 137
+ 399 1
= 400 17
imp 401 44
all 402
imp 403 44
= 400 5
imp 405 44
all 406
imp 407 44
imp 53 408
imp 404 409
all 410
spec 70 362 161
spec 411 6 412
spec 397 398 413
= 362 6
= 360 1
imp 416 395
spec 55 362 161
spec 417 6 418
+ 137 5
= 1 82
= 82 1
= 25 37
spec 15 5 161
spec 423 137 424
= 1 360
+ 5 0
s 427
+ 17 0
s 429
= 430 107
add0 5
law 432
refl 428
law 434
subst 431 427 5 433 435
addS 5 0
law 437
subst 416 428 6 436 438
refl 362
law 440
subst 426 362 6 439 441
subst 422 362 420 425 442
refl 6
law 444
subst 421 6 420 443 445
subst 416 420 6 446 425
mp 415 419 447
mp 385 414 448
= 7 362
imp 450 44
all 451
imp 452 44
= 172 82
imp 454 44
all 455
imp 456 44
imp 100 176
imp 457 458
= 283 17
imp 460 44
all 461
imp 462 44
imp 53 294
imp 463 464
all 465
spec 70 6 161
spec 466 107 467
spec 459 398 468
mp 87 469 161
= 107 398
= 6 1
imp 472 100
spec 55 107 161
spec 473 398 474
= 1 362
spec 15 1 161
spec 14 137 477
refl 398
law 479
subst 476 398 138 478 480
= 362 1
+ 1 0
s 483
= 428 107
add0 1
law 486
refl 484
law 488
subst 485 483 1 487 489
addS 1 0
law 491
subst 482 484 107 490 492
subst 476 398 107 493 480
subst 472 398 138 478 494
subst 472 138 398 481 495
mp 471 475 496
mp 453 470 497
mp 381 449 498
mp 366 377 499
intro 500
gen 501
gen 502
mp 147 359 503
intro 504
spec 112 1 161
= 0 1
imp 507 44
imp 142 508
spec 103 0 161
spec 509 1 510
mp 142 511 161
subst 230 1 0 161 330
mp 507 512 513
intro 514
mp 106 506 515
intro 516
gen 517
mp 144 505 518
intro 519
imp 118 44
spec 131 1 161
spec 130 5 522
mp 521 523 161
mp 100 161 524
intro 525
dne 526
intro 527
gen 528
gen 529
mp 136 520 530
intro 531
imp 230 44
spec 124 1 161
spec 123 5 534
imp 66 44
= 8 57
imp 537 44
all 538
imp 539 44
imp 536 540
spec 120 5 161
spec 541 1 542
mp 114 543 161
mp 118 535 544
imp 210 66
spec 55 5 161
spec 546 1 547
subst 230 1 5 161 330
mp 49 548 549
mp 53 161 550
intro 551
mp 533 545 552
intro 553
gen 554
gen 555
mp 132 532 556
intro 557
mp 106 506 161
= 283 57
imp 560 44
all 561
imp 562 44
spec 561 1 161
+ 282 5
= 565 1
= 1 57
+ 205 17
= 1 568
refl 72
law 570
subst 569 72 17 161 571
refl 17
law 573
subst 567 17 72 572 574
= 565 212
+ 1 57
+ 137 577
+ 57 107
+ 205 6
= 1 580
= 580 1
+ 57 138
+ 205 420
= 584 1
+ 137 58
+ 137 367
= 587 138
+ 1 205
= 212 589
spec 15 57 161
spec 590 1 591
refl 586
law 593
subst 588 58 577 592 594
+ 205 138
+ 137 212
= 596 597
v n5
+ 599 8
+ 599 1
+ 5 601
= 600 602
all 603
spec 29 57 161
spec 604 137 605
spec 598 1 606
subst 585 586 578 595 607
= 580 212
refl 579
law 610
subst 609 107 138 495 611
subst 582 583 578 608 612
subst 581 579 578 613 611
+ 137 57
+ 615 1
+ 137 205
+ 617 5
= 618 1
+ 617 1
= 620 597
+ 420 1
+ 137 8
= 622 623
all 624
spec 23 137 161
spec 625 57 626
spec 621 1 627
subst 619 586 578 595 628
= 565 13
= 282 1
spec 590 137 591
= 1 399
= 399 1
+ 57 0
s 635
+ 205 0
s 637
= 638 107
add0 57
law 640
refl 636
law 642
subst 639 635 57 641 643
addS 57 0
law 645
subst 634 636 167 644 646
refl 386
law 648
subst 633 386 167 647 649
subst 631 386 615 632 650
refl 172
law 652
subst 630 167 615 651 653
subst 566 616 578 629 654
subst 566 578 579 614 655
subst 576 107 5 244 656
subst 566 72 17 575 657
mp 252 564 658
intro 659
mp 563 161 660
intro 661
gen 662
mp 110 559 663
intro 664
dne 665
mp 255 161 666
intro 667
= 57 1
= 57 58
= 1 635
add0 17
law 672
refl 429
law 674
subst 671 429 17 673 675
subst 670 0 1 513 676
subst 669 25 5 161 677
mp 32 161 678
intro 679
dne 680
mp 255 161 681
intro 682
mp 106 668 683
intro 684
dne 685
mp 255 161 686
intro 687
gen 688
mp 52 161 689
intro 690
dne 691
intro 692
intro 693
gen 694
gen 695
mp 125 558 696
intro 697
= 8 82
imp 699 44
all 700
imp 701 44
imp 133 702
all 703
imp 120 704
all 705
imp 47 44
= 8 0
imp 708 44
all 709
imp 710 44
imp 707 711
all 712
ind 120
spec 47 1 161
mp 47 161 715
intro 716
dne 717
intro 718
gen 719
mp 713 714 720
= 25 167
imp 722 44
all 723
imp 724 44
= 8 282
imp 726 44
all 727
imp 728 44
spec 89 1 161
spec 88 17 730
imp 216 44
= 8 205
imp 733 44
all 734
imp 735 44
imp 732 736
spec 737 1 161
imp 216 287
spec 89 17 161
spec 739 1 740
mp 66 741 161
subst 294 107 5 244 742
mp 255 161 743
intro 744
mp 536 738 745
mp 540 731 746
subst 729 107 5 244 747
mp 725 161 748
intro 749
gen 750
mp 110 559 751
intro 752
dne 753
mp 702 161 754
intro 755
= 8 167
imp 757 44
all 758
imp 759 44
spec 47 6 161
subst 760 0 1 513 761
mp 702 161 762
intro 763
mp 106 756 764
intro 765
dne 766
intro 767
gen 768
intro 769
gen 770
mp 706 721 771
mp 121 698 772
intro 773
= 107 0
imp 775 44
= 6 107
imp 777 44
all 778
imp 779 44
imp 776 780
imp 112 781
all 782
= 0 0
imp 784 44
= 0 107
imp 786 44
all 787
imp 788 44
imp 785 789
ind 112
refl 0
law 792
mp 784 161 793
intro 794
dne 795
intro 796
mp 790 791 797
spec 778 1 161
mp 245 799 270
intro 800
intro 801
intro 802
gen 803
mp 783 798 804
mp 113 774 805
intro 806
= 83 17
imp 808 44
all 809
imp 810 44
spec 95 5 161
spec 466 1 467
spec 257 5 813
mp 100 814 161
spec 55 1 161
spec 54 5 816
mp 230 817 314
mp 118 815 818
mp 811 812 819
intro 820
intro 821
gen 822
gen 823
mp 104 807 824
intro 825
nz 1
law 827
+ 5 107
= 829 427
+ 1 6
= 831 483
= 6 0
imp 832 833
+ 1 82
= 835 13
= 82 5
imp 836 837
all 838
spec 41 107 161
spec 839 0 840
spec 834 5 841
+ 17 6
= 843 1
+ 82 5
= 845 1
= 1 429
refl 427
law 848
subst 847 427 5 433 849
subst 846 5 427 850 161
+ 137 13
= 1 845
+ 137 17
+ 854 5
= 855 1
+ 137 18
= 857 138
spec 423 1 424
refl 623
law 860
subst 858 8 13 859 861
+ 854 1
+ 137 25
= 863 864
spec 625 5 626
spec 865 1 866
subst 856 623 852 862 867
= 845 13
refl 7
law 870
subst 869 6 420 443 871
subst 846 622 852 868 872
subst 853 7 852 873 871
+ 5 138
+ 17 420
= 876 1
+ 17 138
= 878 864
+ 57 8
+ 5 58
= 880 881
all 882
spec 29 5 161
spec 883 137 884
spec 879 1 885
subst 877 623 852 862 886
= 843 25
refl 829
law 889
subst 888 107 138 495 890
subst 844 875 852 887 891
subst 844 852 7 874 892
subst 844 7 427 851 893
mp 830 842 894
mp 775 828 895
mp 44 161 896
intro 897
gen 898
mp 93 161 899
intro 900
dne 901
intro 902
gen 903
mp 96 826 904
intro 905
spec 455 1 161
+ 167 5
= 908 107
= 1 72
refl 25
law 911
subst 910 25 5 161 912
subst 241 5 25 913 243
= 908 1
+ 137 37
s 25
s 72
= 1 918
= 918 1
+ 37 137
+ 5 57
+ 922 137
= 923 1
+ 1 854
= 875 623
spec 29 1 161
spec 28 137 927
spec 926 17 928
+ 1 360
+ 5 386
= 931 8
= 58 577
spec 15 17 161
spec 933 137 934
refl 930
law 936
subst 932 360 854 935 937
+ 922 1
= 939 881
spec 23 1 161
spec 22 17 941
spec 940 137 942
subst 924 930 925 938 943
subst 924 925 916 929 944
s 37
= 1 923
+ 37 0
s 948
+ 922 0
s 950
= 951 107
add0 37
law 953
refl 949
law 955
subst 952 948 37 954 956
addS 37 0
law 958
subst 924 949 946 957 959
refl 921
law 961
subst 947 921 946 960 962
= 918 107
spec 933 1 934
refl 917
law 966
subst 964 25 37 965 967
subst 920 946 921 963 968
subst 920 921 916 945 969
subst 919 917 916 970 967
+ 615 5
= 972 1
+ 137 72
= 974 138
refl 864
law 976
subst 975 25 37 965 977
= 616 586
spec 625 17 626
spec 979 1 980
subst 973 864 916 978 981
= 908 13
= 167 1
= 1 386
= 386 1
= 636 107
refl 430
law 988
subst 987 429 17 673 989
addS 17 0
law 991
subst 986 430 82 990 992
refl 360
law 994
subst 985 360 82 993 995
subst 984 360 854 935 996
refl 83
law 998
subst 983 82 854 997 999
subst 915 863 916 982 1000
subst 915 916 917 971 1001
subst 909 25 5 914 1002
mp 84 907 1003
intro 1004
mp 457 161 1005
intro 1006
gen 1007
mp 52 161 1008
intro 1009
dne 1010
intro 1011
gen 1012
gen 1013
mp 90 906 1014
intro 1015
= 212 57
imp 1017 44
all 1018
imp 1019 44
spec 1018 1 161
+ 58 5
= 1022 18
= 368 58
= 367 57
imp 1024 1025
+ 599 17
+ 1027 1
= 1028 8
= 1027 5
imp 1029 1030
all 1031
spec 35 58 161
spec 1032 17 1033
spec 1026 5 1034
+ 367 17
= 1036 1
+ 1 922
+ 568 5
= 1 1039
= 1039 1
+ 17 205
+ 1042 5
= 1043 1
+ 5 577
spec 883 1 884
spec 27 57 1046
+ 17 367
= 1048 25
refl 881
law 1050
subst 1049 58 577 592 1051
+ 1042 1
+ 17 212
= 1053 1054
= 73 880
all 1056
spec 23 5 161
spec 1057 57 1058
spec 1055 1 1059
subst 1044 881 1045 1052 1060
subst 1044 1045 1038 1047 1061
= 1039 13
spec 590 5 591
refl 73
law 1065
subst 1063 72 922 1064 1066
subst 1041 939 1038 1062 1067
subst 1040 73 1038 1068 1066
+ 577 5
+ 5 205
+ 1071 17
= 1072 1
+ 1 72
+ 5 568
= 1075 8
refl 1074
law 1077
subst 1076 72 922 1064 1078
+ 1071 1
+ 5 212
= 1080 1081
spec 22 57 941
spec 1082 5 1083
subst 1073 1074 1038 1079 1084
= 1036 37
refl 1022
law 1087
subst 1086 58 577 592 1088
subst 1037 1070 1038 1085 1089
subst 1037 1038 73 1069 1090
subst 1037 73 18 161 1091
mp 1023 1035 1092
mp 59 1021 1093
intro 1094
mp 1020 161 1095
intro 1096
gen 1097
mp 76 161 1098
intro 1099
dne 1100
intro 1101
gen 1102
gen 1103
gen 1104
mp 81 1016 1105
intro 1106
= 601 57
imp 1108 44
all 1109
imp 1110 44
+ 205 8
= 1112 17
spec 1109 8 161
+ 599 18
= 1115 1
= 1 367
refl 58
law 1118
subst 1117 58 17 161 1119
subst 567 17 58 1120 574
= 1115 13
= 1 205
= 1 1027
refl 367
law 1125
subst 1124 367 57 161 1126
refl 57
law 1128
subst 1123 57 367 1127 1129
+ 1 1071
+ 1027 5
= 1 1132
= 1132 1
+ 17 599
+ 1135 5
= 1136 1
+ 5 589
spec 27 205 1046
+ 599 5
+ 17 1140
= 1141 25
+ 1 599
= 601 1143
spec 15 205 161
spec 1144 1 1145
refl 1081
law 1147
subst 1142 212 589 1146 1148
+ 1135 1
+ 17 601
= 1150 1151
spec 1057 205 1058
spec 1152 1 1153
subst 1137 1081 1138 1149 1154
subst 1137 1138 1131 1139 1155
= 1132 13
spec 1144 5 1145
refl 368
law 1159
subst 1157 367 1071 1158 1160
subst 1134 1080 1131 1156 1161
subst 1133 368 1131 1162 1160
+ 205 13
+ 5 17
+ 599 1165
= 1166 1
+ 1 367
+ 5 1027
= 1169 8
refl 1168
law 1171
subst 1170 367 1071 1158 1172
v n6
+ 1174 8
+ 1174 1
+ 5 1176
= 1175 1177
all 1178
spec 29 205 161
spec 1179 1 1180
spec 603 5 1181
subst 1167 1168 1131 1173 1182
= 1115 601
refl 1112
law 1185
subst 1184 8 13 859 1186
subst 1116 1164 1131 1183 1187
subst 1116 1131 368 1163 1188
subst 1122 367 57 1130 1189
subst 1116 58 17 1121 1190
mp 1113 1114 1191
intro 1192
mp 1111 161 1193
intro 1194
gen 1195
mp 61 161 1196
intro 1197
dne 1198
mp 235 161 1199
intro 1200
gen 1201
mp 61 161 1202
intro 1203
dne 1204
intro 1205
intro 1206
gen 1207
gen 1208
gen 1209
mp 71 1107 1210
intro 1211
= 427 1
spec 51 0 161
= 429 1
subst 1215 5 1 161 433
mp 1213 1214 1216
intro 1217
intro 1218
gen 1219
gen 1220
mp 56 1212 1221
intro 1222
spec 45 1 161
spec 3 1 161
mp 3 1224 1225
intro 1226
gen 1227
mp 48 1223 1228
intro 1229
= 58 25
= 57 17
imp 1231 1232
= 212 8
= 205 5
imp 1234 1235
all 1236
spec 35 17 161
spec 1237 5 1238
spec 1233 1 1239
= 72 1
= 922 1
spec 14 5 477
subst 1242 13 8 1243 161
subst 1241 37 8 1244 965
mp 31 1240 1245
intro 1246
gen 1247
gen 1248
gen 1249
mp 42 1230 1250
intro 1251
+ 17 107
= 1253 829
imp 1254 32
imp 33 1255
all 1256
= 427 483
imp 1258 49
ind 33
subst 1215 483 1 487 161
subst 210 427 1 1261 850
intro 1262
mp 1259 1260 1263
= 917 9
inj 25 8
law 1266
+ 57 6
= 1268 1
addS 5 1
law 1270
subst 1269 829 9 1271 161
= 1 1268
addS 17 1
law 1274
refl 1253
law 1276
subst 1273 1253 917 1275 1277
subst 920 1253 9 1272 1278
mp 1265 1267 1279
mp 31 161 1280
intro 1281
intro 1282
gen 1283
mp 1257 1264 1284
gen 1285
gen 1286
mp 36 1252 1287
intro 1288
+ 57 18
= 1290 1
+ 57 17
+ 1292 5
= 1293 1
+ 1165 1
+ 17 57
+ 1296 1
+ 17 58
= 1297 1298
spec 1057 17 1058
spec 1299 1 1300
= 1293 13
spec 933 5 934
refl 19
law 1304
subst 1302 18 1165 1303 1305
subst 1294 1295 26 1301 1306
= 1 1293
+ 1292 1
+ 57 25
= 1309 1310
= 368 1112
all 1312
spec 23 17 161
spec 1313 5 1314
spec 1311 1 1315
subst 1308 19 20 1316 1305
subst 1291 19 26 1307 1317
gen 1318
gen 1319
gen 1320
mp 30 1289 1321
intro 1322
+ 18 107
+ 17 829
= 1324 1325
imp 21 1326
all 1327
+ 8 0
+ 5 483
= 1329 1330
ind 21
+ 18 0
= 1333 1
= 18 25
= 1 427
refl 483
law 1337
subst 1336 483 1 487 1338
refl 8
law 1340
subst 1335 1 483 1339 1341
add0 8
law 1343
subst 1334 8 1330 1342 1344
mp 1331 1332 1345
+ 1292 6
= 1347 1
s 19
s 1293
= 1350 1
s 20
s 1290
= 1353 1
+ 17 9
s 18
+ 57 1356
= 1357 58
= 1 843
subst 1359 829 9 1271 890
refl 1355
law 1361
subst 1358 9 829 1360 1362
= 1 1357
addS 17 8
law 1365
subst 1364 1355 1352 1366 1362
subst 1354 1355 1325 1363 1367
= 1350 107
refl 1349
law 1370
subst 1369 19 20 161 1371
subst 1351 1352 1325 1368 1372
addS 18 1
law 1374
subst 1348 1349 1325 1373 1375
intro 1376
gen 1377
mp 1328 1346 1378
gen 1379
gen 1380
mp 24 1323 1381
intro 1382
+ 107 5
= 829 1384
imp 14 1385
all 1386
= 483 2
ind 14
+ 0 5
= 1 1390
refl 2
law 1392
subst 1391 2 1 1225 1393
subst 1213 1 2 1394 487
mp 1388 1389 1395
= 1356 1
s 13
+ 6 17
= 1 1399
spec 11 1 161
spec 10 5 1401
refl 1384
law 1403
subst 1400 1384 1398 1402 1404
= 1356 107
refl 9
law 1407
subst 1406 8 13 161 1408
subst 1397 1398 1384 1405 1409
subst 844 9 1384 1410 1271
intro 1411
gen 1412
mp 1387 1396 1413
gen 1414
mp 16 1383 1415
intro 1416
+ 6 107
s 829
= 1418 1419
imp 10 1420
all 1421
+ 107 0
= 1423 484
ind 10
+ 6 0
= 1426 1
subst 777 1 483 1339 270
add0 107
law 1429
subst 1427 107 484 1428 1430
mp 1424 1425 1431
+ 82 6
= 1433 1
s 7
s 845
= 1436 1
s 9
s 1356
= 1439 107
refl 1438
law 1441
subst 1440 9 829 1360 1442
= 1436 107
refl 1435
law 1445
subst 1444 7 9 161 1446
subst 1437 1438 1419 1443 1447
addS 6 1
law 1449
subst 1434 1435 1419 1448 1450
intro 1451
gen 1452
mp 1422 1432 1453
gen 1454
mp 12 1417 1455
intro 1456
+ 0 107
= 1458 107
imp 3 1459
all 1460
+ 0 0
= 1462 0
ind 3
add0 0
law 1465
mp 1463 1464 1466
+ 0 6
= 1468 1
s 2
s 1390
= 1471 107
refl 1470
law 1473
subst 1472 2 1 161 1474
addS 0 1
law 1476
subst 1469 1470 107 1475 1477
intro 1478
gen 1479
mp 1461 1467 1480
mp 4 1457 1481"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n1 = n0) → False) → ((∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (n1 = n2)) → ((((∀ n3 : Nat, (((n0 + n3) = n2) → False)) → False) → (n1 = (Nat.succ n2))) → False)) → False) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n1 = n0) → False) → (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → (n1 = n2)) ∧ ((∃ n3 : Nat, ((n0 + n3) = n2)) → (n1 = (Nat.succ n2)))))))) :=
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
