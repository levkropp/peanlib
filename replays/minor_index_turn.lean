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
+ 18 2
= 24 4
imp 25 6
all 26
imp 27 6
s 2
= 18 29
imp 28 30
= 2 0
z
= 18 33
imp 32 34
s 4
+ 36 2
= 37 10
imp 38 6
all 39
imp 40 6
= 18 2
imp 41 42
imp 43 6
imp 35 44
imp 45 6
imp 46 6
imp 31 47
imp 48 6
imp 23 49
all 50
all 51
all 52"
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
= 123 107
imp 177 89
all 178
imp 179 89
imp 180 89
= 7 107
imp 182 89
all 183
imp 184 89
= 6 147
imp 185 186
= 1 17
= 6 0
imp 188 189
s 107
+ 191 1
= 192 5
imp 193 89
all 194
imp 195 89
= 6 1
imp 196 197
imp 198 89
imp 190 199
imp 200 89
imp 201 89
imp 187 202
imp 203 89
hyp
= 192 122
imp 206 89
all 207
imp 208 89
v n4
= 7 210
imp 211 89
all 212
imp 213 89
= 122 147
imp 214 215
= 1 107
= 122 0
imp 217 218
s 210
+ 220 1
= 221 5
imp 222 89
all 223
imp 224 89
= 122 1
imp 225 226
imp 227 89
imp 219 228
imp 229 89
imp 230 89
imp 216 231
imp 232 89
= 1 5
imp 180 234
= 1 6
imp 112 236
imp 237 89
imp 235 238
mp 237 205 205
intro 240
intro 241
mp 239 205 242
intro 243
dne 244
mp 112 245 205
refl 1
law 247
subst 234 1 6 246 248
= 6 17
imp 250 189
= 6 6
imp 209 252
imp 253 89
imp 251 254
imp 255 89
s 122
+ 257 1
= 258 107
imp 259 89
all 260
imp 261 89
s 6
= 6 263
imp 262 264
= 192 107
imp 266 89
all 267
imp 268 89
spec 135 17 205
= 221 191
imp 271 89
all 272
imp 273 89
imp 196 225
imp 274 275
v n5
s 277
+ 278 1
= 279 17
imp 280 89
all 281
imp 282 89
= 279 5
imp 284 89
all 285
imp 286 89
imp 103 287
imp 283 288
all 289
spec 120 122 205
spec 290 6 291
spec 276 17 292
mp 209 293 205
= 123 257
imp 295 89
all 296
imp 297 89
s 191
= 192 299
imp 300 89
all 301
imp 302 89
+ 299 1
= 304 5
imp 305 89
all 306
imp 307 89
imp 308 196
imp 303 309
= 221 17
imp 311 89
all 312
imp 313 89
imp 103 225
imp 314 315
all 316
spec 120 6 205
spec 317 263 318
spec 310 17 319
spec 97 6 205
mp 298 320 321
mp 262 322 205
mp 180 294 323
mp 269 270 324
intro 325
dne 326
intro 327
mp 265 205 328
= 17 6
= 107 1
imp 331 89
imp 225 332
spec 143 17 205
spec 333 6 334
mp 209 335 205
= 1 122
refl 6
law 338
subst 337 6 17 205 339
mp 330 336 340
intro 341
dne 342
intro 343
mp 251 205 344
intro 339
mp 253 345 346
intro 347
mp 256 329 348
intro 349
subst 233 6 1 249 350
intro 351
+ 210 1
= 353 5
imp 354 89
all 355
imp 356 89
= 221 6
imp 358 89
all 359
imp 360 89
imp 357 361
spec 129 17 205
spec 362 5 363
mp 112 364 205
mp 209 352 365
intro 366
imp 196 89
= 8 107
imp 369 89
all 370
imp 371 89
imp 368 372
spec 175 5 205
spec 373 17 374
mp 181 375 205
mp 112 367 376
mp 204 205 377
intro 378
mp 235 205 205
intro 380
intro 381
mp 239 205 382
intro 383
dne 384
mp 180 385 205
subst 234 1 5 386 248
= 5 17
imp 388 189
= 192 17
imp 390 89
all 391
imp 392 89
= 6 5
imp 393 394
imp 395 89
imp 389 396
imp 397 89
imp 180 252
mp 399 205 346
= 17 1
imp 401 89
imp 196 402
spec 143 5 205
spec 403 17 404
mp 180 405 205
mp 388 406 205
intro 407
dne 408
intro 409
mp 389 205 410
= 123 17
imp 412 89
all 413
imp 414 89
spec 135 5 205
= 192 210
imp 417 89
all 418
imp 419 89
imp 357 196
imp 420 421
spec 317 17 318
spec 422 5 423
mp 180 424 205
= 108 191
imp 426 89
all 427
imp 428 89
= 353 220
imp 430 89
all 431
imp 432 89
imp 225 357
imp 433 434
+ 277 1
= 436 17
imp 437 89
all 438
imp 439 89
= 436 5
imp 441 89
all 442
imp 443 89
imp 103 444
imp 440 445
all 446
spec 120 17 205
spec 447 122 448
spec 435 5 449
spec 97 17 205
mp 429 450 451
mp 393 452 205
mp 112 425 453
mp 415 416 454
intro 455
dne 456
intro 457
mp 395 411 458
intro 459
mp 398 400 460
intro 461
subst 233 5 1 387 462
mp 204 205 463
intro 464
mp 181 379 465
intro 466
dne 467
intro 468
gen 469
gen 470
gen 471
intro 472
imp 158 89
spec 171 1 205
spec 170 5 475
mp 474 476 205
mp 140 205 477
intro 478
dne 479
intro 480
gen 481
gen 482
mp 176 473 483
intro 484
imp 234 89
spec 164 1 205
spec 163 5 487
imp 116 89
imp 489 372
spec 160 5 205
spec 490 1 491
mp 154 492 205
mp 158 488 493
imp 401 116
spec 105 5 205
spec 495 1 496
subst 234 1 5 205 248
mp 99 497 498
mp 103 205 499
intro 500
mp 486 494 501
intro 502
gen 503
gen 504
mp 172 485 505
intro 506
spec 152 1 205
mp 146 508 205
= 221 107
imp 510 89
all 511
imp 512 89
spec 511 1 205
+ 220 5
= 515 1
+ 107 5
+ 210 17
= 1 518
refl 517
law 520
subst 519 517 17 205 521
refl 17
law 523
subst 217 17 517 522 524
= 515 353
refl 5
law 527
subst 188 5 147 205 528
+ 1 107
+ 51 530
+ 107 147
+ 210 6
= 1 533
= 533 1
+ 51 1
+ 107 536
+ 51 5
+ 210 538
= 539 1
+ 51 108
+ 210 5
+ 51 542
= 543 536
+ 1 210
= 353 545
spec 15 107 205
spec 546 1 547
refl 541
law 549
subst 544 108 530 548 550
+ 210 536
+ 51 353
= 552 553
+ 277 8
+ 5 436
= 555 556
all 557
spec 34 107 205
spec 558 51 559
spec 554 1 560
subst 540 541 531 551 561
= 533 353
+ 1 51
spec 15 1 205
spec 14 51 565
+ 5 51
= 1 567
= 567 1
+ 1 0
s 570
+ 5 0
s 572
= 573 147
add0 1
law 575
refl 571
law 577
subst 574 570 1 576 578
addS 1 0
law 580
subst 569 571 147 579 581
refl 564
law 583
subst 568 564 147 582 584
subst 197 564 536 566 585
refl 532
law 587
subst 563 147 536 586 588
subst 535 537 531 562 589
subst 534 532 531 590 588
+ 51 107
+ 592 1
+ 51 210
+ 594 5
= 595 1
+ 594 1
= 597 553
+ 538 1
+ 51 8
= 599 600
all 601
spec 23 51 205
spec 602 107 603
spec 598 1 604
subst 596 541 531 551 605
= 515 13
= 220 1
+ 107 51
spec 546 51 547
+ 210 51
= 1 611
= 611 1
+ 107 0
s 614
+ 210 0
s 616
= 617 147
add0 107
law 619
refl 615
law 621
subst 618 614 107 620 622
addS 107 0
law 624
subst 613 615 191 623 625
refl 609
law 627
subst 612 609 191 626 628
subst 608 609 592 610 629
refl 192
law 631
subst 607 191 592 630 632
subst 516 593 531 606 633
subst 516 531 532 591 634
subst 526 147 5 529 635
subst 516 517 17 525 636
mp 390 514 637
intro 638
mp 513 205 639
intro 640
gen 641
mp 150 509 642
intro 643
dne 644
mp 393 205 645
intro 646
= 107 108
subst 234 1 0 205 248
= 1 614
+ 17 0
add0 17
law 652
refl 651
law 654
subst 650 651 17 653 655
subst 648 0 1 649 656
subst 331 25 5 205 657
mp 37 205 658
intro 659
dne 660
mp 393 205 661
intro 662
mp 146 647 663
intro 664
dne 665
mp 393 205 666
intro 667
gen 668
mp 102 205 669
intro 670
dne 671
intro 672
intro 673
gen 674
gen 675
mp 165 507 676
intro 677
= 8 122
imp 679 89
all 680
imp 681 89
imp 173 682
all 683
imp 160 684
all 685
imp 92 89
= 8 0
imp 688 89
all 689
imp 690 89
imp 687 691
all 692
ind 160
spec 92 1 205
mp 92 205 695
intro 696
dne 697
intro 698
gen 699
mp 693 694 700
= 25 191
imp 702 89
all 703
imp 704 89
= 8 220
imp 706 89
all 707
imp 708 89
spec 129 1 205
spec 128 17 710
imp 357 89
= 8 210
imp 713 89
all 714
imp 715 89
imp 712 716
spec 717 1 205
spec 362 1 363
mp 116 719 205
subst 225 147 5 529 720
mp 393 205 721
intro 722
mp 489 718 723
mp 372 711 724
subst 709 147 5 529 725
mp 705 205 726
intro 727
gen 728
mp 150 509 729
intro 730
dne 731
mp 682 205 732
intro 733
= 8 191
imp 735 89
all 736
imp 737 89
spec 92 6 205
subst 738 0 1 649 739
mp 682 205 740
intro 741
mp 146 734 742
intro 743
dne 744
intro 745
gen 746
intro 747
gen 748
mp 686 701 749
mp 161 678 750
intro 751
= 147 0
imp 753 89
imp 186 89
all 755
imp 756 89
imp 754 757
imp 152 758
all 759
= 0 0
imp 761 89
= 0 147
imp 763 89
all 764
imp 765 89
imp 762 766
ind 152
refl 0
law 769
mp 761 205 770
intro 771
dne 772
intro 773
mp 767 768 774
= 147 147
spec 755 1 205
refl 147
law 778
mp 776 777 779
intro 780
intro 781
intro 782
gen 783
mp 760 775 784
mp 153 752 785
intro 786
imp 103 196
imp 393 788
spec 317 1 318
spec 789 5 790
mp 140 791 205
spec 105 1 205
spec 104 5 793
subst 188 5 1 205 528
mp 234 794 795
mp 158 792 796
mp 415 416 797
intro 798
intro 799
gen 800
gen 801
mp 144 787 802
intro 803
nz 1
law 805
+ 5 147
= 807 572
+ 1 6
= 809 570
imp 810 189
+ 1 122
= 812 13
= 122 5
imp 813 814
all 815
spec 46 147 205
spec 816 0 817
spec 811 5 818
+ 17 6
= 820 1
+ 122 5
= 822 1
= 1 651
add0 5
law 825
refl 572
law 827
subst 824 572 5 826 828
subst 823 5 572 829 205
+ 51 13
= 1 822
+ 51 17
+ 833 5
= 834 1
+ 51 18
= 836 536
= 25 42
spec 15 5 205
spec 838 1 839
refl 600
law 841
subst 837 8 13 840 842
+ 833 1
+ 51 25
= 844 845
spec 602 5 603
spec 846 1 847
subst 835 600 831 843 848
= 822 13
spec 838 51 839
+ 17 51
= 1 852
= 852 1
s 651
= 855 147
refl 573
law 857
subst 856 572 5 826 858
addS 5 0
law 860
subst 854 573 6 859 861
refl 567
law 863
subst 853 567 6 862 864
subst 226 567 538 851 865
refl 7
law 867
subst 850 6 538 866 868
subst 823 599 831 849 869
subst 832 7 831 870 868
+ 5 536
+ 17 538
= 873 1
+ 17 536
= 875 845
+ 107 8
+ 5 108
= 877 878
all 879
spec 34 5 205
spec 880 51 881
spec 876 1 882
subst 874 600 831 843 883
= 820 25
refl 807
law 886
subst 885 147 536 586 887
subst 821 872 831 884 888
subst 821 831 7 871 889
subst 821 7 572 830 890
mp 808 819 891
mp 753 806 892
mp 89 205 893
intro 894
gen 895
mp 133 205 896
intro 897
dne 898
intro 899
gen 900
mp 136 804 901
intro 902
spec 207 1 205
+ 191 5
= 905 147
= 1 517
refl 25
law 908
subst 907 25 5 205 909
subst 188 5 25 910 528
= 905 1
+ 51 42
s 25
s 517
= 1 915
= 915 1
+ 42 51
+ 5 107
+ 919 51
= 920 1
+ 1 833
= 872 600
spec 34 1 205
spec 33 51 924
spec 923 17 925
+ 1 852
+ 5 609
= 928 8
= 108 530
spec 15 17 205
spec 930 51 931
refl 927
law 933
subst 929 852 833 932 934
+ 919 1
= 936 878
spec 23 1 205
spec 22 17 938
spec 937 51 939
subst 921 927 922 935 940
subst 921 922 913 926 941
s 42
= 1 920
+ 42 0
s 945
+ 919 0
s 947
= 948 147
add0 42
law 950
refl 946
law 952
subst 949 945 42 951 953
addS 42 0
law 955
subst 921 946 943 954 956
refl 918
law 958
subst 944 918 943 957 959
= 915 147
spec 930 1 931
refl 914
law 963
subst 961 25 42 962 964
subst 917 943 918 960 965
subst 917 918 913 942 966
subst 916 914 913 967 964
+ 592 5
= 969 1
+ 51 517
= 971 536
refl 845
law 973
subst 972 25 42 962 974
= 593 541
spec 602 17 603
spec 976 1 977
subst 970 845 913 975 978
= 905 13
= 191 1
= 1 609
= 609 1
= 615 147
refl 855
law 985
subst 984 651 17 653 986
addS 17 0
law 988
subst 983 855 122 987 989
refl 852
law 991
subst 982 852 122 990 992
subst 981 852 833 932 993
refl 123
law 995
subst 980 122 833 994 996
subst 912 844 913 979 997
subst 912 913 914 968 998
subst 906 25 5 911 999
mp 124 904 1000
intro 1001
mp 209 205 1002
intro 1003
gen 1004
mp 102 205 1005
intro 1006
dne 1007
intro 1008
gen 1009
gen 1010
mp 130 903 1011
intro 1012
= 353 17
imp 1014 89
all 1015
imp 1016 89
= 436 107
imp 1018 89
all 1019
imp 1020 89
+ 210 8
= 1022 17
spec 1019 8 205
+ 277 18
= 1025 1
= 1 542
refl 108
law 1028
subst 1027 108 17 205 1029
subst 217 17 108 1030 524
= 1025 13
= 1 210
+ 277 17
= 1 1034
refl 542
law 1036
subst 1035 542 107 205 1037
refl 107
law 1039
subst 1033 107 542 1038 1040
+ 5 210
+ 1 1042
+ 542 1
+ 1034 5
= 1 1045
= 1045 1
+ 1042 1
+ 17 277
+ 1049 5
= 1050 1
+ 5 545
spec 880 1 881
spec 32 210 1053
+ 5 353
+ 277 5
+ 17 1056
= 1057 25
+ 1 277
= 436 1059
spec 15 210 205
spec 1060 1 1061
refl 1055
law 1063
subst 1058 353 545 1062 1064
+ 1049 1
+ 17 436
= 1066 1067
+ 517 1
= 1069 877
all 1070
spec 23 5 205
spec 1071 210 1072
spec 1068 1 1073
subst 1051 1055 1052 1065 1074
subst 1051 1052 1043 1054 1075
= 1045 13
spec 1060 5 1061
refl 1044
law 1079
subst 1077 542 1042 1078 1080
subst 1047 1048 1043 1076 1081
subst 1046 1044 1043 1082 1080
+ 210 13
+ 5 17
+ 277 1085
= 1086 1
+ 1 542
+ 5 1034
= 1089 8
refl 1088
law 1091
subst 1090 542 1042 1078 1092
v n6
+ 1094 8
+ 1094 1
+ 5 1096
= 1095 1097
all 1098
spec 34 210 205
spec 1099 1 1100
spec 557 5 1101
subst 1087 1088 1043 1093 1102
= 1025 436
refl 1022
law 1105
subst 1104 8 13 840 1106
subst 1026 1084 1043 1103 1107
subst 1026 1043 1044 1083 1108
subst 1032 542 107 1041 1109
subst 1026 108 17 1031 1110
mp 1023 1024 1111
intro 1112
mp 1021 205 1113
intro 1114
gen 1115
mp 111 205 1116
intro 1117
dne 1118
mp 1017 205 1119
intro 1120
gen 1121
mp 111 205 1122
intro 1123
dne 1124
intro 1125
intro 1126
gen 1127
gen 1128
gen 1129
mp 121 1013 1130
intro 1131
= 572 1
spec 101 0 205
= 651 1
subst 1135 5 1 205 826
mp 1133 1134 1136
intro 1137
intro 1138
gen 1139
gen 1140
mp 106 1132 1141
intro 1142
= 564 147
spec 95 51 205
subst 236 147 536 586 779
subst 569 536 147 1146 566
mp 1144 1145 1147
intro 1148
gen 1149
mp 98 1143 1150
intro 1151
spec 90 1 205
spec 3 1 205
mp 3 1153 1154
intro 1155
gen 1156
mp 93 1152 1157
intro 1158
* 69 147
* 5 147
* 17 1161
= 1160 1162
imp 84 1163
all 1164
* 59 0
* 1 0
* 5 1167
= 1166 1168
ind 84
* 69 0
= 1171 1
= 0 1
* 5 0
* 17 0
= 1175 70
= 1 1174
mul0 1
law 1178
refl 1167
law 1180
subst 1177 1167 0 1179 1181
refl 1174
law 1183
subst 1176 0 1167 1182 1184
= 1 1175
mul0 5
law 1187
subst 1186 1174 0 1188 1184
subst 1173 1174 1168 1185 1189
mul0 59
law 1191
subst 1172 0 1168 1190 1192
mp 1169 1170 1193
* 107 17
* 1195 6
= 1196 1
+ 82 69
* 1195 5
+ 1199 1195
= 1200 1
+ 83 69
* 107 69
+ 1203 1195
= 1204 1
+ 59 5
* 17 1206
+ 69 17
* 107 1208
* 107 1
= 1209 1210
* 17 6
= 1 1212
mulS 5 1
law 1214
refl 1161
law 1216
subst 1213 1161 1206 1215 1217
refl 1207
law 1219
subst 1211 1206 1161 1218 1220
= 1 1209
+ 69 1
* 107 1223
+ 1203 1210
= 1224 1225
* 210 8
* 210 5
* 210 1
+ 1228 1229
= 1227 1230
all 1231
spec 74 17 205
spec 1232 59 1233
spec 1226 5 1234
subst 1222 1207 1202 1235 1220
subst 1205 1207 1162 1221 1236
+ 1 1195
= 1200 1238
refl 1198
law 1240
subst 1239 82 83 205 1241
subst 1201 1202 1162 1237 1242
mulS 69 1
law 1244
subst 1197 1198 1162 1243 1245
intro 1246
gen 1247
mp 1165 1194 1248
gen 1249
gen 1250
mp 87 1159 1251
intro 1252
+ 107 17
* 1254 5
= 1255 1
* 1 18
* 5 1254
= 1258 1
* 1 17
+ 1260 64
* 5 107
* 5 17
+ 1262 1263
= 1264 1
+ 70 64
* 107 5
+ 1267 1263
+ 1267 1
= 1268 1269
spec 66 1 205
spec 65 5 1271
refl 1266
law 1273
subst 1270 64 59 1272 1274
+ 1 1263
= 1264 1276
spec 65 17 1271
refl 1261
law 1279
subst 1277 1260 70 1278 1280
subst 1265 1266 77 1275 1281
* 5 108
+ 1262 59
= 1283 1284
spec 74 1 205
spec 73 17 1286
spec 1285 5 1287
subst 1259 1261 77 1282 1288
* 1254 1
* 1 1254
= 1290 1291
spec 66 18 205
spec 1292 1 1293
subst 1256 1257 77 1289 1294
gen 1295
gen 1296
gen 1297
mp 81 1253 1298
intro 1299
* 17 807
* 17 147
+ 69 1302
= 1301 1303
imp 72 1304
all 1305
* 5 570
+ 59 1174
= 1307 1308
ind 72
* 17 572
= 1311 1
= 69 1
+ 59 0
+ 69 0
= 1315 1223
refl 1314
law 1317
subst 1316 0 1174 1189 1318
= 1 1315
add0 59
law 1321
subst 1320 1314 59 1322 1318
subst 1313 1314 1308 1319 1323
= 1311 70
refl 1307
law 1326
subst 1325 570 1 576 1327
subst 1312 59 1308 1324 1328
mp 1309 1310 1329
* 107 820
= 1331 1
* 17 9
s 18
* 107 1334
= 1335 1
+ 68 17
* 107 18
+ 1338 107
= 1339 1
+ 71 17
+ 1195 1267
+ 1342 107
= 1343 1
+ 70 17
+ 69 1345
+ 1267 107
+ 1195 1347
+ 1195 1
= 1348 1349
* 107 6
= 1 1351
mulS 17 1
law 1353
refl 1302
law 1355
subst 1352 1302 1345 1354 1356
refl 1346
law 1358
subst 1350 1345 1302 1357 1359
+ 1342 1
+ 1195 1269
= 1361 1362
* 210 107
+ 1364 5
+ 1365 1
+ 1364 8
= 1366 1367
all 1368
spec 23 69 205
spec 1369 70 1370
spec 1363 17 1371
subst 1344 1346 1303 1360 1372
= 1339 530
refl 1337
law 1375
subst 1374 68 71 205 1376
subst 1340 1341 1303 1373 1377
mulS 17 8
law 1379
subst 1336 1337 1303 1378 1380
= 1331 1210
addS 5 1
law 1383
refl 1301
law 1385
subst 1382 807 9 1384 1386
subst 1332 1333 1303 1381 1387
intro 1388
gen 1389
mp 1306 1330 1390
gen 1391
gen 1392
mp 75 1300 1393
intro 1394
* 147 5
= 1161 1396
imp 65 1397
all 1398
= 1167 48
ind 65
= 1174 1
* 0 5
= 1 1403
spec 49 1 205
refl 48
law 1406
subst 1404 48 0 1405 1407
subst 1402 0 48 1408 1179
mp 1400 1401 1409
= 1212 1
= 1208 1
+ 64 5
* 6 17
= 1 1414
spec 62 1 205
spec 61 5 1416
refl 1396
law 1418
subst 1415 1396 1413 1417 1419
= 1208 42
refl 1206
law 1422
subst 1421 59 64 205 1423
subst 1412 1413 1396 1420 1424
subst 1411 1206 1396 1425 1215
intro 1426
gen 1427
mp 1399 1410 1428
gen 1429
mp 67 1395 1430
intro 1431
* 6 147
+ 1161 147
= 1433 1434
imp 61 1435
all 1436
* 147 0
+ 1167 0
= 1438 1439
ind 61
* 6 0
= 1442 1
+ 1174 0
= 1 1444
add0 1167
law 1446
refl 1439
law 1448
subst 1445 1439 1167 1447 1449
subst 1173 1167 1439 1450 1182
mul0 147
law 1452
subst 1443 0 1439 1451 1453
mp 1440 1441 1454
* 122 6
= 1456 1
+ 58 6
* 122 5
+ 1459 122
= 1460 1
+ 60 6
+ 69 5
+ 1463 122
= 1464 1
+ 60 5
s 1466
+ 1463 17
s 1468
= 1469 1
+ 1206 1
s 1471
+ 1208 5
s 1473
= 1474 1
+ 1206 147
+ 1208 6
= 1477 809
refl 1476
law 1479
subst 1478 1206 1161 1218 1480
= 1 1477
addS 1206 1
law 1483
subst 1482 1476 1472 1484 1480
subst 1475 1476 1434 1481 1485
= 1469 147
+ 1463 1
+ 1223 5
= 1488 1489
+ 1195 5
+ 1491 1
+ 1349 5
= 1492 1493
all 1494
spec 29 59 205
spec 1495 1 1496
spec 1490 5 1497
refl 1467
law 1499
subst 1487 1466 1471 1498 1500
subst 1470 1472 1434 1486 1501
addS 60 5
law 1503
subst 1465 1467 1434 1502 1504
= 1460 812
refl 1458
law 1507
subst 1506 58 60 205 1508
subst 1461 1462 1434 1505 1509
mulS 6 1
law 1511
subst 1457 1458 1434 1510 1512
intro 1513
gen 1514
mp 1437 1455 1515
gen 1516
mp 63 1432 1517
intro 1518
* 51 147
= 1520 147
imp 56 1521
all 1522
* 51 0
= 1524 0
ind 56
mul0 51
law 1527
mp 1525 1526 1528
* 51 6
= 1530 1
+ 55 51
* 51 5
+ 1533 51
= 1534 1
+ 55 0
s 1536
+ 1533 0
s 1538
= 1539 1
s 55
s 1533
= 1542 147
refl 1541
law 1544
subst 1543 55 1 205 1545
= 1539 147
add0 55
law 1548
refl 1537
law 1550
subst 1547 1536 55 1549 1551
subst 1540 1541 147 1546 1552
addS 55 0
law 1554
subst 1535 1537 147 1553 1555
mulS 51 1
law 1557
subst 1531 1532 147 1556 1558
intro 1559
gen 1560
mp 1523 1529 1561
mp 57 1519 1562
intro 1563
* 5 51
= 1565 1
+ 1167 1
+ 1174 5
= 1568 1
= 1568 13
refl 1567
law 1571
subst 1570 1167 0 1179 1572
subst 1569 2 1 1154 1573
mulS 1 0
law 1575
subst 1566 1567 1 1574 1576
gen 1577
mp 54 1564 1578
intro 1579
* 0 147
= 1581 0
imp 49 1582
all 1583
* 0 0
= 1585 0
ind 49
mul0 0
law 1588
mp 1586 1587 1589
* 0 6
= 1591 1
+ 48 0
+ 1403 0
= 1594 1
add0 48
law 1596
subst 1595 48 0 205 1597
mulS 0 1
law 1599
subst 1592 1593 0 1598 1600
intro 1601
gen 1602
mp 1584 1590 1603
mp 50 1580 1604
intro 1605
= 108 25
= 107 17
imp 1607 1608
= 353 8
= 210 5
imp 1610 1611
all 1612
spec 40 17 205
spec 1613 5 1614
spec 1609 1 1615
= 517 1
= 919 1
spec 14 5 565
subst 1618 13 8 1619 205
subst 1617 42 8 1620 962
mp 36 1616 1621
intro 1622
gen 1623
gen 1624
gen 1625
mp 47 1606 1626
intro 1627
+ 17 147
= 1629 807
imp 1630 37
imp 38 1631
all 1632
= 572 570
imp 1634 99
ind 38
subst 1135 570 1 576 205
subst 401 572 1 1637 829
intro 1638
mp 1635 1636 1639
= 914 9
inj 25 8
law 1642
+ 107 6
= 1644 1
subst 1645 807 9 1384 205
= 1 1644
addS 17 1
law 1648
refl 1629
law 1650
subst 1647 1629 914 1649 1651
subst 917 1629 9 1646 1652
mp 1641 1643 1653
mp 36 205 1654
intro 1655
intro 1656
gen 1657
mp 1633 1640 1658
gen 1659
gen 1660
mp 41 1628 1661
intro 1662
+ 107 18
= 1664 1
+ 1254 5
= 1666 1
+ 1085 1
+ 17 107
+ 1669 1
+ 17 108
= 1670 1671
spec 1071 17 1072
spec 1672 1 1673
= 1666 13
spec 930 5 931
refl 19
law 1677
subst 1675 18 1085 1676 1678
subst 1667 1668 31 1674 1679
= 1 1666
+ 1254 1
+ 107 25
= 1682 1683
= 1044 1022
all 1685
spec 23 17 205
spec 1686 5 1687
spec 1684 1 1688
subst 1681 19 20 1689 1678
subst 1665 19 31 1680 1690
gen 1691
gen 1692
gen 1693
mp 35 1663 1694
intro 1695
+ 17 13
+ 517 17
= 1 1698
spec 1686 1 1687
spec 1070 5 1700
refl 26
law 1702
subst 1699 26 1697 1701 1703
= 1664 108
refl 20
law 1706
subst 1705 8 13 840 1707
subst 1665 1697 26 1704 1708
subst 1667 20 26 1709 1689
gen 1710
gen 1711
gen 1712
mp 30 1696 1713
intro 1714
+ 18 147
+ 17 807
= 1716 1717
imp 21 1718
all 1719
+ 8 0
+ 5 570
= 1721 1722
ind 21
+ 18 0
= 1725 1
= 18 25
= 1 572
refl 570
law 1729
subst 1728 570 1 576 1730
refl 8
law 1732
subst 1727 1 570 1731 1733
add0 8
law 1735
subst 1726 8 1722 1734 1736
mp 1723 1724 1737
+ 1254 6
= 1739 1
s 19
s 1666
= 1742 1
s 20
s 1664
= 1745 1
+ 17 9
+ 107 1334
= 1748 108
= 1 820
subst 1750 807 9 1384 887
refl 1747
law 1752
subst 1749 9 807 1751 1753
= 1 1748
addS 17 8
law 1756
subst 1755 1747 1744 1757 1753
subst 1746 1747 1717 1754 1758
= 1742 147
refl 1741
law 1761
subst 1760 19 20 205 1762
subst 1743 1744 1717 1759 1763
addS 18 1
law 1765
subst 1740 1741 1717 1764 1766
intro 1767
gen 1768
mp 1720 1738 1769
gen 1770
gen 1771
mp 24 1715 1772
intro 1773
+ 147 5
= 807 1775
imp 14 1776
all 1777
= 570 2
ind 14
+ 0 5
= 1 1781
refl 2
law 1783
subst 1782 2 1 1154 1784
subst 1133 1 2 1785 576
mp 1779 1780 1786
= 1334 1
s 13
+ 6 17
= 1 1790
spec 11 1 205
spec 10 5 1792
refl 1775
law 1794
subst 1791 1775 1789 1793 1795
= 1334 147
refl 9
law 1798
subst 1797 8 13 205 1799
subst 1788 1789 1775 1796 1800
subst 821 9 1775 1801 1384
intro 1802
gen 1803
mp 1778 1787 1804
gen 1805
mp 16 1774 1806
intro 1807
+ 6 147
s 807
= 1809 1810
imp 10 1811
all 1812
+ 147 0
= 1814 571
ind 10
+ 6 0
= 1817 1
subst 186 1 570 1731 779
add0 147
law 1820
subst 1818 147 571 1819 1821
mp 1815 1816 1822
+ 122 6
= 1824 1
s 7
s 822
= 1827 1
s 9
s 1334
= 1830 147
refl 1829
law 1832
subst 1831 9 807 1751 1833
= 1827 147
refl 1826
law 1836
subst 1835 7 9 205 1837
subst 1828 1829 1810 1834 1838
addS 6 1
law 1840
subst 1825 1826 1810 1839 1841
intro 1842
gen 1843
mp 1813 1823 1844
gen 1845
mp 12 1808 1846
intro 1847
+ 0 147
= 1849 147
imp 3 1850
all 1851
+ 0 0
= 1853 0
ind 3
add0 0
law 1856
mp 1854 1855 1857
+ 0 6
= 1859 1
s 2
s 1781
= 1862 147
refl 1861
law 1864
subst 1863 2 1 205 1865
addS 0 1
law 1867
subst 1860 1861 147 1866 1868
intro 1869
gen 1870
mp 1852 1858 1871
mp 4 1848 1872"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 4
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 4 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (n2 = n1)) → ((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = (Nat.succ n1))) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → ((Nat.succ n1) = (Nat.succ n2))) → (((((n2 = n0) → ((Nat.succ n1) = 0)) → ((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n2) → False)) → False) → ((Nat.succ n1) = n2)) → False)) → False) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) → (n2 = n1)) ∧ ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = (Nat.succ n1)))) → (((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → ((Nat.succ n1) = (Nat.succ n2))) ∧ (((n2 = n0) → ((Nat.succ n1) = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n2)) → ((Nat.succ n1) = n2)))))))) :=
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
