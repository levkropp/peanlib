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
s 0
v n0
+ 1 2
v n4
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
v n2
= 10 11
imp 9 12
+ 4 2
= 14 0
imp 15 6
all 16
imp 17 6
s 11
= 10 19
imp 18 20
imp 21 6
imp 13 22
imp 23 6
= 2 11
imp 9 25
= 2 19
imp 18 27
imp 28 6
imp 26 29
imp 30 6
= 10 2
imp 31 32
imp 24 33
all 34
all 35
all 36
all 37"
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
= 5 1
= 25 5
imp 83 77
all 84
imp 85 77
imp 82 86
all 87
all 88
s 17
+ 90 1
= 91 6
imp 92 77
all 93
imp 94 77
imp 86 95
all 96
all 97
= 1 0
imp 99 77
s 1
= 5 101
imp 102 77
all 103
imp 104 77
imp 100 105
all 106
imp 86 77
= 8 17
imp 109 77
all 110
imp 111 77
imp 108 112
all 113
all 114
imp 82 77
= 91 5
imp 117 77
all 118
imp 119 77
imp 116 120
imp 86 121
all 122
all 123
= 7 17
imp 125 77
all 126
imp 127 77
imp 108 128
all 129
all 130
imp 120 77
imp 132 112
all 133
all 134
v n3
s 136
+ 137 1
v n4
= 138 139
imp 140 77
all 141
imp 142 77
imp 143 77
hyp
+ 139 1
= 146 136
imp 147 77
all 148
imp 149 77
= 17 1
= 1 5
= 1 17
imp 143 153
= 1 90
imp 150 155
imp 156 77
imp 154 157
mp 156 145 145
intro 159
intro 160
mp 158 145 161
intro 162
dne 163
mp 150 164 145
refl 1
law 166
subst 152 1 90 165 167
= 5 17
imp 143 169
= 5 90
imp 150 171
imp 172 77
imp 170 173
mp 172 145 145
intro 175
intro 176
mp 174 145 177
intro 178
dne 179
mp 150 180 145
subst 151 90 1 168 181
intro 182
s 139
+ 184 1
= 185 5
imp 186 77
all 187
imp 188 77
imp 189 77
= 8 139
imp 191 77
all 192
imp 193 77
imp 190 194
spec 134 17 145
spec 195 136 196
mp 144 197 145
mp 150 183 198
mp 82 145 199
intro 200
mp 154 145 145
intro 202
intro 203
mp 158 145 204
intro 205
dne 206
mp 143 207 145
subst 152 1 17 208 167
mp 170 145 145
intro 210
intro 211
mp 174 145 212
intro 213
dne 214
mp 143 215 145
subst 151 17 1 209 216
mp 82 145 217
intro 218
mp 144 201 219
intro 220
dne 221
intro 222
intro 223
gen 224
gen 225
gen 226
gen 227
intro 228
imp 112 77
spec 130 1 145
spec 129 5 231
mp 230 232 145
mp 120 145 233
intro 234
dne 235
intro 236
gen 237
gen 238
mp 135 229 239
intro 240
imp 152 77
spec 123 1 145
spec 122 5 243
+ 136 1
= 245 5
imp 246 77
all 247
imp 248 77
imp 249 77
= 8 136
imp 251 77
all 252
imp 253 77
imp 250 254
spec 114 5 145
spec 255 1 256
mp 108 257 145
mp 112 244 258
imp 151 249
spec 88 5 145
spec 260 1 261
subst 152 1 5 145 167
mp 82 262 263
mp 86 145 264
intro 265
mp 242 259 266
intro 267
gen 268
gen 269
mp 131 241 270
intro 271
= 138 17
imp 273 77
all 274
imp 275 77
spec 106 1 145
mp 100 277 145
= 185 136
imp 279 77
all 280
imp 281 77
spec 280 1 145
+ 184 5
= 284 1
+ 136 5
= 1 136
+ 139 17
= 1 288
refl 286
law 290
subst 289 286 17 145 291
refl 17
law 293
subst 287 17 286 292 294
= 284 146
refl 5
law 297
subst 153 5 101 145 298
+ 1 136
+ 39 300
+ 136 101
+ 139 6
= 1 303
= 303 1
+ 39 1
+ 136 306
+ 39 5
+ 139 308
= 309 1
+ 39 245
+ 139 5
+ 39 312
= 313 306
+ 1 139
= 146 315
spec 15 136 145
spec 316 1 317
refl 311
law 319
subst 314 245 300 318 320
+ 139 306
+ 39 146
= 322 323
v n5
+ 325 8
+ 325 1
+ 5 327
= 326 328
all 329
spec 34 136 145
spec 330 39 331
spec 324 1 332
subst 310 311 301 321 333
= 303 146
= 6 1
+ 1 39
spec 15 1 145
spec 14 39 338
+ 5 39
= 1 340
= 340 1
+ 1 0
s 343
+ 5 0
s 345
= 346 101
add0 1
law 348
refl 344
law 350
subst 347 343 1 349 351
addS 1 0
law 353
subst 342 344 101 352 354
refl 337
law 356
subst 341 337 101 355 357
subst 336 337 306 339 358
refl 302
law 360
subst 335 101 306 359 361
subst 305 307 301 334 362
subst 304 302 301 363 361
+ 39 136
+ 365 1
+ 39 139
+ 367 5
= 368 1
+ 367 1
= 370 323
+ 308 1
+ 39 8
= 372 373
all 374
spec 23 39 145
spec 375 136 376
spec 371 1 377
subst 369 311 301 321 378
= 284 13
= 184 1
+ 136 39
spec 316 39 317
+ 139 39
= 1 384
= 384 1
+ 136 0
s 387
+ 139 0
s 389
= 390 101
add0 136
law 392
refl 388
law 394
subst 391 387 136 393 395
addS 136 0
law 397
subst 386 388 137 396 398
refl 382
law 400
subst 385 382 137 399 401
subst 381 382 365 383 402
refl 138
law 404
subst 380 137 365 403 405
subst 285 366 301 379 406
subst 285 301 302 364 407
subst 296 101 5 299 408
subst 285 286 17 295 409
mp 273 283 410
intro 411
mp 282 145 412
intro 413
gen 414
mp 104 278 415
intro 416
dne 417
mp 276 145 418
intro 419
= 17 5
= 136 1
= 136 245
subst 152 1 0 145 167
= 1 387
+ 17 0
add0 17
law 427
refl 426
law 429
subst 425 426 17 428 430
subst 423 0 1 424 431
subst 422 25 5 145 432
mp 421 145 433
intro 434
dne 435
mp 276 145 436
intro 437
mp 100 420 438
intro 439
dne 440
mp 276 145 441
intro 442
gen 443
mp 85 145 444
intro 445
dne 446
intro 447
intro 448
gen 449
gen 450
mp 124 272 451
intro 452
= 8 90
imp 454 77
all 455
imp 456 77
imp 132 457
all 458
imp 114 459
all 460
imp 80 77
= 8 0
imp 463 77
all 464
imp 465 77
imp 462 466
all 467
ind 114
spec 80 1 145
mp 80 145 470
intro 471
dne 472
intro 473
gen 474
mp 468 469 475
= 25 137
imp 477 77
all 478
imp 479 77
= 8 184
imp 481 77
all 482
imp 483 77
spec 97 1 145
spec 96 17 485
= 146 5
imp 487 77
all 488
imp 489 77
imp 490 77
imp 491 194
spec 492 1 145
= 185 6
imp 494 77
all 495
imp 496 77
imp 490 497
spec 97 17 145
spec 498 1 499
mp 249 500 145
subst 189 101 5 299 501
mp 276 145 502
intro 503
mp 250 493 504
mp 254 486 505
subst 484 101 5 299 506
mp 480 145 507
intro 508
gen 509
mp 104 278 510
intro 511
dne 512
mp 457 145 513
intro 514
= 8 137
imp 516 77
all 517
imp 518 77
spec 80 6 145
subst 519 0 1 424 520
mp 457 145 521
intro 522
mp 100 515 523
intro 524
dne 525
intro 526
gen 527
intro 528
gen 529
mp 461 476 530
mp 115 453 531
intro 532
= 101 0
imp 534 77
= 6 101
imp 536 77
all 537
imp 538 77
imp 535 539
imp 106 540
all 541
= 0 0
imp 543 77
= 0 101
imp 545 77
all 546
imp 547 77
imp 544 548
ind 106
refl 0
law 551
mp 543 145 552
intro 553
dne 554
intro 555
mp 549 550 556
= 101 101
spec 537 1 145
refl 101
law 560
mp 558 559 561
intro 562
intro 563
intro 564
gen 565
mp 542 557 566
mp 107 533 567
intro 568
= 138 90
imp 570 77
all 571
imp 572 77
spec 571 1 145
+ 137 5
= 575 101
= 1 286
refl 25
law 578
subst 577 25 5 145 579
subst 153 5 25 580 298
= 575 1
+ 1 17
+ 39 583
s 25
s 286
= 1 586
= 586 1
+ 583 39
+ 5 136
+ 590 39
= 591 1
+ 39 17
+ 1 593
+ 5 306
= 595 373
spec 34 1 145
spec 33 39 597
spec 596 17 598
+ 17 39
+ 1 600
+ 5 382
= 602 8
= 245 300
spec 15 17 145
spec 604 39 605
refl 601
law 607
subst 603 600 593 606 608
+ 590 1
+ 5 245
= 610 611
spec 23 1 145
spec 22 17 613
spec 612 39 614
subst 592 601 594 609 615
subst 592 594 584 599 616
s 583
= 1 591
+ 583 0
s 620
+ 590 0
s 622
= 623 101
add0 583
law 625
refl 621
law 627
subst 624 620 583 626 628
addS 583 0
law 630
subst 592 621 618 629 631
refl 589
law 633
subst 619 589 618 632 634
= 586 101
spec 604 1 605
refl 585
law 638
subst 636 25 583 637 639
subst 588 618 589 635 640
subst 588 589 584 617 641
subst 587 585 584 642 639
+ 593 1
+ 365 5
= 645 1
+ 39 25
+ 39 286
= 648 306
refl 647
law 650
subst 649 25 583 637 651
= 366 311
spec 375 17 376
spec 653 1 654
subst 646 647 584 652 655
= 575 13
= 137 1
= 1 382
= 382 1
s 426
= 388 101
refl 661
law 663
subst 662 426 17 428 664
addS 17 0
law 666
subst 660 661 90 665 667
refl 600
law 669
subst 659 600 90 668 670
subst 658 600 593 606 671
refl 91
law 673
subst 657 90 593 672 674
subst 582 644 584 656 675
subst 582 584 585 643 676
subst 576 25 5 581 677
mp 92 574 678
intro 679
mp 573 145 680
intro 681
gen 682
mp 85 145 683
intro 684
dne 685
intro 686
gen 687
gen 688
mp 98 569 689
intro 690
= 345 1
spec 84 0 145
= 426 1
add0 5
law 695
subst 694 5 1 145 696
mp 692 693 697
intro 698
intro 699
gen 700
gen 701
mp 89 691 702
intro 703
spec 78 1 145
spec 3 1 145
mp 3 705 706
intro 707
gen 708
mp 81 704 709
intro 710
* 57 101
* 5 101
* 17 713
= 712 714
imp 72 715
all 716
* 47 0
* 1 0
* 5 719
= 718 720
ind 72
* 57 0
= 723 1
= 0 1
* 5 0
* 17 0
= 727 58
= 1 726
mul0 1
law 730
refl 719
law 732
subst 729 719 0 731 733
refl 726
law 735
subst 728 0 719 734 736
= 1 727
mul0 5
law 739
subst 738 726 0 740 736
subst 725 726 720 737 741
mul0 47
law 743
subst 724 0 720 742 744
mp 721 722 745
* 136 17
* 747 6
= 748 1
+ 70 57
* 747 5
+ 751 747
= 752 1
+ 71 57
* 136 57
+ 755 747
= 756 1
+ 47 5
* 17 758
+ 57 17
* 136 760
* 136 1
= 761 762
* 17 6
= 1 764
mulS 5 1
law 766
refl 713
law 768
subst 765 713 758 767 769
refl 759
law 771
subst 763 758 713 770 772
= 1 761
+ 57 1
* 136 775
+ 755 762
= 776 777
* 139 8
* 139 5
* 139 1
+ 780 781
= 779 782
all 783
spec 62 17 145
spec 784 47 785
spec 778 5 786
subst 774 759 754 787 772
subst 757 759 714 773 788
+ 1 747
= 752 790
refl 750
law 792
subst 791 70 71 145 793
subst 753 754 714 789 794
mulS 57 1
law 796
subst 749 750 714 795 797
intro 798
gen 799
mp 717 746 800
gen 801
gen 802
mp 75 711 803
intro 804
+ 136 17
* 806 5
= 807 1
* 1 18
* 5 806
= 810 1
* 1 17
+ 812 52
* 5 136
* 5 17
+ 814 815
= 816 1
+ 58 52
* 136 5
+ 819 815
+ 819 1
= 820 821
spec 54 1 145
spec 53 5 823
refl 818
law 825
subst 822 52 47 824 826
+ 1 815
= 816 828
spec 53 17 823
refl 813
law 831
subst 829 812 58 830 832
subst 817 818 65 827 833
* 5 245
+ 814 47
= 835 836
spec 62 1 145
spec 61 17 838
spec 837 5 839
subst 811 813 65 834 840
* 806 1
* 1 806
= 842 843
spec 54 18 145
spec 844 1 845
subst 808 809 65 841 846
gen 847
gen 848
gen 849
mp 69 805 850
intro 851
+ 5 101
* 17 853
* 17 101
+ 57 855
= 854 856
imp 60 857
all 858
* 5 343
+ 47 726
= 860 861
ind 60
* 17 345
= 864 1
= 57 1
+ 47 0
+ 57 0
= 868 775
refl 867
law 870
subst 869 0 726 741 871
= 1 868
add0 47
law 874
subst 873 867 47 875 871
subst 866 867 861 872 876
= 864 58
refl 860
law 879
subst 878 343 1 349 880
subst 865 47 861 877 881
mp 862 863 882
+ 17 6
* 136 884
= 885 1
* 17 9
s 18
* 136 888
= 889 1
+ 56 17
* 136 18
+ 892 136
= 893 1
+ 59 17
+ 747 819
+ 896 136
= 897 1
+ 58 17
+ 57 899
+ 819 136
+ 747 901
+ 747 1
= 902 903
* 136 6
= 1 905
mulS 17 1
law 907
refl 855
law 909
subst 906 855 899 908 910
refl 900
law 912
subst 904 899 855 911 913
+ 896 1
+ 747 821
= 915 916
* 139 136
+ 918 5
+ 919 1
+ 918 8
= 920 921
all 922
spec 23 57 145
spec 923 58 924
spec 917 17 925
subst 898 900 856 914 926
= 893 300
refl 891
law 929
subst 928 56 59 145 930
subst 894 895 856 927 931
mulS 17 8
law 933
subst 890 891 856 932 934
= 885 762
addS 5 1
law 937
refl 854
law 939
subst 936 853 9 938 940
subst 886 887 856 935 941
intro 942
gen 943
mp 859 883 944
gen 945
gen 946
mp 63 852 947
intro 948
* 101 5
= 713 950
imp 53 951
all 952
= 719 36
ind 53
= 726 1
* 0 5
= 1 957
spec 37 1 145
refl 36
law 960
subst 958 36 0 959 961
subst 956 0 36 962 731
mp 954 955 963
= 764 1
= 760 1
+ 52 5
* 6 17
= 1 968
spec 50 1 145
spec 49 5 970
refl 950
law 972
subst 969 950 967 971 973
= 760 583
refl 758
law 976
subst 975 47 52 145 977
subst 966 967 950 974 978
subst 965 758 950 979 767
intro 980
gen 981
mp 953 964 982
gen 983
mp 55 949 984
intro 985
* 6 101
+ 713 101
= 987 988
imp 49 989
all 990
* 101 0
+ 719 0
= 992 993
ind 49
* 6 0
= 996 1
+ 726 0
= 1 998
add0 719
law 1000
refl 993
law 1002
subst 999 993 719 1001 1003
subst 725 719 993 1004 734
mul0 101
law 1006
subst 997 0 993 1005 1007
mp 994 995 1008
* 90 6
= 1010 1
+ 46 6
* 90 5
+ 1013 90
= 1014 1
+ 48 6
+ 57 5
+ 1017 90
= 1018 1
+ 48 5
s 1020
+ 1017 17
s 1022
= 1023 1
+ 758 1
s 1025
+ 760 5
s 1027
= 1028 1
+ 758 101
+ 760 6
+ 1 6
= 1031 1032
refl 1030
law 1034
subst 1033 758 713 770 1035
= 1 1031
addS 758 1
law 1038
subst 1037 1030 1026 1039 1035
subst 1029 1030 988 1036 1040
= 1023 101
+ 1017 1
+ 775 5
= 1043 1044
+ 747 5
+ 1046 1
+ 903 5
= 1047 1048
all 1049
spec 29 47 145
spec 1050 1 1051
spec 1045 5 1052
refl 1021
law 1054
subst 1042 1020 1025 1053 1055
subst 1024 1026 988 1041 1056
addS 48 5
law 1058
subst 1019 1021 988 1057 1059
+ 1 90
= 1014 1061
refl 1012
law 1063
subst 1062 46 48 145 1064
subst 1015 1016 988 1060 1065
mulS 6 1
law 1067
subst 1011 1012 988 1066 1068
intro 1069
gen 1070
mp 991 1009 1071
gen 1072
mp 51 986 1073
intro 1074
* 39 101
= 1076 101
imp 44 1077
all 1078
* 39 0
= 1080 0
ind 44
mul0 39
law 1083
mp 1081 1082 1084
* 39 6
= 1086 1
+ 43 39
* 39 5
+ 1089 39
= 1090 1
+ 43 0
s 1092
+ 1089 0
s 1094
= 1095 1
s 43
s 1089
= 1098 101
refl 1097
law 1100
subst 1099 43 1 145 1101
= 1095 101
add0 43
law 1104
refl 1093
law 1106
subst 1103 1092 43 1105 1107
subst 1096 1097 101 1102 1108
addS 43 0
law 1110
subst 1091 1093 101 1109 1111
mulS 39 1
law 1113
subst 1087 1088 101 1112 1114
intro 1115
gen 1116
mp 1079 1085 1117
mp 45 1075 1118
intro 1119
* 5 39
= 1121 1
+ 719 1
+ 726 5
= 1124 1
= 1124 13
refl 1123
law 1127
subst 1126 719 0 731 1128
subst 1125 2 1 706 1129
mulS 1 0
law 1131
subst 1122 1123 1 1130 1132
gen 1133
mp 42 1120 1134
intro 1135
* 0 101
= 1137 0
imp 37 1138
all 1139
* 0 0
= 1141 0
ind 37
mul0 0
law 1144
mp 1142 1143 1145
* 0 6
= 1147 1
+ 36 0
+ 957 0
= 1150 1
add0 36
law 1152
subst 1151 36 0 145 1153
mulS 0 1
law 1155
subst 1148 1149 0 1154 1156
intro 1157
gen 1158
mp 1140 1146 1159
mp 38 1136 1160
intro 1161
+ 136 18
= 1163 1
+ 806 5
= 1165 1
+ 5 17
+ 1167 1
+ 17 136
+ 1169 1
+ 17 245
= 1170 1171
+ 286 1
+ 136 8
= 1173 1174
all 1175
spec 23 5 145
spec 1176 17 1177
spec 1172 1 1178
= 1165 13
spec 604 5 605
refl 19
law 1182
subst 1180 18 1167 1181 1183
subst 1166 1168 31 1179 1184
= 1 1165
+ 806 1
+ 136 25
= 1187 1188
+ 312 1
+ 139 8
= 1190 1191
all 1192
spec 23 17 145
spec 1193 5 1194
spec 1189 1 1195
subst 1186 19 20 1196 1183
subst 1164 19 31 1185 1197
gen 1198
gen 1199
gen 1200
mp 35 1162 1201
intro 1202
+ 17 13
+ 286 17
= 1 1205
spec 1193 1 1194
spec 1175 5 1207
refl 26
law 1209
subst 1206 26 1204 1208 1210
= 1163 245
= 25 583
spec 15 5 145
spec 1213 1 1214
refl 20
law 1216
subst 1212 8 13 1215 1217
subst 1164 1204 26 1211 1218
subst 1166 20 26 1219 1196
gen 1220
gen 1221
gen 1222
mp 30 1203 1223
intro 1224
+ 18 101
+ 17 853
= 1226 1227
imp 21 1228
all 1229
+ 8 0
+ 5 343
= 1231 1232
ind 21
+ 18 0
= 1235 1
= 18 25
= 1 345
refl 343
law 1239
subst 1238 343 1 349 1240
refl 8
law 1242
subst 1237 1 343 1241 1243
add0 8
law 1245
subst 1236 8 1232 1244 1246
mp 1233 1234 1247
+ 806 6
= 1249 1
s 19
s 1165
= 1252 1
s 20
s 1163
= 1255 1
+ 17 9
+ 136 888
= 1258 245
= 1 884
refl 853
law 1261
subst 1260 853 9 938 1262
refl 1257
law 1264
subst 1259 9 853 1263 1265
= 1 1258
addS 17 8
law 1268
subst 1267 1257 1254 1269 1265
subst 1256 1257 1227 1266 1270
= 1252 101
refl 1251
law 1273
subst 1272 19 20 145 1274
subst 1253 1254 1227 1271 1275
addS 18 1
law 1277
subst 1250 1251 1227 1276 1278
intro 1279
gen 1280
mp 1230 1248 1281
gen 1282
gen 1283
mp 24 1225 1284
intro 1285
+ 101 5
= 853 1287
imp 14 1288
all 1289
= 343 2
ind 14
+ 0 5
= 1 1293
refl 2
law 1295
subst 1294 2 1 706 1296
subst 692 1 2 1297 349
mp 1291 1292 1298
= 884 1
= 888 1
s 13
+ 6 17
= 1 1303
spec 11 1 145
spec 10 5 1305
refl 1287
law 1307
subst 1304 1287 1302 1306 1308
= 888 101
refl 9
law 1311
subst 1310 8 13 145 1312
subst 1301 1302 1287 1309 1313
subst 1300 9 1287 1314 938
intro 1315
gen 1316
mp 1290 1299 1317
gen 1318
mp 16 1286 1319
intro 1320
+ 6 101
s 853
= 1322 1323
imp 10 1324
all 1325
+ 101 0
= 1327 344
ind 10
+ 6 0
= 1330 1
subst 536 1 343 1241 561
add0 101
law 1333
subst 1331 101 344 1332 1334
mp 1328 1329 1335
+ 90 6
= 1337 1
s 7
+ 90 5
s 1340
= 1341 1
s 9
s 888
= 1344 101
refl 1343
law 1346
subst 1345 9 853 1263 1347
= 1341 101
refl 1339
law 1350
subst 1349 7 9 145 1351
subst 1342 1343 1323 1348 1352
addS 6 1
law 1354
subst 1338 1339 1323 1353 1355
intro 1356
gen 1357
mp 1326 1336 1358
gen 1359
mp 12 1321 1360
intro 1361
+ 0 101
= 1363 101
imp 3 1364
all 1365
+ 0 0
= 1367 0
ind 3
add0 0
law 1370
mp 1368 1369 1371
+ 0 6
= 1373 1
s 2
s 1293
= 1376 101
refl 1375
law 1378
subst 1377 2 1 145 1379
addS 0 1
law 1381
subst 1374 1375 101 1380 1382
intro 1383
gen 1384
mp 1366 1372 1385
mp 4 1362 1386"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n0) → False)) → False) → (n2 = n1)) → ((((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → (n2 = (Nat.succ n1))) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n0) → False)) → False) → (n3 = n1)) → ((((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → (n3 = (Nat.succ n1))) → False)) → False) → (n2 = n3))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n1) + n4) = n0)) → (n2 = n1)) ∧ ((∃ n4 : Nat, ((n0 + n4) = n1)) → (n2 = (Nat.succ n1)))) → ((((∃ n4 : Nat, (((Nat.succ n1) + n4) = n0)) → (n3 = n1)) ∧ ((∃ n4 : Nat, ((n0 + n4) = n1)) → (n3 = (Nat.succ n1)))) → (n2 = n3))))))) :=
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
