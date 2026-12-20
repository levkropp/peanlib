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
s 11
= 10 12
imp 9 13
= 11 0
z
= 10 16
imp 15 17
s 4
+ 19 2
= 20 0
imp 21 6
all 22
imp 23 6
= 10 11
imp 24 25
imp 26 6
imp 18 27
imp 28 6
imp 29 6
imp 14 30
imp 31 6
= 2 12
imp 9 33
= 2 16
imp 15 35
= 2 11
imp 24 37
imp 38 6
imp 36 39
imp 40 6
imp 41 6
imp 34 42
imp 43 6
= 10 2
imp 44 45
imp 32 46
all 47
all 48
all 49
all 50"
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
= 5 90
imp 143 144
= 17 136
= 5 0
imp 146 147
s 139
+ 149 1
= 150 136
imp 151 77
all 152
imp 153 77
= 5 17
imp 154 155
imp 156 77
imp 148 157
imp 158 77
imp 159 77
imp 145 160
imp 161 77
= 1 90
imp 143 163
imp 146 99
= 1 17
imp 154 166
imp 167 77
imp 165 168
imp 169 77
imp 170 77
imp 164 171
imp 172 77
imp 143 77
hyp
imp 146 77
= 17 1
= 1 5
mp 154 175 175
refl 1
law 180
subst 178 1 17 179 181
subst 177 17 1 182 179
intro 183
= 136 17
imp 185 77
+ 139 1
= 187 136
imp 188 77
all 189
imp 190 77
v n5
+ 192 1
= 193 5
imp 194 77
all 195
imp 196 77
= 139 1
imp 198 77
s 192
+ 200 1
= 201 5
imp 202 77
all 203
imp 204 77
imp 199 205
imp 197 206
spec 123 136 175
spec 207 17 208
= 150 5
imp 210 77
all 211
imp 212 77
imp 213 77
= 8 139
imp 215 77
all 216
imp 217 77
imp 214 218
spec 134 17 175
spec 219 136 220
mp 174 221 175
mp 191 209 222
= 1 139
refl 136
law 225
subst 224 136 17 175 226
mp 146 175 227
intro 228
mp 186 223 229
mp 154 184 230
mp 82 175 231
intro 232
mp 146 175 175
subst 178 1 0 234 181
subst 177 0 1 235 234
mp 82 175 236
intro 237
mp 176 233 238
intro 239
dne 240
mp 82 175 241
intro 242
mp 143 175 175
subst 178 1 90 244 181
subst 177 90 1 245 244
mp 82 175 246
intro 247
mp 174 243 248
intro 249
dne 250
intro 251
mp 167 175 175
intro 253
intro 254
mp 169 175 255
intro 256
dne 257
mp 167 252 258
intro 259
mp 165 175 175
intro 261
intro 262
mp 169 175 263
intro 264
dne 265
mp 165 260 266
intro 267
mp 170 175 175
intro 269
intro 270
mp 172 175 271
intro 272
dne 273
mp 170 268 274
intro 275
mp 164 175 175
intro 277
intro 278
mp 172 175 279
intro 280
dne 281
mp 164 276 282
intro 283
mp 173 284 175
intro 285
mp 156 175 175
intro 287
intro 288
mp 158 175 289
intro 290
dne 291
mp 156 286 292
intro 293
mp 148 175 175
intro 295
intro 296
mp 158 175 297
intro 298
dne 299
mp 148 294 300
intro 301
mp 159 175 175
intro 303
intro 304
mp 161 175 305
intro 306
dne 307
mp 159 302 308
intro 309
mp 145 175 175
intro 311
intro 312
mp 161 175 313
intro 314
dne 315
mp 145 310 316
intro 317
mp 162 318 175
intro 319
intro 320
gen 321
gen 322
gen 323
gen 324
intro 325
imp 112 77
spec 130 1 175
spec 129 5 328
mp 327 329 175
mp 120 175 330
intro 331
dne 332
intro 333
gen 334
gen 335
mp 135 326 336
intro 337
imp 178 77
spec 123 1 175
spec 122 5 340
+ 136 1
= 342 5
imp 343 77
all 344
imp 345 77
imp 346 77
= 8 136
imp 348 77
all 349
imp 350 77
imp 347 351
spec 114 5 175
spec 352 1 353
mp 108 354 175
mp 112 341 355
imp 177 346
spec 88 5 175
spec 357 1 358
subst 178 1 5 175 181
mp 82 359 360
mp 86 175 361
intro 362
mp 339 356 363
intro 364
gen 365
gen 366
mp 131 338 367
intro 368
= 138 17
imp 370 77
all 371
imp 372 77
spec 106 1 175
mp 100 374 175
spec 152 1 175
+ 149 5
= 377 1
+ 136 5
= 1 136
+ 139 17
= 1 381
refl 379
law 383
subst 382 379 17 175 384
refl 17
law 386
subst 380 17 379 385 387
= 377 187
refl 5
law 390
subst 166 5 101 175 391
+ 1 136
+ 39 393
+ 136 101
+ 139 6
= 1 396
= 396 1
+ 39 1
+ 136 399
+ 39 5
+ 139 401
= 402 1
+ 39 342
+ 139 5
+ 39 405
= 406 399
+ 1 139
= 187 408
spec 15 136 175
spec 409 1 410
refl 404
law 412
subst 407 342 393 411 413
+ 139 399
+ 39 187
= 415 416
+ 192 8
+ 5 193
= 418 419
all 420
spec 34 136 175
spec 421 39 422
spec 417 1 423
subst 403 404 394 414 424
= 396 187
= 6 1
+ 1 39
spec 15 1 175
spec 14 39 429
+ 5 39
= 1 431
= 431 1
+ 1 0
s 434
+ 5 0
s 436
= 437 101
add0 1
law 439
refl 435
law 441
subst 438 434 1 440 442
addS 1 0
law 444
subst 433 435 101 443 445
refl 428
law 447
subst 432 428 101 446 448
subst 427 428 399 430 449
refl 395
law 451
subst 426 101 399 450 452
subst 398 400 394 425 453
subst 397 395 394 454 452
+ 39 136
+ 456 1
+ 39 139
+ 458 5
= 459 1
+ 458 1
= 461 416
+ 401 1
+ 39 8
= 463 464
all 465
spec 23 39 175
spec 466 136 467
spec 462 1 468
subst 460 404 394 414 469
= 377 13
= 149 1
+ 136 39
spec 409 39 410
+ 139 39
= 1 475
= 475 1
+ 136 0
s 478
+ 139 0
s 480
= 481 101
add0 136
law 483
refl 479
law 485
subst 482 478 136 484 486
addS 136 0
law 488
subst 477 479 137 487 489
refl 473
law 491
subst 476 473 137 490 492
subst 472 473 456 474 493
refl 138
law 495
subst 471 137 456 494 496
subst 378 457 394 470 497
subst 378 394 395 455 498
subst 389 101 5 392 499
subst 378 379 17 388 500
mp 370 376 501
intro 502
mp 154 175 503
intro 504
gen 505
mp 104 375 506
intro 507
dne 508
mp 373 175 509
intro 510
= 17 5
= 136 1
= 136 342
subst 178 1 0 175 181
= 1 478
+ 17 0
add0 17
law 518
refl 517
law 520
subst 516 517 17 519 521
subst 514 0 1 515 522
subst 513 25 5 175 523
mp 512 175 524
intro 525
dne 526
mp 373 175 527
intro 528
mp 100 511 529
intro 530
dne 531
mp 373 175 532
intro 533
gen 534
mp 85 175 535
intro 536
dne 537
intro 538
intro 539
gen 540
gen 541
mp 124 369 542
intro 543
= 8 90
imp 545 77
all 546
imp 547 77
imp 132 548
all 549
imp 114 550
all 551
imp 80 77
= 8 0
imp 554 77
all 555
imp 556 77
imp 553 557
all 558
ind 114
spec 80 1 175
mp 80 175 561
intro 562
dne 563
intro 564
gen 565
mp 559 560 566
= 25 137
imp 568 77
all 569
imp 570 77
= 8 149
imp 572 77
all 573
imp 574 77
spec 97 1 175
spec 96 17 576
= 187 5
imp 578 77
all 579
imp 580 77
imp 581 77
imp 582 218
spec 583 1 175
= 150 6
imp 585 77
all 586
imp 587 77
imp 581 588
spec 97 17 175
spec 589 1 590
mp 346 591 175
subst 213 101 5 392 592
mp 373 175 593
intro 594
mp 347 584 595
mp 351 577 596
subst 575 101 5 392 597
mp 571 175 598
intro 599
gen 600
mp 104 375 601
intro 602
dne 603
mp 548 175 604
intro 605
= 8 137
imp 607 77
all 608
imp 609 77
spec 80 6 175
subst 610 0 1 515 611
mp 548 175 612
intro 613
mp 100 606 614
intro 615
dne 616
intro 617
gen 618
intro 619
gen 620
mp 552 567 621
mp 115 544 622
intro 623
= 101 0
imp 625 77
= 6 101
imp 627 77
all 628
imp 629 77
imp 626 630
imp 106 631
all 632
= 0 0
imp 634 77
= 0 101
imp 636 77
all 637
imp 638 77
imp 635 639
ind 106
refl 0
law 642
mp 634 175 643
intro 644
dne 645
intro 646
mp 640 641 647
= 101 101
spec 628 1 175
refl 101
law 651
mp 649 650 652
intro 653
intro 654
intro 655
gen 656
mp 633 648 657
mp 107 624 658
intro 659
= 138 90
imp 661 77
all 662
imp 663 77
spec 662 1 175
+ 137 5
= 666 101
= 1 379
refl 25
law 669
subst 668 25 5 175 670
subst 166 5 25 671 391
= 666 1
+ 1 17
+ 39 674
s 25
s 379
= 1 677
= 677 1
+ 674 39
+ 5 136
+ 681 39
= 682 1
+ 39 17
+ 1 684
+ 5 399
= 686 464
spec 34 1 175
spec 33 39 688
spec 687 17 689
+ 17 39
+ 1 691
+ 5 473
= 693 8
= 342 393
spec 15 17 175
spec 695 39 696
refl 692
law 698
subst 694 691 684 697 699
+ 681 1
+ 5 342
= 701 702
spec 23 1 175
spec 22 17 704
spec 703 39 705
subst 683 692 685 700 706
subst 683 685 675 690 707
s 674
= 1 682
+ 674 0
s 711
+ 681 0
s 713
= 714 101
add0 674
law 716
refl 712
law 718
subst 715 711 674 717 719
addS 674 0
law 721
subst 683 712 709 720 722
refl 680
law 724
subst 710 680 709 723 725
= 677 101
spec 695 1 696
refl 676
law 729
subst 727 25 674 728 730
subst 679 709 680 726 731
subst 679 680 675 708 732
subst 678 676 675 733 730
+ 684 1
+ 456 5
= 736 1
+ 39 25
+ 39 379
= 739 399
refl 738
law 741
subst 740 25 674 728 742
= 457 404
spec 466 17 467
spec 744 1 745
subst 737 738 675 743 746
= 666 13
= 137 1
= 1 473
= 473 1
s 517
= 479 101
refl 752
law 754
subst 753 517 17 519 755
addS 17 0
law 757
subst 751 752 90 756 758
refl 691
law 760
subst 750 691 90 759 761
subst 749 691 684 697 762
refl 91
law 764
subst 748 90 684 763 765
subst 673 735 675 747 766
subst 673 675 676 734 767
subst 667 25 5 672 768
mp 92 665 769
intro 770
mp 664 175 771
intro 772
gen 773
mp 85 175 774
intro 775
dne 776
intro 777
gen 778
gen 779
mp 98 660 780
intro 781
= 436 1
spec 84 0 175
= 517 1
add0 5
law 786
subst 785 5 1 175 787
mp 783 784 788
intro 789
intro 790
gen 791
gen 792
mp 89 782 793
intro 794
spec 78 1 175
spec 3 1 175
mp 3 796 797
intro 798
gen 799
mp 81 795 800
intro 801
* 57 101
* 5 101
* 17 804
= 803 805
imp 72 806
all 807
* 47 0
* 1 0
* 5 810
= 809 811
ind 72
* 57 0
= 814 1
= 0 1
* 5 0
* 17 0
= 818 58
= 1 817
mul0 1
law 821
refl 810
law 823
subst 820 810 0 822 824
refl 817
law 826
subst 819 0 810 825 827
= 1 818
mul0 5
law 830
subst 829 817 0 831 827
subst 816 817 811 828 832
mul0 47
law 834
subst 815 0 811 833 835
mp 812 813 836
* 136 17
* 838 6
= 839 1
+ 70 57
* 838 5
+ 842 838
= 843 1
+ 71 57
* 136 57
+ 846 838
= 847 1
+ 47 5
* 17 849
+ 57 17
* 136 851
* 136 1
= 852 853
* 17 6
= 1 855
mulS 5 1
law 857
refl 804
law 859
subst 856 804 849 858 860
refl 850
law 862
subst 854 849 804 861 863
= 1 852
+ 57 1
* 136 866
+ 846 853
= 867 868
* 139 8
* 139 5
* 139 1
+ 871 872
= 870 873
all 874
spec 62 17 175
spec 875 47 876
spec 869 5 877
subst 865 850 845 878 863
subst 848 850 805 864 879
+ 1 838
= 843 881
refl 841
law 883
subst 882 70 71 175 884
subst 844 845 805 880 885
mulS 57 1
law 887
subst 840 841 805 886 888
intro 889
gen 890
mp 808 837 891
gen 892
gen 893
mp 75 802 894
intro 895
+ 136 17
* 897 5
= 898 1
* 1 18
* 5 897
= 901 1
* 1 17
+ 903 52
* 5 136
* 5 17
+ 905 906
= 907 1
+ 58 52
* 136 5
+ 910 906
+ 910 1
= 911 912
spec 54 1 175
spec 53 5 914
refl 909
law 916
subst 913 52 47 915 917
+ 1 906
= 907 919
spec 53 17 914
refl 904
law 922
subst 920 903 58 921 923
subst 908 909 65 918 924
* 5 342
+ 905 47
= 926 927
spec 62 1 175
spec 61 17 929
spec 928 5 930
subst 902 904 65 925 931
* 897 1
* 1 897
= 933 934
spec 54 18 175
spec 935 1 936
subst 899 900 65 932 937
gen 938
gen 939
gen 940
mp 69 896 941
intro 942
+ 5 101
* 17 944
* 17 101
+ 57 946
= 945 947
imp 60 948
all 949
* 5 434
+ 47 817
= 951 952
ind 60
* 17 436
= 955 1
= 57 1
+ 47 0
+ 57 0
= 959 866
refl 958
law 961
subst 960 0 817 832 962
= 1 959
add0 47
law 965
subst 964 958 47 966 962
subst 957 958 952 963 967
= 955 58
refl 951
law 970
subst 969 434 1 440 971
subst 956 47 952 968 972
mp 953 954 973
+ 17 6
* 136 975
= 976 1
* 17 9
s 18
* 136 979
= 980 1
+ 56 17
* 136 18
+ 983 136
= 984 1
+ 59 17
+ 838 910
+ 987 136
= 988 1
+ 58 17
+ 57 990
+ 910 136
+ 838 992
+ 838 1
= 993 994
* 136 6
= 1 996
mulS 17 1
law 998
refl 946
law 1000
subst 997 946 990 999 1001
refl 991
law 1003
subst 995 990 946 1002 1004
+ 987 1
+ 838 912
= 1006 1007
* 139 136
+ 1009 5
+ 1010 1
+ 1009 8
= 1011 1012
all 1013
spec 23 57 175
spec 1014 58 1015
spec 1008 17 1016
subst 989 991 947 1005 1017
= 984 393
refl 982
law 1020
subst 1019 56 59 175 1021
subst 985 986 947 1018 1022
mulS 17 8
law 1024
subst 981 982 947 1023 1025
= 976 853
addS 5 1
law 1028
refl 945
law 1030
subst 1027 944 9 1029 1031
subst 977 978 947 1026 1032
intro 1033
gen 1034
mp 950 974 1035
gen 1036
gen 1037
mp 63 943 1038
intro 1039
* 101 5
= 804 1041
imp 53 1042
all 1043
= 810 36
ind 53
= 817 1
* 0 5
= 1 1048
spec 37 1 175
refl 36
law 1051
subst 1049 36 0 1050 1052
subst 1047 0 36 1053 822
mp 1045 1046 1054
= 855 1
= 851 1
+ 52 5
* 6 17
= 1 1059
spec 50 1 175
spec 49 5 1061
refl 1041
law 1063
subst 1060 1041 1058 1062 1064
= 851 674
refl 849
law 1067
subst 1066 47 52 175 1068
subst 1057 1058 1041 1065 1069
subst 1056 849 1041 1070 858
intro 1071
gen 1072
mp 1044 1055 1073
gen 1074
mp 55 1040 1075
intro 1076
* 6 101
+ 804 101
= 1078 1079
imp 49 1080
all 1081
* 101 0
+ 810 0
= 1083 1084
ind 49
* 6 0
= 1087 1
+ 817 0
= 1 1089
add0 810
law 1091
refl 1084
law 1093
subst 1090 1084 810 1092 1094
subst 816 810 1084 1095 825
mul0 101
law 1097
subst 1088 0 1084 1096 1098
mp 1085 1086 1099
* 90 6
= 1101 1
+ 46 6
* 90 5
+ 1104 90
= 1105 1
+ 48 6
+ 57 5
+ 1108 90
= 1109 1
+ 48 5
s 1111
+ 1108 17
s 1113
= 1114 1
+ 849 1
s 1116
+ 851 5
s 1118
= 1119 1
+ 849 101
+ 851 6
+ 1 6
= 1122 1123
refl 1121
law 1125
subst 1124 849 804 861 1126
= 1 1122
addS 849 1
law 1129
subst 1128 1121 1117 1130 1126
subst 1120 1121 1079 1127 1131
= 1114 101
+ 1108 1
+ 866 5
= 1134 1135
+ 838 5
+ 1137 1
+ 994 5
= 1138 1139
all 1140
spec 29 47 175
spec 1141 1 1142
spec 1136 5 1143
refl 1112
law 1145
subst 1133 1111 1116 1144 1146
subst 1115 1117 1079 1132 1147
addS 48 5
law 1149
subst 1110 1112 1079 1148 1150
+ 1 90
= 1105 1152
refl 1103
law 1154
subst 1153 46 48 175 1155
subst 1106 1107 1079 1151 1156
mulS 6 1
law 1158
subst 1102 1103 1079 1157 1159
intro 1160
gen 1161
mp 1082 1100 1162
gen 1163
mp 51 1077 1164
intro 1165
* 39 101
= 1167 101
imp 44 1168
all 1169
* 39 0
= 1171 0
ind 44
mul0 39
law 1174
mp 1172 1173 1175
* 39 6
= 1177 1
+ 43 39
* 39 5
+ 1180 39
= 1181 1
+ 43 0
s 1183
+ 1180 0
s 1185
= 1186 1
s 43
s 1180
= 1189 101
refl 1188
law 1191
subst 1190 43 1 175 1192
= 1186 101
add0 43
law 1195
refl 1184
law 1197
subst 1194 1183 43 1196 1198
subst 1187 1188 101 1193 1199
addS 43 0
law 1201
subst 1182 1184 101 1200 1202
mulS 39 1
law 1204
subst 1178 1179 101 1203 1205
intro 1206
gen 1207
mp 1170 1176 1208
mp 45 1166 1209
intro 1210
* 5 39
= 1212 1
+ 810 1
+ 817 5
= 1215 1
= 1215 13
refl 1214
law 1218
subst 1217 810 0 822 1219
subst 1216 2 1 797 1220
mulS 1 0
law 1222
subst 1213 1214 1 1221 1223
gen 1224
mp 42 1211 1225
intro 1226
* 0 101
= 1228 0
imp 37 1229
all 1230
* 0 0
= 1232 0
ind 37
mul0 0
law 1235
mp 1233 1234 1236
* 0 6
= 1238 1
+ 36 0
+ 1048 0
= 1241 1
add0 36
law 1243
subst 1242 36 0 175 1244
mulS 0 1
law 1246
subst 1239 1240 0 1245 1247
intro 1248
gen 1249
mp 1231 1237 1250
mp 38 1227 1251
intro 1252
+ 136 18
= 1254 1
+ 897 5
= 1256 1
+ 5 17
+ 1258 1
+ 17 136
+ 1260 1
+ 17 342
= 1261 1262
+ 379 1
+ 136 8
= 1264 1265
all 1266
spec 23 5 175
spec 1267 17 1268
spec 1263 1 1269
= 1256 13
spec 695 5 696
refl 19
law 1273
subst 1271 18 1258 1272 1274
subst 1257 1259 31 1270 1275
= 1 1256
+ 897 1
+ 136 25
= 1278 1279
+ 405 1
+ 139 8
= 1281 1282
all 1283
spec 23 17 175
spec 1284 5 1285
spec 1280 1 1286
subst 1277 19 20 1287 1274
subst 1255 19 31 1276 1288
gen 1289
gen 1290
gen 1291
mp 35 1253 1292
intro 1293
+ 17 13
+ 379 17
= 1 1296
spec 1284 1 1285
spec 1266 5 1298
refl 26
law 1300
subst 1297 26 1295 1299 1301
= 1254 342
= 25 674
spec 15 5 175
spec 1304 1 1305
refl 20
law 1307
subst 1303 8 13 1306 1308
subst 1255 1295 26 1302 1309
subst 1257 20 26 1310 1287
gen 1311
gen 1312
gen 1313
mp 30 1294 1314
intro 1315
+ 18 101
+ 17 944
= 1317 1318
imp 21 1319
all 1320
+ 8 0
+ 5 434
= 1322 1323
ind 21
+ 18 0
= 1326 1
= 18 25
= 1 436
refl 434
law 1330
subst 1329 434 1 440 1331
refl 8
law 1333
subst 1328 1 434 1332 1334
add0 8
law 1336
subst 1327 8 1323 1335 1337
mp 1324 1325 1338
+ 897 6
= 1340 1
s 19
s 1256
= 1343 1
s 20
s 1254
= 1346 1
+ 17 9
+ 136 979
= 1349 342
= 1 975
refl 944
law 1352
subst 1351 944 9 1029 1353
refl 1348
law 1355
subst 1350 9 944 1354 1356
= 1 1349
addS 17 8
law 1359
subst 1358 1348 1345 1360 1356
subst 1347 1348 1318 1357 1361
= 1343 101
refl 1342
law 1364
subst 1363 19 20 175 1365
subst 1344 1345 1318 1362 1366
addS 18 1
law 1368
subst 1341 1342 1318 1367 1369
intro 1370
gen 1371
mp 1321 1339 1372
gen 1373
gen 1374
mp 24 1316 1375
intro 1376
+ 101 5
= 944 1378
imp 14 1379
all 1380
= 434 2
ind 14
+ 0 5
= 1 1384
refl 2
law 1386
subst 1385 2 1 797 1387
subst 783 1 2 1388 440
mp 1382 1383 1389
= 975 1
= 979 1
s 13
+ 6 17
= 1 1394
spec 11 1 175
spec 10 5 1396
refl 1378
law 1398
subst 1395 1378 1393 1397 1399
= 979 101
refl 9
law 1402
subst 1401 8 13 175 1403
subst 1392 1393 1378 1400 1404
subst 1391 9 1378 1405 1029
intro 1406
gen 1407
mp 1381 1390 1408
gen 1409
mp 16 1377 1410
intro 1411
+ 6 101
s 944
= 1413 1414
imp 10 1415
all 1416
+ 101 0
= 1418 435
ind 10
+ 6 0
= 1421 1
subst 627 1 434 1332 652
add0 101
law 1424
subst 1422 101 435 1423 1425
mp 1419 1420 1426
+ 90 6
= 1428 1
s 7
+ 90 5
s 1431
= 1432 1
s 9
s 979
= 1435 101
refl 1434
law 1437
subst 1436 9 944 1354 1438
= 1432 101
refl 1430
law 1441
subst 1440 7 9 175 1442
subst 1433 1434 1414 1439 1443
addS 6 1
law 1445
subst 1429 1430 1414 1444 1446
intro 1447
gen 1448
mp 1417 1427 1449
gen 1450
mp 12 1412 1451
intro 1452
+ 0 101
= 1454 101
imp 3 1455
all 1456
+ 0 0
= 1458 0
ind 3
add0 0
law 1461
mp 1459 1460 1462
+ 0 6
= 1464 1
s 2
s 1384
= 1467 101
refl 1466
law 1469
subst 1468 2 1 175 1470
addS 0 1
law 1472
subst 1465 1466 101 1471 1473
intro 1474
gen 1475
mp 1457 1463 1476
mp 4 1453 1477"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n0) → False)) → False) → (n2 = (Nat.succ n1))) → (((((n1 = n0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n2 = n1)) → False)) → False) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n0) → False)) → False) → (n3 = (Nat.succ n1))) → (((((n1 = n0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n3 = n1)) → False)) → False) → False)) → False) → (n2 = n3))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n1) + n4) = n0)) → (n2 = (Nat.succ n1))) ∧ (((n1 = n0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n2 = n1)))) → ((((∃ n4 : Nat, (((Nat.succ n1) + n4) = n0)) → (n3 = (Nat.succ n1))) ∧ (((n1 = n0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n3 = n1)))) → (n2 = n3))))))) :=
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
