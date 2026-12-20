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
  peanis_table% "v n1
v n0
* 0 1
v n5
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n2
= 2 9
imp 10 5
all 11
imp 12 5
z
s 14
= 1 15
imp 13 16
imp 8 17
all 18
v n4
* 9 20
* 3 0
+ 21 22
v n3
* 9 24
* 3 1
+ 25 26
= 23 27
imp 28 5
all 29
imp 30 5
imp 31 5
all 32
imp 33 5
+ 20 22
+ 24 26
= 35 36
imp 37 5
all 38
imp 39 5
imp 40 5
all 41
imp 42 5
imp 34 43
imp 19 44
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 5 1
= 25 5
imp 115 89
all 116
imp 117 89
imp 114 118
all 119
all 120
v n3
+ 122 1
= 123 17
imp 124 89
all 125
imp 126 89
= 123 5
imp 128 89
all 129
imp 130 89
imp 118 131
imp 127 132
all 133
all 134
all 135
v n4
+ 137 1
= 138 122
imp 139 89
all 140
imp 141 89
+ 137 17
+ 143 1
+ 122 5
= 144 145
imp 146 89
all 147
imp 148 89
imp 118 149
imp 142 150
all 151
all 152
all 153
all 154
* 137 17
+ 156 1
* 122 5
= 157 158
imp 159 89
all 160
imp 161 89
imp 118 162
imp 142 163
all 164
all 165
all 166
all 167
+ 145 1
= 169 18
imp 170 89
all 171
imp 172 89
imp 173 127
all 174
all 175
all 176
s 17
+ 178 1
= 179 6
imp 180 89
all 181
imp 182 89
imp 118 183
all 184
all 185
= 7 5
imp 187 89
all 188
imp 189 89
imp 190 89
all 191
= 179 5
imp 193 89
all 194
imp 195 89
imp 114 89
imp 196 197
all 198
all 199
= 1 0
imp 201 89
s 1
= 5 203
imp 204 89
all 205
imp 206 89
imp 202 207
all 208
imp 118 89
= 8 17
imp 211 89
all 212
imp 213 89
imp 210 214
all 215
all 216
imp 197 196
imp 118 218
all 219
all 220
imp 214 114
imp 118 222
all 223
all 224
= 8 0
imp 226 201
all 227
all 228
* 17 203
* 5 203
= 230 231
imp 232 37
imp 127 233
all 234
all 235
all 236
all 233
all 238
all 239
* 137 5
+ 122 241
* 137 1
+ 17 243
= 242 244
imp 245 89
all 246
imp 247 89
imp 248 89
all 249
imp 250 89
+ 17 241
+ 122 243
= 252 253
imp 254 89
all 255
imp 256 89
imp 257 89
all 258
imp 259 89
imp 251 260
all 261
all 262
all 263
imp 226 89
all 265
imp 266 89
imp 267 201
all 268
* 122 1
= 270 17
imp 271 89
all 272
imp 273 89
= 270 18
imp 275 89
all 276
imp 277 89
= 270 5
imp 279 89
all 280
imp 281 89
imp 278 282
imp 274 283
all 284
all 285
all 286
imp 278 274
imp 282 288
all 289
all 290
all 291
+ 17 158
+ 0 270
= 293 294
imp 295 89
all 296
imp 297 89
imp 298 89
all 299
imp 300 89
= 70 5
imp 302 89
all 303
imp 304 89
imp 301 305
all 306
all 307
+ 17 137
v n5
* 310 5
+ 309 311
+ 17 122
* 310 1
+ 313 314
= 312 315
imp 316 89
all 317
imp 318 89
imp 319 89
all 320
imp 321 89
+ 137 311
+ 122 314
= 323 324
imp 325 89
all 326
imp 327 89
imp 328 89
all 329
imp 330 89
imp 322 331
all 332
all 333
all 334
all 335
imp 331 322
all 337
all 338
all 339
all 340
imp 305 301
all 342
all 343
+ 122 17
+ 345 243
= 242 346
imp 347 89
all 348
imp 349 89
imp 350 89
all 351
imp 352 89
imp 353 282
imp 282 353
imp 355 89
imp 354 356
imp 357 89
all 358
all 359
all 360
= 243 5
imp 362 89
all 363
imp 364 89
imp 331 365
imp 365 331
imp 367 89
imp 366 368
imp 369 89
imp 115 370
all 371
all 372
all 373
all 374
* 122 310
v n6
* 377 5
+ 376 378
* 122 137
* 377 1
+ 380 381
= 379 382
imp 383 89
all 384
imp 385 89
imp 386 89
all 387
imp 388 89
= 381 158
imp 390 89
all 391
imp 392 89
imp 393 305
all 394
+ 310 69
+ 137 70
= 396 397
imp 398 89
all 399
imp 400 89
imp 401 89
all 402
imp 403 89
imp 395 404
imp 389 405
all 406
all 407
all 408
all 409
all 410
= 59 17
imp 412 89
all 413
imp 414 89
imp 415 415
imp 102 416
all 417
imp 418 89
imp 92 419
imp 420 89
imp 421 89
imp 102 422
imp 423 89
all 424
+ 51 1
= 426 5
imp 427 89
all 428
imp 429 89
imp 430 207
all 431
= 426 6
imp 433 89
all 434
imp 435 89
all 436
s 122
= 7 438
imp 439 89
all 440
imp 441 89
* 438 1
+ 443 5
= 444 17
imp 445 89
all 446
imp 447 89
imp 448 89
imp 442 449
imp 450 89
imp 451 89
all 452
imp 453 89
all 454
all 455
= 7 122
imp 457 89
all 458
imp 459 89
+ 69 1
= 461 122
imp 462 89
imp 460 463
imp 464 89
imp 465 89
all 466
imp 467 89
imp 468 89
all 469
imp 470 89
imp 430 471
all 472
all 473
= 17 0
= 1 122
imp 475 476
= 426 122
imp 478 89
all 479
imp 480 89
+ 270 5
= 482 137
imp 483 89
all 484
imp 485 89
imp 486 89
imp 460 487
imp 488 89
imp 481 489
imp 490 89
imp 477 491
imp 492 89
imp 465 493
all 494
all 495
all 496
all 497
= 5 0
= 1 17
imp 499 500
= 426 17
imp 502 89
all 503
imp 504 89
= 7 17
imp 506 89
all 507
imp 508 89
+ 70 5
= 510 122
imp 511 89
all 512
imp 513 89
imp 514 89
imp 509 515
imp 516 89
imp 505 517
imp 518 89
imp 501 519
imp 520 89
imp 521 89
all 522
imp 523 89
all 524
all 525
imp 183 118
all 527
all 528
= 59 122
imp 530 89
all 531
imp 532 89
= 59 137
imp 534 89
all 535
imp 536 89
imp 533 415
imp 537 538
all 539
imp 540 89
imp 415 541
imp 542 89
imp 543 89
imp 533 544
imp 545 89
imp 537 415
imp 533 547
all 548
imp 549 89
imp 533 550
imp 551 89
imp 552 89
imp 415 553
imp 554 89
imp 546 555
all 556
all 557
all 558
+ 122 311
+ 17 314
= 560 561
imp 562 89
all 563
imp 564 89
imp 565 89
all 566
imp 567 89
= 323 561
imp 569 89
all 570
imp 571 89
imp 572 89
all 573
imp 574 89
imp 568 575
imp 331 576
all 577
all 578
all 579
all 580
= 243 122
imp 582 89
all 583
imp 584 89
imp 251 568
imp 585 586
all 587
all 588
all 589
all 590
= 59 310
imp 592 89
all 593
imp 594 89
imp 595 415
imp 537 596
all 597
imp 598 89
imp 537 599
imp 600 89
imp 601 89
imp 533 602
imp 603 89
imp 533 596
all 605
imp 606 89
imp 537 607
imp 608 89
imp 609 89
imp 415 610
imp 611 89
imp 604 612
imp 331 613
all 614
all 615
all 616
all 617
imp 475 499
= 7 137
imp 620 89
all 621
imp 622 89
* 122 17
+ 624 1
= 625 137
imp 626 89
imp 623 627
imp 628 89
imp 629 89
all 630
imp 631 89
imp 481 632
imp 633 89
imp 619 634
imp 635 89
imp 465 636
all 637
all 638
all 639
all 640
imp 499 201
imp 505 468
imp 643 89
imp 642 644
imp 645 89
imp 646 89
all 647
imp 648 89
all 649
all 650
imp 210 509
all 652
all 653
s 137
+ 655 1
s 310
= 656 657
imp 658 89
all 659
imp 660 89
* 655 5
+ 662 122
= 663 310
* 655 1
+ 665 17
= 666 310
imp 667 214
imp 664 668
imp 661 669
all 670
all 671
all 672
all 673
all 674
all 675
+ 438 1
= 677 310
imp 678 89
all 679
imp 680 89
* 137 122
+ 682 17
= 683 310
imp 684 89
imp 681 685
imp 686 89
= 7 310
imp 688 89
all 689
imp 690 89
+ 241 1
= 692 310
imp 693 89
imp 691 694
imp 695 89
= 122 5
= 17 1
imp 698 89
imp 697 699
imp 700 89
imp 696 701
imp 687 702
all 703
all 704
all 705
all 706
all 707
all 708
imp 493 465
imp 636 710
imp 481 711
all 712
all 713
all 714
all 715
imp 493 462
imp 636 717
all 718
all 719
all 720
all 721
+ 137 270
= 293 723
imp 724 89
all 725
imp 726 89
imp 727 89
all 728
imp 729 89
imp 521 730
all 731
all 732
all 733
= 122 0
= 5 17
imp 735 736
= 426 137
imp 738 89
all 739
imp 740 89
= 179 137
imp 742 89
all 743
imp 744 89
+ 243 17
= 746 122
imp 747 89
all 748
imp 749 89
imp 750 89
imp 745 751
imp 752 89
imp 741 753
imp 754 89
imp 737 755
imp 756 89
imp 595 547
all 758
imp 759 89
imp 533 760
imp 761 89
imp 762 89
imp 537 763
imp 764 89
imp 612 765
imp 757 766
all 767
all 768
all 769
all 770
= 25 122
imp 772 89
all 773
imp 774 89
imp 546 89
all 776
imp 777 89
imp 775 778
all 779
all 780
all 781
all 778
all 783
imp 305 282
imp 274 785
all 786
all 787
all 788
* 624 1
= 790 158
imp 791 89
all 792
imp 793 89
imp 305 794
all 795
all 796
all 797
imp 475 89
imp 794 305
imp 799 800
all 801
all 802
all 803
= 270 310
imp 805 89
all 806
imp 807 89
= 270 137
imp 809 89
all 810
imp 811 89
= 59 377
imp 813 89
all 814
imp 815 89
imp 595 537
imp 816 817
all 818
imp 819 89
imp 812 820
imp 821 89
imp 822 89
imp 808 823
imp 824 89
* 17 310
= 59 826
imp 827 89
all 828
imp 829 89
* 17 137
= 59 831
imp 832 89
all 833
imp 834 89
* 17 122
= 59 836
imp 837 89
all 838
imp 839 89
imp 835 840
imp 830 841
imp 825 842
all 843
all 844
all 845
all 846
all 847
imp 114 305
all 849
all 850
= 1 51
imp 415 852
imp 533 853
all 854
= 55 17
imp 856 89
all 857
imp 858 89
= 59 51
imp 860 89
all 861
imp 862 89
imp 415 863
imp 533 864
all 865
imp 866 89
imp 97 867
imp 868 89
imp 869 89
imp 859 870
imp 871 89
imp 855 872
all 873
all 874
= 270 69
imp 876 89
all 877
imp 878 89
imp 274 879
all 880
all 881
all 882
imp 533 852
imp 415 884
all 885
= 59 624
imp 887 89
all 888
imp 889 89
imp 890 533
imp 533 890
imp 892 89
imp 891 893
imp 894 89
imp 886 895
all 896
all 897
all 898
= 314 69
imp 900 89
all 901
imp 902 89
= 314 5
imp 904 89
all 905
imp 906 89
imp 903 907
all 908
+ 831 311
+ 836 314
= 910 911
imp 912 89
all 913
imp 914 89
imp 915 89
all 916
imp 917 89
* 122 377
v n7
* 920 5
+ 919 921
* 920 1
+ 376 923
= 922 924
imp 925 89
all 926
imp 927 89
imp 928 89
all 929
imp 930 89
= 923 158
imp 932 89
all 933
imp 934 89
imp 935 305
all 936
+ 377 69
+ 310 70
= 938 939
imp 940 89
all 941
imp 942 89
imp 943 89
all 944
imp 945 89
imp 937 946
imp 931 947
all 948
* 122 920
v n8
* 951 5
+ 950 952
* 951 1
+ 380 954
= 953 955
imp 956 89
all 957
imp 958 89
imp 959 89
all 960
imp 961 89
= 954 158
imp 963 89
all 964
imp 965 89
imp 966 305
all 967
+ 920 69
= 969 397
imp 970 89
all 971
imp 972 89
imp 973 89
all 974
imp 975 89
imp 968 976
imp 962 977
all 978
all 979
v n9
* 981 5
+ 376 982
* 981 1
+ 380 984
= 983 985
imp 986 89
all 987
imp 988 89
imp 989 89
all 990
imp 991 89
= 984 158
imp 993 89
all 994
imp 995 89
imp 996 305
all 997
imp 998 404
imp 992 999
all 1000
all 1001
all 1002
hyp
spec 410 122 1004
spec 1003 17 1005
spec 980 5 1006
spec 949 1 1007
spec 406 122 1008
mp 918 1009 1004
* 5 17
= 314 1011
imp 1012 89
all 1013
imp 1014 89
imp 1015 907
imp 907 1015
imp 1017 89
imp 1016 1018
imp 816 884
all 1020
imp 537 852
imp 415 1022
all 1023
imp 840 415
imp 415 840
imp 1026 89
imp 1025 1027
imp 1028 89
imp 1024 1029
spec 898 1 1004
spec 897 5 1031
spec 1030 137 1032
mp 1021 1033 1004
mp 1016 1004 1004
intro 1035
intro 1036
mp 1019 1034 1037
intro 1038
dne 1039
= 381 5
imp 1041 89
all 1042
imp 1043 89
* 1 17
= 70 1045
spec 66 5 1004
spec 1046 1 1047
subst 1044 59 64 1048 1004
mp 1015 1040 1049
intro 1050
gen 1051
mp 909 1010 1052
intro 1053
intro 1054
gen 1055
gen 1056
gen 1057
gen 1058
intro 1059
* 17 51
spec 53 17 1004
= 59 158
imp 1063 89
all 1064
imp 1065 89
imp 533 863
imp 415 1067
all 1068
imp 1069 89
imp 859 1070
imp 1071 89
imp 1072 89
imp 97 1073
imp 1074 89
= 55 122
imp 1076 89
all 1077
imp 1078 89
imp 537 863
imp 533 1080
all 1081
imp 1082 89
imp 1079 1083
imp 1084 89
imp 1085 89
imp 859 1086
imp 1087 89
= 59 156
imp 1089 89
all 1090
imp 1091 89
= 59 682
imp 1093 89
all 1094
imp 1095 89
* 137 51
= 59 1097
imp 1098 89
all 1099
imp 1100 89
imp 1096 1101
imp 1092 1102
imp 1088 1103
= 55 137
imp 1105 89
all 1106
imp 1107 89
imp 595 863
imp 537 1109
all 1110
imp 1111 89
imp 1108 1112
imp 1113 89
imp 1114 89
imp 1079 1115
imp 1116 89
= 59 1061
imp 1118 89
all 1119
imp 1120 89
imp 835 1121
imp 840 1122
imp 1117 1123
all 1124
imp 816 537
imp 595 1126
all 1127
imp 1128 89
imp 808 1129
imp 1130 89
imp 1131 89
imp 812 1132
imp 1133 89
imp 830 840
imp 835 1135
imp 1134 1136
all 1137
all 1138
spec 847 1 1004
spec 846 5 1140
spec 1139 51 1141
spec 1125 17 1142
spec 1104 1 1143
spec 874 1 1004
spec 873 5 1145
mp 886 1146 1004
mp 1075 1144 1147
= 1045 70
spec 1064 17 1004
= 1 158
* 1 122
= 270 1152
spec 66 17 1004
spec 1153 1 1154
refl 70
law 1156
subst 1151 70 1045 1155 1157
mp 1149 1150 1158
intro 1159
mp 1066 1148 1160
mp 890 1161 1004
subst 305 1061 17 1062 1162
intro 1163
mp 891 1004 1164
= 70 137
imp 1166 89
all 1167
imp 1168 89
= 70 241
imp 1170 89
all 1171
imp 1172 89
imp 1169 1173
spec 882 1 1004
spec 881 17 1175
spec 1174 5 1176
mp 533 1177 1004
intro 1178
mp 892 1165 1179
intro 1180
intro 1181
gen 1182
gen 1183
gen 1184
mp 899 1060 1185
intro 1186
= 243 624
imp 1188 89
all 1189
imp 1190 89
* 122 64
= 1192 69
spec 1189 64 1004
* 137 1011
= 1195 1
* 270 5
* 241 17
= 1198 1045
refl 1197
law 1200
subst 1199 270 17 1004 1201
= 1 1198
* 241 1
* 137 59
= 1204 1205
* 311 1
* 310 59
= 1207 1208
all 1209
spec 86 122 1004
spec 1210 1 1211
spec 1206 5 1212
subst 1203 1197 1192 1213 1201
subst 1196 1197 69 1202 1214
mp 1193 1194 1215
intro 1216
mp 1191 1004 1217
intro 1218
gen 1219
mp 273 1004 1220
intro 1221
dne 1222
intro 1223
gen 1224
gen 1225
gen 1226
mp 883 1187 1227
intro 1228
spec 97 5 1004
mp 859 1004 1230
spec 97 1 1004
mp 97 1004 1232
spec 850 1 1004
spec 849 51 1234
imp 537 884
spec 1236 1 1004
mp 533 1237 1004
mp 415 1238 1004
mp 852 1235 1239
intro 1240
intro 1241
gen 1242
mp 866 1233 1243
intro 1244
mp 869 1231 1245
intro 1246
intro 1247
gen 1248
gen 1249
mp 875 1229 1250
intro 1251
spec 92 5 1004
subst 282 5 1 1004 1253
intro 1254
gen 1255
gen 1256
mp 851 1252 1257
intro 1258
imp 499 89
= 59 919
imp 1261 89
all 1262
imp 1263 89
= 59 376
imp 1265 89
all 1266
imp 1267 89
* 137 920
= 59 1269
imp 1270 89
all 1271
imp 1272 89
* 137 377
= 59 1274
imp 1275 89
all 1276
imp 1277 89
imp 1278 415
imp 1273 1279
all 1280
imp 1281 89
imp 1268 1282
imp 1283 89
imp 1284 89
imp 1264 1285
imp 1286 89
imp 1287 89
all 1288
* 310 951
= 59 1290
imp 1291 89
all 1292
imp 1293 89
imp 1294 538
all 1295
imp 1296 89
imp 415 1297
imp 1298 89
imp 1299 89
imp 1273 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
* 5 122
* 5 137
spec 783 1307 1004
spec 1305 1306 1308
= 70 380
imp 1310 89
all 1311
imp 1312 89
= 270 376
imp 1314 89
all 1315
imp 1316 89
= 270 919
imp 1318 89
all 1319
imp 1320 89
mp 1284 1004 1004
intro 1322
intro 1323
mp 1286 1004 1324
intro 1325
dne 1326
mp 1281 1004 1004
intro 1328
intro 1329
mp 1283 1327 1330
intro 1331
dne 1332
spec 1280 17 1333
= 826 826
spec 1319 310 1004
refl 826
law 1337
mp 1335 1336 1338
intro 1339
mp 1321 1334 1340
= 831 831
spec 1315 137 1004
refl 831
law 1344
mp 1342 1343 1345
intro 1346
mp 1317 1341 1347
* 137 310
= 270 1349
imp 1350 89
all 1351
imp 1352 89
= 70 1349
imp 1354 89
all 1355
imp 1356 89
imp 282 365
imp 585 1358
= 314 17
imp 1360 89
all 1361
imp 1362 89
imp 305 907
imp 1363 1364
all 1365
spec 788 17 1004
spec 1366 5 1367
spec 1359 380 1368
= 270 1274
imp 1370 89
all 1371
imp 1372 89
= 270 1269
imp 1374 89
all 1375
imp 1376 89
* 310 920
= 59 1378
imp 1379 89
all 1380
imp 1381 89
imp 1382 533
imp 1294 1383
= 70 1274
imp 1385 89
all 1386
imp 1387 89
all 1384
imp 1389 89
imp 1388 1390
= 70 1269
imp 1392 89
all 1393
imp 1394 89
imp 1391 89
imp 1396 89
imp 1395 1397
mp 1396 1004 1004
intro 1399
intro 1400
mp 1398 1004 1401
intro 1402
dne 1403
mp 1389 1004 1004
intro 1405
intro 1406
mp 1391 1404 1407
intro 1408
dne 1409
spec 1384 17 1410
mp 1377 1411 1004
mp 1373 1412 1004
mp 274 1369 1413
* 310 377
= 59 1415
imp 1416 89
all 1417
imp 1418 89
* 310 17
* 1420 1
= 1421 311
imp 1422 89
all 1423
imp 1424 89
imp 305 1425
* 377 17
* 1427 1
= 1428 378
imp 1429 89
all 1430
imp 1431 89
imp 305 1432
all 1433
spec 797 122 1004
spec 1434 1 1435
spec 1426 137 1436
= 59 920
imp 1438 89
all 1439
imp 1440 89
= 59 951
imp 1442 89
all 1443
imp 1444 89
imp 1441 816
imp 1445 1446
= 314 377
imp 1448 89
all 1449
imp 1450 89
all 1447
imp 1452 89
imp 1451 1453
= 314 920
imp 1455 89
all 1456
imp 1457 89
imp 1454 89
imp 1459 89
imp 1458 1460
mp 1459 1004 1004
intro 1462
intro 1463
mp 1461 1004 1464
intro 1465
dne 1466
mp 1452 1004 1004
intro 1468
intro 1469
mp 1454 1467 1470
intro 1471
dne 1472
spec 1447 1 1473
= 1204 1269
imp 1475 89
all 1476
imp 1477 89
imp 735 89
= 137 0
imp 1480 89
imp 1425 305
imp 1481 1482
= 310 0
imp 1484 89
imp 1432 305
imp 1485 1486
all 1487
spec 803 122 1004
spec 1488 1 1489
spec 1483 377 1490
mp 1479 1491 1004
= 1 241
refl 270
law 1494
subst 1493 270 5 1004 1495
mp 1395 1004 1004
intro 1497
intro 1498
mp 1398 1004 1499
intro 1500
dne 1501
subst 1294 5 270 1496 1502
mp 1478 1492 1503
mp 1441 1474 1504
= 1204 1274
imp 1506 89
all 1507
imp 1508 89
spec 1483 310 1490
mp 1479 1510 1004
mp 1388 1004 1004
intro 1512
intro 1513
mp 1391 1404 1514
intro 1515
dne 1516
subst 1382 5 270 1496 1517
mp 1509 1511 1518
mp 816 1505 1519
mp 595 1437 1520
subst 1419 270 5 1004 1521
mp 1357 1414 1522
mp 1353 1004 1523
intro 1524
gen 1525
mp 281 1348 1526
intro 1527
dne 1528
mp 1313 1004 1529
intro 1530
gen 1531
mp 1289 1309 1532
intro 1533
dne 1534
mp 840 1004 1535
intro 1536
= 1 836
= 1152 0
refl 5
law 1540
subst 500 5 0 1004 1541
spec 49 17 1004
subst 1539 0 5 1542 1543
refl 1011
law 1545
subst 1538 1011 0 1544 1546
spec 102 1 1004
subst 305 0 1011 1547 1548
mp 840 1004 1549
intro 1550
mp 1260 1537 1551
intro 1552
dne 1553
intro 1554
intro 1555
intro 1556
gen 1557
gen 1558
gen 1559
gen 1560
gen 1561
mp 848 1259 1562
intro 1563
spec 272 1 1004
= 137 203
imp 1566 89
all 1567
spec 208 122 1004
mp 1479 1569 1004
= 158 17
* 158 203
= 1572 230
* 156 203
* 122 203
= 1574 1575
= 156 122
imp 1576 1577
* 310 122
* 1579 203
= 1580 231
= 1579 5
imp 1581 1582
all 1583
spec 239 158 1004
spec 1584 17 1585
spec 1578 1 1586
* 156 1
= 1588 270
* 156 310
= 1590 1
* 682 5
* 310 137
* 1593 17
= 1594 1
* 1 310
= 314 1596
spec 66 137 1004
spec 1597 17 1598
subst 1595 156 831 1599 1004
* 5 380
= 1 1594
* 380 5
* 1349 17
= 1604 1
* 122 1307
* 137 826
= 1607 1
* 1306 137
* 831 1
* 17 243
= 1610 1611
* 158 1
* 122 59
= 1613 1614
all 1615
spec 86 5 1004
spec 1616 122 1617
spec 1612 137 1618
* 158 137
= 1590 1596
* 1 137
= 243 1622
spec 66 122 1004
spec 1623 5 1624
refl 1620
law 1626
subst 1621 158 1306 1625 1627
= 1 1590
* 137 70
= 1588 1630
spec 1210 5 1211
spec 1631 137 1632
subst 1629 1620 1606 1633 1627
subst 1608 1620 1609 1628 1634
subst 1608 1609 1601 1619 1635
* 122 241
* 137 1420
= 1638 243
spec 1597 5 1598
refl 1637
law 1641
subst 1639 241 1307 1640 1642
* 1349 1
* 137 314
= 1644 1645
spec 1210 137 1211
spec 1646 5 1647
subst 1605 1637 1606 1643 1648
subst 1605 1606 1601 1636 1649
= 1594 1045
spec 1597 122 1598
refl 1592
law 1653
subst 1651 682 380 1652 1654
subst 1595 1603 1601 1650 1655
subst 1602 1592 1601 1656 1654
subst 1591 1609 1601 1619 1628
subst 1591 1601 1592 1657 1658
subst 1591 1592 831 1600 1659
subst 1589 137 203 1004 1660
mp 1573 1587 1661
mp 1571 1004 1662
intro 1663
gen 1664
mp 1568 1570 1665
intro 1666
dne 1667
mp 302 1565 1668
intro 1669
mp 274 1004 1670
intro 1671
gen 1672
mp 793 1004 1673
intro 1674
dne 1675
intro 1676
intro 1677
gen 1678
gen 1679
gen 1680
mp 804 1564 1681
intro 1682
* 682 1
= 1684 156
imp 1685 89
all 1686
imp 1687 89
spec 1686 1 1004
= 1592 1
* 122 70
* 137 158
= 1692 243
refl 1691
law 1694
subst 1693 70 5 1004 1695
* 1 836
= 1 1692
= 1692 1
* 122 1045
* 137 1306
= 1701 1
* 1 624
* 5 682
= 1704 59
spec 1623 17 1624
refl 1703
law 1707
subst 1705 624 836 1706 1708
* 1152 17
* 1307 1
* 5 243
= 1711 1712
spec 86 1 1004
spec 85 122 1714
spec 1713 17 1715
* 270 17
* 241 122
= 1718 1152
spec 1623 1 1624
refl 1717
law 1721
subst 1719 270 1152 1720 1722
= 1 1718
spec 1206 17 1212
subst 1724 1717 1700 1725 1722
subst 1702 1717 1710 1723 1726
subst 1702 1710 1703 1716 1727
subst 1702 1703 1697 1709 1728
subst 1693 70 1045 1155 1695
subst 1699 1700 1697 1729 1730
subst 1698 1691 1697 1731 1695
* 836 1
= 1603 1
* 17 1152
= 1606 1
* 1045 122
* 1306 1
* 5 270
= 1738 1739
spec 85 17 1714
spec 1740 122 1741
* 70 122
= 1620 1622
refl 1743
law 1745
subst 1744 70 1045 1155 1746
= 1 1620
all 1206
spec 86 17 1004
spec 1749 1 1750
spec 1615 122 1751
subst 1748 1743 1735 1752 1746
subst 1736 1743 1737 1747 1753
subst 1736 1737 1697 1742 1754
* 17 270
= 1637 270
refl 1756
law 1758
subst 1757 270 1152 1720 1759
* 380 1
* 122 243
= 1761 1762
spec 1749 122 1750
spec 1763 1 1764
subst 1734 1756 1735 1760 1765
subst 1734 1735 1697 1755 1766
= 1592 64
refl 790
law 1769
subst 1768 624 836 1706 1770
subst 1690 1733 1697 1767 1771
subst 1690 1697 1691 1732 1772
subst 1690 1691 158 1696 1773
mp 791 1689 1774
intro 1775
mp 1688 1004 1776
intro 1777
gen 1778
mp 304 1004 1779
intro 1780
dne 1781
intro 1782
gen 1783
gen 1784
gen 1785
mp 798 1683 1786
intro 1787
= 243 17
imp 1789 89
all 1790
imp 1791 89
= 314 122
imp 1793 89
all 1794
imp 1795 89
= 1205 17
spec 1794 59 1004
* 310 69
= 1799 1
* 1420 5
= 1801 1
= 1801 64
refl 1204
law 1804
subst 1803 241 122 1004 1805
subst 1802 270 17 1004 1806
= 1 1801
* 310 70
= 1421 1809
* 378 1
* 377 59
= 1811 1812
all 1813
spec 86 137 1004
spec 1814 5 1815
spec 1810 1 1816
subst 1808 1204 1205 1817 1805
subst 1800 1204 17 1807 1818
mp 1797 1798 1819
intro 1820
mp 1796 1004 1821
intro 1822
gen 1823
mp 273 1004 1824
intro 1825
dne 1826
mp 1792 1004 1827
intro 1828
gen 1829
mp 273 1004 1830
intro 1831
dne 1832
intro 1833
intro 1834
gen 1835
gen 1836
gen 1837
mp 789 1788 1838
intro 1839
= 25 17
imp 1841 89
all 1842
imp 1843 89
= 123 122
imp 1845 89
all 1846
imp 1847 89
imp 595 538
all 1849
imp 1850 89
imp 415 1851
imp 1852 89
imp 1853 89
imp 537 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
imp 1848 1859
= 25 137
imp 1861 89
all 1862
imp 1863 89
imp 1864 778
all 1865
spec 781 5 1004
spec 1866 5 1867
spec 1860 1 1868
spec 107 5 1004
mp 1844 1869 1870
gen 1871
gen 1872
mp 784 1840 1873
intro 1874
= 25 438
imp 1876 89
all 1877
imp 1878 89
imp 1879 778
all 1880
all 1881
imp 781 1882
all 1883
= 25 0
imp 1885 89
all 1886
imp 1887 89
imp 1888 778
all 1889
all 1890
ind 781
imp 533 416
all 1893
imp 1894 89
imp 92 1895
imp 1896 89
imp 1897 89
imp 415 1898
imp 1899 89
spec 776 1 1004
= 70 17
imp 1902 89
all 1903
imp 1904 89
imp 533 533
imp 415 1906
all 1907
imp 1908 89
imp 1905 1909
imp 1910 89
imp 1911 89
imp 305 1912
imp 1913 89
spec 268 5 1004
mp 1888 1915 1004
subst 500 5 0 1916 1541
spec 424 1 1004
subst 1914 0 5 1917 1918
mp 1900 1901 1919
intro 1920
intro 1921
gen 1922
gen 1923
mp 1891 1892 1924
= 1 5
imp 475 1926
= 482 17
imp 1928 89
all 1929
imp 1930 89
imp 1931 89
imp 460 1932
imp 1933 89
imp 481 1934
imp 1935 89
imp 1927 1936
imp 1937 89
imp 1938 89
all 1939
spec 525 1 1004
spec 524 5 1941
imp 765 89
all 1943
imp 1944 89
imp 612 89
all 1946
= 8 137
imp 1948 89
all 1949
imp 1950 89
= 25 310
imp 1952 89
all 1953
imp 1954 89
imp 1955 778
= 25 377
imp 1957 89
all 1958
imp 1959 89
imp 1960 778
all 1961
spec 1962 1 1004
spec 1956 17 1963
= 7 655
imp 1965 89
all 1966
imp 1967 89
spec 528 1 1004
spec 527 122 1969
= 123 655
imp 1971 89
all 1972
imp 1973 89
= 138 5
imp 1975 89
all 1976
imp 1977 89
imp 1978 196
imp 745 1979
= 677 17
imp 1981 89
all 1982
imp 1983 89
= 677 5
imp 1985 89
all 1986
imp 1987 89
imp 118 1988
imp 1984 1989
all 1990
spec 135 203 1004
spec 1991 17 1992
spec 1980 438 1993
mp 1935 1004 1004
intro 1995
intro 1996
mp 1937 1004 1997
intro 1998
dne 1999
= 0 17
imp 2001 89
= 2 122
imp 2003 89
all 2004
imp 2005 89
= 0 1
imp 2007 89
imp 2008 430
imp 112 2009
spec 220 0 1004
spec 2010 17 2011
spec 112 17 1004
mp 2006 2012 2013
refl 0
law 2015
subst 201 0 17 1004 2016
mp 475 1004 2017
intro 2018
mp 2002 2014 2019
mp 481 2000 2020
mp 460 1004 1004
intro 2022
intro 2023
mp 1933 2021 2024
intro 2025
dne 2026
mp 460 1994 2027
mp 1974 2028 1004
mp 1968 1970 2029
mp 1951 1964 2030
imp 816 596
all 2032
imp 2033 89
imp 537 2034
imp 2035 89
imp 2036 89
imp 595 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
spec 2040 1 1004
= 17 122
imp 1480 2044
= 426 310
imp 2046 89
all 2047
imp 2048 89
+ 314 122
= 2050 137
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
imp 681 2055
imp 2056 89
imp 2049 2057
imp 2058 89
imp 2045 2059
imp 2060 89
imp 816 415
imp 537 2062
all 2063
imp 2064 89
imp 595 2065
imp 2066 89
imp 2067 89
imp 533 2068
imp 2069 89
imp 2070 2039
imp 2061 2071
= 5 137
imp 1484 2073
= 426 377
imp 2075 89
all 2076
imp 2077 89
= 179 377
imp 2079 89
all 2080
imp 2081 89
+ 381 17
= 2083 310
imp 2084 89
all 2085
imp 2086 89
imp 2087 89
imp 2082 2088
imp 2089 89
imp 2078 2090
imp 2091 89
imp 2074 2092
imp 2093 89
imp 1441 415
imp 533 2095
all 2096
imp 2097 89
imp 816 2098
imp 2099 89
imp 2100 89
imp 415 2101
imp 2102 89
imp 1441 2062
all 2104
imp 2105 89
imp 595 2106
imp 2107 89
imp 2108 89
imp 816 2109
imp 2110 89
imp 2103 2111
imp 2094 2112
all 2113
= 377 0
imp 2115 736
= 426 920
imp 2117 89
all 2118
imp 2119 89
= 179 920
imp 2121 89
all 2122
imp 2123 89
+ 923 17
= 2125 122
imp 2126 89
all 2127
imp 2128 89
imp 2129 89
imp 2124 2130
imp 2131 89
imp 2120 2132
imp 2133 89
imp 2116 2134
imp 2135 89
imp 1445 415
imp 533 2137
all 2138
imp 2139 89
imp 1441 2140
imp 2141 89
imp 2142 89
imp 415 2143
imp 2144 89
imp 1445 547
all 2146
imp 2147 89
imp 533 2148
imp 2149 89
imp 2150 89
imp 1441 2151
imp 2152 89
imp 2145 2153
imp 2136 2154
all 2155
all 2156
spec 770 122 1004
spec 2157 17 2158
spec 2114 5 2159
spec 2072 1 2160
mp 757 2161 1004
mp 612 2162 1004
mp 765 2043 2163
intro 2164
mp 2042 1004 2165
intro 2166
gen 2167
mp 1947 2031 2168
intro 2169
dne 2170
mp 1945 1004 2171
intro 2172
gen 2173
mp 1940 1942 2174
intro 2175
dne 2176
mp 778 1004 2177
intro 2178
subst 1914 0 5 1542 1918
mp 1900 1901 2180
intro 2181
mp 778 1004 2182
intro 2183
mp 1260 2179 2184
intro 2185
dne 2186
intro 2187
gen 2188
gen 2189
intro 2190
gen 2191
mp 1884 1925 2192
mp 782 1875 2193
intro 2194
imp 595 2062
all 2196
imp 2197 89
imp 595 2198
imp 2199 89
imp 2200 89
imp 537 2201
imp 2202 89
imp 2203 2039
imp 816 538
all 2205
imp 2206 89
imp 415 2207
imp 2208 89
imp 2209 89
imp 595 2210
imp 2211 89
imp 533 2062
all 2213
imp 2214 89
imp 595 2215
imp 2216 89
imp 2217 89
imp 415 2218
imp 2219 89
imp 2212 2220
all 2221
spec 558 17 1004
spec 2222 122 2223
spec 2204 1 2224
+ 137 314
= 560 2226
imp 2227 89
all 2228
imp 2229 89
imp 2230 89
all 2231
imp 2232 89
+ 137 378
+ 310 381
= 2234 2235
imp 2236 89
all 2237
imp 2238 89
imp 2239 89
all 2240
imp 2241 89
imp 2070 2203
imp 2242 2243
+ 310 921
+ 122 923
= 2245 2246
imp 2247 89
all 2248
imp 2249 89
imp 2250 89
all 2251
imp 2252 89
imp 595 2095
all 2254
imp 2255 89
imp 816 2256
imp 2257 89
imp 2258 89
imp 537 2259
imp 2260 89
imp 2261 2103
imp 2253 2262
all 2263
+ 137 952
+ 122 954
= 2265 2266
imp 2267 89
all 2268
imp 2269 89
imp 2270 89
all 2271
imp 2272 89
imp 537 2137
all 2274
imp 2275 89
imp 1441 2276
imp 2277 89
imp 2278 89
imp 533 2279
imp 2280 89
imp 2281 2145
imp 2273 2282
all 2283
all 2284
spec 617 122 1004
spec 2285 5 2286
spec 2264 17 2287
spec 2244 1 2288
imp 1480 476
+ 314 5
= 2291 137
imp 2292 89
all 2293
imp 2294 89
imp 2295 89
imp 691 2296
imp 2297 89
imp 2049 2298
imp 2299 89
imp 2290 2300
imp 2301 89
+ 17 378
= 2303 2235
imp 2304 89
all 2305
imp 2306 89
imp 2307 89
all 2308
imp 2309 89
imp 2302 2310
= 1 137
imp 499 2312
= 510 310
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
imp 509 2318
imp 2319 89
imp 505 2320
imp 2321 89
imp 2313 2322
imp 2323 89
+ 377 270
= 293 2325
imp 2326 89
all 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
imp 2324 2332
all 2333
spec 733 17 1004
spec 2334 122 2335
spec 2311 5 2336
mp 757 2337 1004
mp 2233 2289 2338
mp 612 2339 1004
mp 604 2225 2340
intro 2341
intro 2342
gen 2343
gen 2344
gen 2345
gen 2346
mp 771 2195 2347
intro 2348
imp 475 201
+ 158 1
= 2351 137
imp 2352 89
imp 623 2353
imp 2354 89
imp 2355 89
all 2356
imp 2357 89
imp 481 2358
imp 2359 89
imp 2350 2360
imp 2361 89
imp 2362 89
all 2363
= 461 310
imp 2365 89
imp 460 2366
imp 2367 89
imp 2368 89
all 2369
imp 2370 89
imp 505 2371
imp 2372 89
imp 642 2373
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
spec 650 17 1004
spec 2378 5 2379
+ 310 243
= 242 2381
imp 2382 89
all 2383
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
spec 2386 1 1004
+ 5 70
* 17 0
+ 122 2391
= 2390 2392
spec 725 0 1004
= 293 1
+ 158 17
= 2396 1
* 122 0
+ 137 2398
= 1 2399
= 2399 1
+ 122 0
add0 122
law 2403
= 2399 138
mul0 17
law 2406
refl 2392
law 2408
subst 2405 2391 0 2407 2409
subst 2401 2402 122 2404 2410
subst 2400 2392 122 2411 2409
= 5 122
imp 475 2413
= 179 122
imp 2415 89
all 2416
imp 2417 89
+ 270 17
= 2419 137
imp 2420 89
all 2421
imp 2422 89
imp 2423 89
imp 2418 2424
imp 2425 89
imp 481 2426
imp 2427 89
imp 2414 2428
imp 2429 89
imp 735 499
= 157 310
imp 2432 89
imp 691 2433
imp 2434 89
imp 2435 89
all 2436
imp 2437 89
imp 741 2438
imp 2439 89
imp 2431 2440
imp 2441 89
imp 735 2312
+ 243 5
= 2444 310
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
imp 623 2449
imp 2450 89
imp 741 2451
imp 2452 89
imp 2443 2453
imp 2454 89
imp 2455 2352
imp 2442 2456
imp 1480 499
= 7 377
imp 2459 89
all 2460
imp 2461 89
+ 1420 1
= 2463 377
imp 2464 89
imp 2462 2465
imp 2466 89
imp 2467 89
all 2468
imp 2469 89
imp 2049 2470
imp 2471 89
imp 2458 2472
imp 2473 89
= 1 310
imp 1480 2475
= 2291 377
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
imp 691 2481
imp 2482 89
imp 2049 2483
imp 2484 89
imp 2476 2485
imp 2486 89
imp 2487 693
imp 2474 2488
all 2489
= 625 920
imp 2491 89
imp 623 2492
imp 2493 89
imp 2494 89
all 2495
imp 2496 89
imp 481 2497
imp 2498 89
imp 619 2499
imp 2500 89
= 1 377
imp 475 2502
= 482 920
imp 2504 89
all 2505
imp 2506 89
imp 2507 89
imp 460 2508
imp 2509 89
imp 481 2510
imp 2511 89
imp 2503 2512
imp 2513 89
= 461 377
imp 2514 2515
imp 2501 2516
all 2517
all 2518
spec 721 122 1004
spec 2519 17 2520
spec 2490 1 2521
spec 2457 5 2522
mp 2362 2523 1004
mp 2430 2524 1004
subst 2397 122 2392 2412 2525
+ 1045 5
= 1 2396
= 2396 42
refl 510
law 2530
subst 2529 70 1045 1155 2531
subst 2528 510 2527 2532 2531
+ 5 1045
= 25 42
spec 15 5 1004
spec 2535 1045 2536
= 293 25
refl 2390
law 2539
subst 2538 70 1045 1155 2540
subst 2395 2534 2527 2537 2541
subst 2395 2527 510 2533 2542
subst 2395 510 2392 2526 2543
mp 2393 2394 2544
intro 2545
mp 727 2389 2546
intro 2547
mp 2388 1004 2548
intro 2549
gen 2550
mp 2364 2380 2551
intro 2552
dne 2553
intro 2554
gen 2555
gen 2556
gen 2557
mp 734 2349 2558
intro 2559
imp 735 475
+ 682 1
= 2562 310
imp 2563 89
imp 691 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
imp 741 2569
imp 2570 89
imp 2561 2571
imp 2572 89
imp 2455 629
imp 2573 2574
imp 741 2575
imp 2487 696
imp 2474 2577
imp 2049 2578
all 2579
imp 2515 89
imp 460 2581
imp 2582 89
imp 2514 2583
imp 2501 2584
imp 481 2585
all 2586
all 2587
spec 715 122 1004
spec 2588 17 2589
spec 2580 5 2590
spec 2576 1 2591
mp 481 2592 2020
mp 636 2593 1004
mp 493 2594 1004
mp 462 1004 1004
intro 2596
intro 2597
mp 464 2595 2598
intro 2599
dne 2600
mp 462 1004 2601
intro 2602
+ 624 5
= 2604 1
mp 477 1004 1004
intro 2606
intro 2607
mp 492 1004 2608
intro 2609
dne 2610
mp 475 2611 1004
spec 3 1 1004
= 2604 13
= 624 1
* 0 5
spec 49 5 1004
= 624 1045
refl 69
law 2619
subst 2618 17 0 1004 2620
subst 2615 2616 0 2617 2621
refl 461
law 2623
subst 2614 69 0 2622 2624
subst 2605 2 1 2613 2625
subst 2605 1 122 2612 2626
mp 462 1004 2627
intro 2628
mp 799 2603 2629
intro 2630
dne 2631
intro 2632
intro 2633
gen 2634
gen 2635
gen 2636
gen 2637
mp 722 2560 2638
intro 2639
mp 633 1004 1004
intro 2641
intro 2642
mp 635 1004 2643
intro 2644
dne 2645
mp 481 2646 1004
= 2604 137
imp 2648 89
imp 745 2649
imp 2650 89
= 746 310
imp 2652 89
all 2653
imp 2654 89
imp 2655 89
imp 745 2656
imp 2657 89
imp 681 2653
imp 2659 89
+ 1593 1
= 2661 377
imp 2662 89
imp 2462 2663
imp 2664 89
= 122 1
imp 736 89
imp 2666 2667
= 179 310
imp 2669 89
all 2670
imp 2671 89
+ 682 5
= 2673 310
imp 2674 89
imp 2672 2675
imp 2676 89
= 677 377
imp 2678 89
all 2679
imp 2680 89
+ 1593 17
= 2682 377
imp 2683 89
imp 2681 2684
imp 2685 89
+ 311 1
= 2687 377
imp 2688 89
imp 2462 2689
imp 2690 89
= 137 5
imp 2692 699
imp 2693 89
imp 2691 2694
imp 2686 2695
= 656 920
imp 2697 89
all 2698
imp 2699 89
* 377 310
+ 2701 122
= 2702 920
imp 2703 89
imp 2700 2704
imp 2705 89
= 7 920
imp 2707 89
all 2708
imp 2709 89
+ 378 1
= 2711 920
imp 2712 89
imp 2710 2713
imp 2714 89
= 310 5
imp 2666 89
imp 2716 2717
imp 2718 89
imp 2715 2719
imp 2706 2720
all 2721
= 677 951
imp 2723 89
all 2724
imp 2725 89
* 920 377
+ 2727 17
= 2728 951
imp 2729 89
imp 2726 2730
imp 2731 89
= 7 951
imp 2733 89
all 2734
imp 2735 89
+ 921 1
= 2737 951
imp 2738 89
imp 2736 2739
imp 2740 89
= 377 5
imp 2742 699
imp 2743 89
imp 2741 2744
imp 2732 2745
all 2746
all 2747
= 677 981
imp 2749 89
all 2750
imp 2751 89
* 951 122
+ 2753 17
= 2754 981
imp 2755 89
imp 2752 2756
imp 2757 89
= 7 981
imp 2759 89
all 2760
imp 2761 89
+ 952 1
= 2763 981
imp 2764 89
imp 2762 2765
imp 2766 89
imp 2767 701
imp 2758 2768
all 2769
all 2770
all 2771
v n10
= 683 2773
imp 2774 89
imp 681 2775
imp 2776 89
= 692 2773
imp 2778 89
imp 691 2779
imp 2780 89
imp 2781 701
imp 2777 2782
all 2783
all 2784
all 2785
all 2786
spec 708 310 1004
spec 2787 137 2788
spec 2772 122 2789
spec 2748 5 2790
spec 2722 1 2791
spec 2696 17 2792
mp 2677 2793 1004
mp 2660 2794 1004
mp 736 1004 1004
intro 2796
intro 2797
mp 2668 2795 2798
intro 2799
dne 2800
subst 2665 5 17 2801 1004
intro 2802
mp 681 1004 1004
mp 2652 2804 1004
intro 2805
mp 2660 2803 2806
mp 687 1004 2807
intro 2808
gen 2809
mp 2654 1004 2810
intro 2811
dne 2812
intro 2813
mp 2655 1004 1004
intro 2815
intro 2816
mp 2657 1004 2817
intro 2818
dne 2819
mp 2655 2814 2820
intro 2821
mp 745 1004 1004
intro 2823
intro 2824
mp 2657 1004 2825
intro 2826
dne 2827
mp 745 2822 2828
intro 2829
imp 735 2073
imp 741 2658
imp 2832 89
imp 2831 2833
mp 2832 1004 1004
intro 2835
intro 2836
mp 2834 1004 2837
intro 2838
dne 2839
mp 741 2840 1004
mp 2658 2830 2841
intro 2842
mp 626 1004 1004
intro 2844
intro 2845
mp 628 1004 2846
intro 2847
dne 2848
mp 626 2843 2849
intro 2850
mp 623 1004 1004
intro 2852
intro 2853
mp 628 1004 2854
intro 2855
dne 2856
mp 623 2851 2857
intro 2858
mp 629 2859 1004
mp 2651 1004 2860
intro 2861
gen 2862
mp 631 2647 2863
intro 2864
dne 2865
intro 2866
intro 2867
intro 2868
gen 2869
gen 2870
gen 2871
gen 2872
mp 716 2640 2873
intro 2874
= 310 203
imp 2876 89
all 2877
spec 431 137 1004
= 426 438
imp 2880 89
all 2881
imp 2882 89
= 426 655
imp 2884 89
all 2885
imp 2886 89
= 656 5
imp 2888 89
all 2889
imp 2890 89
imp 2891 430
imp 2887 2892
imp 118 430
imp 505 2894
all 2895
spec 135 51 1004
spec 2896 178 2897
spec 2893 137 2898
imp 112 436
spec 185 0 1004
spec 2900 17 2901
mp 2006 2902 2013
mp 2883 2899 2903
intro 2804
intro 2905
mp 686 1004 2906
intro 2907
dne 2908
mp 681 2904 2909
mp 2049 2879 2910
= 137 17
imp 697 89
imp 2912 2913
imp 2914 89
= 656 6
imp 2916 89
all 2917
imp 2918 89
* 203 137
+ 2920 122
= 2921 377
imp 2922 89
imp 2919 2923
imp 2924 89
* 203 17
+ 2926 5
= 2927 377
imp 2928 89
imp 183 2929
imp 2930 89
= 123 310
imp 2932 89
all 2933
imp 2934 89
+ 310 1
= 2936 122
imp 2937 89
all 2938
imp 2939 89
+ 377 1
= 2941 5
imp 2942 89
all 2943
imp 2944 89
= 8 377
imp 2946 89
all 2947
imp 2948 89
= 310 1
imp 2949 2950
imp 2945 2951
spec 224 137 1004
spec 2952 17 2953
= 677 178
imp 2955 89
all 2956
imp 2957 89
* 6 122
+ 2959 17
= 2960 920
+ 58 137
= 2962 920
imp 2963 1951
imp 2961 2964
imp 2958 2965
= 656 438
imp 2967 89
all 2968
imp 2969 89
* 178 5
+ 2971 122
= 2972 951
* 178 1
+ 2974 310
= 2975 951
imp 2976 214
imp 2973 2977
imp 2970 2978
all 2979
+ 657 1
= 2981 655
imp 2982 89
all 2983
imp 2984 89
* 438 5
+ 2986 137
= 2987 981
+ 443 17
= 2989 981
imp 2990 214
imp 2988 2991
imp 2985 2992
all 2993
all 2994
= 663 2773
= 666 2773
imp 2997 214
imp 2996 2998
imp 661 2999
all 3000
all 3001
all 3002
v n11
= 663 3004
= 666 3004
imp 3006 214
imp 3005 3007
imp 661 3008
all 3009
all 3010
all 3011
all 3012
spec 675 377 1004
spec 3013 1 3014
spec 3003 5 3015
spec 2995 122 3016
spec 2980 17 3017
spec 2966 137 3018
mp 183 3019 1004
mp 2928 3020 1004
mp 2922 3021 1004
mp 2940 2954 3022
= 2981 178
imp 3024 89
all 3025
imp 3026 89
* 6 310
+ 3028 137
= 3029 920
+ 58 17
= 3031 920
imp 3032 2949
imp 3030 3033
imp 3027 3034
s 377
+ 3036 1
= 3037 438
imp 3038 89
all 3039
imp 3040 89
+ 2971 310
= 3042 951
+ 2974 122
= 3044 951
imp 3045 214
imp 3043 3046
imp 3041 3047
all 3048
s 920
+ 3050 1
= 3051 655
imp 3052 89
all 3053
imp 3054 89
+ 2986 377
= 3056 981
imp 3057 2991
imp 3055 3058
all 3059
all 3060
spec 3003 122 3015
spec 3061 5 3062
spec 3049 137 3063
spec 3035 17 3064
mp 2919 3065 1004
mp 2922 3066 1004
mp 2928 3067 1004
mp 2935 3023 3068
mp 2912 1004 3069
+ 2920 5
= 2921 3071
+ 1 137
= 3073 42
imp 3074 2912
+ 1 310
= 3076 13
imp 3077 2716
all 3078
spec 46 122 1004
spec 3079 5 3080
spec 3075 2920 3081
= 3029 1
= 920 1
= 2960 3031
refl 137
law 3086
subst 2475 137 17 3069 3087
refl 2927
law 3089
subst 3085 17 137 3088 3090
= 1 2960
subst 3092 2927 377 1004 3090
subst 3084 2927 3071 3091 3093
subst 3083 377 3071 3094 1004
mp 3072 3082 3095
mp 697 3070 3096
intro 3097
intro 3098
mp 2928 1004 1004
intro 3100
intro 3101
mp 2930 1004 3102
intro 3103
dne 3104
mp 2928 3099 3105
intro 3106
mp 183 1004 1004
intro 3108
intro 3109
mp 2930 1004 3110
intro 3111
dne 3112
mp 183 3107 3113
intro 3114
+ 1152 17
= 3116 920
imp 3117 89
imp 1988 3118
imp 3119 89
subst 3120 310 203 1004 1004
mp 2931 3115 3121
intro 3122
mp 2922 1004 1004
intro 3124
intro 3125
mp 2924 1004 3126
intro 3127
dne 3128
mp 2922 3123 3129
intro 3130
mp 2919 1004 1004
intro 3132
intro 3133
mp 2924 1004 3134
intro 3135
dne 3136
mp 2919 3131 3137
intro 3138
= 2981 5
imp 3140 89
all 3141
imp 3142 89
+ 1596 137
= 3144 920
imp 3145 89
imp 3143 3146
imp 3147 89
subst 3148 310 203 1004 1004
mp 2925 3139 3149
mp 2915 1004 3150
intro 3151
gen 3152
mp 2878 2911 3153
intro 3154
dne 3155
intro 3156
intro 3157
gen 3158
gen 3159
gen 3160
gen 3161
gen 3162
gen 3163
mp 709 2875 3164
intro 3165
* 657 17
+ 3167 137
s 3168
+ 3169 1
= 3170 3168
imp 3171 89
all 3172
imp 3173 89
spec 191 663 1004
* 657 5
+ 3176 122
+ 3177 1
= 3178 3168
imp 3179 89
all 3180
imp 3181 89
= 3170 3177
imp 3183 89
all 3184
imp 3185 89
* 3036 122
+ 3187 310
s 3188
+ 3189 1
* 3036 17
+ 3191 137
= 3190 3192
imp 3193 89
all 3194
imp 3195 89
+ 3192 1
= 3197 5
imp 3198 89
all 3199
imp 3200 89
= 3190 5
imp 3202 89
all 3203
imp 3204 89
imp 3201 3205
imp 3196 3206
* 3050 137
+ 3208 377
s 3209
+ 3210 1
= 3211 17
imp 3212 89
all 3213
imp 3214 89
= 3211 5
imp 3216 89
all 3217
imp 3218 89
imp 118 3219
imp 3215 3220
all 3221
s 663
spec 135 3223 1004
spec 3222 666 3224
spec 3207 663 3225
+ 3167 657
+ 3227 1
= 3228 3177
imp 3229 89
all 3230
imp 3231 89
= 3170 3227
imp 3233 89
all 3234
imp 3235 89
+ 3187 3036
= 3190 3237
imp 3238 89
all 3239
imp 3240 89
+ 3237 1
= 3242 5
imp 3243 89
all 3244
imp 3245 89
imp 3246 3205
imp 3241 3247
+ 662 655
spec 3222 3249 3224
spec 3248 666 3250
+ 3167 655
+ 3252 1
= 3253 3227
imp 3254 89
all 3255
imp 3256 89
= 3170 3252
imp 3258 89
all 3259
imp 3260 89
+ 3187 657
= 3190 3262
imp 3263 89
all 3264
imp 3265 89
+ 3262 1
= 3267 5
imp 3268 89
all 3269
imp 3270 89
imp 3271 3205
imp 3266 3272
+ 662 438
spec 3222 3274 3224
spec 3273 3249 3275
= 3223 3274
= 3169 1
imp 3278 3205
spec 120 3223 1004
spec 3279 3274 3280
= 1 3252
addS 662 122
law 3283
refl 3274
law 3285
subst 3282 3274 3223 3284 3286
mp 3277 3281 3287
mp 3261 3276 3288
+ 3167 1
= 3290 3167
imp 3291 89
all 3292
imp 3293 89
+ 3187 1
= 3295 3187
imp 3296 89
all 3297
imp 3298 89
+ 3187 5
= 3267 3300
imp 3301 89
all 3302
imp 3303 89
imp 3143 3304
imp 3299 3305
+ 3208 1
= 3307 3208
imp 3308 89
all 3309
imp 3310 89
+ 3208 17
+ 3312 1
+ 3208 5
= 3313 3314
imp 3315 89
all 3316
imp 3317 89
imp 118 3318
imp 3311 3319
all 3320
s 951
* 3322 310
+ 3323 1
= 3324 122
imp 3325 89
all 3326
imp 3327 89
+ 3323 17
+ 3329 1
= 3330 145
imp 3331 89
all 3332
imp 3333 89
imp 118 3334
imp 3328 3335
all 3336
all 3337
spec 154 662 1004
spec 3338 662 3339
spec 3321 438 3340
spec 3306 655 3341
spec 107 662 1004
mp 3294 3342 3343
mp 661 3344 1004
mp 3257 3289 3345
mp 3236 3251 3346
+ 3176 1
= 3348 3177
imp 3349 89
all 3350
imp 3351 89
= 3228 3176
imp 3353 89
all 3354
imp 3355 89
= 3242 3191
imp 3357 89
all 3358
imp 3359 89
+ 3191 1
= 3361 5
imp 3362 89
all 3363
imp 3364 89
imp 3365 3246
imp 3360 3366
+ 3208 3050
+ 3368 1
= 3369 17
imp 3370 89
all 3371
imp 3372 89
= 3369 5
imp 3374 89
all 3375
imp 3376 89
imp 118 3377
imp 3373 3378
all 3379
spec 135 3249 1004
spec 3380 665 3381
spec 3367 666 3382
* 657 178
+ 3384 1
= 3385 3176
imp 3386 89
all 3387
imp 3388 89
= 3228 3384
imp 3390 89
all 3391
imp 3392 89
* 3036 438
= 3242 3394
imp 3395 89
all 3396
imp 3397 89
+ 3394 1
= 3399 5
imp 3400 89
all 3401
imp 3402 89
imp 3403 3246
imp 3398 3404
* 655 6
spec 3380 3406 3381
spec 3405 665 3407
= 3249 3406
= 3227 1
imp 3410 3246
spec 120 3249 1004
spec 3411 3406 3412
= 1 3384
mulS 655 5
law 3415
refl 3406
law 3417
subst 3414 3406 3249 3416 3418
mp 3409 3413 3419
mp 3393 3408 3420
= 2981 657
imp 3422 89
all 3423
imp 3424 89
= 3037 3036
imp 3426 89
all 3427
imp 3428 89
* 3036 5
= 3399 3430
imp 3431 89
all 3432
imp 3433 89
imp 1988 3434
imp 3429 3435
= 3051 3050
imp 3437 89
all 3438
imp 3439 89
* 3050 17
+ 3441 1
* 3050 5
= 3442 3443
imp 3444 89
all 3445
imp 3446 89
imp 118 3447
imp 3440 3448
all 3449
+ 3322 1
= 3451 122
imp 3452 89
all 3453
imp 3454 89
* 3322 17
+ 3456 1
= 3457 158
imp 3458 89
all 3459
imp 3460 89
imp 118 3461
imp 3455 3462
all 3463
all 3464
spec 167 655 1004
spec 3465 655 3466
spec 3450 6 3467
spec 3436 1 3468
spec 107 655 1004
mp 3425 3469 3470
mp 196 3471 1004
mp 3389 3421 3472
mp 3356 3383 3473
= 666 666
spec 3350 17 1004
refl 666
law 3477
mp 3475 3476 3478
intro 3479
mp 3352 3474 3480
mp 3232 3347 3481
mp 3186 3226 3482
= 666 663
= 3177 1
imp 3485 3201
spec 120 666 1004
spec 3486 663 3487
= 1 3168
refl 663
law 3490
subst 3489 663 310 1004 3491
subst 3485 310 663 3492 1004
mp 3484 3488 3493
mp 3182 3483 3494
mp 3174 3175 3495
intro 3496
imp 214 89
spec 653 1 1004
spec 652 5 3499
mp 3498 3500 1004
mp 196 3497 3501
intro 3502
dne 3503
intro 3504
intro 3505
intro 3506
gen 3507
gen 3508
gen 3509
gen 3510
gen 3511
gen 3512
mp 676 3166 3513
intro 3514
imp 1926 89
spec 220 1 1004
spec 219 5 3517
imp 131 89
= 8 122
imp 3520 89
all 3521
imp 3522 89
imp 3519 3523
spec 216 5 1004
spec 3524 1 3525
mp 210 3526 1004
mp 214 3518 3527
imp 698 131
spec 120 5 1004
spec 3529 1 3530
refl 1
law 3532
subst 1926 1 5 1004 3533
mp 114 3531 3534
mp 118 1004 3535
intro 3536
mp 3516 3528 3537
intro 3538
gen 3539
gen 3540
mp 654 3515 3541
intro 3542
= 461 137
imp 3544 89
imp 460 3545
imp 3546 89
imp 3547 89
all 3548
imp 3549 89
imp 3550 89
all 3551
imp 3552 89
imp 430 3553
spec 473 5 1004
spec 3554 1 3555
spec 2010 1 2011
spec 112 1 1004
mp 112 3557 3558
subst 201 0 1 1004 2016
mp 201 1004 3560
intro 3561
mp 2008 3559 3562
mp 430 3556 3563
imp 2364 89
imp 735 201
imp 696 89
all 3567
imp 3568 89
imp 741 3569
imp 3570 89
imp 3566 3571
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
spec 3574 5 1004
imp 629 2573
imp 696 2474
all 3579
imp 2583 2501
all 3581
all 3582
spec 640 122 1004
spec 3583 17 3584
spec 3580 5 3585
spec 3578 1 3586
mp 465 3587 1004
mp 636 3577 3588
intro 3589
mp 3576 1004 3590
intro 3591
gen 3592
mp 467 1004 3593
intro 3594
dne 3595
mp 3565 1004 3596
intro 3597
gen 3598
mp 470 3564 3599
intro 3600
dne 3601
mp 649 1004 3602
intro 3603
= 0 0
imp 201 3605
* 5 0
+ 3607 1
= 3608 17
imp 3609 89
imp 509 3610
imp 3611 89
imp 3612 89
all 3613
imp 3614 89
imp 430 3615
imp 3616 89
imp 3606 3617
imp 3618 89
spec 647 0 1004
intro 2016
mp 3606 1004 3621
imp 430 2008
spec 199 0 1004
spec 3623 1 3624
mp 430 3625 1004
subst 1926 1 0 1004 3533
mp 2007 3626 3627
intro 3628
dne 3629
intro 3630
mp 3616 3622 3631
intro 3632
mp 3619 3620 3633
intro 3634
mp 649 1004 3635
intro 3636
mp 202 3604 3637
intro 3638
dne 3639
gen 3640
gen 3641
mp 651 3543 3642
intro 3643
spec 3623 17 3624
= 426 178
imp 3646 89
all 3647
imp 3648 89
imp 196 430
imp 3649 3650
spec 2896 203 2897
spec 3651 17 3652
spec 2900 1 2901
mp 112 3654 3558
mp 436 3653 3655
mp 464 1004 2024
intro 3657
dne 3658
mp 460 3656 3659
mp 481 3645 3660
refl 17
law 3662
subst 476 17 0 1004 3663
mp 2001 3661 3664
intro 3665
dne 3666
intro 3667
mp 619 1004 3668
spec 630 1 1004
mp 465 3670 1004
intro 3671
intro 3672
mp 633 3669 3673
intro 3674
intro 3675
gen 3676
gen 3677
gen 3678
gen 3679
mp 641 3644 3680
intro 3681
+ 122 69
+ 0 70
= 3683 3684
imp 3685 89
all 3686
imp 3687 89
imp 3688 89
all 3689
imp 3690 89
spec 307 1 1004
spec 306 5 3692
+ 137 69
= 3694 3684
imp 3695 89
all 3696
imp 3697 89
imp 3698 89
all 3699
imp 3700 89
= 3683 397
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
+ 137 158
+ 310 270
= 3709 3710
imp 3711 89
all 3712
imp 3713 89
imp 3714 89
all 3715
imp 3716 89
+ 310 158
+ 17 270
= 3718 3719
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
all 3724
imp 3725 89
= 3709 3719
imp 3727 89
all 3728
imp 3729 89
imp 3730 89
all 3731
imp 3732 89
imp 3726 3733
imp 3717 3734
+ 310 241
= 3736 253
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
all 3741
imp 3742 89
= 3736 244
imp 3744 89
all 3745
imp 3746 89
imp 3747 89
all 3748
imp 3749 89
imp 251 3750
imp 3743 3751
all 3752
spec 580 1 1004
spec 579 5 3754
spec 3753 17 3755
spec 3735 0 3756
+ 122 70
= 3694 3758
imp 3759 89
all 3760
imp 3761 89
imp 3762 89
all 3763
imp 3764 89
= 293 3710
imp 3766 89
all 3767
imp 3768 89
imp 3769 89
all 3770
imp 3771 89
imp 3726 3772
spec 263 1 1004
spec 262 17 3774
spec 3773 5 3775
= 70 310
imp 3777 89
all 3778
imp 3779 89
+ 310 378
+ 17 381
= 3781 3782
imp 3783 89
all 3784
imp 3785 89
imp 3786 89
all 3787
imp 3788 89
imp 3789 3726
imp 3780 3790
= 270 377
imp 3792 89
all 3793
imp 3794 89
+ 122 921
+ 17 923
= 3796 3797
imp 3798 89
all 3799
imp 3800 89
imp 3801 89
all 3802
imp 3803 89
imp 3804 251
imp 3795 3805
all 3806
spec 590 1 1004
spec 589 122 3808
spec 3807 17 3809
spec 3791 5 3810
mp 601 1004 1004
intro 3812
intro 3813
mp 603 1004 3814
intro 3815
dne 3816
mp 537 1004 1004
intro 3818
intro 3819
mp 600 3817 3820
intro 3821
dne 3822
mp 537 3811 3823
mp 331 3824 1004
mp 3765 3776 3825
mp 3708 3757 3826
spec 343 1 1004
spec 342 17 3828
mp 533 1004 1004
intro 3830
intro 3831
mp 603 1004 3832
intro 3833
dne 3834
mp 533 3829 3835
mp 3701 3827 3836
mp 3691 3693 3837
mp 415 1004 3838
mp 537 1004 3823
imp 816 533
imp 595 3841
all 3842
imp 3843 89
imp 3780 3844
imp 3845 89
imp 3846 89
imp 1169 3847
mp 3846 1004 1004
intro 3849
intro 3850
mp 3848 1004 3851
intro 3852
dne 3853
mp 3843 1004 1004
intro 3855
intro 3856
mp 3845 3854 3857
intro 3858
dne 3859
spec 3842 1 3860
= 396 3684
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
spec 306 122 3692
+ 377 158
= 3870 3710
imp 3871 89
all 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
= 3870 3719
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
all 3882
imp 3883 89
imp 3726 3884
imp 3877 3885
+ 920 241
= 3887 253
imp 3888 89
all 3889
imp 3890 89
imp 3891 89
all 3892
imp 3893 89
= 3887 244
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
imp 251 3901
imp 3894 3902
all 3903
spec 579 122 3754
spec 3904 17 3905
spec 3886 0 3906
= 3694 939
imp 3908 89
all 3909
imp 3910 89
imp 3911 89
all 3912
imp 3913 89
spec 3773 122 3775
= 70 377
imp 3916 89
all 3917
imp 3918 89
= 2245 3797
imp 3920 89
all 3921
imp 3922 89
imp 3923 89
all 3924
imp 3925 89
imp 3926 3726
imp 3919 3927
= 270 920
imp 3929 89
all 3930
imp 3931 89
+ 122 952
+ 17 954
= 3933 3934
imp 3935 89
all 3936
imp 3937 89
imp 3938 89
all 3939
imp 3940 89
imp 3941 251
imp 3932 3942
all 3943
spec 589 137 3808
spec 3944 17 3945
spec 3928 122 3946
mp 595 3947 1004
+ 137 381
= 3781 3949
imp 3950 89
all 3951
imp 3952 89
imp 3953 89
all 3954
imp 3955 89
+ 377 921
= 3957 3797
imp 3958 89
all 3959
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
+ 17 921
+ 377 923
= 3965 3966
imp 3967 89
all 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
imp 3964 3973
+ 17 952
= 3975 2266
imp 3976 89
all 3977
imp 3978 89
imp 3979 89
all 3980
imp 3981 89
imp 3941 3982
all 3983
spec 263 137 1004
spec 3984 122 3985
spec 3974 17 3986
mp 3956 3987 1004
mp 2242 3948 3988
mp 3914 3915 3989
mp 404 3907 3990
mp 533 3829 1004
mp 3701 3991 3992
mp 3868 3869 3993
mp 537 3861 3994
mp 595 3995 1004
intro 3996
intro 3997
gen 3998
mp 606 3840 3999
intro 4000
mp 609 3839 4001
intro 4002
intro 4003
intro 4004
gen 4005
gen 4006
gen 4007
gen 4008
mp 618 3682 4009
intro 4010
+ 122 381
= 2234 4012
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
all 4017
imp 4018 89
+ 137 923
= 2245 4020
imp 4021 89
all 4022
imp 4023 89
imp 4024 89
all 4025
imp 4026 89
+ 377 952
+ 310 954
= 4028 4029
imp 4030 89
all 4031
imp 4032 89
imp 4033 89
all 4034
imp 4035 89
* 920 624
+ 310 4037
= 4038 4020
imp 4039 89
all 4040
imp 4041 89
spec 4034 69 1004
* 377 69
+ 137 4044
* 377 70
+ 122 4046
= 4045 4047
spec 4040 70 1004
= 4038 1
* 1427 5
+ 137 4051
* 920 122
* 4053 17
+ 310 4054
= 4055 1
+ 310 1427
= 4057 1
= 2234 1
+ 122 1428
* 4053 5
+ 137 4061
= 4062 1
* 17 377
* 1 4064
+ 4065 122
* 920 158
+ 137 4067
= 1 4068
= 4068 1
+ 122 4065
= 138 3073
spec 15 122 1004
spec 4072 4065 4073
= 4068 138
= 4067 1
* 377 1045
* 920 1306
= 4078 1
* 1 1427
* 5 4053
= 4081 59
* 1 920
= 923 4083
spec 66 377 1004
spec 4084 17 4085
refl 4080
law 4087
subst 4082 1427 4064 4086 4088
* 1 377
* 4090 17
* 5 920
* 4092 1
* 5 923
= 4093 4094
spec 85 377 1714
spec 4095 17 4096
* 381 17
* 921 122
= 4099 1152
spec 4084 1 4085
refl 4098
law 4102
subst 4100 381 4090 4101 4103
= 1 4099
* 921 1
* 920 59
= 4106 4107
* 952 1
* 951 59
= 4109 4110
all 4111
spec 86 377 1004
spec 4112 1 4113
spec 4108 17 4114
subst 4105 4098 4077 4115 4103
subst 4079 4098 4091 4104 4116
subst 4079 4091 4080 4097 4117
subst 4079 4080 4065 4089 4118
= 4067 923
refl 4046
law 4121
subst 4120 70 1045 1155 4122
subst 4076 4077 4065 4119 4123
refl 4047
law 4125
subst 4075 4046 4065 4124 4126
subst 4070 4071 4066 4074 4127
subst 4069 4047 4066 4128 4126
= 4062 138
= 4061 1
* 4064 1
* 950 5
= 4133 1
* 17 4090
* 122 4092
= 4136 1
* 1045 377
spec 1740 377 1741
* 70 377
* 158 920
= 4141 4083
refl 4140
law 4143
subst 4142 70 1045 1155 4144
= 1 4141
spec 1615 377 1751
subst 4146 4140 4135 4147 4144
subst 4137 4140 4138 4145 4148
subst 4137 4138 4065 4139 4149
* 17 381
* 122 921
= 4152 270
refl 4151
law 4154
subst 4153 381 4090 4101 4155
* 950 1
* 122 923
= 4157 4158
spec 1749 377 1750
spec 4159 1 4160
subst 4134 4151 4135 4156 4161
subst 4134 4135 4065 4150 4162
= 4061 64
refl 1428
law 4165
subst 4164 1427 4064 4086 4166
subst 4131 4132 4065 4163 4167
refl 4060
law 4169
subst 4130 1428 4065 4168 4170
subst 4063 4071 4066 4074 4171
subst 4063 4066 4047 4129 4172
+ 137 64
= 2234 4174
= 1 4053
refl 1427
law 4177
subst 4176 1427 310 1004 4178
refl 324
law 4180
subst 4175 310 1427 4179 4181
subst 4059 4060 4047 4173 4182
subst 4058 324 4047 4183 1004
+ 310 1045
= 4055 4185
refl 4052
law 4187
subst 4186 1427 310 1004 4188
subst 4056 323 4047 4184 4189
* 5 4064
+ 4191 137
= 1 4055
+ 137 4191
= 2936 3076
spec 15 137 1004
spec 4195 4191 4196
= 4055 2936
= 4054 1
* 4064 5
* 950 17
= 4201 1
* 5 377
* 17 4203
* 17 920
* 122 4205
= 4206 1
* 1011 377
= 1733 1756
spec 1616 17 1617
spec 4209 377 4210
* 69 377
* 624 920
= 4213 4083
spec 1153 5 1154
refl 4212
law 4216
subst 4214 69 1011 4215 4217
= 1 4213
= 790 1691
spec 1749 5 1750
spec 4220 377 4221
subst 4219 4212 4204 4222 4217
subst 4207 4212 4208 4218 4223
subst 4207 4208 4191 4211 4224
* 17 378
* 920 17
* 122 4227
= 4228 270
spec 4084 5 4085
refl 4226
law 4231
subst 4229 378 4203 4230 4232
spec 4159 5 4160
subst 4202 4226 4204 4233 4234
subst 4202 4204 4191 4225 4235
= 4054 1045
refl 4051
law 4238
subst 4237 1427 4064 4086 4239
subst 4199 4200 4191 4236 4240
subst 4198 4051 4191 4241 4188
subst 4056 4194 4192 4197 4242
subst 4193 4052 4192 4243 4188
= 4038 2936
= 4037 1
* 377 1011
* 920 836
= 4248 1
* 5 1427
* 17 4053
= 4251 70
refl 4250
law 4253
subst 4252 1427 4064 4086 4254
* 4203 17
* 4205 1
* 17 923
= 4257 4258
spec 1616 377 1617
spec 4259 17 4260
* 378 17
* 4227 122
= 4263 1152
refl 4262
law 4265
subst 4264 378 4203 4230 4266
= 1 4263
* 4227 1
* 920 70
= 4269 4270
spec 4112 5 4113
spec 4271 17 4272
subst 4268 4262 4247 4273 4266
subst 4249 4262 4256 4267 4274
subst 4249 4256 4250 4261 4275
subst 4249 4250 4191 4255 4276
= 4037 923
refl 4044
law 4279
subst 4278 69 1011 4215 4280
subst 4246 4247 4191 4277 4281
refl 4045
law 4283
subst 4245 4044 4191 4282 4284
subst 4050 4194 4192 4197 4285
subst 4050 4192 4052 4244 4286
subst 4050 4052 4047 4190 4287
mp 4048 4049 4288
intro 4289
mp 4042 4043 4290
intro 4291
mp 4036 1004 4292
intro 4293
gen 4294
mp 327 1004 4295
intro 4296
dne 4297
mp 4027 1004 4298
intro 4299
gen 4300
mp 330 1004 4301
intro 4302
dne 4303
mp 4019 1004 4304
intro 4305
gen 4306
mp 584 1004 4307
intro 4308
dne 4309
intro 4310
intro 4311
gen 4312
gen 4313
gen 4314
gen 4315
mp 591 4011 4316
intro 4317
= 3781 4012
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
all 4323
imp 4324 89
= 3957 4020
imp 4326 89
all 4327
imp 4328 89
imp 4329 89
all 4330
imp 4331 89
+ 920 952
= 4333 4029
imp 4334 89
all 4335
imp 4336 89
imp 4337 89
all 4338
imp 4339 89
+ 951 982
+ 377 984
= 4341 4342
imp 4343 89
all 4344
imp 4345 89
imp 4346 89
all 4347
imp 4348 89
* 951 143
+ 920 4350
= 4351 4029
imp 4352 89
all 4353
imp 4354 89
spec 4347 145 1004
* 920 145
+ 377 4357
* 920 25
+ 137 4359
= 4358 4360
spec 4353 25 1004
= 4351 1
+ 377 4053
+ 4364 921
* 951 137
+ 920 4366
* 951 17
+ 4367 4368
= 4369 1
+ 310 4227
+ 4371 921
+ 377 2753
+ 4373 4368
= 4374 1
+ 2245 4227
+ 377 4368
+ 4377 2753
= 4378 1
+ 4020 4227
+ 310 952
+ 4381 2753
= 4382 1
+ 4205 137
+ 4083 4384
* 951 145
+ 310 4386
= 1 4387
= 4387 1
+ 4083 4205
+ 137 4390
* 5 951
* 122 951
+ 4392 4393
+ 310 4394
= 4395 1
+ 137 4205
+ 4083 4397
+ 310 4393
+ 4392 4399
+ 4392 1
= 4400 4401
spec 4195 4205 4196
refl 4398
law 4404
subst 4402 4397 4384 4403 4405
+ 310 4401
+ 4392 2936
= 4407 4408
+ 377 8
+ 5 2941
= 4410 4411
all 4412
spec 34 137 1004
spec 4413 4083 4414
spec 4409 4205 4415
subst 4396 4398 4385 4406 4416
= 4387 2936
= 4386 1
* 920 42
+ 5 122
* 951 4421
= 4422 1
+ 923 4227
+ 952 2753
= 4425 1
+ 4083 4227
+ 4392 2753
= 4428 4401
* 1 951
= 954 4430
spec 66 920 1004
spec 4431 17 4432
refl 4427
law 4434
subst 4429 4227 4205 4433 4435
+ 1 2753
= 4425 4437
spec 4431 1 4432
refl 4424
law 4440
subst 4438 923 4083 4439 4441
subst 4426 4427 4390 4436 4442
* 951 8
+ 952 954
= 4444 4445
* 981 8
+ 982 984
= 4447 4448
all 4449
spec 74 920 1004
spec 4450 1 4451
spec 4446 17 4452
subst 4423 4424 4390 4443 4453
= 4386 954
+ 1 122
= 123 4456
spec 15 17 1004
spec 4457 1 4458
refl 4359
law 4460
subst 4455 25 42 4459 4461
subst 4419 4420 4390 4454 4462
refl 4360
law 4464
subst 4418 4359 4390 4463 4465
subst 4389 4391 4385 4417 4466
subst 4388 4360 4385 4467 4465
+ 4083 137
+ 4469 4205
+ 4392 310
+ 4471 4393
= 4472 1
+ 4471 1
= 4474 4408
* 17 981
+ 4476 5
+ 4477 1
+ 4476 8
= 4478 4479
all 4480
spec 23 4083 1004
spec 4481 137 4482
spec 4475 4205 4483
subst 4473 4398 4385 4406 4484
+ 4469 4227
+ 4471 2753
= 4487 4474
refl 4486
law 4489
subst 4488 4227 4205 4433 4490
= 4382 4437
= 4381 1
+ 137 4083
spec 4195 4083 4196
= 4381 2936
refl 4020
law 4497
subst 4496 923 4083 4439 4498
subst 4493 4494 4469 4495 4499
refl 4380
law 4501
subst 4492 4020 4469 4500 4502
subst 4383 4486 4470 4491 4503
subst 4383 4470 4385 4485 4504
subst 4383 4385 4360 4468 4505
= 4378 4437
refl 4376
law 4508
subst 4507 2245 4020 1004 4509
subst 4379 4380 4360 4506 4510
+ 4205 310
+ 4092 4512
= 1 4378
+ 4092 310
+ 4515 4205
* 17 951
+ 4517 377
+ 4518 4393
= 4519 1
+ 310 4205
+ 4092 4521
+ 377 4393
+ 4517 4523
+ 4517 1
= 4524 4525
+ 1 377
= 2941 4527
spec 15 310 1004
spec 4528 4205 4529
refl 4522
law 4531
subst 4526 4521 4512 4530 4532
+ 4518 1
+ 4517 2941
= 4534 4535
* 122 981
+ 4537 5
+ 4538 1
+ 4537 8
= 4539 4540
all 4541
spec 23 4092 1004
spec 4542 310 4543
spec 4536 4205 4544
subst 4520 4522 4513 4533 4545
+ 4515 4227
+ 4518 2753
= 4548 4534
refl 4547
law 4550
subst 4549 4227 4205 4433 4551
= 4377 1
+ 310 4092
spec 4528 4092 4529
= 4377 2941
spec 4431 5 4432
refl 2245
law 4558
subst 4556 921 4092 4557 4559
subst 4553 4554 4515 4555 4560
subst 4507 2245 4515 4561 4509
subst 4379 4547 4516 4552 4562
subst 4379 4516 4513 4546 4563
subst 4514 4376 4513 4564 4509
+ 4512 4092
+ 4393 377
+ 4567 4517
= 4568 1
+ 4205 4515
+ 4393 4525
+ 4393 1
+ 4517 4572
= 4571 4573
* 137 981
+ 4575 8
+ 4575 1
+ 5 4577
= 4576 4578
all 4579
spec 34 4205 1004
spec 4580 4092 4581
spec 4574 310 4582
+ 4205 4554
+ 377 4517
+ 4393 4585
= 4586 4572
refl 4584
law 4588
subst 4587 4554 4515 4555 4589
+ 4567 1
+ 4393 2941
= 4591 4592
+ 4575 5
+ 4594 1
= 4595 4576
all 4596
spec 23 4205 1004
spec 4597 310 4598
spec 4593 4092 4599
subst 4569 4584 4570 4590 4600
subst 4569 4570 4513 4583 4601
+ 4512 921
+ 4567 4368
= 4604 4591
refl 4603
law 4606
subst 4605 921 4092 4557 4607
+ 1 4368
= 4374 4609
= 4373 1
= 4373 2941
refl 4371
law 4613
subst 4612 4227 4205 4433 4614
subst 4611 4521 4512 4530 4615
refl 4372
law 4617
subst 4610 4371 4512 4616 4618
subst 4375 4603 4566 4608 4619
subst 4375 4566 4513 4602 4620
subst 4375 4513 4376 4565 4621
subst 4375 4376 4360 4511 4622
= 4369 4609
refl 4365
law 4625
subst 4624 4364 4371 1004 4626
subst 4370 4372 4360 4623 4627
+ 950 377
+ 4092 4629
= 1 4369
+ 4629 4092
* 137 951
+ 4633 920
+ 4634 4517
= 4635 1
+ 4092 377
+ 950 4637
+ 4633 4525
+ 4633 1
+ 4517 4640
= 4639 4641
* 310 981
+ 4643 8
+ 4643 1
+ 5 4645
= 4644 4646
all 4647
spec 34 950 1004
spec 4648 4092 4649
spec 4642 377 4650
+ 377 4092
+ 950 4652
+ 920 4517
+ 4633 4654
= 4655 4640
+ 920 1
+ 1 920
= 4657 4658
spec 15 377 1004
spec 4659 4092 4660
refl 4653
law 4662
subst 4656 4652 4637 4661 4663
+ 4634 1
+ 4633 4657
= 4665 4666
+ 4643 5
+ 4668 1
= 4669 4644
all 4670
spec 23 950 1004
spec 4671 377 4672
spec 4667 4092 4673
subst 4636 4653 4638 4664 4674
subst 4636 4638 4630 4651 4675
+ 4629 921
+ 4634 4368
= 4678 4665
refl 4677
law 4680
subst 4679 921 4092 4557 4681
= 4367 1
+ 377 950
spec 4659 950 4660
= 4367 4657
spec 4431 122 4432
refl 4364
law 4688
subst 4686 4053 950 4687 4689
subst 4683 4684 4629 4685 4690
subst 4624 4364 4629 4691 4626
subst 4370 4677 4632 4682 4692
subst 4370 4632 4630 4676 4693
subst 4631 4365 4630 4694 4626
+ 4092 950
+ 377 4696
+ 4517 4633
+ 920 4698
= 4699 1
+ 4092 4684
+ 920 4633
+ 4517 4702
= 4703 4525
refl 4701
law 4705
subst 4704 4684 4629 4685 4706
+ 920 4525
+ 4517 4657
= 4708 4709
+ 951 8
+ 951 1
+ 5 4712
= 4711 4713
all 4714
spec 34 377 1004
spec 4715 4092 4716
spec 4710 950 4717
subst 4700 4701 4630 4707 4718
= 4351 4657
= 4350 1
* 920 4421
* 951 309
= 4723 1
+ 921 4053
+ 4368 4366
= 4726 1
+ 4092 4053
+ 4517 4366
= 4729 4525
refl 4728
law 4731
subst 4730 4053 950 4687 4732
+ 1 4366
= 4726 4734
refl 4725
law 4736
subst 4735 921 4092 4557 4737
subst 4727 4728 4696 4733 4738
* 951 25
+ 4368 954
= 4740 4741
spec 4450 5 4451
spec 4742 122 4743
subst 4724 4725 4696 4739 4744
= 4350 954
spec 4072 5 4073
refl 4357
law 4748
subst 4746 145 4421 4747 4749
subst 4721 4722 4696 4745 4750
refl 4358
law 4752
subst 4720 4357 4696 4751 4753
subst 4363 4697 4630 4719 4754
subst 4363 4630 4365 4695 4755
subst 4363 4365 4360 4628 4756
mp 4361 4362 4757
intro 4758
mp 4355 4356 4759
intro 4760
mp 4349 1004 4761
intro 4762
gen 4763
mp 4023 1004 4764
intro 4765
dne 4766
mp 4340 1004 4767
intro 4768
gen 4769
mp 4026 1004 4770
intro 4771
dne 4772
mp 4332 1004 4773
intro 4774
gen 4775
mp 327 1004 4776
intro 4777
dne 4778
mp 4325 1004 4779
intro 4780
gen 4781
mp 330 1004 4782
intro 4783
dne 4784
intro 4785
intro 4786
gen 4787
gen 4788
gen 4789
gen 4790
mp 581 4318 4791
intro 4792
mp 543 1004 1004
intro 4794
intro 4795
mp 545 1004 4796
intro 4797
dne 4798
mp 415 1004 1004
intro 4800
intro 4801
mp 542 4799 4802
intro 4803
dne 4804
mp 415 1004 4805
mp 545 1004 3832
intro 4807
dne 4808
mp 533 1004 4809
imp 537 533
imp 595 4811
= 70 122
imp 4813 89
all 4814
imp 4815 89
all 4812
imp 4817 89
imp 4816 4818
imp 4819 89
imp 4820 89
imp 1169 4821
mp 4820 1004 1004
intro 4823
intro 4824
mp 4822 1004 4825
intro 4826
dne 4827
mp 4817 1004 1004
intro 4829
intro 4830
mp 4819 4828 4831
intro 4832
dne 4833
spec 4812 1 4834
mp 537 4835 1004
mp 533 4836 1004
intro 4837
intro 4838
gen 4839
mp 549 4810 4840
intro 4841
mp 552 4806 4842
intro 4843
intro 4844
gen 4845
gen 4846
gen 4847
mp 559 4793 4848
intro 4849
+ 17 51
+ 4851 1
+ 5 51
= 4852 4853
imp 4854 89
all 4855
imp 4856 89
+ 137 5
+ 4858 1
= 4859 18
imp 4860 89
all 4861
imp 4862 89
= 138 17
imp 4864 89
all 4865
imp 4866 89
imp 4863 4867
all 4868
spec 176 5 1004
spec 4869 1 4870
spec 174 51 4871
= 179 4853
imp 4873 89
all 4874
imp 4875 89
= 4852 178
imp 4877 89
all 4878
imp 4879 89
+ 122 51
+ 4881 1
= 4882 438
imp 4883 89
all 4884
imp 4885 89
= 4882 5
imp 4887 89
all 4888
imp 4889 89
imp 1988 4890
imp 4886 4891
+ 1 51
+ 137 51
+ 4894 1
= 4895 17
imp 4896 89
all 4897
imp 4898 89
= 4895 5
imp 4900 89
all 4901
imp 4902 89
imp 118 4903
imp 4899 4904
all 4905
spec 135 4853 1004
spec 4906 6 4907
spec 4892 4893 4908
= 4853 6
= 4851 1
imp 4911 4890
spec 120 4853 1004
spec 4912 6 4913
+ 51 5
= 1 178
= 178 1
spec 2535 51 2536
= 1 4851
+ 5 0
s 4920
+ 17 0
s 4922
= 4923 203
add0 5
law 4925
refl 4921
law 4927
subst 4924 4920 5 4926 4928
addS 5 0
law 4930
subst 4911 4921 6 4929 4931
refl 4853
law 4933
subst 4919 4853 6 4932 4934
subst 4917 4853 4915 4918 4935
refl 6
law 4937
subst 4916 6 4915 4936 4938
subst 4911 4915 6 4939 4918
mp 4910 4914 4940
mp 4880 4909 4941
= 7 4853
imp 4943 89
all 4944
imp 4945 89
imp 196 1988
imp 2958 4947
= 656 17
imp 4949 89
all 4950
imp 4951 89
imp 118 2891
imp 4952 4953
all 4954
spec 135 6 1004
spec 4955 203 4956
spec 4948 4893 4957
mp 183 4958 1004
= 203 4893
= 6 1
imp 4961 196
spec 120 203 1004
spec 4962 4893 4963
= 1 4853
spec 15 1 1004
spec 14 51 4966
refl 4893
law 4968
subst 4965 4893 426 4967 4969
= 4853 1
+ 1 0
s 4972
= 4921 203
add0 1
law 4975
refl 4973
law 4977
subst 4974 4972 1 4976 4978
addS 1 0
law 4980
subst 4971 4973 203 4979 4981
subst 4965 4893 203 4982 4969
subst 4961 4893 426 4967 4983
subst 4961 426 4893 4970 4984
mp 4960 4964 4985
mp 4946 4959 4986
mp 4876 4942 4987
mp 4857 4872 4988
intro 4989
gen 4990
gen 4991
mp 529 4850 4992
intro 4993
imp 493 89
all 4995
imp 4996 89
imp 2455 89
all 4998
imp 4999 89
spec 4998 1 1004
imp 629 2455
imp 696 2487
all 5003
imp 2583 2514
all 5005
all 5006
spec 497 122 1004
spec 5007 17 5008
spec 5004 5 5009
spec 5002 1 5010
mp 465 5011 1004
mp 493 5001 5012
intro 5013
mp 5000 1004 5014
intro 5015
gen 5016
mp 467 1004 5017
intro 5018
dne 5019
mp 4997 1004 5020
intro 5021
gen 5022
mp 470 3564 5023
intro 5024
dne 5025
mp 524 1004 5026
intro 5027
= 5 5
imp 201 5029
+ 59 17
= 5031 17
imp 5032 89
all 5033
imp 5034 89
imp 5035 89
imp 196 5036
imp 5037 89
imp 430 5038
imp 5039 89
imp 5030 5040
imp 5041 89
spec 522 5 1004
intro 1541
mp 5030 1004 5044
mp 5039 5045 3631
intro 5046
mp 5042 5043 5047
intro 5048
mp 524 1004 5049
intro 5050
mp 202 5028 5051
intro 5052
dne 5053
gen 5054
gen 5055
mp 526 4994 5056
intro 5057
mp 477 1004 3668
mp 460 1004 3659
spec 484 5 1004
mp 464 1004 2598
intro 5062
dne 5063
mp 462 5061 5064
intro 5065
mp 486 5060 5066
intro 5067
intro 5068
mp 490 5059 5069
intro 5070
intro 5071
gen 5072
gen 5073
gen 5074
gen 5075
mp 498 5058 5076
intro 5077
spec 431 1 1004
mp 430 5079 1004
imp 2358 89
all 5081
imp 5082 89
imp 2371 89
all 5084
imp 5085 89
subst 500 5 203 1004 1541
= 7 178
imp 5088 89
all 5089
imp 5090 89
+ 2974 5
= 5092 137
imp 5093 89
all 5094
imp 5095 89
imp 5096 89
imp 5091 5097
imp 5098 89
imp 5099 89
all 5100
spec 455 1 1004
spec 454 17 5102
+ 2986 1
= 5104 310
imp 5105 89
imp 1968 5106
imp 5107 89
imp 5108 89
all 5109
imp 5110 89
imp 5111 89
all 5112
imp 5113 89
= 7 657
imp 5115 89
all 5116
imp 5117 89
+ 662 1
= 5119 377
imp 5120 89
imp 5118 5121
imp 5122 89
imp 5123 89
all 5124
imp 5125 89
imp 5126 89
all 5127
imp 5128 89
spec 5127 1 1004
= 179 438
imp 5131 89
all 5132
imp 5133 89
imp 5134 5094
imp 5135 89
spec 5109 5 1004
mp 5134 1004 1004
mp 5093 5138 1004
intro 5139
mp 5136 5137 5140
intro 5141
mp 5111 5130 5142
intro 5143
mp 5129 1004 5144
intro 5145
gen 5146
mp 5095 1004 5147
intro 5148
dne 5149
intro 5150
mp 5096 1004 1004
intro 5152
intro 5153
mp 5098 1004 5154
intro 5155
dne 5156
mp 5096 5151 5157
intro 5158
mp 5091 1004 1004
intro 5160
intro 5161
mp 5098 1004 5162
intro 5163
dne 5164
mp 5091 5159 5165
intro 5166
mp 5099 5167 1004
mp 5114 1004 5168
intro 5169
gen 5170
mp 5101 5103 5171
intro 5172
dne 5173
subst 5086 203 5 5087 5174
mp 5083 1004 5175
intro 5176
gen 5177
mp 206 5080 5178
intro 5179
dne 5180
intro 5181
gen 5182
gen 5183
mp 474 5078 5184
intro 5185
= 444 178
imp 5187 89
all 5188
imp 5189 89
imp 5190 89
imp 442 5191
imp 5192 89
imp 5193 89
all 5194
imp 5195 89
imp 454 5196
all 5197
= 5092 0
imp 5199 89
all 5200
imp 5201 89
imp 5202 89
imp 5091 5203
imp 5204 89
imp 5205 89
all 5206
imp 5207 89
ind 454
+ 58 0
= 5210 0
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
imp 436 5215
imp 5216 89
spec 5206 0 1004
spec 436 1 1004
mp 436 1004 5219
* 203 0
+ 5221 0
= 5222 0
spec 5212 0 1004
* 6 0
+ 5225 0
= 5226 1
mul0 203
law 5228
add0 5221
law 5230
subst 5227 5221 0 5229 5231
mp 5223 5224 5232
intro 5233
mp 5214 5220 5234
intro 5235
mp 5217 5218 5236
intro 5237
mp 5208 5209 5238
+ 665 5
= 5240 438
imp 5241 89
all 5242
imp 5243 89
imp 5244 89
imp 1968 5245
imp 5246 89
imp 5247 89
all 5248
imp 5249 89
mp 448 1004 1004
intro 5251
intro 5252
mp 450 1004 5253
intro 5254
dne 5255
* 657 1
+ 5257 5
= 5258 655
imp 5259 89
all 5260
imp 5261 89
imp 5262 89
imp 5118 5263
imp 5264 89
imp 5265 89
all 5266
imp 5267 89
= 6 438
imp 5269 89
s 178
+ 5271 1
= 5272 655
imp 5273 89
all 5274
imp 5275 89
+ 665 178
= 5277 438
imp 5278 89
all 5279
imp 5280 89
imp 5281 89
imp 5276 5282
imp 5283 89
spec 5266 6 1004
= 179 655
imp 5286 89
all 5287
imp 5288 89
imp 4917 89
s 438
+ 5291 1
= 5292 5
imp 5293 89
all 5294
imp 5295 89
imp 5290 5296
imp 1988 5297
spec 220 6 1004
spec 5298 438 5299
mp 5289 5300 1004
mp 5270 5301 1004
mp 5276 1004 5302
+ 443 6
= 5304 178
spec 5279 1 1004
+ 662 178
= 5307 1
s 444
+ 662 17
s 5310
= 5311 203
refl 5309
law 5313
subst 5312 444 17 1004 5314
addS 443 5
law 5316
subst 5308 5309 178 5315 5317
mp 5305 5306 5318
intro 5319
mp 5281 5303 5320
intro 5321
mp 5284 5285 5322
intro 5323
mp 5268 1004 5324
intro 5325
+ 665 0
= 5327 438
imp 5328 89
all 5329
imp 5330 89
imp 5331 89
imp 2887 5332
imp 5333 89
spec 5266 0 1004
spec 436 122 1004
mp 2887 1004 5336
* 438 203
+ 5338 0
= 5339 178
spec 5329 203 1004
+ 3406 0
= 5342 1
+ 443 438
= 3249 1
+ 64 1
+ 64 178
= 5346 5347
= 1 655
subst 4916 6 438 1004 4938
refl 438
law 5351
subst 5349 438 6 5350 5352
+ 58 6
refl 5354
law 5355
subst 5348 6 438 5353 5356
subst 5345 5304 178 5318 5357
mulS 438 1
law 5359
add0 5338
law 5361
subst 5343 5338 5344 5360 5362
subst 5343 5344 178 5358 5363
mp 5340 5341 5364
intro 5365
mp 5331 5337 5366
intro 5367
mp 5334 5335 5368
intro 5369
mp 5268 1004 5370
intro 5371
mp 5270 5326 5372
intro 5373
dne 5374
mp 5268 1004 5375
intro 5376
gen 5377
mp 447 5256 5378
intro 5379
dne 5380
intro 5381
mp 442 1004 1004
intro 5383
intro 5384
mp 450 1004 5385
intro 5386
dne 5387
mp 442 5382 5388
mp 5250 1004 5389
intro 5390
gen 5391
mp 453 1004 5392
intro 5393
dne 5394
intro 5395
gen 5396
mp 5198 5239 5397
gen 5398
mp 456 5186 5399
intro 5400
gen 3655
mp 437 5401 5402
intro 5403
spec 208 1 1004
mp 202 5405 3629
intro 5406
gen 5407
mp 432 5404 5408
intro 5409
mp 102 1004 1548
spec 92 1 1004
mp 92 1004 5412
intro 1004
intro 5414
gen 5415
mp 418 5413 5416
intro 5417
mp 421 5411 5418
intro 5419
gen 5420
mp 425 5410 5421
intro 5422
imp 142 89
= 123 137
imp 5425 89
all 5426
= 2936 5
imp 5428 89
all 5429
imp 5430 89
imp 5431 89
= 8 310
imp 5433 89
all 5434
imp 5435 89
imp 5432 5436
spec 216 122 1004
spec 5437 17 5438
mp 5424 5439 1004
= 3718 2325
imp 5441 89
all 5442
imp 5443 89
imp 5444 89
all 5445
imp 5446 89
imp 5447 305
imp 305 5447
imp 5449 89
imp 5448 5450
= 138 310
+ 377 241
+ 920 243
= 5453 5454
imp 5455 89
all 5456
imp 5457 89
imp 5458 89
all 5459
imp 5460 89
imp 5461 282
imp 282 5461
imp 5463 89
imp 5462 5464
imp 5465 89
imp 5452 5466
+ 920 311
= 5468 324
imp 5469 89
all 5470
imp 5471 89
imp 5472 89
all 5473
imp 5474 89
imp 5475 365
imp 365 5475
imp 5477 89
imp 5476 5478
imp 5479 89
imp 5428 5480
all 5481
imp 4019 907
imp 907 4019
imp 5484 89
imp 5483 5485
imp 5486 89
imp 115 5487
all 5488
all 5489
spec 374 5 1004
spec 5490 122 5491
spec 5482 137 5492
spec 5467 1 5493
mp 5425 5494 1004
mp 5449 1004 1004
intro 5496
intro 5497
mp 5451 5495 5498
intro 5499
dne 5500
= 923 241
imp 5502 89
all 5503
imp 5504 89
imp 5505 282
spec 5506 1 1004
+ 1349 921
+ 1274 923
= 5508 5509
imp 5510 89
all 5511
imp 5512 89
imp 5513 89
all 5514
imp 5515 89
imp 5516 393
imp 393 5516
imp 5518 89
imp 5517 5519
+ 836 70
= 5521 831
+ 380 1
= 5523 376
+ 1415 952
+ 1378 954
= 5525 5526
imp 5527 89
all 5528
imp 5529 89
imp 5530 89
all 5531
imp 5532 89
= 923 5
imp 5534 89
all 5535
imp 5536 89
imp 5533 5537
imp 5537 5533
imp 5539 89
imp 5538 5540
imp 5541 89
imp 5524 5542
+ 1349 1
= 5544 5
* 377 920
+ 5546 982
+ 122 984
= 5547 5548
imp 5549 89
all 5550
imp 5551 89
imp 5552 89
all 5553
imp 5554 89
= 954 5
imp 5556 89
all 5557
imp 5558 89
imp 5555 5559
imp 5559 5555
imp 5561 89
imp 5560 5562
imp 5563 89
imp 5545 5564
all 5565
* 2773 5
+ 137 5567
* 2773 1
+ 122 5569
= 5568 5570
imp 5571 89
all 5572
imp 5573 89
imp 5574 89
all 5575
imp 5576 89
= 984 5
imp 5578 89
all 5579
imp 5580 89
imp 5577 5581
imp 5581 5577
imp 5583 89
imp 5582 5584
imp 5585 89
imp 115 5586
all 5587
all 5588
spec 374 310 1004
spec 5589 836 5590
spec 5566 831 5591
spec 5543 70 5592
+ 380 158
= 5594 1
* 17 123
* 122 4858
= 5597 270
refl 5596
law 5599
subst 5598 123 137 1004 5600
+ 1045 836
= 1 5597
= 5597 1
* 17 4456
+ 5 137
* 122 5606
= 5607 1
+ 70 836
+ 158 380
+ 1 380
= 5610 5611
refl 5609
law 5613
subst 5612 70 1045 1155 5614
* 122 8
+ 158 270
= 5616 5617
* 137 8
+ 241 243
= 5619 5620
all 5621
spec 74 17 1004
spec 5622 1 5623
spec 5618 122 5624
subst 5608 5609 5602 5615 5625
spec 4072 1 4073
subst 5598 123 4456 5627 5600
subst 5604 5605 5602 5626 5628
subst 5603 5596 5602 5629 5600
+ 836 1045
= 5523 5611
spec 15 836 1004
spec 5632 1045 5633
= 5594 5523
refl 5521
law 5636
subst 5635 70 1045 1155 5637
subst 5595 5631 5602 5634 5638
subst 5595 5602 5596 5630 5639
subst 5595 5596 831 5601 5640
mp 5522 5593 5641
mp 5517 1004 1004
intro 5643
intro 5644
mp 5520 5642 5645
intro 5646
dne 5647
+ 1274 921
+ 1349 923
= 5649 5650
imp 5651 89
all 5652
imp 5653 89
imp 5654 89
all 5655
imp 5656 89
+ 1378 952
= 5658 3934
imp 5659 89
all 5660
imp 5661 89
imp 5662 89
all 5663
imp 5664 89
= 3975 5526
imp 5666 89
all 5667
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
imp 5665 5672
+ 122 982
+ 17 984
= 5674 5675
imp 5676 89
all 5677
imp 5678 89
imp 5679 89
all 5680
imp 5681 89
+ 17 982
= 5683 5548
imp 5684 89
all 5685
imp 5686 89
imp 5687 89
all 5688
imp 5689 89
imp 5682 5690
all 5691
spec 263 310 1004
spec 5692 831 5693
spec 5673 836 5694
mp 5657 5695 1004
mp 5516 5648 5696
mp 393 5507 5697
mp 305 5501 5698
mp 5447 1004 5699
intro 5700
gen 5701
mp 5427 5440 5702
intro 5703
dne 5704
mp 3914 3915 5705
mp 404 1004 5706
intro 5707
imp 3877 305
imp 305 3877
imp 5710 89
imp 5709 5711
= 2936 137
+ 377 243
= 3887 5714
imp 5715 89
all 5716
imp 5717 89
imp 5718 89
all 5719
imp 5720 89
imp 5721 282
imp 282 5721
imp 5723 89
imp 5722 5724
imp 5725 89
imp 5713 5726
+ 951 311
= 5728 324
imp 5729 89
all 5730
imp 5731 89
imp 5732 89
all 5733
imp 5734 89
imp 5735 365
imp 365 5735
imp 5737 89
imp 5736 5738
imp 5739 89
imp 2942 5740
all 5741
spec 5490 137 5491
spec 5742 122 5743
spec 5727 1 5744
mp 139 5745 1004
mp 5710 1004 1004
intro 5747
intro 5748
mp 5712 5746 5749
intro 5750
dne 5751
imp 5657 393
imp 393 5657
imp 5754 89
imp 5753 5755
+ 831 70
= 5757 836
+ 376 1
= 5759 380
+ 1415 954
= 5658 5761
imp 5762 89
all 5763
imp 5764 89
imp 5765 89
all 5766
imp 5767 89
imp 5768 5537
imp 5537 5768
imp 5770 89
imp 5769 5771
imp 5772 89
imp 5760 5773
+ 1274 1
= 5775 5
* 377 951
+ 5777 982
= 5778 5548
imp 5779 89
all 5780
imp 5781 89
imp 5782 89
all 5783
imp 5784 89
imp 5785 5559
imp 5559 5785
imp 5787 89
imp 5786 5788
imp 5789 89
imp 5776 5790
all 5791
spec 5589 831 5590
spec 5792 836 5793
spec 5774 70 5794
+ 376 158
= 5796 1
* 17 138
+ 310 5
* 122 5799
= 5800 270
refl 5798
law 5802
subst 5801 138 122 1004 5803
+ 1045 831
= 1 5800
= 5800 1
* 17 3073
+ 5 310
* 122 5809
= 5810 1
+ 70 831
+ 158 376
+ 1 376
= 5813 5814
refl 5812
law 5816
subst 5815 70 1045 1155 5817
spec 5618 137 5624
subst 5811 5812 5805 5818 5819
spec 4195 1 4196
subst 5801 138 3073 5821 5803
subst 5807 5808 5805 5820 5822
subst 5806 5798 5805 5823 5803
+ 831 1045
= 5759 5814
spec 15 831 1004
spec 5826 1045 5827
= 5796 5759
refl 5757
law 5830
subst 5829 70 1045 1155 5831
subst 5797 5825 5805 5828 5832
subst 5797 5805 5798 5824 5833
subst 5797 5798 836 5804 5834
mp 5758 5795 5835
mp 5753 1004 1004
intro 5837
intro 5838
mp 5756 5836 5839
intro 5840
dne 5841
mp 5657 5842 1004
mp 393 5507 5843
mp 305 5752 5844
mp 3877 1004 5845
intro 5846
gen 5847
mp 141 1004 5848
intro 5849
dne 5850
mp 404 1004 5851
intro 5852
mp 5424 5708 5853
intro 5854
dne 5855
intro 5856
intro 5857
gen 5858
gen 5859
gen 5860
gen 5861
gen 5862
mp 411 5423 5863
intro 5864
+ 143 314
= 323 5866
imp 5867 89
all 5868
imp 5869 89
imp 5870 89
all 5871
imp 5872 89
imp 5873 365
imp 365 5873
imp 5875 89
imp 5874 5876
+ 310 17
+ 5878 381
= 3781 5879
imp 5880 89
all 5881
imp 5882 89
imp 5883 89
all 5884
imp 5885 89
imp 5886 907
imp 907 5886
imp 5888 89
imp 5887 5889
imp 5890 89
+ 345 923
= 3796 5892
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
all 5897
imp 5898 89
imp 5899 1044
imp 1044 5899
imp 5901 89
imp 5900 5902
imp 5903 89
all 5904
spec 360 122 1004
spec 5905 17 5906
spec 5891 1 5907
mp 5874 1004 1004
intro 5909
intro 5910
mp 5877 5908 5911
intro 5912
dne 5913
= 1 145
refl 25
law 5916
subst 5915 25 5 1004 5917
subst 3789 5 25 5918 1004
mp 5873 5914 5919
intro 5920
mp 366 1004 5921
mp 5875 1004 1004
intro 5923
intro 5924
mp 5877 5908 5925
intro 5926
dne 5927
mp 365 5928 1004
subst 3789 25 5 1004 5929
intro 5930
mp 367 5922 5931
intro 5932
intro 5933
gen 5934
gen 5935
gen 5936
gen 5937
mp 375 5865 5938
intro 5939
+ 0 243
= 252 5941
imp 5942 89
all 5943
imp 5944 89
imp 5945 89
all 5946
imp 5947 89
+ 17 311
+ 0 314
= 5949 5950
imp 5951 89
all 5952
imp 5953 89
imp 5954 89
all 5955
imp 5956 89
imp 5957 365
spec 307 17 1004
spec 5958 1 5959
+ 345 241
+ 2402 243
= 5961 5962
imp 5963 89
all 5964
imp 5965 89
imp 5966 89
all 5967
imp 5968 89
+ 313 311
+ 4922 314
= 5970 5971
imp 5972 89
all 5973
imp 5974 89
imp 5975 89
all 5976
imp 5977 89
= 560 5950
imp 5979 89
all 5980
imp 5981 89
imp 5982 89
all 5983
imp 5984 89
imp 5978 5985
+ 309 378
+ 313 381
= 5987 5988
imp 5989 89
all 5990
imp 5991 89
imp 5992 89
all 5993
imp 5994 89
imp 5995 4019
all 5996
+ 309 921
+ 313 923
= 5998 5999
imp 6000 89
all 6001
imp 6002 89
imp 6003 89
all 6004
imp 6005 89
+ 137 921
= 6007 2246
imp 6008 89
all 6009
imp 6010 89
imp 6011 89
all 6012
imp 6013 89
imp 6006 6014
all 6015
all 6016
spec 335 17 1004
spec 6017 1 6018
spec 5997 0 6019
spec 5986 5 6020
+ 137 122
+ 6022 311
= 6023 561
imp 6024 89
all 6025
imp 6026 89
imp 6027 89
all 6028
imp 6029 89
= 1 4922
refl 4920
law 6032
subst 6031 4920 5 4926 6033
= 5949 2226
imp 6035 89
all 6036
imp 6037 89
imp 6038 89
all 6039
imp 6040 89
refl 8
law 6042
imp 575 6041
+ 122 378
= 6045 3782
imp 6046 89
all 6047
imp 6048 89
imp 6049 89
all 6050
imp 6051 89
= 2303 4012
imp 6053 89
all 6054
imp 6055 89
imp 6056 89
all 6057
imp 6058 89
imp 6052 6059
all 6060
spec 263 17 1004
spec 6061 5 6062
spec 6044 8 6063
mp 353 6064 1004
subst 6041 8 8 6043 6065
subst 6030 5 4920 6034 6066
mp 5969 6021 6067
mp 5948 5960 6068
intro 6069
mp 354 1004 6070
= 5961 253
imp 6072 89
all 6073
imp 6074 89
imp 6075 89
all 6076
imp 6077 89
+ 6022 314
= 5949 6079
imp 6080 89
all 6081
imp 6082 89
imp 6083 89
all 6084
imp 6085 89
imp 6030 6086
spec 6061 8 6062
spec 6087 5 6088
+ 137 0
+ 6090 314
= 5949 6091
imp 6092 89
all 6093
imp 6094 89
imp 6095 89
all 6096
imp 6097 89
imp 5985 5978
imp 4019 5995
all 6100
imp 6014 6006
all 6102
all 6103
spec 340 17 1004
spec 6104 1 6105
spec 6101 0 6106
spec 6099 5 6107
imp 365 5957
spec 343 17 1004
spec 6109 1 6110
mp 282 6111 1004
mp 5948 6108 6112
subst 6098 8 8 6043 6113
subst 6030 4920 5 4926 6114
mp 6078 6089 6115
intro 6116
mp 355 6071 6117
intro 6118
gen 6119
gen 6120
gen 6121
mp 361 5940 6122
intro 6123
= 242 5941
imp 6125 89
all 6126
imp 6127 89
imp 6128 89
all 6129
imp 6130 89
+ 17 2398
= 6132 294
imp 6133 89
all 6134
imp 6135 89
spec 6129 0 1004
+ 5 2391
= 6138 3684
spec 6134 1 1004
= 6132 1
= 158 1
+ 0 158
= 1 6143
= 6143 1
+ 0 1045
spec 3 1045 1004
= 6143 2
refl 3684
law 6149
subst 6148 70 1045 1155 6150
subst 6145 6146 1045 6147 6151
subst 6144 3684 1045 6152 6150
subst 6142 1045 3684 6153 1155
subst 1151 70 5 1004 1157
subst 698 70 3684 6154 6155
= 6132 25
refl 6138
law 6158
subst 6157 2391 0 2407 6159
subst 6141 4920 5 4926 6160
subst 6141 5 3684 6156 6161
mp 6139 6140 6162
intro 6163
mp 6136 6137 6164
intro 6165
mp 6131 1004 6166
intro 6167
gen 6168
mp 304 1004 6169
intro 6170
dne 6171
intro 6172
gen 6173
gen 6174
mp 344 6124 6175
intro 6176
+ 122 310
+ 6178 378
+ 122 137
+ 6180 381
= 6179 6181
imp 6182 89
all 6183
imp 6184 89
imp 6185 89
all 6186
imp 6187 89
+ 137 377
+ 6189 921
+ 137 310
+ 6191 923
= 6190 6192
imp 6193 89
all 6194
imp 6195 89
imp 6196 89
all 6197
imp 6198 89
+ 6178 1427
= 6200 6181
imp 6201 89
all 6202
imp 6203 89
spec 6197 5 1004
spec 6202 1 1004
= 6200 1
+ 17 323
+ 122 4057
= 6209 1
+ 17 324
+ 122 2234
= 6212 1
+ 1596 313
+ 6180 378
= 1 6215
= 6215 1
+ 313 1596
+ 6180 4203
= 6219 1
+ 1596 122
+ 17 6221
+ 4203 1
+ 122 6223
+ 4203 123
= 6224 6225
+ 137 8
+ 5 138
= 6227 6228
all 6229
spec 34 17 1004
spec 6230 1596 6231
spec 6226 122 6232
+ 122 1596
+ 17 6234
+ 137 4203
+ 122 6236
= 6237 123
spec 4072 1596 4073
refl 6235
law 6240
subst 6238 6234 6221 6239 6241
+ 6180 1
+ 122 138
= 6243 6244
= 4859 6227
all 6246
spec 23 17 1004
spec 6247 122 6248
spec 6245 1596 6249
subst 6220 6235 6222 6242 6250
subst 6220 6222 6214 6233 6251
= 6215 6243
= 381 4090
spec 66 310 1004
spec 6254 1 6255
refl 315
law 6257
subst 6253 314 1596 6256 6258
subst 6217 6218 6214 6252 6259
subst 6216 315 6214 6260 6258
= 6212 123
= 2234 138
subst 6263 314 1596 6256 4181
subst 4059 6234 6221 6239 6264
refl 6211
law 6266
subst 6262 324 6221 6265 6267
subst 6213 6222 6214 6233 6268
subst 6213 6214 315 6261 6269
= 6209 123
refl 6208
law 6272
subst 6271 323 324 1004 6273
subst 6210 6211 315 6270 6274
* 5 310
+ 6276 309
= 1 6209
+ 6276 137
+ 17 6279
+ 4064 1
+ 122 6281
+ 4064 123
= 6282 6283
spec 6230 6276 6231
spec 6284 137 6285
+ 137 6276
spec 4195 6276 4196
= 4057 2936
spec 6254 5 6255
refl 323
law 6291
subst 6289 311 6276 6290 6292
subst 4058 6287 6279 6288 6293
subst 6271 323 6279 6294 6273
subst 6210 6280 6277 6286 6295
subst 6278 6208 6277 6296 6273
+ 309 6276
+ 6178 4064
= 6299 1
+ 17 6287
+ 310 4064
+ 122 6302
= 6303 123
refl 6301
law 6305
subst 6304 6287 6279 6288 6306
+ 6178 1
+ 122 2936
= 6308 6309
spec 6247 137 6248
spec 6310 6276 6311
subst 6300 6301 6280 6307 6312
subst 6300 6280 6277 6286 6313
= 6200 6308
refl 312
law 6316
subst 6315 311 6276 6290 6317
subst 6207 6298 6277 6314 6318
subst 6207 6277 6208 6297 6319
subst 6207 6208 315 6275 6320
mp 316 6206 6321
intro 6322
mp 6204 6205 6323
intro 6324
mp 6199 1004 6325
intro 6326
gen 6327
mp 327 1004 6328
intro 6329
dne 6330
mp 6188 1004 6331
intro 6332
gen 6333
mp 330 1004 6334
intro 6335
dne 6336
intro 6337
gen 6338
gen 6339
gen 6340
gen 6341
mp 341 6177 6342
intro 6343
+ 310 923
= 3957 6345
imp 6346 89
all 6347
imp 6348 89
imp 6349 89
all 6350
imp 6351 89
= 4057 3949
imp 6353 89
all 6354
imp 6355 89
spec 6350 5 1004
spec 6354 1 1004
= 6208 6211
+ 1 4057
+ 1 2234
= 6360 6361
= 4057 2234
imp 6362 6363
+ 1 4364
= 6365 13
= 4364 5
imp 6366 6367
all 6368
spec 46 323 1004
spec 6369 324 6370
spec 6364 17 6371
= 1 6212
subst 6373 6211 6214 6269 6267
subst 6217 6214 6211 6374 6260
subst 6207 315 6211 6375 1004
= 1 6200
subst 6377 312 6277 6319 6317
subst 6210 6277 312 6378 6296
subst 6210 312 6211 6376 6379
mp 6359 6372 6380
mp 325 6358 6381
intro 6382
mp 6356 6357 6383
intro 6384
mp 6352 1004 6385
intro 6386
gen 6387
mp 318 1004 6388
intro 6389
dne 6390
mp 3956 1004 6391
intro 6392
gen 6393
mp 321 1004 6394
intro 6395
dne 6396
intro 6397
gen 6398
gen 6399
gen 6400
gen 6401
mp 336 6344 6402
intro 6403
+ 122 156
= 243 6405
imp 6406 89
all 6407
imp 6408 89
= 243 156
imp 6410 89
all 6411
imp 6412 89
= 314 4858
imp 6414 89
all 6415
imp 6416 89
= 314 137
imp 6418 89
all 6419
imp 6420 89
imp 6417 6421
imp 907 6422
= 381 18
imp 6424 89
all 6425
imp 6426 89
= 381 17
imp 6428 89
all 6429
imp 6430 89
imp 6427 6431
imp 1044 6432
all 6433
spec 291 122 1004
spec 6434 17 6435
spec 6423 158 6436
= 158 158
spec 6411 5 1004
refl 158
law 6440
mp 6438 6439 6441
intro 6442
mp 6413 6437 6443
= 270 293
spec 6407 1 1004
= 241 1
= 1 6405
refl 293
law 6449
subst 6448 293 294 1004 6450
+ 0 241
= 1 6452
= 6452 1
+ 0 1152
spec 3 1152 1004
= 6452 2
refl 294
law 6458
subst 6457 270 1152 1720 6459
subst 6454 6455 1152 6456 6460
subst 6453 294 1152 6461 6459
subst 6447 1152 294 6462 1720
subst 6447 294 293 6451 6463
mp 6445 6446 6464
intro 6465
mp 6409 6444 6466
mp 585 1004 6467
intro 6468
gen 6469
mp 297 1004 6470
intro 6471
dne 6472
mp 274 1004 6473
intro 6474
gen 6475
mp 300 1004 6476
intro 6477
dne 6478
intro 6479
gen 6480
gen 6481
mp 308 6404 6482
intro 6483
+ 5 17
= 270 6485
imp 6486 89
all 6487
imp 6488 89
= 243 18
imp 6490 89
all 6491
imp 6492 89
imp 6493 365
imp 1792 6494
= 314 18
imp 6496 89
all 6497
imp 6498 89
imp 6499 907
imp 1363 6500
all 6501
spec 286 17 1004
spec 6502 1 6503
spec 6495 5 6504
mp 282 6505 1004
spec 2535 1 2536
subst 365 8 13 6507 1004
mp 6489 6506 6508
intro 6509
intro 6510
gen 6511
gen 6512
gen 6513
mp 292 6484 6514
intro 6515
= 243 345
imp 6517 89
all 6518
+ 6022 1
= 6520 137
imp 6521 89
all 6522
imp 6523 89
spec 102 137 1004
subst 1044 0 17 3664 6525
intro 6526
= 123 0
imp 6528 89
all 6529
imp 6530 89
spec 268 17 1004
+ 0 137
= 6243 6533
imp 6534 89
all 6535
imp 6536 89
+ 0 5
= 4859 6538
imp 6539 89
all 6540
imp 6541 89
= 138 0
imp 6543 89
all 6544
imp 6545 89
imp 6542 6546
+ 5799 1
= 6548 18
imp 6549 89
all 6550
imp 6551 89
= 2936 17
imp 6553 89
all 6554
imp 6555 89
imp 6552 6556
all 6557
spec 176 17 1004
spec 6558 0 6559
spec 6547 122 6560
= 6520 6533
imp 6562 89
all 6563
imp 6564 89
= 6243 6022
imp 6566 89
all 6567
imp 6568 89
+ 6191 1
+ 310 137
= 6570 6571
imp 6572 89
all 6573
imp 6574 89
+ 6571 1
= 6576 5
imp 6577 89
all 6578
imp 6579 89
= 6570 5
imp 6581 89
all 6582
imp 6583 89
imp 6580 6584
imp 6575 6585
+ 0 122
+ 310 377
+ 6588 1
= 6589 17
imp 6590 89
all 6591
imp 6592 89
= 6589 5
imp 6594 89
all 6595
imp 6596 89
imp 118 6597
imp 6593 6598
all 6599
spec 135 313 1004
spec 6600 345 6601
spec 6586 6587 6602
= 313 345
= 6180 1
imp 6605 6584
spec 120 313 1004
spec 6606 345 6607
= 1 6022
spec 4072 17 4073
refl 345
law 6611
subst 6609 345 313 6610 6612
mp 6604 6608 6613
mp 6569 6603 6614
= 138 6533
imp 6616 89
all 6617
imp 6618 89
= 6576 310
imp 6620 89
all 6621
imp 6622 89
imp 5431 6580
imp 6623 6624
+ 377 310
+ 6626 1
= 6627 17
imp 6628 89
all 6629
imp 6630 89
= 6627 5
imp 6632 89
all 6633
imp 6634 89
imp 118 6635
imp 6631 6636
all 6637
spec 135 345 1004
spec 6638 122 6639
spec 6625 6587 6640
mp 6524 6641 1004
= 122 6587
= 137 1
imp 6644 5431
spec 120 122 1004
spec 6645 6587 6646
= 1 6533
spec 3 122 1004
refl 6587
law 6650
subst 6648 6587 122 6649 6651
mp 6643 6647 6652
mp 6619 6642 6653
mp 6565 6615 6654
mp 6537 6561 6655
mp 6531 6532 6656
mp 475 6527 6657
intro 6658
= 2687 137
imp 6660 89
all 6661
imp 6662 89
= 6520 311
imp 6664 89
all 6665
imp 6666 89
= 6576 1427
imp 6668 89
all 6669
imp 6670 89
+ 1427 1
= 6672 5
imp 6673 89
all 6674
imp 6675 89
imp 6676 6580
imp 6671 6677
spec 6638 243 6639
spec 6678 122 6679
= 345 243
= 6022 1
imp 6682 6580
spec 120 345 1004
spec 6683 243 6684
= 1 311
refl 243
law 6687
subst 6686 243 345 1004 6688
mp 6681 6685 6689
mp 6667 6680 6690
= 2463 137
imp 6692 89
all 6693
imp 6694 89
= 2687 1420
imp 6696 89
all 6697
imp 6698 89
* 377 122
= 6672 6700
imp 6701 89
all 6702
imp 6703 89
+ 6700 1
= 6705 5
imp 6706 89
all 6707
imp 6708 89
imp 6709 6676
imp 6704 6710
+ 4053 1
= 6712 17
imp 6713 89
all 6714
imp 6715 89
= 6712 5
imp 6717 89
all 6718
imp 6719 89
imp 118 6720
imp 6716 6721
all 6722
spec 135 243 1004
spec 6723 241 6724
spec 6711 122 6725
= 2936 310
imp 6727 89
all 6728
imp 6729 89
= 2941 377
imp 6731 89
all 6732
imp 6733 89
= 6672 378
imp 6735 89
all 6736
imp 6737 89
imp 118 6738
imp 6734 6739
= 4657 920
imp 6741 89
all 6742
imp 6743 89
+ 4227 1
= 6745 921
imp 6746 89
all 6747
imp 6748 89
imp 118 6749
imp 6744 6750
all 6751
= 4712 122
imp 6753 89
all 6754
imp 6755 89
+ 4368 1
= 6757 158
imp 6758 89
all 6759
imp 6760 89
imp 118 6761
imp 6756 6762
all 6763
all 6764
spec 167 137 1004
spec 6765 137 6766
spec 6752 1 6767
spec 6740 5 6768
spec 107 137 1004
mp 6730 6769 6770
mp 214 6771 3527
mp 6699 6726 6772
= 241 122
= 1420 1
imp 6775 6709
spec 120 241 1004
spec 6776 122 6777
mp 6774 6778 1004
mp 6695 6773 6779
mp 6663 6691 6780
mp 6524 6659 6781
mp 1796 1004 6782
intro 6783
= 381 137
imp 6785 89
all 6786
imp 6787 89
spec 6786 1 1004
= 2226 6022
+ 1 378
= 6791 3073
= 378 137
imp 6792 6793
+ 1 4227
= 6795 13
= 4227 5
imp 6796 6797
all 6798
spec 46 314 1004
spec 6799 122 6800
spec 6794 137 6801
= 3781 1
+ 1420 314
+ 6700 378
= 6805 1
* 310 25
* 377 145
= 6808 1
= 6808 381
refl 6807
law 6811
subst 6810 25 5 1004 6812
subst 6809 311 6022 1004 6813
= 1 6808
* 377 123
+ 6700 381
= 6816 6817
* 920 8
+ 921 923
= 6819 6820
all 6821
spec 74 310 1004
spec 6822 17 6823
spec 6818 1 6824
subst 6815 6807 6804 6825 6812
subst 6806 6807 6022 6814 6826
= 3781 6791
= 1 6700
refl 1420
law 6830
subst 6829 1420 137 1004 6831
refl 2226
law 6833
subst 6828 137 1420 6832 6834
subst 6803 6804 6022 6827 6835
mp 6790 6802 6836
mp 1793 6789 6837
intro 6838
mp 6788 1004 6839
intro 6840
gen 6841
mp 117 1004 6842
intro 6843
dne 6844
mp 1796 1004 6845
intro 6846
mp 210 6784 6847
intro 6848
dne 6849
mp 1796 1004 6850
intro 6851
gen 6852
mp 6519 1004 6853
intro 6854
dne 6855
mp 1792 1004 6856
intro 6857
gen 6858
mp 273 1004 6859
intro 6860
dne 6861
intro 6862
intro 6863
gen 6864
gen 6865
gen 6866
mp 287 6516 6867
intro 6868
spec 224 1 1004
spec 223 0 6870
mp 267 6871 1004
mp 112 6872 3558
intro 6873
gen 6874
mp 269 6869 6875
intro 6876
spec 2240 1 1004
= 244 242
spec 2228 5 1004
+ 137 1420
= 1 6881
refl 242
law 6883
subst 6882 242 244 1004 6884
mp 6879 6880 6885
intro 6886
mp 2230 6878 6887
intro 6888
mp 2242 1004 6889
intro 6890
gen 6891
mp 247 1004 6892
intro 6893
dne 6894
mp 2233 1004 6895
intro 6896
gen 6897
mp 250 1004 6898
intro 6899
dne 6900
intro 6901
gen 6902
gen 6903
gen 6904
mp 264 6877 6905
intro 6906
imp 127 89
= 231 230
imp 5427 89
= 230 1575
imp 6911 2044
imp 6910 6912
= 1575 231
imp 6914 697
imp 4867 6915
all 6916
spec 236 5 1004
spec 6917 17 6918
spec 6913 1 6919
imp 1978 89
imp 6921 1951
spec 216 17 1004
spec 6922 5 6923
mp 6908 6924 1004
mp 775 6920 6925
* 122 6
= 1 6927
refl 230
law 6929
subst 6928 230 231 1004 6930
mp 6909 6926 6931
subst 500 5 17 6932 1541
mp 37 1004 6933
intro 6934
= 1575 230
= 122 17
imp 6936 6937
imp 142 6938
* 137 203
= 6940 231
imp 6941 2692
imp 6556 6942
all 6943
spec 236 17 1004
spec 6944 5 6945
spec 6939 1 6946
mp 127 6947 1004
mp 232 6948 1004
mp 37 1004 6949
intro 6950
mp 6908 6935 6951
intro 6952
dne 6953
intro 6954
gen 6955
gen 6956
gen 6957
mp 240 6907 6958
intro 6959
* 1 6
= 6961 0
= 137 138
= 1 6090
refl 2402
law 6965
subst 6964 2402 122 2404 6966
subst 6963 0 1 3627 6967
subst 6644 123 17 1004 6968
intro 6969
= 5346 0
+ 1011 1
= 6972 0
imp 6973 201
spec 228 64 1004
spec 6974 1 6975
+ 1011 5
= 6977 1
* 5 178
= 1 6979
mulS 1 5
law 6981
refl 6961
law 6983
subst 6980 6961 5346 6982 6984
subst 6978 6961 0 1004 6985
mp 6971 6976 6986
mp 201 6970 6987
intro 6988
+ 6927 6961
+ 6927 0
= 6990 6991
+ 1 6979
= 6993 4972
= 6979 0
imp 6994 6995
* 17 438
+ 1 6997
= 6998 13
= 6997 5
imp 6999 7000
all 7001
spec 46 6961 1004
spec 7002 0 7003
spec 6996 6927 7004
* 137 178
+ 7006 6979
= 7007 1
* 123 6
* 4858 178
= 7010 1
* 17 6
* 122 178
= 7013 1
+ 7006 0
= 1 7015
add0 6927
law 7017
refl 6991
law 7019
subst 7016 6991 6927 7018 7020
= 1 7006
refl 6927
law 7023
subst 7022 6927 7012 1004 7024
subst 7014 6927 6991 7021 7025
* 1 178
= 7010 7027
refl 7009
law 7029
subst 7028 123 17 1004 7030
subst 7011 7012 6991 7026 7031
+ 1306 122
+ 64 7033
+ 1 7034
= 1 7010
* 4456 4915
+ 51 17
* 5606 7038
= 7039 1
+ 1 64
+ 7041 7033
+ 5 1011
+ 7043 1
+ 5 6972
= 7044 7045
spec 23 1 1004
spec 22 64 7047
spec 7046 7033 7048
* 1 4915
* 122 4915
+ 7050 7051
* 5 7038
* 137 7038
+ 7053 7054
= 7055 1
+ 7041 7051
+ 7043 7054
= 7058 7044
= 7054 1
+ 122 1306
spec 4072 1306 4073
* 122 51
+ 7063 158
+ 1097 156
= 7065 1
+ 122 158
+ 137 156
= 7068 138
refl 7067
law 7070
subst 7069 158 1306 1625 7071
+ 1 156
= 7065 7073
spec 53 122 1004
refl 7064
law 7076
subst 7074 7063 122 7075 7077
subst 7066 7067 7061 7072 7078
* 137 426
+ 1097 243
= 7080 7081
* 310 8
+ 311 314
= 7083 7084
all 7085
spec 74 122 1004
spec 7086 51 7087
spec 7082 5 7088
subst 7060 7064 7061 7079 7089
subst 7060 7061 7033 7062 7090
refl 7057
law 7092
subst 7059 7051 7033 7091 7093
+ 1 7054
= 7055 7095
= 7053 1
+ 52 64
* 5 51
+ 7099 1011
+ 1 1011
= 7100 7101
spec 53 1 1004
refl 7098
law 7104
subst 7102 52 1 7103 7105
* 5 426
+ 7099 59
= 7107 7108
spec 74 1 1004
spec 73 51 7110
spec 7109 5 7111
subst 7097 7098 7041 7106 7112
refl 7052
law 7114
subst 7096 7050 7041 7113 7115
subst 7056 7057 7042 7094 7116
* 5606 1
+ 59 243
= 7118 7119
spec 80 1 1004
spec 79 122 7121
spec 7120 4915 7122
subst 7040 7052 7042 7117 7123
subst 7040 7042 7035 7049 7124
* 4456 6
* 5606 178
= 7127 7118
refl 7126
law 7129
subst 7128 6 4915 4936 7130
subst 7028 123 4456 5627 7030
subst 7011 7126 7037 7131 7132
subst 7011 7037 7035 7125 7133
subst 7036 7009 7035 7134 7030
+ 7033 7041
+ 831 137
+ 7137 7043
= 7138 1
+ 64 122
+ 1 7140
+ 1306 7141
+ 1011 137
+ 5 7143
+ 831 7144
= 7145 1
+ 1306 7140
+ 1 7147
+ 831 7143
+ 5 7149
= 7150 8
+ 831 6972
+ 831 1
+ 1011 7153
= 7152 7154
+ 376 8
+ 5 5759
= 7156 7157
all 7158
spec 34 1306 1004
spec 7159 64 7160
spec 7155 122 7161
refl 7148
law 7163
subst 7151 7147 7034 7162 7164
+ 831 8
+ 5 7153
= 7166 7167
spec 7159 1 7160
spec 7168 7140 7169
subst 7146 7148 7035 7165 7170
+ 122 7041
+ 1306 7172
+ 137 7043
+ 831 7174
= 7175 7153
= 7174 1
+ 122 64
+ 1 7178
+ 137 1011
+ 5 7180
= 7181 8
spec 4072 64 4073
refl 7179
law 7184
subst 7182 7178 7140 7183 7185
+ 310 8
+ 5 2936
= 7187 7188
all 7189
spec 34 122 1004
spec 7190 1 7191
spec 6229 64 7192
subst 7177 7179 7141 7186 7193
refl 7173
law 7195
subst 7176 7172 7141 7194 7196
+ 7137 1
+ 831 138
= 7198 7199
+ 376 5
+ 7201 1
= 7202 7156
all 7203
spec 23 1306 1004
spec 7204 122 7205
spec 7200 7041 7206
subst 7139 7173 7142 7197 7207
subst 7139 7142 7035 7171 7208
+ 7033 6961
+ 7137 6979
= 7211 7198
= 6979 1
= 6979 59
subst 7214 6 4915 4936 6984
subst 7213 7050 7041 7113 7215
refl 7210
law 7217
subst 7212 6961 7041 7216 7218
= 7007 6993
= 7006 1
= 7006 243
subst 7222 6 4915 4936 7024
subst 7221 7051 7033 7091 7223
refl 6990
law 7225
subst 7220 6927 7033 7224 7226
subst 7008 7210 7136 7219 7227
subst 7008 7136 7035 7209 7228
subst 7008 7035 7009 7135 7229
subst 7008 7009 6991 7032 7230
mp 6992 7005 7231
mp 6962 6989 7232
mp 6937 1004 7233
intro 7234
gen 7235
mp 126 1004 7236
intro 7237
dne 7238
intro 7239
intro 7240
gen 7241
gen 7242
gen 7243
mp 237 6960 7244
intro 7245
+ 5 203
= 7247 0
= 203 0
imp 7248 7249
imp 227 7250
all 7251
= 4972 0
imp 7253 3605
ind 227
mp 7254 7255 3621
= 9 0
nz 8
law 7258
s 18
= 7260 1
+ 17 6
= 1 7262
addS 5 1
law 7264
refl 7247
law 7266
subst 7263 7247 9 7265 7267
subst 7261 7247 0 1004 7268
mp 7257 7259 7269
intro 7270
dne 7271
intro 7272
intro 7273
gen 7274
mp 7252 7256 7275
gen 7276
mp 229 7246 7277
intro 7278
= 179 17
imp 7280 89
all 7281
imp 7282 89
spec 191 5 1004
spec 4955 1 4956
spec 1990 5 7285
imp 699 1988
imp 131 7287
spec 220 5 1004
spec 7288 1 7289
mp 118 7290 1004
mp 197 7291 1004
mp 196 7286 7292
mp 214 7293 1004
mp 7283 7284 7294
intro 7295
dne 7296
intro 7297
intro 7298
gen 7299
gen 7300
mp 225 7279 7301
intro 7302
mp 202 5405 1004
= 656 122
imp 7305 89
all 7306
imp 7307 89
spec 7306 1 1004
+ 655 5
= 7310 1
= 1 143
refl 145
law 7313
subst 7312 145 17 1004 7314
subst 476 17 145 7315 3663
= 7310 138
+ 51 4456
+ 122 203
+ 137 6
= 1 7320
= 7320 1
+ 122 426
+ 137 4915
= 7324 1
+ 51 123
+ 51 4858
= 7327 426
refl 7326
law 7329
subst 7328 123 4456 5627 7330
+ 137 426
+ 51 138
= 7332 7333
spec 7190 51 7191
spec 7334 1 7335
subst 7325 7326 7318 7331 7336
= 7320 138
refl 7319
law 7339
subst 7338 203 426 4984 7340
subst 7322 7323 7318 7337 7341
subst 7321 7319 7318 7342 7340
+ 51 122
+ 7344 1
+ 51 137
+ 7346 5
= 7347 1
+ 7346 1
= 7349 7333
+ 4915 1
+ 51 8
= 7351 7352
all 7353
spec 23 51 1004
spec 7354 122 7355
spec 7350 1 7356
subst 7348 7326 7318 7331 7357
= 7310 13
= 655 1
spec 4072 51 4073
= 1 4894
= 4894 1
s 2402
s 6090
= 7365 203
refl 7364
law 7367
subst 7366 2402 122 2404 7368
addS 122 0
law 7370
subst 7363 7364 438 7369 7371
refl 4881
law 7373
subst 7362 4881 438 7372 7374
subst 7360 4881 7344 7361 7375
refl 677
law 7377
subst 7359 438 7344 7376 7378
subst 7311 7345 7318 7358 7379
subst 7311 7318 7319 7343 7380
subst 7317 203 5 5087 7381
subst 7311 145 17 7316 7382
mp 1981 7309 7383
intro 7384
mp 7308 1004 7385
intro 7386
gen 7387
mp 206 7304 7388
intro 7389
dne 7390
mp 1984 1004 7391
intro 7392
= 122 123
= 1 2402
add0 17
law 7396
refl 4922
law 7398
subst 7395 4922 17 7397 7399
subst 7394 0 1 3627 7400
subst 2666 25 5 1004 7401
mp 37 1004 7402
intro 7403
dne 7404
mp 1984 1004 7405
intro 7406
mp 202 7393 7407
intro 7408
dne 7409
mp 1984 1004 7410
intro 7411
gen 7412
mp 117 1004 7413
intro 7414
dne 7415
intro 7416
intro 7417
gen 7418
gen 7419
mp 221 7303 7420
intro 7421
imp 196 89
= 8 178
imp 7424 89
all 7425
imp 7426 89
imp 7423 7427
all 7428
imp 216 7429
all 7430
imp 112 89
imp 7432 267
all 7433
ind 216
mp 112 1004 3558
intro 7436
dne 7437
intro 7438
gen 7439
mp 7434 7435 7440
= 8 655
imp 7442 89
all 7443
imp 7444 89
spec 185 1 1004
spec 184 17 7446
spec 6922 1 1004
imp 1978 2919
spec 185 17 1004
spec 7449 1 7450
mp 131 7451 1004
subst 2891 203 5 5087 7452
mp 1984 1004 7453
intro 7454
mp 3519 7448 7455
mp 3523 7447 7456
subst 7445 203 5 5087 7457
mp 1879 1004 7458
intro 7459
gen 7460
mp 206 7304 7461
intro 7462
dne 7463
mp 7427 1004 7464
intro 7465
= 8 438
imp 7467 89
all 7468
imp 7469 89
spec 112 6 1004
subst 7470 0 1 3627 7471
mp 7427 1004 7472
intro 7473
mp 202 7466 7474
intro 7475
dne 7476
intro 7477
gen 7478
intro 7479
gen 7480
mp 7431 7441 7481
mp 217 7422 7482
intro 7483
imp 7249 89
= 6 203
imp 7486 89
all 7487
imp 7488 89
imp 7485 7489
imp 208 7490
all 7491
imp 3605 89
= 0 203
imp 7494 89
all 7495
imp 7496 89
imp 7493 7497
ind 208
mp 3605 1004 2016
intro 7500
dne 7501
intro 7502
mp 7498 7499 7503
= 203 203
spec 7487 1 1004
refl 203
law 7507
mp 7505 7506 7508
intro 7509
intro 7510
intro 7511
gen 7512
mp 7492 7504 7513
mp 209 7484 7514
intro 7515
mp 196 7286 1004
spec 120 1 1004
spec 119 5 7518
subst 500 5 1 1004 1541
mp 1926 7519 7520
mp 214 7517 7521
mp 7283 7284 7522
intro 7523
intro 7524
gen 7525
gen 7526
mp 200 7516 7527
intro 7528
nz 1
law 7530
= 7247 4920
+ 1 6
= 7533 4972
= 6 0
imp 7534 7535
+ 1 178
= 7537 13
= 178 5
imp 7538 7539
all 7540
spec 46 203 1004
spec 7541 0 7542
spec 7536 5 7543
= 7262 1
+ 178 5
= 7546 1
subst 7547 5 4920 6034 1004
+ 51 13
= 1 7546
+ 7038 5
= 7551 1
+ 51 18
= 7553 426
refl 7352
law 7555
subst 7554 8 13 6507 7556
+ 7038 1
+ 51 25
= 7558 7559
spec 7354 5 7355
spec 7560 1 7561
subst 7552 7352 7549 7557 7562
= 7546 13
refl 7
law 7565
subst 7564 6 4915 4936 7566
subst 7547 7351 7549 7563 7567
subst 7550 7 7549 7568 7566
+ 5 426
+ 17 4915
= 7571 1
+ 17 426
= 7573 7559
+ 122 8
+ 5 123
= 7575 7576
all 7577
spec 34 5 1004
spec 7578 51 7579
spec 7574 1 7580
subst 7572 7352 7549 7557 7581
= 7262 25
subst 7583 203 426 4984 7267
subst 7545 7570 7549 7582 7584
subst 7545 7549 7 7569 7585
subst 7545 7 4920 7548 7586
mp 7532 7544 7587
mp 7249 7531 7588
mp 89 1004 7589
intro 7590
gen 7591
mp 189 1004 7592
intro 7593
dne 7594
intro 7595
gen 7596
mp 192 7529 7597
intro 7598
spec 2956 1 1004
+ 438 5
= 7601 203
subst 500 5 25 5918 1541
= 7601 1
+ 51 42
s 25
s 145
= 1 7607
= 7607 1
+ 42 51
+ 4421 51
= 7611 1
+ 1 7038
= 7570 7352
spec 34 1 1004
spec 33 51 7615
spec 7614 17 7616
+ 1 4851
+ 5 4881
= 7619 8
spec 4457 51 4458
refl 7618
law 7622
subst 7620 4851 7038 7621 7623
+ 4421 1
= 7625 7576
spec 22 17 7047
spec 7626 51 7627
subst 7612 7618 7613 7624 7628
subst 7612 7613 7605 7617 7629
s 42
= 1 7611
+ 42 0
s 7633
+ 4421 0
s 7635
= 7636 203
add0 42
law 7638
refl 7634
law 7640
subst 7637 7633 42 7639 7641
addS 42 0
law 7643
subst 7612 7634 7631 7642 7644
refl 7610
law 7646
subst 7632 7610 7631 7645 7647
= 7607 203
refl 7606
law 7650
subst 7649 25 42 4459 7651
subst 7609 7631 7610 7648 7652
subst 7609 7610 7605 7630 7653
subst 7608 7606 7605 7654 7651
+ 7344 5
= 7656 1
+ 51 145
= 7658 426
refl 7559
law 7660
subst 7659 25 42 4459 7661
= 7345 7326
spec 7354 17 7355
spec 7663 1 7664
subst 7657 7559 7605 7662 7665
= 7601 13
= 438 1
= 1 4881
= 4881 1
= 7364 203
refl 4923
law 7672
subst 7671 4922 17 7397 7673
addS 17 0
law 7675
subst 7670 4923 178 7674 7676
refl 4851
law 7678
subst 7669 4851 178 7677 7679
subst 7668 4851 7038 7621 7680
refl 179
law 7682
subst 7667 178 7038 7681 7683
subst 7604 7558 7605 7666 7684
subst 7604 7605 7606 7655 7685
subst 7602 25 5 7603 7686
mp 180 7600 7687
intro 7688
mp 2958 1004 7689
intro 7690
gen 7691
mp 117 1004 7692
intro 7693
dne 7694
intro 7695
gen 7696
gen 7697
mp 186 7599 7698
intro 7699
spec 140 1 1004
+ 123 5
= 7702 18
= 4859 123
= 4858 122
imp 7704 7705
+ 5878 1
= 7707 8
= 5878 5
imp 7708 7709
all 7710
spec 40 123 1004
spec 7711 17 7712
spec 7706 5 7713
+ 4858 17
= 7715 1
+ 1 4421
+ 143 5
= 1 7718
= 7718 1
+ 309 5
= 7721 1
+ 5 4456
spec 7578 1 7579
spec 32 122 7724
+ 17 4858
= 7726 25
refl 7576
law 7728
subst 7727 123 4456 5627 7729
+ 309 1
+ 17 138
= 7731 7732
= 169 7575
all 7734
spec 23 5 1004
spec 7735 122 7736
spec 7733 1 7737
subst 7722 7576 7723 7730 7738
subst 7722 7723 7717 7725 7739
= 7718 13
refl 169
law 7742
subst 7741 145 4421 4747 7743
subst 7720 7625 7717 7740 7744
subst 7719 169 7717 7745 7743
+ 4456 5
+ 5606 17
= 7748 1
+ 1 145
+ 5 143
= 7751 8
refl 7750
law 7753
subst 7752 145 4421 4747 7754
+ 5606 1
= 7756 6228
spec 22 122 7047
spec 7757 5 7758
subst 7749 7750 7717 7755 7759
= 7715 42
refl 7702
law 7762
subst 7761 123 4456 5627 7763
subst 7716 7747 7717 7760 7764
subst 7716 7717 169 7746 7765
subst 7716 169 18 1004 7766
mp 7703 7714 7767
mp 124 7701 7768
intro 7769
mp 142 1004 7770
intro 7771
gen 7772
mp 172 1004 7773
intro 7774
dne 7775
intro 7776
gen 7777
gen 7778
gen 7779
mp 177 7700 7780
intro 7781
+ 1579 1
= 7783 156
imp 7784 89
all 7785
imp 7786 89
* 377 137
+ 7788 1
= 7789 1579
imp 7790 89
all 7791
imp 7792 89
+ 1306 243
+ 1579 7794
= 7795 156
spec 7791 7794 1004
+ 831 64
+ 7788 7798
= 7799 1152
+ 377 17
= 1 7801
refl 5799
law 7803
subst 7802 5799 137 1004 7804
subst 2475 137 5799 7805 3087
* 7801 5
+ 831 7807
+ 7788 7808
* 7801 1
= 7809 7810
= 1 4858
refl 123
law 7813
subst 7812 123 17 1004 7814
subst 476 17 123 7815 3663
= 7809 1
+ 1306 376
+ 1596 7818
+ 64 7819
* 5799 123
* 7801 4858
= 1 7822
= 7822 1
* 5809 4456
+ 17 377
* 7826 5606
= 7827 1
+ 64 1306
+ 1596 376
+ 7829 7830
+ 1011 831
+ 4203 1274
+ 7832 7833
= 7834 1
+ 1306 7830
+ 64 7836
+ 831 7833
+ 1011 7838
= 7839 6972
+ 831 6223
+ 4203 7153
= 7841 7842
spec 7159 1596 7160
spec 7843 376 7844
refl 7837
law 7846
subst 7840 7836 7819 7845 7847
+ 7832 1
= 7849 7154
+ 836 5
+ 7851 1
+ 836 8
= 7852 7853
all 7854
spec 23 64 1004
spec 7855 1306 7856
spec 7850 7830 7857
subst 7835 7837 7820 7848 7858
* 5 4456
* 310 4456
+ 7860 7861
* 17 5606
* 377 5606
+ 7863 7864
= 7865 1
+ 7829 7861
+ 7832 7864
= 7868 7849
= 7864 1
+ 314 1579
+ 378 7788
= 7872 1
+ 1596 1579
+ 4203 7788
= 7875 6223
spec 6254 122 6255
refl 7874
law 7878
subst 7876 1579 376 7877 7879
+ 1 7788
= 7872 7881
refl 7871
law 7883
subst 7882 314 1596 6256 7884
subst 7873 7874 7830 7880 7885
* 377 8
+ 378 381
= 7887 7888
spec 6822 1 6823
spec 7889 122 7890
subst 7870 7871 7830 7886 7891
refl 7867
law 7893
subst 7869 7861 7830 7892 7894
+ 1 7864
= 7865 7896
= 7863 1
+ 59 1306
+ 69 831
+ 1 831
= 7900 7901
refl 7899
law 7903
subst 7902 59 64 1048 7904
all 5618
spec 74 5 1004
spec 7906 1 7907
spec 72 122 7908
subst 7898 7899 7829 7905 7909
refl 7862
law 7911
subst 7897 7860 7829 7910 7912
subst 7866 7867 7831 7895 7913
* 7826 1
+ 70 381
= 7915 7916
* 145 1
+ 270 59
= 7918 7919
all 7920
spec 80 5 1004
spec 7921 310 7922
spec 7917 4456 7923
subst 7828 7862 7831 7914 7924
subst 7828 7831 7820 7859 7925
* 5809 123
* 7826 4858
= 7928 7915
refl 7927
law 7930
subst 7929 123 4456 5627 7931
* 1 4858
= 7822 7933
spec 4528 5 4529
refl 7821
law 7936
subst 7934 5799 5809 7935 7937
subst 7824 7927 7825 7932 7938
subst 7824 7825 7820 7926 7939
subst 7823 7821 7820 7940 7937
+ 1596 1306
+ 64 7942
+ 376 7943
+ 4203 831
+ 1011 7945
+ 1274 7946
= 7947 1
+ 376 7942
+ 64 7949
+ 1274 7945
+ 1011 7951
= 7952 6972
= 7951 1
+ 376 1306
+ 1596 7955
+ 1274 831
+ 4203 7957
= 7958 6223
+ 1 1274
= 5775 7960
spec 15 376 1004
spec 7961 1306 7962
refl 7956
law 7964
subst 7959 7955 7818 7963 7965
+ 1274 6223
+ 4203 5775
= 7967 7968
+ 1378 8
+ 1378 1
+ 5 7971
= 7970 7972
all 7973
spec 34 376 1004
spec 7974 1596 7975
spec 7969 1306 7976
subst 7954 7956 7819 7966 7977
refl 7950
law 7979
subst 7953 7949 7819 7978 7980
+ 1274 6972
+ 1011 5775
= 7982 7983
spec 7974 64 7975
spec 7984 7942 7985
subst 7948 7950 7820 7981 7986
* 5799 1
+ 1306 7988
+ 376 7989
+ 1274 7808
= 7991 5775
= 7808 1
+ 64 1596
+ 1306 7994
+ 1011 4203
+ 831 7996
= 7997 1
+ 1306 1596
+ 64 7999
+ 831 4203
+ 1011 8001
= 8002 6972
= 7153 7901
spec 15 1306 1004
spec 8004 1596 8005
refl 8000
law 8007
subst 8003 7999 7942 8006 8008
spec 7155 1596 7161
subst 7998 8000 7943 8009 8010
= 7808 7153
= 7807 1
* 5809 1
* 7826 5
= 8015 1
+ 59 314
+ 69 378
= 8018 1
+ 64 314
+ 1011 378
= 8021 6972
refl 8020
law 8023
subst 8022 314 1596 6256 8024
= 8018 6791
refl 8017
law 8027
subst 8026 59 64 1048 8028
subst 8019 8020 7994 8025 8029
spec 7917 1 7923
subst 8016 8017 7994 8030 8031
= 7807 64
refl 7988
law 8034
subst 8033 5799 5809 7935 8035
subst 8013 8014 7994 8032 8036
refl 7989
law 8038
subst 8012 7988 7994 8037 8039
subst 7993 7995 7943 8011 8040
refl 7990
law 8042
subst 7992 7989 7943 8041 8043
+ 1 7808
= 7809 8045
+ 1579 7989
refl 8047
law 8048
subst 8046 1579 376 7877 8049
subst 7817 7990 7944 8044 8050
subst 7817 7944 7820 7987 8051
subst 7817 7820 7821 7941 8052
subst 7811 123 17 7816 8053
subst 7800 5799 137 7806 8054
mp 7796 7797 8055
intro 8056
mp 7793 1004 8057
intro 8058
gen 8059
mp 126 1004 8060
intro 8061
dne 8062
mp 7787 1004 8063
intro 8064
gen 8065
mp 141 1004 8066
intro 8067
dne 8068
intro 8069
intro 8070
gen 8071
gen 8072
gen 8073
gen 8074
mp 168 7782 8075
intro 8076
+ 310 122
+ 8078 1
= 8079 143
imp 8080 89
all 8081
imp 8082 89
+ 377 137
+ 8084 1
= 8085 8078
imp 8086 89
all 8087
imp 8088 89
+ 8078 8
= 8090 143
spec 8087 8 1004
+ 8084 18
= 8093 4456
+ 7801 1
= 8093 8095
= 8093 1
+ 5 6178
+ 1 8098
+ 5799 123
+ 7801 4858
= 1 8101
= 8101 1
+ 5809 4456
+ 7826 5606
= 8105 1
+ 1 6178
+ 5 8107
spec 32 6178 7724
+ 310 4456
+ 5 8110
+ 377 5606
+ 17 8112
= 8113 25
= 8112 1
+ 1 8078
+ 5 8084
= 8117 8
spec 4528 122 4529
refl 8116
law 8120
subst 8118 8078 6178 8119 8121
+ 920 8
+ 5 4657
= 8123 8124
all 8125
spec 34 310 1004
spec 8126 1 8127
spec 4412 122 8128
subst 8115 8116 8107 8122 8129
refl 8111
law 8131
subst 8114 8110 8107 8130 8132
+ 7826 1
+ 17 2941
= 8134 8135
spec 7735 310 7736
spec 8136 4456 8137
subst 8106 8111 8108 8133 8138
subst 8106 8108 8099 8109 8139
+ 5809 123
+ 7826 4858
= 8142 8134
refl 8141
law 8144
subst 8143 123 4456 5627 8145
+ 1 4858
= 8101 8147
refl 8100
law 8149
subst 8148 5799 5809 7935 8150
subst 8103 8141 8104 8146 8151
subst 8103 8104 8099 8140 8152
subst 8102 8100 8099 8153 8150
+ 6178 13
+ 6189 6485
= 8156 1
+ 1 5809
+ 122 8158
+ 5 7826
+ 137 8160
= 8161 1
+ 122 5809
+ 1 8163
+ 137 7826
+ 5 8165
= 8166 8
+ 137 25
= 8168 7732
spec 7190 5 7191
spec 8169 310 8170
refl 8164
law 8172
subst 8167 8163 8098 8171 8173
spec 6229 5809 7192
subst 8162 8164 8099 8174 8175
+ 310 13
+ 122 8177
+ 377 6485
+ 137 8179
= 8180 138
= 8179 1
+ 1 5799
+ 5 7801
= 8184 8
refl 8183
law 8186
subst 8185 5799 5809 7935 8187
spec 4412 5 8128
subst 8182 8183 8158 8188 8189
refl 8178
law 8191
subst 8181 8177 8158 8190 8192
+ 6189 1
+ 137 2941
= 8194 8195
= 6548 7187
all 8197
spec 23 122 1004
spec 8198 310 8199
spec 8196 13 8200
subst 8157 8178 8159 8193 8201
subst 8157 8159 8099 8176 8202
+ 6178 8
+ 6189 18
= 8205 8194
refl 8204
law 8207
subst 8206 8 13 6507 8208
+ 1 18
= 8093 8210
refl 8090
law 8212
subst 8211 8078 6178 8119 8213
subst 8097 8204 8155 8209 8214
subst 8097 8155 8099 8203 8215
subst 8097 8099 8100 8154 8216
subst 8096 123 17 7816 8217
subst 8094 5799 137 7806 8218
mp 8091 8092 8219
intro 8220
mp 8089 1004 8221
intro 8222
gen 8223
mp 126 1004 8224
intro 8225
dne 8226
mp 8083 1004 8227
intro 8228
gen 8229
mp 141 1004 8230
intro 8231
dne 8232
intro 8233
intro 8234
gen 8235
gen 8236
gen 8237
gen 8238
mp 155 8077 8239
intro 8240
= 6227 17
spec 2938 8 1004
+ 310 18
= 8244 1
= 8244 13
= 1 5878
refl 4858
law 8248
subst 8247 4858 122 1004 8249
refl 122
law 8251
subst 2312 122 4858 8250 8252
+ 1 5606
+ 5878 5
= 1 8255
= 8255 1
+ 17 310
+ 8258 5
= 8259 1
+ 5 3073
spec 32 137 7724
+ 17 5799
= 8263 25
refl 6228
law 8265
subst 8264 138 3073 5821 8266
+ 8258 1
+ 17 2936
= 8268 8269
spec 7735 137 7736
spec 8270 1 8271
subst 8260 6228 8261 8267 8272
subst 8260 8261 8254 8262 8273
= 8255 13
spec 4195 5 4196
refl 4859
law 8277
subst 8275 4858 5606 8276 8278
subst 8257 7756 8254 8274 8279
subst 8256 4859 8254 8280 8278
+ 137 13
+ 310 6485
= 8283 1
+ 5 5878
= 8285 8
refl 8147
law 8287
subst 8286 4858 5606 8276 8288
spec 4413 1 4414
spec 7189 5 8290
subst 8284 8147 8254 8289 8291
= 8244 2936
refl 6227
law 8294
subst 8293 8 13 6507 8295
subst 8245 8282 8254 8292 8296
subst 8245 8254 4859 8281 8297
subst 8246 4858 122 8253 8298
subst 8245 123 17 7816 8299
mp 8242 8243 8300
intro 8301
mp 2940 1004 8302
intro 8303
gen 8304
mp 126 1004 8305
intro 8306
dne 8307
mp 4867 1004 8308
intro 8309
gen 8310
mp 126 1004 8311
intro 8312
dne 8313
intro 8314
intro 8315
gen 8316
gen 8317
gen 8318
mp 136 8241 8319
intro 8320
= 4920 1
spec 116 0 1004
= 4922 1
subst 8324 5 1 1004 4926
mp 8322 8323 8325
intro 8326
intro 8327
gen 8328
gen 8329
mp 121 8321 8330
intro 8331
spec 110 1 1004
mp 3 8333 2613
intro 8334
gen 8335
mp 113 8332 8336
intro 8337
= 4972 1
spec 105 0 1004
mp 8339 8340 4976
intro 8341
gen 8342
mp 108 8338 8343
intro 8344
* 1 0
= 8346 0
spec 100 0 1004
mul0 1
law 8349
mp 8347 8348 8350
intro 8351
gen 8352
mp 103 8345 8353
intro 8354
spec 95 1 1004
spec 56 1 1004
mp 56 8356 8357
intro 8358
gen 8359
mp 98 8355 8360
intro 8361
spec 90 51 1004
mp 53 8363 7103
intro 8364
gen 8365
mp 93 8362 8366
intro 8367
* 69 203
* 17 231
= 8369 8370
imp 84 8371
all 8372
* 59 0
* 5 8346
= 8374 8375
ind 84
* 69 0
= 8378 1
= 2391 70
= 1 3607
refl 8346
law 8382
subst 8381 8346 0 8350 8383
refl 3607
law 8385
subst 8380 0 8346 8384 8386
= 1 2391
mul0 5
law 8389
subst 8388 3607 0 8390 8386
subst 2007 3607 8375 8387 8391
mul0 59
law 8393
subst 8379 0 8375 8392 8394
mp 8376 8377 8395
* 624 6
= 8397 1
+ 82 69
* 624 5
+ 8400 624
= 8401 1
+ 83 69
* 122 69
+ 8404 624
= 8405 1
+ 59 5
* 17 8407
+ 69 17
* 122 8409
= 8410 270
= 1 7012
mulS 5 1
law 8413
refl 231
law 8415
subst 8412 231 8407 8414 8416
refl 8408
law 8418
subst 8411 8407 231 8417 8419
= 1 8410
* 122 461
+ 8404 270
= 8422 8423
spec 5622 59 5623
spec 8424 5 8425
subst 8421 8408 8403 8426 8419
subst 8406 8408 8370 8420 8427
+ 1 624
= 8401 8429
refl 8399
law 8431
subst 8430 82 83 1004 8432
subst 8402 8403 8370 8428 8433
mulS 69 1
law 8435
subst 8398 8399 8370 8434 8436
intro 8437
gen 8438
mp 8373 8396 8439
gen 8440
gen 8441
mp 87 8368 8442
intro 8443
* 345 5
= 8445 1
* 1 18
* 5 345
= 8448 1
+ 1045 64
+ 1306 1011
= 8451 1
+ 70 64
+ 158 1011
= 8454 2351
spec 66 1 1004
spec 65 5 8456
refl 8453
law 8458
subst 8455 64 59 8457 8459
= 8451 7101
spec 65 17 8456
refl 8450
law 8463
subst 8461 1045 70 8462 8464
subst 8452 8453 77 8460 8465
* 5 123
+ 1306 59
= 8467 8468
spec 73 17 7110
spec 8469 5 8470
subst 8449 8450 77 8466 8471
* 345 1
* 1 345
= 8473 8474
spec 66 18 1004
spec 8475 1 8476
subst 8446 8447 77 8472 8477
gen 8478
gen 8479
gen 8480
mp 81 8444 8481
intro 8482
* 17 7247
+ 69 230
= 8484 8485
imp 72 8486
all 8487
* 5 4972
+ 59 3607
= 8489 8490
ind 72
* 17 4920
= 8493 1
= 69 1
+ 59 0
+ 69 0
= 8497 461
refl 8496
law 8499
subst 8498 0 3607 8391 8500
= 1 8497
add0 59
law 8503
subst 8502 8496 59 8504 8500
subst 8495 8496 8490 8501 8505
= 8493 70
refl 8489
law 8508
subst 8507 4972 1 4976 8509
subst 8494 59 8490 8506 8510
mp 8491 8492 8511
* 122 7262
= 8513 1
* 17 9
* 122 7260
= 8516 1
+ 68 17
* 122 18
+ 8519 122
= 8520 1
+ 71 17
+ 624 158
+ 8523 122
= 8524 1
+ 70 17
+ 69 8526
+ 158 122
+ 624 8528
= 8529 625
mulS 17 1
law 8531
subst 6928 230 8526 8532 6930
refl 8527
law 8534
subst 8530 8526 230 8533 8535
+ 8523 1
+ 624 2351
= 8537 8538
+ 2673 1
+ 682 8
= 8540 8541
all 8542
spec 23 69 1004
spec 8543 70 8544
spec 8539 17 8545
subst 8525 8527 8485 8536 8546
= 8520 4456
refl 8518
law 8549
subst 8548 68 71 1004 8550
subst 8521 8522 8485 8547 8551
mulS 17 8
law 8553
subst 8517 8518 8485 8552 8554
= 8513 270
refl 8484
law 8557
subst 8556 7247 9 7265 8558
subst 8514 8515 8485 8555 8559
intro 8560
gen 8561
mp 8488 8512 8562
gen 8563
gen 8564
mp 75 8483 8565
intro 8566
* 203 5
= 231 8568
imp 65 8569
all 8570
= 8346 48
ind 65
= 3607 1
= 1 2616
spec 49 1 1004
refl 48
law 8577
subst 8575 48 0 8576 8578
subst 8574 0 48 8579 8350
mp 8572 8573 8580
= 7012 1
= 8409 1
+ 64 5
* 6 17
= 1 8585
spec 62 1 1004
spec 61 5 8587
refl 8568
law 8589
subst 8586 8568 8584 8588 8590
= 8409 42
refl 8407
law 8593
subst 8592 59 64 1004 8594
subst 8583 8584 8568 8591 8595
subst 8582 8407 8568 8596 8414
intro 8597
gen 8598
mp 8571 8581 8599
gen 8600
mp 67 8567 8601
intro 8602
* 6 203
+ 231 203
= 8604 8605
imp 61 8606
all 8607
+ 8346 0
= 5221 8609
ind 61
= 5225 1
+ 3607 0
= 1 8613
add0 8346
law 8615
refl 8609
law 8617
subst 8614 8609 8346 8616 8618
subst 2007 8346 8609 8619 8384
subst 8612 0 8609 8620 5229
mp 8610 8611 8621
* 178 6
= 8623 1
+ 2971 178
= 8625 1
+ 60 6
+ 69 5
+ 8628 178
= 8629 1
+ 60 5
s 8631
+ 8628 17
s 8633
= 8634 1
+ 8407 1
s 8636
+ 8409 5
s 8638
= 8639 1
+ 8407 203
+ 8409 6
= 8642 7533
refl 8641
law 8644
subst 8643 8407 231 8417 8645
= 1 8642
addS 8407 1
law 8648
subst 8647 8641 8637 8649 8645
subst 8640 8641 8605 8646 8650
= 8634 203
+ 8628 1
+ 461 5
= 8653 8654
+ 2604 1
+ 625 5
= 8656 8657
all 8658
spec 29 59 1004
spec 8659 1 8660
spec 8655 5 8661
refl 8632
law 8663
subst 8652 8631 8636 8662 8664
subst 8635 8637 8605 8651 8665
addS 60 5
law 8667
subst 8630 8632 8605 8666 8668
= 8625 7537
subst 8670 58 60 1004 5356
subst 8626 8627 8605 8669 8671
mulS 6 1
law 8673
subst 8624 5354 8605 8672 8674
intro 8675
gen 8676
mp 8608 8622 8677
gen 8678
mp 63 8603 8679
intro 8680
* 51 203
= 8682 203
imp 56 8683
all 8684
* 51 0
= 8686 0
ind 56
mul0 51
law 8689
mp 8687 8688 8690
* 51 6
= 8692 1
+ 55 51
* 51 5
+ 8695 51
= 8696 1
+ 55 0
s 8698
+ 8695 0
s 8700
= 8701 1
s 55
s 8695
= 8704 203
refl 8703
law 8706
subst 8705 55 1 1004 8707
= 8701 203
add0 55
law 8710
refl 8699
law 8712
subst 8709 8698 55 8711 8713
subst 8702 8703 203 8708 8714
addS 55 0
law 8716
subst 8697 8699 203 8715 8717
mulS 51 1
law 8719
subst 8693 8694 203 8718 8720
intro 8721
gen 8722
mp 8685 8691 8723
mp 57 8681 8724
intro 8725
= 7099 1
+ 8346 1
+ 3607 5
= 8729 1
= 8729 13
refl 8728
law 8732
subst 8731 8346 0 8350 8733
subst 8730 2 1 2613 8734
mulS 1 0
law 8736
subst 8727 8728 1 8735 8737
gen 8738
mp 54 8726 8739
intro 8740
* 0 203
= 8742 0
imp 49 8743
all 8744
* 0 0
= 8746 0
ind 49
mul0 0
law 8749
mp 8747 8748 8750
* 0 6
= 8752 1
+ 48 0
+ 2616 0
= 8755 1
add0 48
law 8757
subst 8756 48 0 1004 8758
mulS 0 1
law 8760
subst 8753 8754 0 8759 8761
intro 8762
gen 8763
mp 8745 8751 8764
mp 50 8741 8765
intro 8766
= 123 25
imp 8768 6937
= 138 8
imp 8770 2692
all 8771
spec 40 17 1004
spec 8772 5 8773
spec 8769 1 8774
= 145 1
= 4421 1
spec 14 5 4966
subst 8777 13 8 8778 1004
subst 8776 42 8 8779 4459
mp 36 8775 8780
intro 8781
gen 8782
gen 8783
gen 8784
mp 47 8767 8785
intro 8786
+ 17 203
= 8788 7247
imp 8789 37
imp 38 8790
all 8791
= 4920 4972
imp 8793 114
ind 38
subst 8324 4972 1 4976 1004
subst 698 4920 1 8796 6034
intro 8797
mp 8794 8795 8798
= 7606 9
inj 25 8
law 8801
+ 122 6
= 8803 1
subst 8804 7247 9 7265 1004
= 1 8803
addS 17 1
law 8807
refl 8788
law 8809
subst 8806 8788 7606 8808 8810
subst 7609 8788 9 8805 8811
mp 8800 8802 8812
mp 36 1004 8813
intro 8814
intro 8815
gen 8816
mp 8792 8799 8817
gen 8818
gen 8819
mp 41 8787 8820
intro 8821
+ 122 18
= 8823 1
+ 345 5
= 8825 1
+ 6485 1
+ 313 1
+ 17 123
= 8828 8829
spec 7735 17 7736
spec 8830 1 8831
= 8825 13
spec 4457 5 4458
refl 19
law 8835
subst 8833 18 6485 8834 8836
subst 8826 8827 31 8832 8837
= 1 8825
+ 345 1
+ 122 25
= 8840 8841
spec 6247 5 6248
spec 8842 1 8843
subst 8839 19 20 8844 8836
subst 8824 19 31 8838 8845
gen 8846
gen 8847
gen 8848
mp 35 8822 8849
intro 8850
+ 17 13
+ 145 17
= 1 8853
spec 6247 1 6248
spec 7734 5 8855
refl 26
law 8857
subst 8854 26 8852 8856 8858
= 8823 123
refl 20
law 8861
subst 8860 8 13 6507 8862
subst 8824 8852 26 8859 8863
subst 8826 20 26 8864 8844
gen 8865
gen 8866
gen 8867
mp 30 8851 8868
intro 8869
+ 18 203
+ 17 7247
= 8871 8872
imp 21 8873
all 8874
+ 8 0
+ 5 4972
= 8876 8877
ind 21
+ 18 0
= 8880 1
= 18 25
= 1 4920
refl 4972
law 8884
subst 8883 4972 1 4976 8885
subst 8882 1 4972 8886 6043
add0 8
law 8888
subst 8881 8 8877 8887 8889
mp 8878 8879 8890
+ 345 6
= 8892 1
s 19
s 8825
= 8895 1
s 20
s 8823
= 8898 1
+ 17 9
+ 122 7260
= 8901 123
refl 8900
law 8903
subst 8902 9 7247 7268 8904
= 1 8901
addS 17 8
law 8907
subst 8906 8900 8897 8908 8904
subst 8899 8900 8872 8905 8909
= 8895 203
refl 8894
law 8912
subst 8911 19 20 1004 8913
subst 8896 8897 8872 8910 8914
addS 18 1
law 8916
subst 8893 8894 8872 8915 8917
intro 8918
gen 8919
mp 8875 8891 8920
gen 8921
gen 8922
mp 24 8870 8923
intro 8924
+ 203 5
= 7247 8926
imp 14 8927
all 8928
= 4972 2
ind 14
= 1 6538
refl 2
law 8933
subst 8932 2 1 2613 8934
subst 8322 1 2 8935 4976
mp 8930 8931 8936
s 13
+ 6 17
= 1 8939
spec 11 1 1004
spec 10 5 8941
refl 8926
law 8943
subst 8940 8926 8938 8942 8944
= 7260 203
refl 9
law 8947
subst 8946 8 13 1004 8948
subst 7261 8938 8926 8945 8949
subst 7545 9 8926 8950 7265
intro 8951
gen 8952
mp 8929 8937 8953
gen 8954
mp 16 8925 8955
intro 8956
+ 6 203
s 7247
= 8958 8959
imp 10 8960
all 8961
+ 203 0
= 8963 4973
ind 10
+ 6 0
= 8966 1
subst 7486 1 4972 8886 7508
add0 203
law 8969
subst 8967 203 4973 8968 8970
mp 8964 8965 8971
+ 178 6
= 8973 1
s 7
s 7546
= 8976 1
s 9
s 7260
= 8979 203
refl 8978
law 8981
subst 8980 9 7247 7268 8982
= 8976 203
refl 8975
law 8985
subst 8984 7 9 1004 8986
subst 8977 8978 8959 8983 8987
addS 6 1
law 8989
subst 8974 8975 8959 8988 8990
intro 8991
gen 8992
mp 8962 8972 8993
gen 8994
mp 12 8957 8995
intro 8996
+ 0 203
= 8998 203
imp 3 8999
all 9000
+ 0 0
= 9002 0
ind 3
add0 0
law 9005
mp 9003 9004 9006
+ 0 6
= 9008 1
s 2
s 6538
= 9011 203
refl 9010
law 9013
subst 9012 2 1 1004 9014
addS 0 1
law 9016
subst 9009 9010 203 9015 9017
intro 9018
gen 9019
mp 9001 9007 9020
mp 4 8997 9021"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 12
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 6
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 10
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 6
theorem result6 : part6.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part6.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 12 result3
    (link Peanis.Theory.pa target part3.rest 6 result4
    (link Peanis.Theory.pa target part4.rest 10 result5
    (link Peanis.Theory.pa target part5.rest 6 result6 bodyOk)))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (n4 = (Nat.succ 0))))) → (((∀ n4 : Nat, (((∀ n5 : Nat, ((((n3 * n1) + (n0 * n4)) = ((n3 * n2) + (n0 * n5))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + (n0 * n4)) = (n2 + (n0 * n5))) → False)) → False) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n3)) → (n4 = (Nat.succ 0))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((n3 * n1) + (n0 * n4)) = ((n3 * n2) + (n0 * n5))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n1 + (n0 * n4)) = (n2 + (n0 * n5))))))))))) :=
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
