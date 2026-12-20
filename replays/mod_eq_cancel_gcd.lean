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
  peanis_table% "z
s 0
v n0
+ 1 2
v n6
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n4
* 10 4
v n7
v n1
* 12 13
+ 11 14
v n5
* 10 16
* 12 2
+ 17 18
= 15 19
imp 20 6
all 21
imp 22 6
imp 23 6
all 24
imp 25 6
v n2
* 27 2
= 28 4
imp 29 6
all 30
imp 31 6
v n3
= 28 33
imp 34 6
all 35
imp 36 6
* 13 2
= 38 12
imp 39 6
all 40
imp 41 6
= 38 10
imp 43 6
all 44
imp 45 6
= 38 33
imp 47 6
all 48
imp 49 6
imp 46 50
imp 42 51
all 52
imp 53 6
imp 37 54
imp 55 6
imp 56 6
imp 32 57
imp 58 6
= 13 0
= 2 0
imp 60 61
= 3 27
imp 63 6
all 64
imp 65 6
s 13
+ 67 2
= 68 33
imp 69 6
all 70
imp 71 6
* 27 13
+ 73 2
= 74 4
imp 75 6
imp 72 76
imp 77 6
imp 78 6
all 79
imp 80 6
imp 66 81
imp 82 6
imp 62 83
imp 84 6
+ 4 73
+ 16 28
= 86 87
imp 88 6
all 89
imp 90 6
imp 91 6
all 92
imp 93 6
imp 85 94
imp 59 95
imp 26 96
imp 9 97
all 98
all 99
all 100
all 101
all 102
all 103"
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
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
* 66 1
* 17 56
= 79 80
all 81
all 82
all 83
= 56 5
bot
imp 85 86
all 87
imp 88 86
all 89
= 56 0
imp 91 86
all 92
imp 93 86
all 94
= 8 5
imp 96 86
all 97
imp 98 86
all 99
= 2 5
imp 101 86
all 102
imp 103 86
all 104
= 5 1
= 25 5
imp 107 86
all 108
imp 109 86
imp 106 110
all 111
all 112
v n3
+ 114 1
= 115 17
imp 116 86
all 117
imp 118 86
= 115 5
imp 120 86
all 121
imp 122 86
imp 110 123
imp 119 124
all 125
all 126
all 127
v n4
+ 129 1
= 130 114
imp 131 86
all 132
imp 133 86
+ 129 17
+ 135 1
+ 114 5
= 136 137
imp 138 86
all 139
imp 140 86
imp 110 141
imp 134 142
all 143
all 144
all 145
all 146
* 129 17
+ 148 1
* 114 5
= 149 150
imp 151 86
all 152
imp 153 86
imp 110 154
imp 134 155
all 156
all 157
all 158
all 159
+ 137 1
= 161 18
imp 162 86
all 163
imp 164 86
imp 165 119
all 166
all 167
all 168
s 17
+ 170 1
= 171 6
imp 172 86
all 173
imp 174 86
imp 110 175
all 176
all 177
= 7 5
imp 179 86
all 180
imp 181 86
imp 182 86
all 183
= 171 5
imp 185 86
all 186
imp 187 86
imp 106 86
imp 188 189
all 190
all 191
= 1 0
imp 193 86
s 1
= 5 195
imp 196 86
all 197
imp 198 86
imp 194 199
all 200
imp 110 86
= 8 17
imp 203 86
all 204
imp 205 86
imp 202 206
all 207
all 208
imp 189 188
imp 110 210
all 211
all 212
imp 206 106
imp 110 214
all 215
all 216
= 8 0
imp 218 193
all 219
all 220
* 17 195
* 5 195
= 222 223
imp 224 37
imp 119 225
all 226
all 227
all 228
all 225
all 230
all 231
* 129 5
+ 114 233
* 129 1
+ 17 235
= 234 236
imp 237 86
all 238
imp 239 86
imp 240 86
all 241
imp 242 86
+ 17 233
+ 114 235
= 244 245
imp 246 86
all 247
imp 248 86
imp 249 86
all 250
imp 251 86
imp 243 252
all 253
all 254
all 255
imp 218 86
all 257
imp 258 86
imp 259 193
all 260
* 114 1
= 262 17
imp 263 86
all 264
imp 265 86
= 262 18
imp 267 86
all 268
imp 269 86
= 262 5
imp 271 86
all 272
imp 273 86
imp 270 274
imp 266 275
all 276
all 277
all 278
imp 270 266
imp 274 280
all 281
all 282
all 283
+ 17 150
+ 0 262
= 285 286
imp 287 86
all 288
imp 289 86
imp 290 86
all 291
imp 292 86
= 67 5
imp 294 86
all 295
imp 296 86
imp 293 297
all 298
all 299
+ 17 129
v n5
* 302 5
+ 301 303
+ 17 114
* 302 1
+ 305 306
= 304 307
imp 308 86
all 309
imp 310 86
imp 311 86
all 312
imp 313 86
+ 129 303
+ 114 306
= 315 316
imp 317 86
all 318
imp 319 86
imp 320 86
all 321
imp 322 86
imp 314 323
all 324
all 325
all 326
all 327
imp 323 314
all 329
all 330
all 331
all 332
imp 297 293
all 334
all 335
+ 114 17
+ 337 235
= 234 338
imp 339 86
all 340
imp 341 86
imp 342 86
all 343
imp 344 86
imp 345 274
imp 274 345
imp 347 86
imp 346 348
imp 349 86
all 350
all 351
all 352
= 235 5
imp 354 86
all 355
imp 356 86
imp 323 357
imp 357 323
imp 359 86
imp 358 360
imp 361 86
imp 107 362
all 363
all 364
all 365
all 366
* 114 302
v n6
* 369 5
+ 368 370
* 114 129
* 369 1
+ 372 373
= 371 374
imp 375 86
all 376
imp 377 86
imp 378 86
all 379
imp 380 86
= 373 150
imp 382 86
all 383
imp 384 86
imp 385 297
all 386
+ 302 66
+ 129 67
= 388 389
imp 390 86
all 391
imp 392 86
imp 393 86
all 394
imp 395 86
imp 387 396
imp 381 397
all 398
all 399
all 400
all 401
all 402
= 17 0
imp 404 86
* 114 17
* 406 1
= 407 150
imp 408 86
all 409
imp 410 86
imp 411 297
imp 405 412
all 413
all 414
all 415
= 48 5
imp 417 86
all 418
imp 419 86
imp 420 193
all 421
+ 51 1
= 423 5
imp 424 86
all 425
imp 426 86
imp 427 199
all 428
= 7 17
imp 430 86
all 431
imp 432 86
imp 202 433
all 434
all 435
s 129
+ 437 1
s 302
= 438 439
imp 440 86
all 441
imp 442 86
* 437 5
+ 444 114
= 445 302
* 437 1
+ 447 17
= 448 302
imp 449 206
imp 446 450
imp 443 451
all 452
all 453
all 454
all 455
all 456
all 457
s 114
+ 459 1
= 460 302
imp 461 86
all 462
imp 463 86
* 129 114
+ 465 17
= 466 302
imp 467 86
imp 464 468
imp 469 86
= 7 302
imp 471 86
all 472
imp 473 86
+ 233 1
= 475 302
imp 476 86
imp 474 477
imp 478 86
= 114 5
= 17 1
imp 481 86
imp 480 482
imp 483 86
imp 479 484
imp 470 485
all 486
all 487
all 488
all 489
all 490
all 491
= 5 0
imp 404 493
= 423 114
imp 495 86
all 496
imp 497 86
= 7 129
imp 499 86
all 500
imp 501 86
+ 406 1
= 503 129
imp 504 86
imp 502 505
imp 506 86
imp 507 86
all 508
imp 509 86
imp 498 510
imp 511 86
imp 494 512
imp 513 86
imp 404 193
+ 150 1
= 516 129
imp 517 86
imp 502 518
imp 519 86
imp 520 86
all 521
imp 522 86
imp 498 523
imp 524 86
imp 515 525
imp 526 86
imp 527 106
imp 514 528
all 529
all 530
all 531
all 532
= 7 114
imp 534 86
all 535
imp 536 86
+ 66 1
= 538 114
imp 539 86
imp 537 540
imp 541 86
imp 542 514
all 543
all 544
all 545
all 546
= 516 17
imp 548 86
imp 502 549
imp 550 86
imp 551 86
all 552
imp 553 86
imp 498 554
imp 555 86
imp 515 556
imp 557 86
imp 558 294
imp 266 559
all 560
all 561
all 562
= 56 17
imp 564 86
all 565
imp 566 86
imp 567 567
imp 94 568
all 569
imp 570 86
imp 89 571
imp 572 86
imp 573 86
imp 94 574
imp 575 86
all 576
= 423 6
imp 578 86
all 579
imp 580 86
all 581
= 7 459
imp 583 86
all 584
imp 585 86
* 459 1
+ 587 5
= 588 17
imp 589 86
all 590
imp 591 86
imp 592 86
imp 586 593
imp 594 86
imp 595 86
all 596
imp 597 86
all 598
all 599
imp 542 86
all 601
imp 602 86
imp 603 86
all 604
imp 605 86
imp 427 606
all 607
all 608
= 1 114
imp 404 610
+ 262 5
= 612 129
imp 613 86
all 614
imp 615 86
imp 616 86
imp 537 617
imp 618 86
imp 498 619
imp 620 86
imp 611 621
imp 622 86
imp 542 623
all 624
all 625
all 626
all 627
= 1 17
imp 493 629
= 423 17
imp 631 86
all 632
imp 633 86
+ 67 5
= 635 114
imp 636 86
all 637
imp 638 86
imp 639 86
imp 433 640
imp 641 86
imp 634 642
imp 643 86
imp 630 644
imp 645 86
imp 646 86
all 647
imp 648 86
all 649
all 650
imp 175 110
all 652
all 653
= 56 114
imp 655 86
all 656
imp 657 86
= 56 129
imp 659 86
all 660
imp 661 86
imp 658 567
imp 662 663
all 664
imp 665 86
imp 567 666
imp 667 86
imp 668 86
imp 658 669
imp 670 86
imp 662 567
imp 658 672
all 673
imp 674 86
imp 658 675
imp 676 86
imp 677 86
imp 567 678
imp 679 86
imp 671 680
all 681
all 682
all 683
+ 114 303
+ 17 306
= 685 686
imp 687 86
all 688
imp 689 86
imp 690 86
all 691
imp 692 86
= 315 686
imp 694 86
all 695
imp 696 86
imp 697 86
all 698
imp 699 86
imp 693 700
imp 323 701
all 702
all 703
all 704
all 705
= 235 114
imp 707 86
all 708
imp 709 86
imp 243 693
imp 710 711
all 712
all 713
all 714
all 715
= 56 302
imp 717 86
all 718
imp 719 86
imp 720 567
imp 662 721
all 722
imp 723 86
imp 662 724
imp 725 86
imp 726 86
imp 658 727
imp 728 86
imp 658 721
all 730
imp 731 86
imp 662 732
imp 733 86
imp 734 86
imp 567 735
imp 736 86
imp 729 737
imp 323 738
all 739
all 740
all 741
all 742
imp 493 193
imp 634 603
imp 745 86
imp 744 746
imp 747 86
imp 748 86
all 749
imp 750 86
all 751
all 752
imp 623 542
imp 514 754
imp 498 755
all 756
all 757
all 758
all 759
imp 623 539
imp 514 761
all 762
all 763
all 764
all 765
+ 129 262
= 285 767
imp 768 86
all 769
imp 770 86
imp 771 86
all 772
imp 773 86
imp 646 774
all 775
all 776
all 777
= 114 0
= 5 17
imp 779 780
= 423 129
imp 782 86
all 783
imp 784 86
= 171 129
imp 786 86
all 787
imp 788 86
+ 235 17
= 790 114
imp 791 86
all 792
imp 793 86
imp 794 86
imp 789 795
imp 796 86
imp 785 797
imp 798 86
imp 781 799
imp 800 86
imp 720 672
all 802
imp 803 86
imp 658 804
imp 805 86
imp 806 86
imp 662 807
imp 808 86
imp 737 809
imp 801 810
all 811
all 812
all 813
all 814
= 25 114
imp 816 86
all 817
imp 818 86
imp 671 86
all 820
imp 821 86
imp 819 822
all 823
all 824
all 825
all 822
all 827
imp 297 274
imp 266 829
all 830
all 831
all 832
imp 297 411
all 834
all 835
all 836
= 262 302
imp 838 86
all 839
imp 840 86
= 262 129
imp 842 86
all 843
imp 844 86
= 56 369
imp 846 86
all 847
imp 848 86
imp 720 662
imp 849 850
all 851
imp 852 86
imp 845 853
imp 854 86
imp 855 86
imp 841 856
imp 857 86
* 17 302
= 56 859
imp 860 86
all 861
imp 862 86
* 17 129
= 56 864
imp 865 86
all 866
imp 867 86
* 17 114
= 56 869
imp 870 86
all 871
imp 872 86
imp 868 873
imp 863 874
imp 858 875
all 876
all 877
all 878
all 879
all 880
= 423 302
imp 882 86
all 883
imp 884 86
= 503 302
imp 886 86
imp 502 887
imp 888 86
imp 889 86
all 890
imp 891 86
imp 498 892
imp 893 86
imp 494 894
imp 895 86
= 306 233
imp 897 86
all 898
imp 899 86
imp 900 297
imp 896 901
imp 858 902
imp 885 903
all 904
all 905
all 906
all 907
all 908
v n7
* 910 1
= 911 233
imp 912 86
all 913
imp 914 86
imp 915 297
all 916
* 129 369
* 910 5
+ 918 919
* 129 302
+ 921 911
= 920 922
imp 923 86
all 924
imp 925 86
imp 926 86
all 927
imp 928 86
* 302 910
v n8
* 931 5
+ 930 932
* 302 369
* 931 1
+ 934 935
= 933 936
imp 937 86
all 938
imp 939 86
imp 940 86
all 941
imp 942 86
= 935 303
imp 944 86
all 945
imp 946 86
imp 947 297
all 948
+ 910 66
+ 369 67
= 950 951
imp 952 86
all 953
imp 954 86
imp 955 86
all 956
imp 957 86
imp 949 958
imp 943 959
* 114 931
v n9
* 962 5
+ 961 963
* 114 910
* 962 1
+ 965 966
= 964 967
imp 968 86
all 969
imp 970 86
imp 971 86
all 972
imp 973 86
= 966 150
imp 975 86
all 976
imp 977 86
imp 978 297
all 979
+ 931 66
+ 910 67
= 981 982
imp 983 86
all 984
imp 985 86
imp 986 86
all 987
imp 988 86
imp 980 989
imp 974 990
all 991
* 114 962
v n10
* 994 5
+ 993 995
* 994 1
+ 372 997
= 996 998
imp 999 86
all 1000
imp 1001 86
imp 1002 86
all 1003
imp 1004 86
= 997 150
imp 1006 86
all 1007
imp 1008 86
imp 1009 297
all 1010
+ 962 66
= 1012 389
imp 1013 86
all 1014
imp 1015 86
imp 1016 86
all 1017
imp 1018 86
imp 1011 1019
imp 1005 1020
all 1021
all 1022
v n11
* 1024 5
+ 368 1025
* 1024 1
+ 372 1027
= 1026 1028
imp 1029 86
all 1030
imp 1031 86
imp 1032 86
all 1033
imp 1034 86
= 1027 150
imp 1036 86
all 1037
imp 1038 86
imp 1039 297
all 1040
imp 1041 396
imp 1035 1042
all 1043
all 1044
all 1045
hyp
spec 402 302 1047
spec 1046 129 1048
spec 1023 114 1049
spec 992 17 1050
spec 960 1 1051
mp 929 1052 1047
= 503 910
imp 1054 86
imp 502 1055
imp 1056 86
imp 1057 86
all 1058
imp 1059 86
imp 498 1060
imp 1061 86
imp 494 1062
imp 1063 86
= 262 910
imp 1065 86
all 1066
imp 1067 86
= 56 931
imp 1069 86
all 1070
imp 1071 86
imp 1072 850
all 1073
imp 1074 86
imp 845 1075
imp 1076 86
imp 1077 86
imp 1068 1078
imp 1079 86
= 423 910
imp 1081 86
all 1082
imp 1083 86
= 423 931
imp 1085 86
all 1086
imp 1087 86
= 235 931
imp 1089 86
all 1090
imp 1091 86
= 235 302
imp 1093 86
all 1094
imp 1095 86
= 56 962
imp 1097 86
all 1098
imp 1099 86
imp 849 720
imp 1100 1101
all 1102
imp 1103 86
imp 1096 1104
imp 1105 86
imp 1106 86
imp 1092 1107
imp 1108 86
imp 779 404
+ 465 1
= 1111 931
imp 1112 86
imp 474 1113
imp 1114 86
imp 1115 86
all 1116
imp 1117 86
imp 785 1118
imp 1119 86
imp 1110 1120
imp 1121 86
imp 947 274
imp 1122 1123
imp 1109 1124
imp 1088 1125
= 423 962
imp 1127 86
all 1128
imp 1129 86
= 306 962
imp 1131 86
all 1132
imp 1133 86
= 306 369
imp 1135 86
all 1136
imp 1137 86
= 56 994
imp 1139 86
all 1140
imp 1141 86
= 56 910
imp 1143 86
all 1144
imp 1145 86
imp 1146 849
imp 1142 1147
all 1148
imp 1149 86
imp 1138 1150
imp 1151 86
imp 1152 86
imp 1134 1153
imp 1154 86
= 129 0
imp 1156 493
= 7 369
imp 1158 86
all 1159
imp 1160 86
* 302 17
+ 1162 1
= 1163 962
imp 1164 86
imp 1161 1165
imp 1166 86
imp 1167 86
all 1168
imp 1169 86
imp 885 1170
imp 1171 86
imp 1157 1172
imp 1173 86
= 966 370
imp 1175 86
all 1176
imp 1177 86
imp 1178 297
imp 1174 1179
imp 1155 1180
imp 1130 1181
all 1182
= 423 994
imp 1184 86
all 1185
imp 1186 86
= 262 994
imp 1188 86
all 1189
imp 1190 86
= 56 1024
imp 1192 86
all 1193
imp 1194 86
imp 1072 662
imp 1195 1196
all 1197
imp 1198 86
imp 1068 1199
imp 1200 86
imp 1201 86
imp 1191 1202
imp 1203 86
= 503 994
imp 1205 86
imp 502 1206
imp 1207 86
imp 1208 86
all 1209
imp 1210 86
imp 498 1211
imp 1212 86
imp 494 1213
imp 1214 86
= 997 919
imp 1216 86
all 1217
imp 1218 86
imp 1219 297
imp 1215 1220
imp 1204 1221
imp 1187 1222
all 1223
all 1224
= 423 1024
imp 1226 86
all 1227
imp 1228 86
= 262 1024
imp 1230 86
all 1231
imp 1232 86
v n12
= 56 1234
imp 1235 86
all 1236
imp 1237 86
imp 1238 850
all 1239
imp 1240 86
imp 845 1241
imp 1242 86
imp 1243 86
imp 1233 1244
imp 1245 86
= 503 1024
imp 1247 86
imp 502 1248
imp 1249 86
imp 1250 86
all 1251
imp 1252 86
imp 498 1253
imp 1254 86
imp 494 1255
imp 1256 86
= 1027 233
imp 1258 86
all 1259
imp 1260 86
imp 1261 297
imp 1257 1262
imp 1246 1263
imp 1229 1264
all 1265
all 1266
all 1267
spec 908 369 1047
spec 1268 114 1269
spec 1225 17 1270
spec 1183 5 1271
spec 1126 1 1272
mp 1084 1273 1047
mp 1080 1274 1047
mp 1064 1275 1047
mp 915 1276 1047
intro 1277
gen 1278
mp 917 1053 1279
intro 1280
intro 1281
intro 1282
intro 1283
gen 1284
gen 1285
gen 1286
gen 1287
gen 1288
gen 1289
intro 1290
imp 779 86
* 465 1
= 1293 233
imp 1294 86
all 1295
imp 1296 86
imp 1297 274
imp 1292 1298
imp 1156 86
* 1162 1
= 1301 303
imp 1302 86
all 1303
imp 1304 86
imp 1305 297
imp 1300 1306
all 1307
spec 415 17 1047
spec 1308 5 1309
spec 1299 1 1310
= 0 129
= 0 1
imp 1313 86
imp 427 1314
spec 191 0 1047
spec 1315 129 1316
mp 885 1317 1047
= 1 302
= 48 302
imp 1320 86
all 1321
imp 1322 86
spec 421 129 1047
mp 841 1047 1047
intro 1325
intro 1326
mp 857 1047 1327
intro 1328
dne 1329
subst 849 17 0 1047 1330
mp 1323 1324 1331
refl 129
law 1333
subst 1319 129 0 1332 1334
mp 1312 1318 1335
intro 1336
mp 405 1311 1337
= 56 148
imp 1339 86
all 1340
imp 1341 86
= 1 406
= 235 369
imp 1344 86
all 1345
imp 1346 86
imp 779 193
= 475 369
imp 1349 86
imp 474 1350
imp 1351 86
imp 1352 86
all 1353
imp 1354 86
imp 785 1355
imp 1356 86
imp 1348 1357
imp 1358 86
imp 1359 838
imp 1347 1360
= 306 17
imp 1362 86
all 1363
imp 1364 86
imp 1156 193
+ 303 1
= 1367 17
imp 1368 86
imp 1161 1369
imp 1370 86
imp 1371 86
all 1372
imp 1373 86
imp 885 1374
imp 1375 86
imp 1366 1376
imp 1377 86
imp 1378 354
imp 1365 1379
all 1380
spec 562 17 1047
spec 1381 129 1382
spec 1361 5 1383
mp 841 1384 1330
mp 896 1385 1047
refl 66
law 1387
subst 1343 66 129 1386 1388
= 373 5
imp 1390 86
all 1391
imp 1392 86
* 1 17
= 1 150
* 1 114
= 262 1396
spec 63 17 1047
spec 1397 1 1398
refl 67
law 1400
subst 1395 67 1394 1399 1401
* 5 129
= 306 1403
imp 1404 86
all 1405
imp 1406 86
* 5 302
= 306 1408
imp 1409 86
all 1410
imp 1411 86
imp 1146 1101
all 1413
imp 1414 86
imp 1096 1415
imp 1416 86
imp 1417 86
imp 1347 1418
imp 1419 86
* 17 369
= 56 1421
imp 1422 86
all 1423
imp 1424 86
imp 863 868
imp 1425 1426
imp 1420 1427
= 306 910
imp 1429 86
all 1430
imp 1431 86
imp 1072 1147
all 1433
imp 1434 86
imp 1138 1435
imp 1436 86
imp 1437 86
imp 1432 1438
imp 1439 86
* 17 910
= 56 1441
imp 1442 86
all 1443
imp 1444 86
imp 1425 863
imp 1445 1446
imp 1440 1447
all 1448
= 262 931
imp 1450 86
all 1451
imp 1452 86
imp 1100 1196
all 1454
imp 1455 86
imp 1068 1456
imp 1457 86
imp 1458 86
imp 1453 1459
imp 1460 86
* 17 931
= 56 1462
imp 1463 86
all 1464
imp 1465 86
imp 1445 873
imp 1466 1467
imp 1461 1468
all 1469
all 1470
= 262 962
imp 1472 86
all 1473
imp 1474 86
imp 1142 850
all 1476
imp 1477 86
imp 845 1478
imp 1479 86
imp 1480 86
imp 1475 1481
imp 1482 86
* 17 962
= 56 1484
imp 1485 86
all 1486
imp 1487 86
imp 1488 874
imp 1483 1489
all 1490
all 1491
all 1492
spec 880 129 1047
spec 1493 114 1494
spec 1471 17 1495
spec 1449 1 1496
spec 1428 129 1497
mp 858 1498 1047
* 1 129
= 235 1500
spec 1410 1 1047
* 1 302
= 306 1503
spec 63 129 1047
spec 1504 1 1505
mp 1501 1502 1506
intro 1507
mp 1412 1499 1508
spec 63 114 1047
spec 1501 1 1510
subst 1393 262 1396 1511 1047
mp 1407 1509 1512
subst 1393 1394 67 1402 1513
subst 1342 129 66 1389 1514
mp 411 1338 1515
intro 1516
intro 1517
intro 1518
intro 1519
gen 1520
gen 1521
gen 1522
gen 1523
gen 1524
mp 909 1291 1525
intro 1526
imp 493 86
* 114 369
= 56 1529
imp 1530 86
all 1531
imp 1532 86
= 56 368
imp 1534 86
all 1535
imp 1536 86
* 129 910
= 56 1538
imp 1539 86
all 1540
imp 1541 86
= 56 918
imp 1543 86
all 1544
imp 1545 86
imp 1546 567
imp 1542 1547
all 1548
imp 1549 86
imp 1537 1550
imp 1551 86
imp 1552 86
imp 1533 1553
imp 1554 86
imp 1555 86
all 1556
* 302 931
= 56 1558
imp 1559 86
all 1560
imp 1561 86
imp 1562 663
all 1563
imp 1564 86
imp 567 1565
imp 1566 86
imp 1567 86
imp 1542 1568
imp 1569 86
imp 1570 86
all 1571
imp 1572 86
* 5 114
spec 827 1403 1047
spec 1573 1574 1575
= 67 372
imp 1577 86
all 1578
imp 1579 86
= 262 368
imp 1581 86
all 1582
imp 1583 86
= 262 1529
imp 1585 86
all 1586
imp 1587 86
mp 1552 1047 1047
intro 1589
intro 1590
mp 1554 1047 1591
intro 1592
dne 1593
mp 1549 1047 1047
intro 1595
intro 1596
mp 1551 1594 1597
intro 1598
dne 1599
spec 1548 17 1600
= 859 859
spec 1586 302 1047
refl 859
law 1604
mp 1602 1603 1605
intro 1606
mp 1588 1601 1607
= 864 864
spec 1582 129 1047
refl 864
law 1611
mp 1609 1610 1612
intro 1613
mp 1584 1608 1614
= 262 921
imp 1616 86
all 1617
imp 1618 86
= 67 921
imp 1620 86
all 1621
imp 1622 86
imp 274 357
imp 710 1624
= 306 5
imp 1626 86
all 1627
imp 1628 86
imp 297 1629
imp 1365 1630
all 1631
spec 832 17 1047
spec 1632 5 1633
spec 1625 372 1634
= 262 918
imp 1636 86
all 1637
imp 1638 86
= 262 1538
imp 1640 86
all 1641
imp 1642 86
= 56 930
imp 1644 86
all 1645
imp 1646 86
imp 1647 658
imp 1562 1648
= 67 918
imp 1650 86
all 1651
imp 1652 86
all 1649
imp 1654 86
imp 1653 1655
= 67 1538
imp 1657 86
all 1658
imp 1659 86
imp 1656 86
imp 1661 86
imp 1660 1662
mp 1661 1047 1047
intro 1664
intro 1665
mp 1663 1047 1666
intro 1667
dne 1668
mp 1654 1047 1047
intro 1670
intro 1671
mp 1656 1669 1672
intro 1673
dne 1674
spec 1649 17 1675
mp 1643 1676 1047
mp 1639 1677 1047
mp 266 1635 1678
= 56 934
imp 1680 86
all 1681
imp 1682 86
imp 297 1305
* 369 17
* 1685 1
= 1686 370
imp 1687 86
all 1688
imp 1689 86
imp 297 1690
all 1691
spec 836 114 1047
spec 1692 1 1693
spec 1684 129 1694
mp 1437 1047 1047
intro 1696
intro 1697
mp 1439 1047 1698
intro 1699
dne 1700
mp 1434 1047 1047
intro 1702
intro 1703
mp 1436 1701 1704
intro 1705
dne 1706
spec 1433 1 1707
* 233 1
= 1709 1538
imp 1710 86
all 1711
imp 1712 86
= 302 0
imp 1714 86
imp 1690 297
imp 1715 1716
all 1717
spec 415 114 1047
spec 1718 1 1719
spec 1307 369 1720
mp 1292 1721 1047
= 1 233
refl 262
law 1724
subst 1723 262 5 1047 1725
mp 1660 1047 1047
intro 1727
intro 1728
mp 1663 1047 1729
intro 1730
dne 1731
subst 1562 5 262 1726 1732
mp 1713 1722 1733
mp 1146 1708 1734
= 1709 918
imp 1736 86
all 1737
imp 1738 86
spec 1307 302 1720
mp 1292 1740 1047
mp 1653 1047 1047
intro 1742
intro 1743
mp 1656 1669 1744
intro 1745
dne 1746
subst 1647 5 262 1726 1747
mp 1739 1741 1748
mp 849 1735 1749
mp 720 1695 1750
subst 1683 262 5 1047 1751
mp 1623 1679 1752
mp 1619 1047 1753
intro 1754
gen 1755
mp 273 1615 1756
intro 1757
dne 1758
mp 1580 1047 1759
intro 1760
gen 1761
mp 1557 1576 1762
intro 1763
dne 1764
mp 873 1047 1765
intro 1766
* 5 17
= 1 869
= 1396 0
refl 5
law 1771
subst 629 5 0 1047 1772
spec 49 17 1047
subst 1770 0 5 1773 1774
refl 1768
law 1776
subst 1769 1768 0 1775 1777
spec 94 1 1047
subst 297 0 1768 1778 1779
mp 873 1047 1780
intro 1781
mp 1528 1767 1782
intro 1783
dne 1784
intro 1785
intro 1786
intro 1787
gen 1788
gen 1789
gen 1790
gen 1791
gen 1792
mp 881 1527 1793
intro 1794
= 1293 148
imp 1796 86
all 1797
imp 1798 86
spec 1797 1 1047
* 465 5
= 1801 1
* 114 67
* 129 150
= 1804 235
refl 1803
law 1806
subst 1805 67 5 1047 1807
* 1 869
= 1 1804
= 1804 1
* 114 1394
* 129 1574
= 1813 1
* 1 406
* 5 465
= 1816 56
spec 1501 17 1510
refl 1815
law 1819
subst 1817 406 869 1818 1820
* 1396 17
* 1403 1
* 5 235
= 1823 1824
spec 83 1 1047
spec 82 114 1826
spec 1825 17 1827
* 262 17
* 233 114
= 1830 1396
refl 1829
law 1832
subst 1831 262 1396 1511 1833
= 1 1830
* 129 56
= 1709 1836
* 303 1
* 302 56
= 1838 1839
all 1840
spec 83 114 1047
spec 1841 1 1842
spec 1837 17 1843
subst 1835 1829 1812 1844 1833
subst 1814 1829 1822 1834 1845
subst 1814 1822 1815 1828 1846
subst 1814 1815 1809 1821 1847
subst 1805 67 1394 1399 1807
subst 1811 1812 1809 1848 1849
subst 1810 1803 1809 1850 1807
* 869 1
* 372 5
= 1853 1
* 17 1396
* 114 1403
= 1856 1
* 1394 114
* 1574 1
* 5 262
= 1859 1860
spec 82 17 1826
spec 1861 114 1862
* 67 114
* 150 129
= 1865 1500
refl 1864
law 1867
subst 1866 67 1394 1399 1868
= 1 1865
* 150 1
* 114 56
= 1871 1872
all 1837
spec 83 17 1047
spec 1874 1 1875
spec 1873 114 1876
subst 1870 1864 1855 1877 1868
subst 1857 1864 1858 1869 1878
subst 1857 1858 1809 1863 1879
* 17 262
* 114 233
= 1882 262
refl 1881
law 1884
subst 1883 262 1396 1511 1885
* 372 1
* 114 235
= 1887 1888
spec 1874 114 1875
spec 1889 1 1890
subst 1854 1881 1855 1886 1891
subst 1854 1855 1809 1880 1892
= 1801 61
refl 407
law 1895
subst 1894 406 869 1818 1896
subst 1802 1852 1809 1893 1897
subst 1802 1809 1803 1851 1898
subst 1802 1803 150 1808 1899
mp 408 1800 1900
intro 1901
mp 1799 1047 1902
intro 1903
gen 1904
mp 296 1047 1905
intro 1906
dne 1907
intro 1908
gen 1909
gen 1910
gen 1911
mp 837 1795 1912
intro 1913
= 235 17
imp 1915 86
all 1916
imp 1917 86
= 306 114
imp 1919 86
all 1920
imp 1921 86
= 1836 17
spec 1920 56 1047
* 302 66
= 1925 1
* 1162 5
= 1927 1
= 1927 61
refl 1709
law 1930
subst 1929 233 114 1047 1931
subst 1928 262 17 1047 1932
= 1 1927
* 302 67
= 1301 1935
* 370 1
* 369 56
= 1937 1938
all 1939
spec 83 129 1047
spec 1940 5 1941
spec 1936 1 1942
subst 1934 1709 1836 1943 1931
subst 1926 1709 17 1933 1944
mp 1923 1924 1945
intro 1946
mp 1922 1047 1947
intro 1948
gen 1949
mp 265 1047 1950
intro 1951
dne 1952
mp 1918 1047 1953
intro 1954
gen 1955
mp 265 1047 1956
intro 1957
dne 1958
intro 1959
intro 1960
gen 1961
gen 1962
gen 1963
mp 833 1914 1964
intro 1965
= 25 17
imp 1967 86
all 1968
imp 1969 86
= 115 114
imp 1971 86
all 1972
imp 1973 86
imp 720 663
all 1975
imp 1976 86
imp 567 1977
imp 1978 86
imp 1979 86
imp 662 1980
imp 1981 86
imp 1982 86
all 1983
imp 1984 86
imp 1974 1985
= 25 129
imp 1987 86
all 1988
imp 1989 86
imp 1990 822
all 1991
spec 825 5 1047
spec 1992 5 1993
spec 1986 1 1994
spec 99 5 1047
mp 1970 1995 1996
gen 1997
gen 1998
mp 828 1966 1999
intro 2000
= 25 459
imp 2002 86
all 2003
imp 2004 86
imp 2005 822
all 2006
all 2007
imp 825 2008
all 2009
= 25 0
imp 2011 86
all 2012
imp 2013 86
imp 2014 822
all 2015
all 2016
ind 825
imp 658 568
all 2019
imp 2020 86
imp 89 2021
imp 2022 86
imp 2023 86
imp 567 2024
imp 2025 86
spec 820 1 1047
= 67 17
imp 2028 86
all 2029
imp 2030 86
imp 658 658
imp 567 2032
all 2033
imp 2034 86
imp 2031 2035
imp 2036 86
imp 2037 86
imp 297 2038
imp 2039 86
spec 260 5 1047
mp 2014 2041 1047
subst 629 5 0 2042 1772
spec 576 1 1047
subst 2040 0 5 2043 2044
mp 2026 2027 2045
intro 2046
intro 2047
gen 2048
gen 2049
mp 2017 2018 2050
= 1 5
imp 404 2052
= 612 17
imp 2054 86
all 2055
imp 2056 86
imp 2057 86
imp 537 2058
imp 2059 86
imp 498 2060
imp 2061 86
imp 2053 2062
imp 2063 86
imp 2064 86
all 2065
spec 650 1 1047
spec 649 5 2067
imp 809 86
all 2069
imp 2070 86
imp 737 86
all 2072
= 8 129
imp 2074 86
all 2075
imp 2076 86
= 25 302
imp 2078 86
all 2079
imp 2080 86
imp 2081 822
= 25 369
imp 2083 86
all 2084
imp 2085 86
imp 2086 822
all 2087
spec 2088 1 1047
spec 2082 17 2089
= 7 437
imp 2091 86
all 2092
imp 2093 86
spec 653 1 1047
spec 652 114 2095
= 115 437
imp 2097 86
all 2098
imp 2099 86
= 130 5
imp 2101 86
all 2102
imp 2103 86
imp 2104 188
imp 789 2105
= 460 17
imp 2107 86
all 2108
imp 2109 86
= 460 5
imp 2111 86
all 2112
imp 2113 86
imp 110 2114
imp 2110 2115
all 2116
spec 127 195 1047
spec 2117 17 2118
spec 2106 459 2119
mp 2061 1047 1047
intro 2121
intro 2122
mp 2063 1047 2123
intro 2124
dne 2125
= 0 17
imp 2127 86
= 2 114
imp 2129 86
all 2130
imp 2131 86
imp 1314 427
imp 104 2133
spec 212 0 1047
spec 2134 17 2135
spec 104 17 1047
mp 2132 2136 2137
refl 0
law 2139
subst 193 0 17 1047 2140
mp 404 1047 2141
intro 2142
mp 2128 2138 2143
mp 498 2126 2144
mp 537 1047 1047
intro 2146
intro 2147
mp 2059 2145 2148
intro 2149
dne 2150
mp 537 2120 2151
mp 2100 2152 1047
mp 2094 2096 2153
mp 2077 2090 2154
imp 849 721
all 2156
imp 2157 86
imp 662 2158
imp 2159 86
imp 2160 86
imp 720 2161
imp 2162 86
imp 2163 86
all 2164
imp 2165 86
spec 2164 1 1047
= 17 114
imp 1156 2168
+ 306 114
= 2170 129
imp 2171 86
all 2172
imp 2173 86
imp 2174 86
imp 464 2175
imp 2176 86
imp 885 2177
imp 2178 86
imp 2169 2179
imp 2180 86
imp 849 567
imp 662 2182
all 2183
imp 2184 86
imp 720 2185
imp 2186 86
imp 2187 86
imp 658 2188
imp 2189 86
imp 2190 2163
imp 2181 2191
= 5 129
imp 1714 2193
= 423 369
imp 2195 86
all 2196
imp 2197 86
= 171 369
imp 2199 86
all 2200
imp 2201 86
+ 373 17
= 2203 302
imp 2204 86
all 2205
imp 2206 86
imp 2207 86
imp 2202 2208
imp 2209 86
imp 2198 2210
imp 2211 86
imp 2194 2212
imp 2213 86
imp 1146 567
imp 658 2215
all 2216
imp 2217 86
imp 849 2218
imp 2219 86
imp 2220 86
imp 567 2221
imp 2222 86
imp 1146 2182
all 2224
imp 2225 86
imp 720 2226
imp 2227 86
imp 2228 86
imp 849 2229
imp 2230 86
imp 2223 2231
imp 2214 2232
all 2233
= 369 0
imp 2235 780
= 171 910
imp 2237 86
all 2238
imp 2239 86
+ 911 17
= 2241 114
imp 2242 86
all 2243
imp 2244 86
imp 2245 86
imp 2240 2246
imp 2247 86
imp 1084 2248
imp 2249 86
imp 2236 2250
imp 2251 86
imp 1072 567
imp 658 2253
all 2254
imp 2255 86
imp 1146 2256
imp 2257 86
imp 2258 86
imp 567 2259
imp 2260 86
imp 1072 672
all 2262
imp 2263 86
imp 658 2264
imp 2265 86
imp 2266 86
imp 1146 2267
imp 2268 86
imp 2261 2269
imp 2252 2270
all 2271
all 2272
spec 814 114 1047
spec 2273 17 2274
spec 2234 5 2275
spec 2192 1 2276
mp 801 2277 1047
mp 737 2278 1047
mp 809 2167 2279
intro 2280
mp 2166 1047 2281
intro 2282
gen 2283
mp 2073 2155 2284
intro 2285
dne 2286
mp 2071 1047 2287
intro 2288
gen 2289
mp 2066 2068 2290
intro 2291
dne 2292
mp 822 1047 2293
intro 2294
subst 2040 0 5 1773 2044
mp 2026 2027 2296
intro 2297
mp 822 1047 2298
intro 2299
mp 1528 2295 2300
intro 2301
dne 2302
intro 2303
gen 2304
gen 2305
intro 2306
gen 2307
mp 2010 2051 2308
mp 826 2001 2309
intro 2310
imp 720 2182
all 2312
imp 2313 86
imp 720 2314
imp 2315 86
imp 2316 86
imp 662 2317
imp 2318 86
imp 2319 2163
imp 849 663
all 2321
imp 2322 86
imp 567 2323
imp 2324 86
imp 2325 86
imp 720 2326
imp 2327 86
imp 658 2182
all 2329
imp 2330 86
imp 720 2331
imp 2332 86
imp 2333 86
imp 567 2334
imp 2335 86
imp 2328 2336
all 2337
spec 683 17 1047
spec 2338 114 2339
spec 2320 1 2340
+ 129 306
= 685 2342
imp 2343 86
all 2344
imp 2345 86
imp 2346 86
all 2347
imp 2348 86
+ 129 370
+ 302 373
= 2350 2351
imp 2352 86
all 2353
imp 2354 86
imp 2355 86
all 2356
imp 2357 86
imp 2190 2319
imp 2358 2359
+ 302 919
+ 114 911
= 2361 2362
imp 2363 86
all 2364
imp 2365 86
imp 2366 86
all 2367
imp 2368 86
imp 720 2215
all 2370
imp 2371 86
imp 849 2372
imp 2373 86
imp 2374 86
imp 662 2375
imp 2376 86
imp 2377 2223
imp 2369 2378
all 2379
+ 129 932
+ 114 935
= 2381 2382
imp 2383 86
all 2384
imp 2385 86
imp 2386 86
all 2387
imp 2388 86
imp 662 2253
all 2390
imp 2391 86
imp 1146 2392
imp 2393 86
imp 2394 86
imp 658 2395
imp 2396 86
imp 2397 2261
imp 2389 2398
all 2399
all 2400
spec 742 114 1047
spec 2401 5 2402
spec 2380 17 2403
spec 2360 1 2404
imp 1156 610
+ 306 5
= 2407 129
imp 2408 86
all 2409
imp 2410 86
imp 2411 86
imp 474 2412
imp 2413 86
imp 885 2414
imp 2415 86
imp 2406 2416
imp 2417 86
+ 17 370
= 2419 2351
imp 2420 86
all 2421
imp 2422 86
imp 2423 86
all 2424
imp 2425 86
imp 2418 2426
= 1 129
imp 493 2428
= 635 302
imp 2430 86
all 2431
imp 2432 86
imp 2433 86
imp 433 2434
imp 2435 86
imp 634 2436
imp 2437 86
imp 2429 2438
imp 2439 86
+ 369 262
= 285 2441
imp 2442 86
all 2443
imp 2444 86
imp 2445 86
all 2446
imp 2447 86
imp 2440 2448
all 2449
spec 777 17 1047
spec 2450 114 2451
spec 2427 5 2452
mp 801 2453 1047
mp 2349 2405 2454
mp 737 2455 1047
mp 729 2341 2456
intro 2457
intro 2458
gen 2459
gen 2460
gen 2461
gen 2462
mp 815 2311 2463
intro 2464
imp 527 86
all 2466
= 538 302
imp 2468 86
imp 537 2469
imp 2470 86
imp 2471 86
all 2472
imp 2473 86
imp 634 2474
imp 2475 86
imp 744 2476
imp 2477 86
imp 2478 86
all 2479
imp 2480 86
spec 752 17 1047
spec 2481 5 2482
+ 302 235
= 234 2484
imp 2485 86
all 2486
imp 2487 86
imp 2488 86
all 2489
imp 2490 86
spec 2489 1 1047
+ 5 67
* 17 0
+ 114 2494
= 2493 2495
spec 769 0 1047
= 285 1
+ 150 17
= 2499 1
* 114 0
+ 129 2501
= 1 2502
= 2502 1
+ 114 0
add0 114
law 2506
= 2502 130
mul0 17
law 2509
refl 2495
law 2511
subst 2508 2494 0 2510 2512
subst 2504 2505 114 2507 2513
subst 2503 2495 114 2514 2512
= 5 114
imp 404 2516
= 171 114
imp 2518 86
all 2519
imp 2520 86
+ 262 17
= 2522 129
imp 2523 86
all 2524
imp 2525 86
imp 2526 86
imp 2521 2527
imp 2528 86
imp 498 2529
imp 2530 86
imp 2517 2531
imp 2532 86
imp 779 493
= 149 302
imp 2535 86
imp 474 2536
imp 2537 86
imp 2538 86
all 2539
imp 2540 86
imp 785 2541
imp 2542 86
imp 2534 2543
imp 2544 86
imp 779 2428
+ 235 5
= 2547 302
imp 2548 86
all 2549
imp 2550 86
imp 2551 86
imp 502 2552
imp 2553 86
imp 785 2554
imp 2555 86
imp 2546 2556
imp 2557 86
imp 2558 517
imp 2545 2559
= 1163 369
imp 2561 86
imp 1161 2562
imp 2563 86
imp 2564 86
all 2565
imp 2566 86
imp 885 2567
imp 2568 86
imp 1157 2569
imp 2570 86
imp 1156 1319
= 2407 369
imp 2573 86
all 2574
imp 2575 86
imp 2576 86
imp 474 2577
imp 2578 86
imp 885 2579
imp 2580 86
imp 2572 2581
imp 2582 86
imp 2583 476
imp 2571 2584
all 2585
= 1 369
imp 404 2587
= 612 910
imp 2589 86
all 2590
imp 2591 86
imp 2592 86
imp 537 2593
imp 2594 86
imp 498 2595
imp 2596 86
imp 2588 2597
imp 2598 86
= 538 369
imp 2599 2600
imp 1064 2601
all 2602
all 2603
spec 765 114 1047
spec 2604 17 2605
spec 2586 1 2606
spec 2560 5 2607
mp 527 2608 1047
mp 2533 2609 1047
subst 2500 114 2495 2515 2610
+ 1394 5
= 1 2499
= 2499 42
refl 635
law 2615
subst 2614 67 1394 1399 2616
subst 2613 635 2612 2617 2616
+ 5 1394
= 25 42
spec 15 5 1047
spec 2620 1394 2621
= 285 25
refl 2493
law 2624
subst 2623 67 1394 1399 2625
subst 2498 2619 2612 2622 2626
subst 2498 2612 635 2618 2627
subst 2498 635 2495 2611 2628
mp 2496 2497 2629
intro 2630
mp 771 2492 2631
intro 2632
mp 2491 1047 2633
intro 2634
gen 2635
mp 2467 2483 2636
intro 2637
dne 2638
intro 2639
gen 2640
gen 2641
gen 2642
mp 778 2465 2643
intro 2644
= 1111 302
imp 2646 86
imp 474 2647
imp 2648 86
imp 2649 86
all 2650
imp 2651 86
imp 785 2652
imp 2653 86
imp 1110 2654
imp 2655 86
imp 2558 507
imp 2656 2657
imp 785 2658
imp 2583 479
imp 2571 2660
imp 885 2661
all 2662
imp 2600 86
imp 537 2664
imp 2665 86
imp 2599 2666
imp 1064 2667
imp 498 2668
all 2669
all 2670
spec 759 114 1047
spec 2671 17 2672
spec 2663 5 2673
spec 2659 1 2674
mp 498 2675 2144
mp 514 2676 1047
mp 623 2677 1047
mp 539 1047 1047
intro 2679
intro 2680
mp 541 2678 2681
intro 2682
dne 2683
mp 539 1047 2684
intro 2685
+ 406 5
= 2687 1
mp 611 1047 1047
intro 2689
intro 2690
mp 622 1047 2691
intro 2692
dne 2693
mp 404 2694 1047
spec 3 1 1047
= 2687 13
= 406 1
* 0 5
spec 49 5 1047
= 406 1394
subst 2701 17 0 1047 1388
subst 2698 2699 0 2700 2702
refl 538
law 2704
subst 2697 66 0 2703 2705
subst 2688 2 1 2696 2706
subst 2688 1 114 2695 2707
mp 539 1047 2708
intro 2709
mp 405 2686 2710
intro 2711
dne 2712
intro 2713
intro 2714
gen 2715
gen 2716
gen 2717
gen 2718
mp 766 2645 2719
intro 2720
mp 511 1047 1047
intro 2722
intro 2723
mp 513 1047 2724
intro 2725
dne 2726
mp 498 2727 1047
= 2687 129
imp 2729 86
imp 789 2730
imp 2731 86
= 790 302
imp 2733 86
all 2734
imp 2735 86
imp 2736 86
imp 789 2737
imp 2738 86
imp 464 2734
imp 2740 86
* 302 129
+ 2742 1
= 2743 369
imp 2744 86
imp 1161 2745
imp 2746 86
= 114 1
imp 780 86
imp 2748 2749
= 171 302
imp 2751 86
all 2752
imp 2753 86
+ 465 5
= 2755 302
imp 2756 86
imp 2754 2757
imp 2758 86
= 460 369
imp 2760 86
all 2761
imp 2762 86
+ 2742 17
= 2764 369
imp 2765 86
imp 2763 2766
imp 2767 86
= 1367 369
imp 2769 86
imp 1161 2770
imp 2771 86
= 129 5
imp 2773 482
imp 2774 86
imp 2772 2775
imp 2768 2776
= 438 910
imp 2778 86
all 2779
imp 2780 86
* 369 302
+ 2782 114
= 2783 910
imp 2784 86
imp 2781 2785
imp 2786 86
= 7 910
imp 2788 86
all 2789
imp 2790 86
+ 370 1
= 2792 910
imp 2793 86
imp 2791 2794
imp 2795 86
= 302 5
imp 2748 86
imp 2797 2798
imp 2799 86
imp 2796 2800
imp 2787 2801
all 2802
= 460 931
imp 2804 86
all 2805
imp 2806 86
* 910 369
+ 2808 17
= 2809 931
imp 2810 86
imp 2807 2811
imp 2812 86
= 7 931
imp 2814 86
all 2815
imp 2816 86
+ 919 1
= 2818 931
imp 2819 86
imp 2817 2820
imp 2821 86
= 369 5
imp 2823 482
imp 2824 86
imp 2822 2825
imp 2813 2826
all 2827
all 2828
= 460 962
imp 2830 86
all 2831
imp 2832 86
* 931 114
+ 2834 17
= 2835 962
imp 2836 86
imp 2833 2837
imp 2838 86
= 7 962
imp 2840 86
all 2841
imp 2842 86
+ 932 1
= 2844 962
imp 2845 86
imp 2843 2846
imp 2847 86
imp 2848 484
imp 2839 2849
all 2850
all 2851
all 2852
= 466 994
imp 2854 86
imp 464 2855
imp 2856 86
= 475 994
imp 2858 86
imp 474 2859
imp 2860 86
imp 2861 484
imp 2857 2862
all 2863
all 2864
all 2865
all 2866
spec 491 302 1047
spec 2867 129 2868
spec 2853 114 2869
spec 2829 5 2870
spec 2803 1 2871
spec 2777 17 2872
mp 2759 2873 1047
mp 2741 2874 1047
mp 780 1047 1047
intro 2876
intro 2877
mp 2750 2875 2878
intro 2879
dne 2880
subst 2747 5 17 2881 1047
intro 2882
mp 464 1047 1047
mp 2733 2884 1047
intro 2885
mp 2741 2883 2886
mp 470 1047 2887
intro 2888
gen 2889
mp 2735 1047 2890
intro 2891
dne 2892
intro 2893
mp 2736 1047 1047
intro 2895
intro 2896
mp 2738 1047 2897
intro 2898
dne 2899
mp 2736 2894 2900
intro 2901
mp 789 1047 1047
intro 2903
intro 2904
mp 2738 1047 2905
intro 2906
dne 2907
mp 789 2902 2908
intro 2909
imp 779 2193
imp 785 2739
imp 2912 86
imp 2911 2913
mp 2912 1047 1047
intro 2915
intro 2916
mp 2914 1047 2917
intro 2918
dne 2919
mp 785 2920 1047
mp 2739 2910 2921
intro 2922
mp 504 1047 1047
intro 2924
intro 2925
mp 506 1047 2926
intro 2927
dne 2928
mp 504 2923 2929
intro 2930
mp 502 1047 1047
intro 2932
intro 2933
mp 506 1047 2934
intro 2935
dne 2936
mp 502 2931 2937
intro 2938
mp 507 2939 1047
mp 2732 1047 2940
intro 2941
gen 2942
mp 509 2728 2943
intro 2944
dne 2945
intro 2946
intro 2947
intro 2948
gen 2949
gen 2950
gen 2951
gen 2952
mp 760 2721 2953
intro 2954
= 538 129
imp 2956 86
imp 537 2957
imp 2958 86
imp 2959 86
all 2960
imp 2961 86
imp 2962 86
all 2963
imp 2964 86
imp 427 2965
spec 608 5 1047
spec 2966 1 2967
spec 2134 1 2135
spec 104 1 1047
mp 104 2969 2970
subst 193 0 1 1047 2140
mp 193 1047 2972
intro 2973
mp 1314 2971 2974
mp 427 2968 2975
imp 2467 86
imp 479 86
all 2978
imp 2979 86
imp 785 2980
imp 2981 86
imp 1348 2982
imp 2983 86
imp 2984 86
all 2985
imp 2986 86
spec 2985 5 1047
imp 507 2656
imp 479 2571
all 2990
imp 2666 1064
all 2992
all 2993
spec 546 114 1047
spec 2994 17 2995
spec 2991 5 2996
spec 2989 1 2997
mp 542 2998 1047
mp 514 2988 2999
intro 3000
mp 2987 1047 3001
intro 3002
gen 3003
mp 602 1047 3004
intro 3005
dne 3006
mp 2977 1047 3007
intro 3008
gen 3009
mp 605 2976 3010
intro 3011
dne 3012
mp 751 1047 3013
intro 3014
= 0 0
imp 193 3016
* 5 0
+ 3018 1
= 3019 17
imp 3020 86
imp 433 3021
imp 3022 86
imp 3023 86
all 3024
imp 3025 86
imp 427 3026
imp 3027 86
imp 3017 3028
imp 3029 86
spec 749 0 1047
intro 2140
mp 3017 1047 3032
spec 1315 1 1316
mp 427 3034 1047
refl 1
law 3036
subst 2052 1 0 1047 3037
mp 1313 3035 3038
intro 3039
dne 3040
intro 3041
mp 3027 3033 3042
intro 3043
mp 3030 3031 3044
intro 3045
mp 751 1047 3046
intro 3047
mp 194 3015 3048
intro 3049
dne 3050
gen 3051
gen 3052
mp 753 2955 3053
intro 3054
+ 114 66
+ 0 67
= 3056 3057
imp 3058 86
all 3059
imp 3060 86
imp 3061 86
all 3062
imp 3063 86
spec 299 1 1047
spec 298 5 3065
+ 129 66
= 3067 3057
imp 3068 86
all 3069
imp 3070 86
imp 3071 86
all 3072
imp 3073 86
= 3056 389
imp 3075 86
all 3076
imp 3077 86
imp 3078 86
all 3079
imp 3080 86
+ 129 150
+ 302 262
= 3082 3083
imp 3084 86
all 3085
imp 3086 86
imp 3087 86
all 3088
imp 3089 86
+ 302 150
+ 17 262
= 3091 3092
imp 3093 86
all 3094
imp 3095 86
imp 3096 86
all 3097
imp 3098 86
= 3082 3092
imp 3100 86
all 3101
imp 3102 86
imp 3103 86
all 3104
imp 3105 86
imp 3099 3106
imp 3090 3107
+ 302 233
= 3109 245
imp 3110 86
all 3111
imp 3112 86
imp 3113 86
all 3114
imp 3115 86
= 3109 236
imp 3117 86
all 3118
imp 3119 86
imp 3120 86
all 3121
imp 3122 86
imp 243 3123
imp 3116 3124
all 3125
spec 705 1 1047
spec 704 5 3127
spec 3126 17 3128
spec 3108 0 3129
+ 114 67
= 3067 3131
imp 3132 86
all 3133
imp 3134 86
imp 3135 86
all 3136
imp 3137 86
= 285 3083
imp 3139 86
all 3140
imp 3141 86
imp 3142 86
all 3143
imp 3144 86
imp 3099 3145
spec 255 1 1047
spec 254 17 3147
spec 3146 5 3148
= 67 302
imp 3150 86
all 3151
imp 3152 86
+ 302 370
+ 17 373
= 3154 3155
imp 3156 86
all 3157
imp 3158 86
imp 3159 86
all 3160
imp 3161 86
imp 3162 3099
imp 3153 3163
= 262 369
imp 3165 86
all 3166
imp 3167 86
+ 114 919
+ 17 911
= 3169 3170
imp 3171 86
all 3172
imp 3173 86
imp 3174 86
all 3175
imp 3176 86
imp 3177 243
imp 3168 3178
all 3179
spec 715 1 1047
spec 714 114 3181
spec 3180 17 3182
spec 3164 5 3183
mp 726 1047 1047
intro 3185
intro 3186
mp 728 1047 3187
intro 3188
dne 3189
mp 662 1047 1047
intro 3191
intro 3192
mp 725 3190 3193
intro 3194
dne 3195
mp 662 3184 3196
mp 323 3197 1047
mp 3138 3149 3198
mp 3081 3130 3199
spec 335 1 1047
spec 334 17 3201
mp 658 1047 1047
intro 3203
intro 3204
mp 728 1047 3205
intro 3206
dne 3207
mp 658 3202 3208
mp 3074 3200 3209
mp 3064 3066 3210
mp 567 1047 3211
mp 662 1047 3196
imp 849 658
imp 720 3214
all 3215
imp 3216 86
imp 3153 3217
= 67 129
imp 3219 86
all 3220
imp 3221 86
imp 3218 86
imp 3223 86
imp 3222 3224
mp 3223 1047 1047
intro 3226
intro 3227
mp 3225 1047 3228
intro 3229
dne 3230
mp 3216 1047 1047
intro 3232
intro 3233
mp 3218 3231 3234
intro 3235
dne 3236
spec 3215 1 3237
= 388 3057
imp 3239 86
all 3240
imp 3241 86
imp 3242 86
all 3243
imp 3244 86
spec 298 114 3065
+ 369 150
= 3247 3083
imp 3248 86
all 3249
imp 3250 86
imp 3251 86
all 3252
imp 3253 86
= 3247 3092
imp 3255 86
all 3256
imp 3257 86
imp 3258 86
all 3259
imp 3260 86
imp 3099 3261
imp 3254 3262
+ 910 233
= 3264 245
imp 3265 86
all 3266
imp 3267 86
imp 3268 86
all 3269
imp 3270 86
= 3264 236
imp 3272 86
all 3273
imp 3274 86
imp 3275 86
all 3276
imp 3277 86
imp 243 3278
imp 3271 3279
all 3280
spec 704 114 3127
spec 3281 17 3282
spec 3263 0 3283
+ 302 67
= 3067 3285
imp 3286 86
all 3287
imp 3288 86
imp 3289 86
all 3290
imp 3291 86
spec 3146 114 3148
= 67 369
imp 3294 86
all 3295
imp 3296 86
= 2361 3170
imp 3298 86
all 3299
imp 3300 86
imp 3301 86
all 3302
imp 3303 86
imp 3304 3099
imp 3297 3305
+ 114 932
+ 17 935
= 3307 3308
imp 3309 86
all 3310
imp 3311 86
imp 3312 86
all 3313
imp 3314 86
imp 3315 243
imp 1068 3316
all 3317
spec 714 129 3181
spec 3318 17 3319
spec 3306 114 3320
mp 720 3321 1047
+ 129 373
= 3154 3323
imp 3324 86
all 3325
imp 3326 86
imp 3327 86
all 3328
imp 3329 86
+ 369 919
= 3331 3170
imp 3332 86
all 3333
imp 3334 86
imp 3335 86
all 3336
imp 3337 86
+ 17 919
+ 369 911
= 3339 3340
imp 3341 86
all 3342
imp 3343 86
imp 3344 86
all 3345
imp 3346 86
imp 3338 3347
+ 17 932
= 3349 2382
imp 3350 86
all 3351
imp 3352 86
imp 3353 86
all 3354
imp 3355 86
imp 3315 3356
all 3357
spec 255 129 1047
spec 3358 114 3359
spec 3348 17 3360
mp 3330 3361 1047
mp 2358 3322 3362
mp 3292 3293 3363
mp 396 3284 3364
mp 658 3202 1047
mp 3074 3365 3366
mp 3245 3246 3367
mp 662 3238 3368
mp 720 3369 1047
intro 3370
intro 3371
gen 3372
mp 731 3213 3373
intro 3374
mp 734 3212 3375
intro 3376
intro 3377
intro 3378
gen 3379
gen 3380
gen 3381
gen 3382
mp 743 3055 3383
intro 3384
+ 114 373
= 2350 3386
imp 3387 86
all 3388
imp 3389 86
imp 3390 86
all 3391
imp 3392 86
+ 129 911
= 2361 3394
imp 3395 86
all 3396
imp 3397 86
imp 3398 86
all 3399
imp 3400 86
+ 369 932
+ 302 935
= 3402 3403
imp 3404 86
all 3405
imp 3406 86
imp 3407 86
all 3408
imp 3409 86
* 910 406
+ 302 3411
= 3412 3394
imp 3413 86
all 3414
imp 3415 86
spec 3408 66 1047
* 369 66
+ 129 3418
* 369 67
+ 114 3420
= 3419 3421
spec 3414 67 1047
= 3412 1
* 1685 5
+ 129 3425
* 910 114
* 3427 17
+ 302 3428
= 3429 1
+ 302 1685
= 3431 1
= 2350 1
+ 114 1686
* 3427 5
+ 129 3435
= 3436 1
* 1 1421
+ 3438 114
* 910 150
+ 129 3440
= 1 3441
= 3441 1
+ 114 3438
+ 1 129
= 130 3445
spec 15 114 1047
spec 3446 3438 3447
= 3441 130
= 3440 1
* 369 1394
* 910 1574
= 3452 1
* 1 1685
* 5 3427
= 3455 56
* 1 910
= 911 3457
spec 63 369 1047
spec 3458 17 3459
refl 3454
law 3461
subst 3456 1685 1421 3460 3462
* 1 369
* 3464 17
* 5 910
* 3466 1
* 5 911
= 3467 3468
spec 82 369 1826
spec 3469 17 3470
* 373 17
* 919 114
= 3473 1396
spec 3458 1 3459
refl 3472
law 3476
subst 3474 373 3464 3475 3477
= 1 3473
* 919 1
* 910 56
= 3480 3481
* 932 1
* 931 56
= 3483 3484
all 3485
spec 83 369 1047
spec 3486 1 3487
spec 3482 17 3488
subst 3479 3472 3451 3489 3477
subst 3453 3472 3465 3478 3490
subst 3453 3465 3454 3471 3491
subst 3453 3454 3438 3463 3492
= 3440 911
refl 3420
law 3495
subst 3494 67 1394 1399 3496
subst 3450 3451 3438 3493 3497
refl 3421
law 3499
subst 3449 3420 3438 3498 3500
subst 3443 3444 3439 3448 3501
subst 3442 3421 3439 3502 3500
= 3436 130
= 3435 1
* 1421 1
* 965 5
= 3507 1
* 17 3464
* 114 3466
= 3510 1
* 1394 369
spec 1861 369 1862
* 67 369
* 150 910
= 3515 3457
refl 3514
law 3517
subst 3516 67 1394 1399 3518
= 1 3515
spec 1873 369 1876
subst 3520 3514 3509 3521 3518
subst 3511 3514 3512 3519 3522
subst 3511 3512 3438 3513 3523
* 17 373
* 114 919
= 3526 262
refl 3525
law 3528
subst 3527 373 3464 3475 3529
* 965 1
* 114 911
= 3531 3532
spec 1874 369 1875
spec 3533 1 3534
subst 3508 3525 3509 3530 3535
subst 3508 3509 3438 3524 3536
= 3435 61
refl 1686
law 3539
subst 3538 1685 1421 3460 3540
subst 3505 3506 3438 3537 3541
refl 3434
law 3543
subst 3504 1686 3438 3542 3544
subst 3437 3444 3439 3448 3545
subst 3437 3439 3421 3503 3546
+ 129 61
= 2350 3548
= 1 3427
refl 1685
law 3551
subst 3550 1685 302 1047 3552
refl 316
law 3554
subst 3549 302 1685 3553 3555
subst 3433 3434 3421 3547 3556
subst 3432 316 3421 3557 1047
+ 302 1394
= 3429 3559
refl 3426
law 3561
subst 3560 1685 302 1047 3562
subst 3430 315 3421 3558 3563
* 5 1421
+ 3565 129
= 1 3429
+ 129 3565
+ 302 1
+ 1 302
= 3569 3570
spec 15 129 1047
spec 3571 3565 3572
= 3429 3569
= 3428 1
* 1421 5
* 965 17
= 3577 1
* 5 369
* 17 3579
* 114 1441
= 3581 1
* 1768 369
= 1852 1881
all 1873
spec 83 5 1047
spec 3585 17 3586
spec 3584 369 3587
* 66 369
* 406 910
= 3590 3457
spec 1397 5 1398
refl 3589
law 3593
subst 3591 66 1768 3592 3594
= 1 3590
= 407 1803
spec 1874 5 1875
spec 3597 369 3598
subst 3596 3589 3580 3599 3594
subst 3582 3589 3583 3595 3600
subst 3582 3583 3565 3588 3601
* 17 370
* 910 17
* 114 3604
= 3605 262
spec 3458 5 3459
refl 3603
law 3608
subst 3606 370 3579 3607 3609
spec 3533 5 3534
subst 3578 3603 3580 3610 3611
subst 3578 3580 3565 3602 3612
= 3428 1394
refl 3425
law 3615
subst 3614 1685 1421 3460 3616
subst 3575 3576 3565 3613 3617
subst 3574 3425 3565 3618 3562
subst 3430 3568 3566 3573 3619
subst 3567 3426 3566 3620 3562
= 3412 3569
= 3411 1
* 369 1768
* 910 869
= 3625 1
* 5 1685
* 17 3427
= 3628 67
refl 3627
law 3630
subst 3629 1685 1421 3460 3631
* 3579 17
* 1441 1
* 17 911
= 3634 3635
spec 3585 369 3586
spec 3636 17 3637
* 370 17
* 3604 114
= 3640 1396
refl 3639
law 3642
subst 3641 370 3579 3607 3643
= 1 3640
* 3604 1
* 910 67
= 3646 3647
spec 3486 5 3487
spec 3648 17 3649
subst 3645 3639 3624 3650 3643
subst 3626 3639 3633 3644 3651
subst 3626 3633 3627 3638 3652
subst 3626 3627 3565 3632 3653
= 3411 911
refl 3418
law 3656
subst 3655 66 1768 3592 3657
subst 3623 3624 3565 3654 3658
refl 3419
law 3660
subst 3622 3418 3565 3659 3661
subst 3424 3568 3566 3573 3662
subst 3424 3566 3426 3621 3663
subst 3424 3426 3421 3564 3664
mp 3422 3423 3665
intro 3666
mp 3416 3417 3667
intro 3668
mp 3410 1047 3669
intro 3670
gen 3671
mp 319 1047 3672
intro 3673
dne 3674
mp 3401 1047 3675
intro 3676
gen 3677
mp 322 1047 3678
intro 3679
dne 3680
mp 3393 1047 3681
intro 3682
gen 3683
mp 709 1047 3684
intro 3685
dne 3686
intro 3687
intro 3688
gen 3689
gen 3690
gen 3691
gen 3692
mp 716 3385 3693
intro 3694
= 3154 3386
imp 3696 86
all 3697
imp 3698 86
imp 3699 86
all 3700
imp 3701 86
= 3331 3394
imp 3703 86
all 3704
imp 3705 86
imp 3706 86
all 3707
imp 3708 86
+ 910 932
= 3710 3403
imp 3711 86
all 3712
imp 3713 86
imp 3714 86
all 3715
imp 3716 86
+ 931 963
+ 369 966
= 3718 3719
imp 3720 86
all 3721
imp 3722 86
imp 3723 86
all 3724
imp 3725 86
* 931 135
+ 910 3727
= 3728 3403
imp 3729 86
all 3730
imp 3731 86
spec 3724 137 1047
* 910 137
+ 369 3734
* 910 25
+ 129 3736
= 3735 3737
spec 3730 25 1047
= 3728 1
+ 369 3427
+ 3741 919
* 931 129
+ 910 3743
* 931 17
+ 3744 3745
= 3746 1
+ 302 3604
+ 3748 919
+ 369 2834
+ 3750 3745
= 3751 1
+ 2361 3604
+ 369 3745
+ 3754 2834
= 3755 1
+ 3394 3604
+ 302 932
+ 3758 2834
= 3759 1
+ 1441 129
+ 3457 3761
* 931 137
+ 302 3763
= 1 3764
= 3764 1
+ 3457 1441
+ 129 3767
* 5 931
+ 3769 961
+ 302 3770
= 3771 1
+ 129 1441
+ 3457 3773
+ 302 961
+ 3769 3775
+ 3769 1
= 3776 3777
spec 3571 1441 3572
refl 3774
law 3780
subst 3778 3773 3761 3779 3781
+ 302 3777
+ 3769 3569
= 3783 3784
+ 369 8
+ 369 1
+ 5 3787
= 3786 3788
all 3789
spec 34 129 1047
spec 3790 3457 3791
spec 3785 1441 3792
subst 3772 3774 3762 3782 3793
= 3764 3569
= 3763 1
* 910 42
+ 5 114
* 931 3798
= 3799 1
+ 911 3604
+ 932 2834
= 3802 1
+ 3457 3604
+ 3769 2834
= 3805 3777
* 1 931
= 935 3807
spec 63 910 1047
spec 3808 17 3809
refl 3804
law 3811
subst 3806 3604 1441 3810 3812
+ 1 2834
= 3802 3814
spec 3808 1 3809
refl 3801
law 3817
subst 3815 911 3457 3816 3818
subst 3803 3804 3767 3813 3819
* 931 8
+ 932 935
= 3821 3822
* 962 8
+ 963 966
= 3824 3825
all 3826
spec 71 910 1047
spec 3827 1 3828
spec 3823 17 3829
subst 3800 3801 3767 3820 3830
= 3763 935
+ 1 114
= 115 3833
spec 15 17 1047
spec 3834 1 3835
refl 3736
law 3837
subst 3832 25 42 3836 3838
subst 3796 3797 3767 3831 3839
refl 3737
law 3841
subst 3795 3736 3767 3840 3842
subst 3766 3768 3762 3794 3843
subst 3765 3737 3762 3844 3842
+ 3457 129
+ 3846 1441
+ 3769 302
+ 3848 961
= 3849 1
+ 3848 1
= 3851 3784
+ 1484 5
+ 3853 1
+ 1484 8
= 3854 3855
all 3856
spec 23 3457 1047
spec 3857 129 3858
spec 3852 1441 3859
subst 3850 3774 3762 3782 3860
+ 3846 3604
+ 3848 2834
= 3863 3851
refl 3862
law 3865
subst 3864 3604 1441 3810 3866
= 3759 3814
= 3758 1
+ 129 3457
spec 3571 3457 3572
= 3758 3569
refl 3394
law 3873
subst 3872 911 3457 3816 3874
subst 3869 3870 3846 3871 3875
refl 3757
law 3877
subst 3868 3394 3846 3876 3878
subst 3760 3862 3847 3867 3879
subst 3760 3847 3762 3861 3880
subst 3760 3762 3737 3845 3881
= 3755 3814
refl 3753
law 3884
subst 3883 2361 3394 1047 3885
subst 3756 3757 3737 3882 3886
+ 1441 302
+ 3466 3888
= 1 3755
+ 3466 302
+ 3891 1441
+ 1462 369
+ 3893 961
= 3894 1
+ 302 1441
+ 3466 3896
+ 369 961
+ 1462 3898
+ 1462 1
= 3899 3900
+ 1 369
= 3787 3902
spec 15 302 1047
spec 3903 1441 3904
refl 3897
law 3906
subst 3901 3896 3888 3905 3907
+ 3893 1
+ 1462 3787
= 3909 3910
+ 993 5
+ 3912 1
+ 993 8
= 3913 3914
all 3915
spec 23 3466 1047
spec 3916 302 3917
spec 3911 1441 3918
subst 3895 3897 3889 3908 3919
+ 3891 3604
+ 3893 2834
= 3922 3909
refl 3921
law 3924
subst 3923 3604 1441 3810 3925
= 3754 1
+ 302 3466
spec 3903 3466 3904
= 3754 3787
spec 3808 5 3809
refl 2361
law 3932
subst 3930 919 3466 3931 3933
subst 3927 3928 3891 3929 3934
subst 3883 2361 3891 3935 3885
subst 3756 3921 3892 3926 3936
subst 3756 3892 3889 3920 3937
subst 3890 3753 3889 3938 3885
+ 3888 3466
+ 961 369
+ 3941 1462
= 3942 1
+ 1441 3891
+ 961 3900
+ 961 1
+ 1462 3946
= 3945 3947
* 129 962
+ 3949 8
+ 3949 1
+ 5 3951
= 3950 3952
all 3953
spec 34 1441 1047
spec 3954 3466 3955
spec 3948 302 3956
+ 1441 3928
+ 369 1462
+ 961 3959
= 3960 3946
refl 3958
law 3962
subst 3961 3928 3891 3929 3963
+ 3941 1
+ 961 3787
= 3965 3966
+ 3949 5
+ 3968 1
= 3969 3950
all 3970
spec 23 1441 1047
spec 3971 302 3972
spec 3967 3466 3973
subst 3943 3958 3944 3964 3974
subst 3943 3944 3889 3957 3975
+ 3888 919
+ 3941 3745
= 3978 3965
refl 3977
law 3980
subst 3979 919 3466 3931 3981
+ 1 3745
= 3751 3983
= 3750 1
= 3750 3787
refl 3748
law 3987
subst 3986 3604 1441 3810 3988
subst 3985 3896 3888 3905 3989
refl 3749
law 3991
subst 3984 3748 3888 3990 3992
subst 3752 3977 3940 3982 3993
subst 3752 3940 3889 3976 3994
subst 3752 3889 3753 3939 3995
subst 3752 3753 3737 3887 3996
= 3746 3983
refl 3742
law 3999
subst 3998 3741 3748 1047 4000
subst 3747 3749 3737 3997 4001
+ 965 369
+ 3466 4003
= 1 3746
+ 4003 3466
* 129 931
+ 4007 910
+ 4008 1462
= 4009 1
+ 3466 369
+ 965 4011
+ 4007 3900
+ 4007 1
+ 1462 4014
= 4013 4015
* 302 962
+ 4017 8
+ 4017 1
+ 5 4019
= 4018 4020
all 4021
spec 34 965 1047
spec 4022 3466 4023
spec 4016 369 4024
+ 369 3466
+ 965 4026
+ 910 1462
+ 4007 4028
= 4029 4014
+ 910 1
+ 1 910
= 4031 4032
spec 15 369 1047
spec 4033 3466 4034
refl 4027
law 4036
subst 4030 4026 4011 4035 4037
+ 4008 1
+ 4007 4031
= 4039 4040
+ 4017 5
+ 4042 1
= 4043 4018
all 4044
spec 23 965 1047
spec 4045 369 4046
spec 4041 3466 4047
subst 4010 4027 4012 4038 4048
subst 4010 4012 4004 4025 4049
+ 4003 919
+ 4008 3745
= 4052 4039
refl 4051
law 4054
subst 4053 919 3466 3931 4055
= 3744 1
+ 369 965
spec 4033 965 4034
= 3744 4031
spec 3808 114 3809
refl 3741
law 4062
subst 4060 3427 965 4061 4063
subst 4057 4058 4003 4059 4064
subst 3998 3741 4003 4065 4000
subst 3747 4051 4006 4056 4066
subst 3747 4006 4004 4050 4067
subst 4005 3742 4004 4068 4000
+ 3466 965
+ 369 4070
+ 1462 4007
+ 910 4072
= 4073 1
+ 3466 4058
+ 910 4007
+ 1462 4076
= 4077 3900
refl 4075
law 4079
subst 4078 4058 4003 4059 4080
+ 910 3900
+ 1462 4031
= 4082 4083
+ 931 8
+ 931 1
+ 5 4086
= 4085 4087
all 4088
spec 34 369 1047
spec 4089 3466 4090
spec 4084 965 4091
subst 4074 4075 4004 4081 4092
= 3728 4031
= 3727 1
* 910 3798
* 931 301
= 4097 1
+ 919 3427
+ 3745 3743
= 4100 1
+ 3466 3427
+ 1462 3743
= 4103 3900
refl 4102
law 4105
subst 4104 3427 965 4061 4106
+ 1 3743
= 4100 4108
refl 4099
law 4110
subst 4109 919 3466 3931 4111
subst 4101 4102 4070 4107 4112
* 931 25
+ 3745 935
= 4114 4115
spec 3827 5 3828
spec 4116 114 4117
subst 4098 4099 4070 4113 4118
= 3727 935
spec 3446 5 3447
refl 3734
law 4122
subst 4120 137 3798 4121 4123
subst 4095 4096 4070 4119 4124
refl 3735
law 4126
subst 4094 3734 4070 4125 4127
subst 3740 4071 4004 4093 4128
subst 3740 4004 3742 4069 4129
subst 3740 3742 3737 4002 4130
mp 3738 3739 4131
intro 4132
mp 3732 3733 4133
intro 4134
mp 3726 1047 4135
intro 4136
gen 4137
mp 3397 1047 4138
intro 4139
dne 4140
mp 3717 1047 4141
intro 4142
gen 4143
mp 3400 1047 4144
intro 4145
dne 4146
mp 3709 1047 4147
intro 4148
gen 4149
mp 319 1047 4150
intro 4151
dne 4152
mp 3702 1047 4153
intro 4154
gen 4155
mp 322 1047 4156
intro 4157
dne 4158
intro 4159
intro 4160
gen 4161
gen 4162
gen 4163
gen 4164
mp 706 3695 4165
intro 4166
mp 668 1047 1047
intro 4168
intro 4169
mp 670 1047 4170
intro 4171
dne 4172
mp 567 1047 1047
intro 4174
intro 4175
mp 667 4173 4176
intro 4177
dne 4178
mp 567 1047 4179
mp 670 1047 3205
intro 4181
dne 4182
mp 658 1047 4183
imp 662 658
imp 720 4185
= 67 114
imp 4187 86
all 4188
imp 4189 86
all 4186
imp 4191 86
imp 4190 4192
imp 4193 86
imp 4194 86
imp 3222 4195
mp 4194 1047 1047
intro 4197
intro 4198
mp 4196 1047 4199
intro 4200
dne 4201
mp 4191 1047 1047
intro 4203
intro 4204
mp 4193 4202 4205
intro 4206
dne 4207
spec 4186 1 4208
mp 662 4209 1047
mp 658 4210 1047
intro 4211
intro 4212
gen 4213
mp 674 4184 4214
intro 4215
mp 677 4180 4216
intro 4217
intro 4218
gen 4219
gen 4220
gen 4221
mp 684 4167 4222
intro 4223
+ 17 51
+ 4225 1
+ 5 51
= 4226 4227
imp 4228 86
all 4229
imp 4230 86
+ 129 5
+ 4232 1
= 4233 18
imp 4234 86
all 4235
imp 4236 86
= 130 17
imp 4238 86
all 4239
imp 4240 86
imp 4237 4241
all 4242
spec 168 5 1047
spec 4243 1 4244
spec 166 51 4245
= 171 4227
imp 4247 86
all 4248
imp 4249 86
= 4226 170
imp 4251 86
all 4252
imp 4253 86
+ 114 51
+ 4255 1
= 4256 459
imp 4257 86
all 4258
imp 4259 86
= 4256 5
imp 4261 86
all 4262
imp 4263 86
imp 2114 4264
imp 4260 4265
+ 1 51
+ 129 51
+ 4268 1
= 4269 17
imp 4270 86
all 4271
imp 4272 86
= 4269 5
imp 4274 86
all 4275
imp 4276 86
imp 110 4277
imp 4273 4278
all 4279
spec 127 4227 1047
spec 4280 6 4281
spec 4266 4267 4282
= 4227 6
= 4225 1
imp 4285 4264
spec 112 4227 1047
spec 4286 6 4287
+ 51 5
= 1 170
= 170 1
spec 2620 51 2621
= 1 4225
+ 5 0
s 4294
+ 17 0
s 4296
= 4297 195
add0 5
law 4299
refl 4295
law 4301
subst 4298 4294 5 4300 4302
addS 5 0
law 4304
subst 4285 4295 6 4303 4305
refl 4227
law 4307
subst 4293 4227 6 4306 4308
subst 4291 4227 4289 4292 4309
refl 6
law 4311
subst 4290 6 4289 4310 4312
subst 4285 4289 6 4313 4292
mp 4284 4288 4314
mp 4254 4283 4315
= 7 4227
imp 4317 86
all 4318
imp 4319 86
= 460 170
imp 4321 86
all 4322
imp 4323 86
imp 188 2114
imp 4324 4325
= 438 17
imp 4327 86
all 4328
imp 4329 86
= 438 5
imp 4331 86
all 4332
imp 4333 86
imp 110 4334
imp 4330 4335
all 4336
spec 127 6 1047
spec 4337 195 4338
spec 4326 4267 4339
mp 175 4340 1047
= 195 4267
= 6 1
imp 4343 188
spec 112 195 1047
spec 4344 4267 4345
= 1 4227
spec 15 1 1047
spec 14 51 4348
refl 4267
law 4350
subst 4347 4267 423 4349 4351
= 4227 1
+ 1 0
s 4354
= 4295 195
add0 1
law 4357
refl 4355
law 4359
subst 4356 4354 1 4358 4360
addS 1 0
law 4362
subst 4353 4355 195 4361 4363
subst 4347 4267 195 4364 4351
subst 4343 4267 423 4349 4365
subst 4343 423 4267 4352 4366
mp 4342 4346 4367
mp 4320 4341 4368
mp 4250 4316 4369
mp 4231 4246 4370
intro 4371
gen 4372
gen 4373
mp 654 4224 4374
intro 4375
imp 623 86
all 4377
imp 4378 86
imp 2558 86
all 4380
imp 4381 86
spec 4380 1 1047
imp 507 2558
imp 479 2583
all 4385
imp 2666 2599
all 4387
all 4388
spec 627 114 1047
spec 4389 17 4390
spec 4386 5 4391
spec 4384 1 4392
mp 542 4393 1047
mp 623 4383 4394
intro 4395
mp 4382 1047 4396
intro 4397
gen 4398
mp 602 1047 4399
intro 4400
dne 4401
mp 4379 1047 4402
intro 4403
gen 4404
mp 605 2976 4405
intro 4406
dne 4407
mp 649 1047 4408
intro 4409
= 5 5
imp 193 4411
+ 56 17
= 4413 17
imp 4414 86
all 4415
imp 4416 86
imp 4417 86
imp 188 4418
imp 4419 86
imp 427 4420
imp 4421 86
imp 4412 4422
imp 4423 86
spec 647 5 1047
intro 1772
mp 4412 1047 4426
mp 4421 4427 3042
intro 4428
mp 4424 4425 4429
intro 4430
mp 649 1047 4431
intro 4432
mp 194 4410 4433
intro 4434
dne 4435
gen 4436
gen 4437
mp 651 4376 4438
intro 4439
spec 1315 17 1316
= 423 170
imp 4442 86
all 4443
imp 4444 86
imp 188 427
imp 4445 4446
imp 110 427
imp 634 4448
all 4449
spec 127 51 1047
spec 4450 195 4451
spec 4447 17 4452
imp 104 581
spec 177 0 1047
spec 4454 1 4455
mp 104 4456 2970
mp 581 4453 4457
mp 541 1047 2148
intro 4459
dne 4460
mp 537 4458 4461
mp 498 4441 4462
refl 17
law 4464
subst 610 17 0 1047 4465
mp 2127 4463 4466
intro 4467
dne 4468
intro 4469
mp 611 1047 4470
mp 537 1047 4461
spec 614 5 1047
mp 541 1047 2681
intro 4474
dne 4475
mp 539 4473 4476
intro 4477
mp 616 4472 4478
intro 4479
intro 4480
mp 620 4471 4481
intro 4482
intro 4483
gen 4484
gen 4485
gen 4486
gen 4487
mp 628 4440 4488
intro 4489
spec 428 1 1047
mp 427 4491 1047
imp 523 86
all 4493
imp 4494 86
imp 2474 86
all 4496
imp 4497 86
subst 629 5 195 1047 1772
= 7 170
imp 4500 86
all 4501
imp 4502 86
* 170 1
+ 4504 5
= 4505 129
imp 4506 86
all 4507
imp 4508 86
imp 4509 86
imp 4503 4510
imp 4511 86
imp 4512 86
all 4513
spec 599 1 1047
spec 598 17 4515
* 459 5
+ 4517 1
= 4518 302
imp 4519 86
imp 2094 4520
imp 4521 86
imp 4522 86
all 4523
imp 4524 86
imp 4525 86
all 4526
imp 4527 86
= 7 439
imp 4529 86
all 4530
imp 4531 86
+ 444 1
= 4533 369
imp 4534 86
imp 4532 4535
imp 4536 86
imp 4537 86
all 4538
imp 4539 86
imp 4540 86
all 4541
imp 4542 86
spec 4541 1 1047
= 171 459
imp 4545 86
all 4546
imp 4547 86
imp 4548 4507
imp 4549 86
spec 4523 5 1047
mp 4548 1047 1047
mp 4506 4552 1047
intro 4553
mp 4550 4551 4554
intro 4555
mp 4525 4544 4556
intro 4557
mp 4543 1047 4558
intro 4559
gen 4560
mp 4508 1047 4561
intro 4562
dne 4563
intro 4564
mp 4509 1047 1047
intro 4566
intro 4567
mp 4511 1047 4568
intro 4569
dne 4570
mp 4509 4565 4571
intro 4572
mp 4503 1047 1047
intro 4574
intro 4575
mp 4511 1047 4576
intro 4577
dne 4578
mp 4503 4573 4579
intro 4580
mp 4512 4581 1047
mp 4528 1047 4582
intro 4583
gen 4584
mp 4514 4516 4585
intro 4586
dne 4587
subst 4498 195 5 4499 4588
mp 4495 1047 4589
intro 4590
gen 4591
mp 198 4492 4592
intro 4593
dne 4594
intro 4595
gen 4596
gen 4597
mp 609 4490 4598
intro 4599
= 588 170
imp 4601 86
all 4602
imp 4603 86
imp 4604 86
imp 586 4605
imp 4606 86
imp 4607 86
all 4608
imp 4609 86
imp 598 4610
all 4611
= 4505 0
imp 4613 86
all 4614
imp 4615 86
imp 4616 86
imp 4503 4617
imp 4618 86
imp 4619 86
all 4620
imp 4621 86
ind 598
+ 55 0
= 4624 0
imp 4625 86
all 4626
imp 4627 86
imp 4628 86
imp 581 4629
imp 4630 86
spec 4620 0 1047
spec 581 1 1047
mp 581 1047 4633
* 195 0
+ 4635 0
= 4636 0
spec 4626 0 1047
* 6 0
+ 4639 0
= 4640 1
mul0 195
law 4642
add0 4635
law 4644
subst 4641 4635 0 4643 4645
mp 4637 4638 4646
intro 4647
mp 4628 4634 4648
intro 4649
mp 4631 4632 4650
intro 4651
mp 4622 4623 4652
+ 447 5
= 4654 459
imp 4655 86
all 4656
imp 4657 86
imp 4658 86
imp 2094 4659
imp 4660 86
imp 4661 86
all 4662
imp 4663 86
mp 592 1047 1047
intro 4665
intro 4666
mp 594 1047 4667
intro 4668
dne 4669
* 439 1
+ 4671 5
= 4672 437
imp 4673 86
all 4674
imp 4675 86
imp 4676 86
imp 4532 4677
imp 4678 86
imp 4679 86
all 4680
imp 4681 86
= 6 459
imp 4683 86
s 170
+ 4685 1
= 4686 437
imp 4687 86
all 4688
imp 4689 86
+ 447 170
= 4691 459
imp 4692 86
all 4693
imp 4694 86
imp 4695 86
imp 4690 4696
imp 4697 86
spec 4680 6 1047
= 171 437
imp 4700 86
all 4701
imp 4702 86
imp 4291 86
s 459
+ 4705 1
= 4706 5
imp 4707 86
all 4708
imp 4709 86
imp 4704 4710
imp 2114 4711
spec 212 6 1047
spec 4712 459 4713
mp 4703 4714 1047
mp 4684 4715 1047
mp 4690 1047 4716
+ 587 6
= 4718 170
spec 4693 1 1047
+ 444 170
= 4721 1
s 588
+ 444 17
s 4724
= 4725 195
refl 4723
law 4727
subst 4726 588 17 1047 4728
addS 587 5
law 4730
subst 4722 4723 170 4729 4731
mp 4719 4720 4732
intro 4733
mp 4695 4717 4734
intro 4735
mp 4698 4699 4736
intro 4737
mp 4682 1047 4738
intro 4739
= 423 437
imp 4741 86
all 4742
imp 4743 86
+ 447 0
= 4745 459
imp 4746 86
all 4747
imp 4748 86
imp 4749 86
imp 4744 4750
imp 4751 86
spec 4680 0 1047
spec 581 114 1047
mp 4744 1047 4754
* 459 195
+ 4756 0
= 4757 170
spec 4747 195 1047
* 437 6
+ 4760 0
= 4761 1
+ 587 459
+ 444 437
= 4764 1
+ 61 1
+ 61 170
= 4766 4767
= 1 437
subst 4290 6 459 1047 4312
refl 459
law 4771
subst 4769 459 6 4770 4772
+ 55 6
refl 4774
law 4775
subst 4768 6 459 4773 4776
subst 4765 4718 170 4732 4777
mulS 459 1
law 4779
add0 4756
law 4781
subst 4762 4756 4763 4780 4782
subst 4762 4763 170 4778 4783
mp 4758 4759 4784
intro 4785
mp 4749 4755 4786
intro 4787
mp 4752 4753 4788
intro 4789
mp 4682 1047 4790
intro 4791
mp 4684 4740 4792
intro 4793
dne 4794
mp 4682 1047 4795
intro 4796
gen 4797
mp 591 4670 4798
intro 4799
dne 4800
intro 4801
mp 586 1047 1047
intro 4803
intro 4804
mp 594 1047 4805
intro 4806
dne 4807
mp 586 4802 4808
mp 4664 1047 4809
intro 4810
gen 4811
mp 597 1047 4812
intro 4813
dne 4814
intro 4815
gen 4816
mp 4612 4653 4817
gen 4818
mp 600 4600 4819
intro 4820
gen 4457
mp 582 4821 4822
intro 4823
mp 94 1047 1779
spec 89 1 1047
mp 89 1047 4826
intro 1047
intro 4828
gen 4829
mp 570 4827 4830
intro 4831
mp 573 4825 4832
intro 4833
gen 4834
mp 577 4824 4835
intro 4836
= 150 17
= 148 1
= 148 235
= 475 114
imp 4841 86
imp 474 4842
imp 4843 86
imp 4844 86
all 4845
imp 4846 86
imp 785 4847
imp 4848 86
imp 1348 4849
imp 4850 86
= 149 114
imp 4852 86
imp 474 4853
imp 4854 86
imp 4855 86
all 4856
imp 4857 86
imp 785 4858
imp 4859 86
imp 2534 4860
imp 4861 86
imp 1156 404
* 302 114
+ 4864 1
= 4865 129
imp 4866 86
imp 1161 4867
imp 4868 86
imp 4869 86
all 4870
imp 4871 86
imp 885 4872
imp 4873 86
imp 4863 4874
imp 4875 86
= 1367 129
imp 4877 86
imp 1161 4878
imp 4879 86
imp 4880 86
all 4881
imp 4882 86
imp 885 4883
imp 4884 86
imp 1366 4885
imp 4886 86
imp 4887 481
imp 4876 4888
imp 1714 493
+ 1685 1
= 4891 302
imp 4892 86
imp 2791 4893
imp 4894 86
imp 4895 86
all 4896
imp 4897 86
imp 2198 4898
imp 4899 86
imp 4890 4900
imp 4901 86
imp 1714 193
= 2792 302
imp 4904 86
imp 2791 4905
imp 4906 86
imp 4907 86
all 4908
imp 4909 86
imp 2198 4910
imp 4911 86
imp 4903 4912
imp 4913 86
imp 4914 106
imp 4902 4915
all 4916
= 503 369
imp 4918 86
imp 502 4919
imp 4920 86
imp 4921 86
all 4922
imp 4923 86
imp 498 4924
imp 4925 86
imp 494 4926
imp 4927 86
= 516 369
imp 4929 86
imp 502 4930
imp 4931 86
imp 4932 86
all 4933
imp 4934 86
imp 498 4935
imp 4936 86
imp 515 4937
imp 4938 86
imp 4939 106
imp 4928 4940
all 4941
all 4942
spec 532 17 1047
spec 4943 114 4944
spec 4917 5 4945
spec 4889 1 4946
mp 4862 4947 1047
+ 262 0
= 4949 17
imp 4950 86
imp 785 4951
imp 4952 86
= 1163 129
imp 4954 86
imp 1161 4955
imp 4956 86
imp 4957 86
all 4958
imp 4959 86
imp 885 4960
imp 4961 86
imp 1157 4962
imp 4963 86
imp 4844 4964
imp 4880 4902
all 4966
imp 2471 4928
all 4968
all 4969
spec 546 17 1047
spec 4970 114 4971
spec 4967 1 4972
spec 4965 0 4973
= 0 114
imp 4975 86
= 2 129
imp 4977 86
all 4978
imp 4979 86
spec 2134 114 2135
spec 104 114 1047
mp 4980 4981 4982
subst 193 0 114 1047 2140
mp 779 1047 4984
intro 4985
mp 4976 4983 4986
mp 785 1047 4987
+ 233 0
= 4989 1
subst 1723 262 1396 1511 1725
+ 1396 0
add0 1396
law 4993
= 4989 4354
refl 4949
law 4996
subst 4995 262 1396 1511 4997
subst 4990 4992 1396 4994 4998
subst 4990 1396 262 4991 4999
subst 4990 262 17 1047 5000
mp 4950 4988 5001
intro 5002
mp 4953 4974 5003
mp 4851 4948 5004
refl 150
law 5006
subst 4840 5 1 5005 5007
subst 4839 262 17 1047 5008
mp 4838 1047 5009
intro 5010
* 0 17
= 5012 1
= 2699 1
= 2699 61
refl 114
law 5016
subst 2428 114 0 1047 5017
refl 48
law 5019
subst 5015 0 114 5018 5020
subst 5014 262 17 1047 5021
= 1 2699
spec 49 1 1047
subst 5023 48 0 5024 5020
subst 5013 0 48 5025 2700
subst 5013 48 17 5022 5026
= 148 1394
subst 5028 114 0 1047 5007
subst 4839 2699 17 5027 5029
mp 4838 1047 5030
intro 5031
mp 1292 5011 5032
intro 5033
dne 5034
mp 4838 1047 5035
intro 5036
gen 5037
mp 265 1047 5038
intro 5039
dne 5040
intro 5041
intro 5042
gen 5043
gen 5044
gen 5045
mp 563 4837 5046
intro 5047
mp 494 1047 4470
spec 508 1 1047
mp 542 5050 1047
intro 5051
intro 5052
mp 511 5049 5053
intro 5054
intro 5055
gen 5056
gen 5057
gen 5058
gen 5059
mp 547 5048 5060
intro 5061
mp 498 2727 2144
mp 2542 1047 1047
intro 5064
intro 5065
mp 2544 1047 5066
intro 5067
dne 5068
mp 785 5069 4987
= 114 17
imp 5071 189
= 4865 369
imp 5073 86
imp 1161 5074
imp 5075 86
= 129 114
imp 5077 482
imp 5078 86
imp 5076 5079
imp 2768 5080
spec 2803 17 2871
spec 5081 1 5082
mp 2759 5083 1047
mp 2538 5084 1047
mp 5071 1047 1047
intro 5086
intro 5087
mp 5072 5085 5088
intro 5089
dne 5090
intro 5091
mp 2535 1047 1047
intro 5093
intro 5094
mp 2537 1047 5095
intro 5096
dne 5097
mp 2535 5092 5098
intro 5099
mp 474 1047 1047
intro 5101
intro 5102
mp 2537 1047 5103
intro 5104
dne 5105
mp 474 5100 5106
intro 5107
mp 2538 5108 1047
mp 5071 1047 5109
intro 5110
gen 5111
mp 2540 5070 5112
intro 5113
dne 5114
intro 5115
mp 504 5116 2929
intro 5117
mp 502 5118 2937
intro 5119
mp 507 5120 1047
mp 37 1047 5121
intro 5122
gen 5123
mp 509 5063 5124
intro 5125
dne 5126
mp 106 1047 5127
intro 5128
mp 515 1047 1047
intro 5130
intro 5131
mp 526 1047 5132
intro 5133
dne 5134
mp 404 5135 1047
subst 2052 1 0 5136 3037
mp 494 1047 1047
intro 5138
intro 5139
mp 513 1047 5140
intro 5141
dne 5142
mp 404 5143 1047
subst 481 0 1 5137 5144
mp 106 1047 5145
intro 5146
mp 405 5129 5147
intro 5148
dne 5149
intro 5150
intro 5151
gen 5152
gen 5153
gen 5154
gen 5155
mp 533 5062 5156
intro 5157
= 302 195
imp 5159 86
all 5160
spec 428 129 1047
= 423 459
imp 5163 86
all 5164
imp 5165 86
imp 4334 427
imp 4744 5167
spec 4450 170 4451
spec 5168 129 5169
spec 4454 17 4455
mp 2132 5171 2137
mp 5166 5170 5172
intro 2884
intro 5174
mp 469 1047 5175
intro 5176
dne 5177
mp 464 5173 5178
mp 885 5162 5179
= 129 17
imp 480 86
imp 5181 5182
imp 5183 86
= 438 6
imp 5185 86
all 5186
imp 5187 86
* 195 129
+ 5189 114
= 5190 369
imp 5191 86
imp 5188 5192
imp 5193 86
* 195 17
+ 5195 5
= 5196 369
imp 5197 86
imp 175 5198
imp 5199 86
= 115 302
imp 5201 86
all 5202
imp 5203 86
= 3569 114
imp 5205 86
all 5206
imp 5207 86
= 3787 5
imp 5209 86
all 5210
imp 5211 86
= 8 369
imp 5213 86
all 5214
imp 5215 86
= 302 1
imp 5216 5217
imp 5212 5218
spec 216 129 1047
spec 5219 17 5220
* 6 114
+ 5222 17
= 5223 910
+ 55 129
= 5225 910
imp 5226 2077
imp 5224 5227
imp 4324 5228
= 438 459
imp 5230 86
all 5231
imp 5232 86
* 170 5
+ 5234 114
= 5235 931
+ 4504 302
= 5237 931
imp 5238 206
imp 5236 5239
imp 5233 5240
all 5241
+ 439 1
= 5243 437
imp 5244 86
all 5245
imp 5246 86
+ 4517 129
= 5248 962
+ 587 17
= 5250 962
imp 5251 206
imp 5249 5252
imp 5247 5253
all 5254
all 5255
= 445 994
= 448 994
imp 5258 206
imp 5257 5259
imp 443 5260
all 5261
all 5262
all 5263
= 445 1024
= 448 1024
imp 5266 206
imp 5265 5267
imp 443 5268
all 5269
all 5270
all 5271
all 5272
spec 457 369 1047
spec 5273 1 5274
spec 5264 5 5275
spec 5256 114 5276
spec 5242 17 5277
spec 5229 129 5278
mp 175 5279 1047
mp 5197 5280 1047
mp 5191 5281 1047
mp 5208 5221 5282
= 5243 170
imp 5284 86
all 5285
imp 5286 86
* 6 302
+ 5288 129
= 5289 910
+ 55 17
= 5291 910
imp 5292 5216
imp 5290 5293
imp 5287 5294
s 369
+ 5296 1
= 5297 459
imp 5298 86
all 5299
imp 5300 86
+ 5234 302
= 5302 931
+ 4504 114
= 5304 931
imp 5305 206
imp 5303 5306
imp 5301 5307
all 5308
s 910
+ 5310 1
= 5311 437
imp 5312 86
all 5313
imp 5314 86
+ 4517 369
= 5316 962
imp 5317 5252
imp 5315 5318
all 5319
all 5320
spec 5264 114 5275
spec 5321 5 5322
spec 5309 129 5323
spec 5295 17 5324
mp 5188 5325 1047
mp 5191 5326 1047
mp 5197 5327 1047
mp 5204 5283 5328
mp 5181 1047 5329
+ 5189 5
= 5190 5331
= 3445 42
imp 5333 5181
= 3570 13
imp 5335 2797
all 5336
spec 46 114 1047
spec 5337 5 5338
spec 5334 5189 5339
= 5289 1
= 910 1
= 5223 5291
subst 1319 129 17 5329 1334
refl 5196
law 5345
subst 5343 17 129 5344 5346
= 1 5223
subst 5348 5196 369 1047 5346
subst 5342 5196 5331 5347 5349
subst 5341 369 5331 5350 1047
mp 5332 5340 5351
mp 480 5330 5352
intro 5353
intro 5354
mp 5197 1047 1047
intro 5356
intro 5357
mp 5199 1047 5358
intro 5359
dne 5360
mp 5197 5355 5361
intro 5362
mp 175 1047 1047
intro 5364
intro 5365
mp 5199 1047 5366
intro 5367
dne 5368
mp 175 5363 5369
intro 5370
+ 1396 17
= 5372 910
imp 5373 86
imp 2114 5374
imp 5375 86
subst 5376 302 195 1047 1047
mp 5200 5371 5377
intro 5378
mp 5191 1047 1047
intro 5380
intro 5381
mp 5193 1047 5382
intro 5383
dne 5384
mp 5191 5379 5385
intro 5386
mp 5188 1047 1047
intro 5388
intro 5389
mp 5193 1047 5390
intro 5391
dne 5392
mp 5188 5387 5393
intro 5394
= 5243 5
imp 5396 86
all 5397
imp 5398 86
+ 1503 129
= 5400 910
imp 5401 86
imp 5399 5402
imp 5403 86
subst 5404 302 195 1047 1047
mp 5194 5395 5405
mp 5184 1047 5406
intro 5407
gen 5408
mp 5161 5180 5409
intro 5410
dne 5411
intro 5412
intro 5413
gen 5414
gen 5415
gen 5416
gen 5417
gen 5418
gen 5419
mp 492 5158 5420
intro 5421
* 439 17
+ 5423 129
s 5424
+ 5425 1
= 5426 5424
imp 5427 86
all 5428
imp 5429 86
spec 183 445 1047
* 439 5
+ 5432 114
+ 5433 1
= 5434 5424
imp 5435 86
all 5436
imp 5437 86
= 5426 5433
imp 5439 86
all 5440
imp 5441 86
* 5296 114
+ 5443 302
s 5444
+ 5445 1
* 5296 17
+ 5447 129
= 5446 5448
imp 5449 86
all 5450
imp 5451 86
+ 5448 1
= 5453 5
imp 5454 86
all 5455
imp 5456 86
= 5446 5
imp 5458 86
all 5459
imp 5460 86
imp 5457 5461
imp 5452 5462
* 5310 129
+ 5464 369
s 5465
+ 5466 1
= 5467 17
imp 5468 86
all 5469
imp 5470 86
= 5467 5
imp 5472 86
all 5473
imp 5474 86
imp 110 5475
imp 5471 5476
all 5477
s 445
spec 127 5479 1047
spec 5478 448 5480
spec 5463 445 5481
+ 5423 439
+ 5483 1
= 5484 5433
imp 5485 86
all 5486
imp 5487 86
= 5426 5483
imp 5489 86
all 5490
imp 5491 86
+ 5443 5296
= 5446 5493
imp 5494 86
all 5495
imp 5496 86
+ 5493 1
= 5498 5
imp 5499 86
all 5500
imp 5501 86
imp 5502 5461
imp 5497 5503
spec 5478 4764 5480
spec 5504 448 5505
+ 5423 437
+ 5507 1
= 5508 5483
imp 5509 86
all 5510
imp 5511 86
= 5426 5507
imp 5513 86
all 5514
imp 5515 86
+ 5443 439
= 5446 5517
imp 5518 86
all 5519
imp 5520 86
+ 5517 1
= 5522 5
imp 5523 86
all 5524
imp 5525 86
imp 5526 5461
imp 5521 5527
+ 444 459
spec 5478 5529 5480
spec 5528 4764 5530
= 5479 5529
= 5425 1
imp 5533 5461
spec 112 5479 1047
spec 5534 5529 5535
= 1 5507
addS 444 114
law 5538
refl 5529
law 5540
subst 5537 5529 5479 5539 5541
mp 5532 5536 5542
mp 5516 5531 5543
+ 5423 1
= 5545 5423
imp 5546 86
all 5547
imp 5548 86
+ 5443 1
= 5550 5443
imp 5551 86
all 5552
imp 5553 86
+ 5443 5
= 5522 5555
imp 5556 86
all 5557
imp 5558 86
imp 5399 5559
imp 5554 5560
+ 5464 1
= 5562 5464
imp 5563 86
all 5564
imp 5565 86
+ 5464 17
+ 5567 1
+ 5464 5
= 5568 5569
imp 5570 86
all 5571
imp 5572 86
imp 110 5573
imp 5566 5574
all 5575
s 931
* 5577 302
+ 5578 1
= 5579 114
imp 5580 86
all 5581
imp 5582 86
+ 5578 17
+ 5584 1
= 5585 137
imp 5586 86
all 5587
imp 5588 86
imp 110 5589
imp 5583 5590
all 5591
all 5592
spec 146 444 1047
spec 5593 444 5594
spec 5576 459 5595
spec 5561 437 5596
spec 99 444 1047
mp 5549 5597 5598
mp 443 5599 1047
mp 5512 5544 5600
mp 5492 5506 5601
+ 5432 1
= 5603 5433
imp 5604 86
all 5605
imp 5606 86
= 5484 5432
imp 5608 86
all 5609
imp 5610 86
= 5498 5447
imp 5612 86
all 5613
imp 5614 86
+ 5447 1
= 5616 5
imp 5617 86
all 5618
imp 5619 86
imp 5620 5502
imp 5615 5621
+ 5464 5310
+ 5623 1
= 5624 17
imp 5625 86
all 5626
imp 5627 86
= 5624 5
imp 5629 86
all 5630
imp 5631 86
imp 110 5632
imp 5628 5633
all 5634
spec 127 4764 1047
spec 5635 447 5636
spec 5622 448 5637
* 439 170
+ 5639 1
= 5640 5432
imp 5641 86
all 5642
imp 5643 86
= 5484 5639
imp 5645 86
all 5646
imp 5647 86
* 5296 459
= 5498 5649
imp 5650 86
all 5651
imp 5652 86
+ 5649 1
= 5654 5
imp 5655 86
all 5656
imp 5657 86
imp 5658 5502
imp 5653 5659
spec 5635 4760 5636
spec 5660 447 5661
= 4764 4760
= 5483 1
imp 5664 5502
spec 112 4764 1047
spec 5665 4760 5666
= 1 5639
mulS 437 5
law 5669
refl 4760
law 5671
subst 5668 4760 4764 5670 5672
mp 5663 5667 5673
mp 5648 5662 5674
= 5243 439
imp 5676 86
all 5677
imp 5678 86
= 5297 5296
imp 5680 86
all 5681
imp 5682 86
* 5296 5
= 5654 5684
imp 5685 86
all 5686
imp 5687 86
imp 2114 5688
imp 5683 5689
= 5311 5310
imp 5691 86
all 5692
imp 5693 86
* 5310 17
+ 5695 1
* 5310 5
= 5696 5697
imp 5698 86
all 5699
imp 5700 86
imp 110 5701
imp 5694 5702
all 5703
+ 5577 1
= 5705 114
imp 5706 86
all 5707
imp 5708 86
* 5577 17
+ 5710 1
= 5711 150
imp 5712 86
all 5713
imp 5714 86
imp 110 5715
imp 5709 5716
all 5717
all 5718
spec 159 437 1047
spec 5719 437 5720
spec 5704 6 5721
spec 5690 1 5722
spec 99 437 1047
mp 5679 5723 5724
mp 188 5725 1047
mp 5644 5675 5726
mp 5611 5638 5727
= 448 448
spec 5605 17 1047
refl 448
law 5731
mp 5729 5730 5732
intro 5733
mp 5607 5728 5734
mp 5488 5602 5735
mp 5442 5482 5736
= 448 445
= 5433 1
imp 5739 5457
spec 112 448 1047
spec 5740 445 5741
= 1 5424
refl 445
law 5744
subst 5743 445 302 1047 5745
subst 5739 302 445 5746 1047
mp 5738 5742 5747
mp 5438 5737 5748
mp 5430 5431 5749
intro 5750
imp 206 86
spec 435 1 1047
spec 434 5 5753
mp 5752 5754 1047
mp 188 5751 5755
intro 5756
dne 5757
intro 5758
intro 5759
intro 5760
gen 5761
gen 5762
gen 5763
gen 5764
gen 5765
gen 5766
mp 458 5422 5767
intro 5768
imp 2052 86
spec 212 1 1047
spec 211 5 5771
imp 123 86
= 8 114
imp 5774 86
all 5775
imp 5776 86
imp 5773 5777
spec 208 5 1047
spec 5778 1 5779
mp 202 5780 1047
mp 206 5772 5781
imp 481 123
spec 112 5 1047
spec 5783 1 5784
subst 2052 1 5 1047 3037
mp 106 5785 5786
mp 110 1047 5787
intro 5788
mp 5770 5782 5789
intro 5790
gen 5791
gen 5792
mp 436 5769 5793
intro 5794
spec 200 1 1047
mp 194 5796 3040
intro 5797
gen 5798
mp 429 5795 5799
intro 5800
subst 5023 48 5 1047 5020
subst 481 48 0 5024 5802
mp 493 1047 5803
intro 5804
gen 5805
mp 419 1047 5806
intro 5807
dne 5808
intro 5809
gen 5810
mp 422 5801 5811
intro 5812
spec 264 1 1047
= 129 195
imp 5815 86
all 5816
spec 200 114 1047
mp 1292 5818 1047
* 150 195
= 5820 222
* 148 195
* 114 195
= 5822 5823
= 148 114
imp 5824 5825
* 4864 195
= 5827 223
= 4864 5
imp 5828 5829
all 5830
spec 231 150 1047
spec 5831 17 5832
spec 5826 1 5833
* 148 1
= 5835 262
* 148 302
= 5837 1
* 2742 17
= 5839 1
spec 1504 17 1505
subst 5840 148 864 5841 1047
* 5 372
= 1 5839
* 921 17
= 5845 1
* 129 859
= 5847 1
* 1574 129
* 864 1
* 17 235
= 5850 5851
spec 3585 114 3586
spec 5852 129 5853
= 5837 1503
spec 1501 5 1510
refl 1865
law 5857
subst 5855 150 1574 5856 5858
= 1 5837
* 129 67
= 5835 5861
spec 1841 5 1842
spec 5862 129 5863
subst 5860 1865 1856 5864 5858
subst 5848 1865 5849 5859 5865
subst 5848 5849 5843 5854 5866
* 129 1162
= 5868 235
spec 1504 5 1505
refl 1882
law 5871
subst 5869 233 1403 5870 5872
* 921 1
* 129 306
= 5874 5875
spec 1841 129 1842
spec 5876 5 5877
subst 5846 1882 1856 5873 5878
subst 5846 1856 5843 5867 5879
= 5839 1394
spec 1504 114 1505
refl 1801
law 5883
subst 5881 465 372 5882 5884
subst 5840 1853 5843 5880 5885
subst 5844 1801 5843 5886 5884
subst 5838 5849 5843 5854 5859
subst 5838 5843 1801 5887 5888
subst 5838 1801 864 5842 5889
subst 5836 129 195 1047 5890
mp 5821 5834 5891
mp 4838 1047 5892
intro 5893
gen 5894
mp 5817 5819 5895
intro 5896
dne 5897
mp 294 5814 5898
intro 5899
mp 266 1047 5900
intro 5901
gen 5902
mp 410 1047 5903
intro 5904
dne 5905
intro 5906
intro 5907
gen 5908
gen 5909
gen 5910
mp 416 5813 5911
intro 5912
imp 134 86
= 115 129
imp 5915 86
all 5916
= 3569 5
imp 5918 86
all 5919
imp 5920 86
imp 5921 86
= 8 302
imp 5923 86
all 5924
imp 5925 86
imp 5922 5926
spec 208 114 1047
spec 5927 17 5928
mp 5914 5929 1047
= 3091 2441
imp 5931 86
all 5932
imp 5933 86
imp 5934 86
all 5935
imp 5936 86
imp 5937 297
imp 297 5937
imp 5939 86
imp 5938 5940
= 130 302
+ 369 233
+ 910 235
= 5943 5944
imp 5945 86
all 5946
imp 5947 86
imp 5948 86
all 5949
imp 5950 86
imp 5951 274
imp 274 5951
imp 5953 86
imp 5952 5954
imp 5955 86
imp 5942 5956
+ 910 303
= 5958 316
imp 5959 86
all 5960
imp 5961 86
imp 5962 86
all 5963
imp 5964 86
imp 5965 357
imp 357 5965
imp 5967 86
imp 5966 5968
imp 5969 86
imp 5918 5970
all 5971
imp 3393 1629
imp 1629 3393
imp 5974 86
imp 5973 5975
imp 5976 86
imp 107 5977
all 5978
all 5979
spec 366 5 1047
spec 5980 114 5981
spec 5972 129 5982
spec 5957 1 5983
mp 5915 5984 1047
mp 5939 1047 1047
intro 5986
intro 5987
mp 5941 5985 5988
intro 5989
dne 5990
imp 915 274
spec 5992 1 1047
+ 921 919
+ 918 911
= 5994 5995
imp 5996 86
all 5997
imp 5998 86
imp 5999 86
all 6000
imp 6001 86
imp 6002 385
imp 385 6002
imp 6004 86
imp 6003 6005
+ 869 67
= 6007 864
+ 372 1
= 6009 368
+ 934 932
+ 930 935
= 6011 6012
imp 6013 86
all 6014
imp 6015 86
imp 6016 86
all 6017
imp 6018 86
= 911 5
imp 6020 86
all 6021
imp 6022 86
imp 6019 6023
imp 6023 6019
imp 6025 86
imp 6024 6026
imp 6027 86
imp 6010 6028
+ 921 1
= 6030 5
* 369 910
+ 6032 963
+ 114 966
= 6033 6034
imp 6035 86
all 6036
imp 6037 86
imp 6038 86
all 6039
imp 6040 86
= 935 5
imp 6042 86
all 6043
imp 6044 86
imp 6041 6045
imp 6045 6041
imp 6047 86
imp 6046 6048
imp 6049 86
imp 6031 6050
all 6051
+ 129 995
+ 114 997
= 6053 6054
imp 6055 86
all 6056
imp 6057 86
imp 6058 86
all 6059
imp 6060 86
= 966 5
imp 6062 86
all 6063
imp 6064 86
imp 6061 6065
imp 6065 6061
imp 6067 86
imp 6066 6068
imp 6069 86
imp 107 6070
all 6071
all 6072
spec 366 302 1047
spec 6073 869 6074
spec 6052 864 6075
spec 6029 67 6076
+ 372 150
= 6078 1
* 17 115
* 114 4232
= 6081 262
refl 6080
law 6083
subst 6082 115 129 1047 6084
+ 1394 869
= 1 6081
= 6081 1
* 17 3833
+ 5 129
* 114 6090
= 6091 1
+ 67 869
+ 150 372
+ 1 372
= 6094 6095
refl 6093
law 6097
subst 6096 67 1394 1399 6098
* 114 8
+ 150 262
= 6100 6101
* 129 8
+ 233 235
= 6103 6104
all 6105
spec 71 17 1047
spec 6106 1 6107
spec 6102 114 6108
subst 6092 6093 6086 6099 6109
spec 3446 1 3447
subst 6082 115 3833 6111 6084
subst 6088 6089 6086 6110 6112
subst 6087 6080 6086 6113 6084
+ 869 1394
= 6009 6095
spec 15 869 1047
spec 6116 1394 6117
= 6078 6009
refl 6007
law 6120
subst 6119 67 1394 1399 6121
subst 6079 6115 6086 6118 6122
subst 6079 6086 6080 6114 6123
subst 6079 6080 864 6085 6124
mp 6008 6077 6125
mp 6003 1047 1047
intro 6127
intro 6128
mp 6006 6126 6129
intro 6130
dne 6131
= 933 3308
imp 6133 86
all 6134
imp 6135 86
imp 6136 86
all 6137
imp 6138 86
= 3349 6012
imp 6140 86
all 6141
imp 6142 86
imp 6143 86
all 6144
imp 6145 86
imp 6139 6146
+ 114 963
+ 17 966
= 6148 6149
imp 6150 86
all 6151
imp 6152 86
imp 6153 86
all 6154
imp 6155 86
+ 17 963
= 6157 6034
imp 6158 86
all 6159
imp 6160 86
imp 6161 86
all 6162
imp 6163 86
imp 6156 6164
all 6165
spec 255 302 1047
spec 6166 864 6167
spec 6147 869 6168
mp 929 6169 1047
mp 6002 6132 6170
mp 385 5993 6171
mp 297 5991 6172
mp 5937 1047 6173
intro 6174
gen 6175
mp 5917 5930 6176
intro 6177
dne 6178
mp 3292 3293 6179
mp 396 1047 6180
intro 6181
imp 3254 297
imp 297 3254
imp 6184 86
imp 6183 6185
= 3569 129
+ 369 235
= 3264 6188
imp 6189 86
all 6190
imp 6191 86
imp 6192 86
all 6193
imp 6194 86
imp 6195 274
imp 274 6195
imp 6197 86
imp 6196 6198
imp 6199 86
imp 6187 6200
+ 931 303
= 6202 316
imp 6203 86
all 6204
imp 6205 86
imp 6206 86
all 6207
imp 6208 86
imp 6209 357
imp 357 6209
imp 6211 86
imp 6210 6212
imp 6213 86
imp 5209 6214
all 6215
spec 5980 129 5981
spec 6216 114 6217
spec 6201 1 6218
mp 131 6219 1047
mp 6184 1047 1047
intro 6221
intro 6222
mp 6186 6220 6223
intro 6224
dne 6225
imp 929 385
imp 385 929
imp 6228 86
imp 6227 6229
+ 864 67
= 6231 869
+ 368 1
= 6233 372
imp 943 6023
imp 6023 943
imp 6236 86
imp 6235 6237
imp 6238 86
imp 6234 6239
+ 918 1
= 6241 5
* 369 931
+ 6243 963
= 6244 6034
imp 6245 86
all 6246
imp 6247 86
imp 6248 86
all 6249
imp 6250 86
imp 6251 6045
imp 6045 6251
imp 6253 86
imp 6252 6254
imp 6255 86
imp 6242 6256
all 6257
spec 6073 864 6074
spec 6258 869 6259
spec 6240 67 6260
+ 368 150
= 6262 1
* 17 130
+ 302 5
* 114 6265
= 6266 262
refl 6264
law 6268
subst 6267 130 114 1047 6269
+ 1394 864
= 1 6266
= 6266 1
* 17 3445
+ 5 302
* 114 6275
= 6276 1
+ 67 864
+ 150 368
+ 1 368
= 6279 6280
refl 6278
law 6282
subst 6281 67 1394 1399 6283
spec 6102 129 6108
subst 6277 6278 6271 6284 6285
spec 3571 1 3572
subst 6267 130 3445 6287 6269
subst 6273 6274 6271 6286 6288
subst 6272 6264 6271 6289 6269
+ 864 1394
= 6233 6280
spec 15 864 1047
spec 6292 1394 6293
= 6262 6233
refl 6231
law 6296
subst 6295 67 1394 1399 6297
subst 6263 6291 6271 6294 6298
subst 6263 6271 6264 6290 6299
subst 6263 6264 869 6270 6300
mp 6232 6261 6301
mp 6227 1047 1047
intro 6303
intro 6304
mp 6230 6302 6305
intro 6306
dne 6307
mp 929 6308 1047
mp 385 5993 6309
mp 297 6226 6310
mp 3254 1047 6311
intro 6312
gen 6313
mp 133 1047 6314
intro 6315
dne 6316
mp 396 1047 6317
intro 6318
mp 5914 6182 6319
intro 6320
dne 6321
intro 6322
intro 6323
gen 6324
gen 6325
gen 6326
gen 6327
gen 6328
mp 403 5913 6329
intro 6330
+ 135 306
= 315 6332
imp 6333 86
all 6334
imp 6335 86
imp 6336 86
all 6337
imp 6338 86
imp 6339 357
imp 357 6339
imp 6341 86
imp 6340 6342
+ 302 17
+ 6344 373
= 3154 6345
imp 6346 86
all 6347
imp 6348 86
imp 6349 86
all 6350
imp 6351 86
imp 6352 1629
imp 1629 6352
imp 6354 86
imp 6353 6355
imp 6356 86
+ 337 911
= 3169 6358
imp 6359 86
all 6360
imp 6361 86
imp 6362 86
all 6363
imp 6364 86
imp 6365 1393
imp 1393 6365
imp 6367 86
imp 6366 6368
imp 6369 86
all 6370
spec 352 114 1047
spec 6371 17 6372
spec 6357 1 6373
mp 6340 1047 1047
intro 6375
intro 6376
mp 6343 6374 6377
intro 6378
dne 6379
= 1 137
refl 25
law 6382
subst 6381 25 5 1047 6383
subst 3162 5 25 6384 1047
mp 6339 6380 6385
intro 6386
mp 358 1047 6387
mp 6341 1047 1047
intro 6389
intro 6390
mp 6343 6374 6391
intro 6392
dne 6393
mp 357 6394 1047
subst 3162 25 5 1047 6395
intro 6396
mp 359 6388 6397
intro 6398
intro 6399
gen 6400
gen 6401
gen 6402
gen 6403
mp 367 6331 6404
intro 6405
+ 0 235
= 244 6407
imp 6408 86
all 6409
imp 6410 86
imp 6411 86
all 6412
imp 6413 86
+ 17 303
+ 0 306
= 6415 6416
imp 6417 86
all 6418
imp 6419 86
imp 6420 86
all 6421
imp 6422 86
imp 6423 357
spec 299 17 1047
spec 6424 1 6425
+ 337 233
+ 2505 235
= 6427 6428
imp 6429 86
all 6430
imp 6431 86
imp 6432 86
all 6433
imp 6434 86
+ 305 303
+ 4296 306
= 6436 6437
imp 6438 86
all 6439
imp 6440 86
imp 6441 86
all 6442
imp 6443 86
= 685 6416
imp 6445 86
all 6446
imp 6447 86
imp 6448 86
all 6449
imp 6450 86
imp 6444 6451
+ 301 370
+ 305 373
= 6453 6454
imp 6455 86
all 6456
imp 6457 86
imp 6458 86
all 6459
imp 6460 86
imp 6461 3393
all 6462
+ 301 919
+ 305 911
= 6464 6465
imp 6466 86
all 6467
imp 6468 86
imp 6469 86
all 6470
imp 6471 86
+ 129 919
= 6473 2362
imp 6474 86
all 6475
imp 6476 86
imp 6477 86
all 6478
imp 6479 86
imp 6472 6480
all 6481
all 6482
spec 327 17 1047
spec 6483 1 6484
spec 6463 0 6485
spec 6452 5 6486
+ 129 114
+ 6488 303
= 6489 686
imp 6490 86
all 6491
imp 6492 86
imp 6493 86
all 6494
imp 6495 86
= 1 4296
refl 4294
law 6498
subst 6497 4294 5 4300 6499
= 6415 2342
imp 6501 86
all 6502
imp 6503 86
imp 6504 86
all 6505
imp 6506 86
refl 8
law 6508
imp 700 6507
+ 114 370
= 6511 3155
imp 6512 86
all 6513
imp 6514 86
imp 6515 86
all 6516
imp 6517 86
= 2419 3386
imp 6519 86
all 6520
imp 6521 86
imp 6522 86
all 6523
imp 6524 86
imp 6518 6525
all 6526
spec 255 17 1047
spec 6527 5 6528
spec 6510 8 6529
mp 345 6530 1047
subst 6507 8 8 6509 6531
subst 6496 5 4294 6500 6532
mp 6435 6487 6533
mp 6414 6426 6534
intro 6535
mp 346 1047 6536
= 6427 245
imp 6538 86
all 6539
imp 6540 86
imp 6541 86
all 6542
imp 6543 86
+ 6488 306
= 6415 6545
imp 6546 86
all 6547
imp 6548 86
imp 6549 86
all 6550
imp 6551 86
imp 6496 6552
spec 6527 8 6528
spec 6553 5 6554
+ 129 0
+ 6556 306
= 6415 6557
imp 6558 86
all 6559
imp 6560 86
imp 6561 86
all 6562
imp 6563 86
imp 6451 6444
imp 3393 6461
all 6566
imp 6480 6472
all 6568
all 6569
spec 332 17 1047
spec 6570 1 6571
spec 6567 0 6572
spec 6565 5 6573
imp 357 6423
spec 335 17 1047
spec 6575 1 6576
mp 274 6577 1047
mp 6414 6574 6578
subst 6564 8 8 6509 6579
subst 6496 4294 5 4300 6580
mp 6544 6555 6581
intro 6582
mp 347 6537 6583
intro 6584
gen 6585
gen 6586
gen 6587
mp 353 6406 6588
intro 6589
= 234 6407
imp 6591 86
all 6592
imp 6593 86
imp 6594 86
all 6595
imp 6596 86
+ 17 2501
= 6598 286
imp 6599 86
all 6600
imp 6601 86
spec 6595 0 1047
+ 5 2494
= 6604 3057
spec 6600 1 1047
= 6598 1
= 150 1
+ 0 150
= 1 6609
= 6609 1
+ 0 1394
spec 3 1394 1047
= 6609 2
refl 3057
law 6615
subst 6614 67 1394 1399 6616
subst 6611 6612 1394 6613 6617
subst 6610 3057 1394 6618 6616
subst 6608 1394 3057 6619 1399
subst 1395 67 5 1047 1401
subst 481 67 3057 6620 6621
= 6598 25
refl 6604
law 6624
subst 6623 2494 0 2510 6625
subst 6607 4294 5 4300 6626
subst 6607 5 3057 6622 6627
mp 6605 6606 6628
intro 6629
mp 6602 6603 6630
intro 6631
mp 6597 1047 6632
intro 6633
gen 6634
mp 296 1047 6635
intro 6636
dne 6637
intro 6638
gen 6639
gen 6640
mp 336 6590 6641
intro 6642
+ 114 302
+ 6644 370
+ 114 129
+ 6646 373
= 6645 6647
imp 6648 86
all 6649
imp 6650 86
imp 6651 86
all 6652
imp 6653 86
+ 129 369
+ 6655 919
+ 129 302
+ 6657 911
= 6656 6658
imp 6659 86
all 6660
imp 6661 86
imp 6662 86
all 6663
imp 6664 86
+ 6644 1685
= 6666 6647
imp 6667 86
all 6668
imp 6669 86
spec 6663 5 1047
spec 6668 1 1047
= 6666 1
+ 17 315
+ 114 3431
= 6675 1
+ 17 316
+ 114 2350
= 6678 1
+ 1503 305
+ 6646 370
= 1 6681
= 6681 1
+ 305 1503
+ 6646 3579
= 6685 1
+ 1503 114
+ 17 6687
+ 3579 1
+ 114 6689
+ 3579 115
= 6690 6691
+ 129 8
+ 5 130
= 6693 6694
all 6695
spec 34 17 1047
spec 6696 1503 6697
spec 6692 114 6698
+ 114 1503
+ 17 6700
+ 129 3579
+ 114 6702
= 6703 115
spec 3446 1503 3447
refl 6701
law 6706
subst 6704 6700 6687 6705 6707
+ 6646 1
+ 114 130
= 6709 6710
= 4233 6693
all 6712
spec 23 17 1047
spec 6713 114 6714
spec 6711 1503 6715
subst 6686 6701 6688 6708 6716
subst 6686 6688 6680 6699 6717
= 6681 6709
= 373 3464
spec 63 302 1047
spec 6720 1 6721
refl 307
law 6723
subst 6719 306 1503 6722 6724
subst 6683 6684 6680 6718 6725
subst 6682 307 6680 6726 6724
= 6678 115
= 2350 130
subst 6729 306 1503 6722 3555
subst 3433 6700 6687 6705 6730
refl 6677
law 6732
subst 6728 316 6687 6731 6733
subst 6679 6688 6680 6699 6734
subst 6679 6680 307 6727 6735
= 6675 115
refl 6674
law 6738
subst 6737 315 316 1047 6739
subst 6676 6677 307 6736 6740
+ 1408 301
= 1 6675
+ 1408 129
+ 17 6744
+ 1421 1
+ 114 6746
+ 1421 115
= 6747 6748
spec 6696 1408 6697
spec 6749 129 6750
+ 129 1408
spec 3571 1408 3572
= 3431 3569
spec 6720 5 6721
refl 315
law 6756
subst 6754 303 1408 6755 6757
subst 3432 6752 6744 6753 6758
subst 6737 315 6744 6759 6739
subst 6676 6745 6742 6751 6760
subst 6743 6674 6742 6761 6739
+ 301 1408
+ 6644 1421
= 6764 1
+ 17 6752
+ 302 1421
+ 114 6767
= 6768 115
refl 6766
law 6770
subst 6769 6752 6744 6753 6771
+ 6644 1
+ 114 3569
= 6773 6774
spec 6713 129 6714
spec 6775 1408 6776
subst 6765 6766 6745 6772 6777
subst 6765 6745 6742 6751 6778
= 6666 6773
refl 304
law 6781
subst 6780 303 1408 6755 6782
subst 6673 6763 6742 6779 6783
subst 6673 6742 6674 6762 6784
subst 6673 6674 307 6741 6785
mp 308 6672 6786
intro 6787
mp 6670 6671 6788
intro 6789
mp 6665 1047 6790
intro 6791
gen 6792
mp 319 1047 6793
intro 6794
dne 6795
mp 6654 1047 6796
intro 6797
gen 6798
mp 322 1047 6799
intro 6800
dne 6801
intro 6802
gen 6803
gen 6804
gen 6805
gen 6806
mp 333 6643 6807
intro 6808
+ 302 911
= 3331 6810
imp 6811 86
all 6812
imp 6813 86
imp 6814 86
all 6815
imp 6816 86
= 3431 3323
imp 6818 86
all 6819
imp 6820 86
spec 6815 5 1047
spec 6819 1 1047
= 6674 6677
+ 1 3431
+ 1 2350
= 6825 6826
= 3431 2350
imp 6827 6828
+ 1 3741
= 6830 13
= 3741 5
imp 6831 6832
all 6833
spec 46 315 1047
spec 6834 316 6835
spec 6829 17 6836
= 1 6678
subst 6838 6677 6680 6735 6733
subst 6683 6680 6677 6839 6726
subst 6673 307 6677 6840 1047
= 1 6666
subst 6842 304 6742 6784 6782
subst 6676 6742 304 6843 6761
subst 6676 304 6677 6841 6844
mp 6824 6837 6845
mp 317 6823 6846
intro 6847
mp 6821 6822 6848
intro 6849
mp 6817 1047 6850
intro 6851
gen 6852
mp 310 1047 6853
intro 6854
dne 6855
mp 3330 1047 6856
intro 6857
gen 6858
mp 313 1047 6859
intro 6860
dne 6861
intro 6862
gen 6863
gen 6864
gen 6865
gen 6866
mp 328 6809 6867
intro 6868
+ 114 148
= 235 6870
imp 6871 86
all 6872
imp 6873 86
= 235 148
imp 6875 86
all 6876
imp 6877 86
= 306 4232
imp 6879 86
all 6880
imp 6881 86
= 306 129
imp 6883 86
all 6884
imp 6885 86
imp 6882 6886
imp 1629 6887
= 373 18
imp 6889 86
all 6890
imp 6891 86
= 373 17
imp 6893 86
all 6894
imp 6895 86
imp 6892 6896
imp 1393 6897
all 6898
spec 283 114 1047
spec 6899 17 6900
spec 6888 150 6901
= 150 150
spec 6876 5 1047
mp 6903 6904 5007
intro 6905
mp 6878 6902 6906
= 262 285
spec 6872 1 1047
= 233 1
= 1 6870
refl 285
law 6912
subst 6911 285 286 1047 6913
+ 0 233
= 1 6915
= 6915 1
+ 0 1396
spec 3 1396 1047
= 6915 2
refl 286
law 6921
subst 6920 262 1396 1511 6922
subst 6917 6918 1396 6919 6923
subst 6916 286 1396 6924 6922
subst 6910 1396 286 6925 1511
subst 6910 286 285 6914 6926
mp 6908 6909 6927
intro 6928
mp 6874 6907 6929
mp 710 1047 6930
intro 6931
gen 6932
mp 289 1047 6933
intro 6934
dne 6935
mp 266 1047 6936
intro 6937
gen 6938
mp 292 1047 6939
intro 6940
dne 6941
intro 6942
gen 6943
gen 6944
mp 300 6869 6945
intro 6946
+ 5 17
= 262 6948
imp 6949 86
all 6950
imp 6951 86
= 235 18
imp 6953 86
all 6954
imp 6955 86
imp 6956 357
imp 1918 6957
= 306 18
imp 6959 86
all 6960
imp 6961 86
imp 6962 1629
imp 1365 6963
all 6964
spec 278 17 1047
spec 6965 1 6966
spec 6958 5 6967
mp 274 6968 1047
spec 2620 1 2621
subst 357 8 13 6970 1047
mp 6952 6969 6971
intro 6972
intro 6973
gen 6974
gen 6975
gen 6976
mp 284 6947 6977
intro 6978
= 235 337
imp 6980 86
all 6981
+ 6488 1
= 6983 129
imp 6984 86
all 6985
imp 6986 86
spec 94 129 1047
subst 1393 0 17 4466 6988
intro 6989
= 115 0
imp 6991 86
all 6992
imp 6993 86
spec 260 17 1047
+ 0 129
= 6709 6996
imp 6997 86
all 6998
imp 6999 86
+ 0 5
= 4233 7001
imp 7002 86
all 7003
imp 7004 86
= 130 0
imp 7006 86
all 7007
imp 7008 86
imp 7005 7009
+ 6265 1
= 7011 18
imp 7012 86
all 7013
imp 7014 86
= 3569 17
imp 7016 86
all 7017
imp 7018 86
imp 7015 7019
all 7020
spec 168 17 1047
spec 7021 0 7022
spec 7010 114 7023
= 6983 6996
imp 7025 86
all 7026
imp 7027 86
= 6709 6488
imp 7029 86
all 7030
imp 7031 86
+ 6657 1
+ 302 129
= 7033 7034
imp 7035 86
all 7036
imp 7037 86
+ 7034 1
= 7039 5
imp 7040 86
all 7041
imp 7042 86
= 7033 5
imp 7044 86
all 7045
imp 7046 86
imp 7043 7047
imp 7038 7048
+ 0 114
+ 302 369
+ 7051 1
= 7052 17
imp 7053 86
all 7054
imp 7055 86
= 7052 5
imp 7057 86
all 7058
imp 7059 86
imp 110 7060
imp 7056 7061
all 7062
spec 127 305 1047
spec 7063 337 7064
spec 7049 7050 7065
= 305 337
= 6646 1
imp 7068 7047
spec 112 305 1047
spec 7069 337 7070
= 1 6488
spec 3446 17 3447
refl 337
law 7074
subst 7072 337 305 7073 7075
mp 7067 7071 7076
mp 7032 7066 7077
= 130 6996
imp 7079 86
all 7080
imp 7081 86
= 7039 302
imp 7083 86
all 7084
imp 7085 86
imp 5921 7043
imp 7086 7087
+ 369 302
+ 7089 1
= 7090 17
imp 7091 86
all 7092
imp 7093 86
= 7090 5
imp 7095 86
all 7096
imp 7097 86
imp 110 7098
imp 7094 7099
all 7100
spec 127 337 1047
spec 7101 114 7102
spec 7088 7050 7103
mp 6987 7104 1047
= 114 7050
= 129 1
imp 7107 5921
spec 112 114 1047
spec 7108 7050 7109
= 1 6996
spec 3 114 1047
refl 7050
law 7113
subst 7111 7050 114 7112 7114
mp 7106 7110 7115
mp 7082 7105 7116
mp 7028 7078 7117
mp 7000 7024 7118
mp 6994 6995 7119
mp 404 6990 7120
intro 7121
all 4878
imp 7123 86
= 6983 303
imp 7125 86
all 7126
imp 7127 86
= 7039 1685
imp 7129 86
all 7130
imp 7131 86
= 4891 5
imp 7133 86
all 7134
imp 7135 86
imp 7136 7043
imp 7132 7137
spec 7101 235 7102
spec 7138 114 7139
= 337 235
= 6488 1
imp 7142 7043
spec 112 337 1047
spec 7143 235 7144
= 1 303
refl 235
law 7147
subst 7146 235 337 1047 7148
mp 7141 7145 7149
mp 7128 7140 7150
all 4955
imp 7152 86
= 1367 1162
imp 7154 86
all 7155
imp 7156 86
* 369 114
= 4891 7158
imp 7159 86
all 7160
imp 7161 86
+ 7158 1
= 7163 5
imp 7164 86
all 7165
imp 7166 86
imp 7167 7136
imp 7162 7168
+ 3427 1
= 7170 17
imp 7171 86
all 7172
imp 7173 86
= 7170 5
imp 7175 86
all 7176
imp 7177 86
imp 110 7178
imp 7174 7179
all 7180
spec 127 235 1047
spec 7181 233 7182
spec 7169 114 7183
= 3569 302
imp 7185 86
all 7186
imp 7187 86
= 3787 369
imp 7189 86
all 7190
imp 7191 86
= 4891 370
imp 7193 86
all 7194
imp 7195 86
imp 110 7196
imp 7192 7197
= 4031 910
imp 7199 86
all 7200
imp 7201 86
+ 3604 1
= 7203 919
imp 7204 86
all 7205
imp 7206 86
imp 110 7207
imp 7202 7208
all 7209
= 4086 114
imp 7211 86
all 7212
imp 7213 86
+ 3745 1
= 7215 150
imp 7216 86
all 7217
imp 7218 86
imp 110 7219
imp 7214 7220
all 7221
all 7222
spec 159 129 1047
spec 7223 129 7224
spec 7210 1 7225
spec 7198 5 7226
spec 99 129 1047
mp 7188 7227 7228
mp 206 7229 5781
mp 7157 7184 7230
= 233 114
= 1162 1
imp 7233 7167
spec 112 233 1047
spec 7234 114 7235
mp 7232 7236 1047
mp 7153 7231 7237
mp 7124 7151 7238
mp 6987 7122 7239
mp 1922 1047 7240
intro 7241
= 373 129
imp 7243 86
all 7244
imp 7245 86
spec 7244 1 1047
= 2342 6488
+ 1 370
= 7249 3445
= 370 129
imp 7250 7251
+ 1 3604
= 7253 13
= 3604 5
imp 7254 7255
all 7256
spec 46 306 1047
spec 7257 114 7258
spec 7252 129 7259
= 3154 1
+ 1162 306
+ 7158 370
= 7263 1
* 302 25
* 369 137
= 7266 1
= 7266 373
refl 7265
law 7269
subst 7268 25 5 1047 7270
subst 7267 303 6488 1047 7271
= 1 7266
* 369 115
+ 7158 373
= 7274 7275
* 910 8
+ 919 911
= 7277 7278
all 7279
spec 71 302 1047
spec 7280 17 7281
spec 7276 1 7282
subst 7273 7265 7262 7283 7270
subst 7264 7265 6488 7272 7284
= 3154 7249
= 1 7158
refl 1162
law 7288
subst 7287 1162 129 1047 7289
refl 2342
law 7291
subst 7286 129 1162 7290 7292
subst 7261 7262 6488 7285 7293
mp 7248 7260 7294
mp 1919 7247 7295
intro 7296
mp 7246 1047 7297
intro 7298
gen 7299
mp 109 1047 7300
intro 7301
dne 7302
mp 1922 1047 7303
intro 7304
mp 202 7242 7305
intro 7306
dne 7307
mp 1922 1047 7308
intro 7309
gen 7310
mp 6982 1047 7311
intro 7312
dne 7313
mp 1918 1047 7314
intro 7315
gen 7316
mp 265 1047 7317
intro 7318
dne 7319
intro 7320
intro 7321
gen 7322
gen 7323
gen 7324
mp 279 6979 7325
intro 7326
spec 216 1 1047
spec 215 0 7328
mp 259 7329 1047
mp 104 7330 2970
intro 7331
gen 7332
mp 261 7327 7333
intro 7334
spec 2356 1 1047
= 236 234
spec 2344 5 1047
+ 129 1162
= 1 7339
refl 234
law 7341
subst 7340 234 236 1047 7342
mp 7337 7338 7343
intro 7344
mp 2346 7336 7345
intro 7346
mp 2358 1047 7347
intro 7348
gen 7349
mp 239 1047 7350
intro 7351
dne 7352
mp 2349 1047 7353
intro 7354
gen 7355
mp 242 1047 7356
intro 7357
dne 7358
intro 7359
gen 7360
gen 7361
gen 7362
mp 256 7335 7363
intro 7364
imp 119 86
= 223 222
imp 5917 86
= 222 5823
imp 7369 2168
imp 7368 7370
= 5823 223
imp 7372 480
imp 4241 7373
all 7374
spec 228 5 1047
spec 7375 17 7376
spec 7371 1 7377
imp 2104 86
imp 7379 2077
spec 208 17 1047
spec 7380 5 7381
mp 7366 7382 1047
mp 819 7378 7383
* 114 6
= 1 7385
refl 222
law 7387
subst 7386 222 223 1047 7388
mp 7367 7384 7389
subst 629 5 17 7390 1772
mp 37 1047 7391
intro 7392
= 5823 222
imp 7394 5071
imp 134 7395
* 129 195
= 7397 223
imp 7398 2773
imp 7019 7399
all 7400
spec 228 17 1047
spec 7401 5 7402
spec 7396 1 7403
mp 119 7404 1047
mp 224 7405 1047
mp 37 1047 7406
intro 7407
mp 7366 7393 7408
intro 7409
dne 7410
intro 7411
gen 7412
gen 7413
gen 7414
mp 232 7365 7415
intro 7416
* 1 6
= 7418 0
= 129 130
= 1 6556
refl 2505
law 7422
subst 7421 2505 114 2507 7423
subst 7420 0 1 3038 7424
subst 7107 115 17 1047 7425
intro 7426
= 4766 0
+ 1768 1
= 7429 0
imp 7430 193
spec 220 61 1047
spec 7431 1 7432
+ 1768 5
= 7434 1
* 5 170
= 1 7436
mulS 1 5
law 7438
refl 7418
law 7440
subst 7437 7418 4766 7439 7441
subst 7435 7418 0 1047 7442
mp 7428 7433 7443
mp 193 7427 7444
intro 7445
+ 7385 7418
+ 7385 0
= 7447 7448
+ 1 7436
= 7450 4354
= 7436 0
imp 7451 7452
* 17 459
+ 1 7454
= 7455 13
= 7454 5
imp 7456 7457
all 7458
spec 46 7418 1047
spec 7459 0 7460
spec 7453 7385 7461
* 129 170
+ 7463 7436
= 7464 1
* 115 6
* 4232 170
= 7467 1
* 17 6
* 114 170
= 7470 1
+ 7463 0
= 1 7472
add0 7385
law 7474
refl 7448
law 7476
subst 7473 7448 7385 7475 7477
= 1 7463
refl 7385
law 7480
subst 7479 7385 7469 1047 7481
subst 7471 7385 7448 7478 7482
* 1 170
= 7467 7484
refl 7466
law 7486
subst 7485 115 17 1047 7487
subst 7468 7469 7448 7483 7488
+ 1574 114
+ 61 7490
+ 1 7491
= 1 7467
* 3833 4289
+ 51 17
* 6090 7495
= 7496 1
+ 1 61
+ 7498 7490
+ 5 1768
+ 7500 1
+ 5 7429
= 7501 7502
spec 23 1 1047
spec 22 61 7504
spec 7503 7490 7505
* 1 4289
* 114 4289
+ 7507 7508
* 5 7495
* 129 7495
+ 7510 7511
= 7512 1
+ 7498 7508
+ 7500 7511
= 7515 7501
= 7511 1
+ 114 1574
spec 3446 1574 3447
* 114 51
+ 7520 150
* 129 51
+ 7522 148
= 7523 1
+ 114 150
+ 129 148
= 7526 130
refl 7525
law 7528
subst 7527 150 1574 5856 7529
+ 1 148
= 7523 7531
spec 53 114 1047
refl 7521
law 7534
subst 7532 7520 114 7533 7535
subst 7524 7525 7518 7530 7536
* 129 423
+ 7522 235
= 7538 7539
* 302 8
+ 303 306
= 7541 7542
all 7543
spec 71 114 1047
spec 7544 51 7545
spec 7540 5 7546
subst 7517 7521 7518 7537 7547
subst 7517 7518 7490 7519 7548
refl 7514
law 7550
subst 7516 7508 7490 7549 7551
+ 1 7511
= 7512 7553
= 7510 1
+ 52 61
* 5 51
+ 7557 1768
+ 1 1768
= 7558 7559
spec 53 1 1047
refl 7556
law 7562
subst 7560 52 1 7561 7563
* 5 423
+ 7557 56
= 7565 7566
spec 71 1 1047
spec 70 51 7568
spec 7567 5 7569
subst 7555 7556 7498 7564 7570
refl 7509
law 7572
subst 7554 7507 7498 7571 7573
subst 7513 7514 7499 7552 7574
* 6090 1
+ 56 235
= 7576 7577
spec 77 1 1047
spec 76 114 7579
spec 7578 4289 7580
subst 7497 7509 7499 7575 7581
subst 7497 7499 7492 7506 7582
* 3833 6
* 6090 170
= 7585 7576
refl 7584
law 7587
subst 7586 6 4289 4310 7588
subst 7485 115 3833 6111 7487
subst 7468 7584 7494 7589 7590
subst 7468 7494 7492 7583 7591
subst 7493 7466 7492 7592 7487
+ 7490 7498
+ 864 129
+ 7595 7500
= 7596 1
+ 61 114
+ 1 7598
+ 1574 7599
+ 1768 129
+ 5 7601
+ 864 7602
= 7603 1
+ 1574 7598
+ 1 7605
+ 864 7601
+ 5 7607
= 7608 8
+ 864 7429
+ 864 1
+ 1768 7611
= 7610 7612
+ 368 8
+ 5 6233
= 7614 7615
all 7616
spec 34 1574 1047
spec 7617 61 7618
spec 7613 114 7619
refl 7606
law 7621
subst 7609 7605 7491 7620 7622
+ 864 8
+ 5 7611
= 7624 7625
spec 7617 1 7618
spec 7626 7598 7627
subst 7604 7606 7492 7623 7628
+ 114 7498
+ 1574 7630
+ 129 7500
+ 864 7632
= 7633 7611
= 7632 1
+ 114 61
+ 1 7636
+ 129 1768
+ 5 7638
= 7639 8
spec 3446 61 3447
refl 7637
law 7642
subst 7640 7636 7598 7641 7643
+ 302 8
+ 5 3569
= 7645 7646
all 7647
spec 34 114 1047
spec 7648 1 7649
spec 6695 61 7650
subst 7635 7637 7599 7644 7651
refl 7631
law 7653
subst 7634 7630 7599 7652 7654
+ 7595 1
+ 864 130
= 7656 7657
+ 368 5
+ 7659 1
= 7660 7614
all 7661
spec 23 1574 1047
spec 7662 114 7663
spec 7658 7498 7664
subst 7597 7631 7600 7655 7665
subst 7597 7600 7492 7629 7666
+ 7490 7418
+ 7595 7436
= 7669 7656
= 7436 1
= 7436 56
subst 7672 6 4289 4310 7441
subst 7671 7507 7498 7571 7673
refl 7668
law 7675
subst 7670 7418 7498 7674 7676
= 7464 7450
= 7463 1
= 7463 235
subst 7680 6 4289 4310 7481
subst 7679 7508 7490 7549 7681
refl 7447
law 7683
subst 7678 7385 7490 7682 7684
subst 7465 7668 7594 7677 7685
subst 7465 7594 7492 7667 7686
subst 7465 7492 7466 7593 7687
subst 7465 7466 7448 7489 7688
mp 7449 7462 7689
mp 7419 7446 7690
mp 5071 1047 7691
intro 7692
gen 7693
mp 118 1047 7694
intro 7695
dne 7696
intro 7697
intro 7698
gen 7699
gen 7700
gen 7701
mp 229 7417 7702
intro 7703
+ 5 195
= 7705 0
= 195 0
imp 7706 7707
imp 219 7708
all 7709
= 4354 0
imp 7711 3016
ind 219
mp 7712 7713 3032
= 9 0
nz 8
law 7716
s 18
= 7718 1
+ 17 6
= 1 7720
addS 5 1
law 7722
refl 7705
law 7724
subst 7721 7705 9 7723 7725
subst 7719 7705 0 1047 7726
mp 7715 7717 7727
intro 7728
dne 7729
intro 7730
intro 7731
gen 7732
mp 7710 7714 7733
gen 7734
mp 221 7704 7735
intro 7736
= 171 17
imp 7738 86
all 7739
imp 7740 86
spec 183 5 1047
spec 4337 1 4338
spec 2116 5 7743
imp 482 2114
imp 123 7745
spec 212 5 1047
spec 7746 1 7747
mp 110 7748 1047
mp 189 7749 1047
mp 188 7744 7750
mp 206 7751 1047
mp 7741 7742 7752
intro 7753
dne 7754
intro 7755
intro 7756
gen 7757
gen 7758
mp 217 7737 7759
intro 7760
mp 194 5796 1047
= 438 114
imp 7763 86
all 7764
imp 7765 86
spec 7764 1 1047
+ 437 5
= 7768 1
= 1 135
refl 137
law 7771
subst 7770 137 17 1047 7772
subst 610 17 137 7773 4465
= 7768 130
+ 51 3833
+ 114 195
+ 129 6
= 1 7778
= 7778 1
+ 114 423
+ 129 4289
= 7782 1
+ 51 115
+ 51 4232
= 7785 423
refl 7784
law 7787
subst 7786 115 3833 6111 7788
+ 129 423
+ 51 130
= 7790 7791
spec 7648 51 7649
spec 7792 1 7793
subst 7783 7784 7776 7789 7794
= 7778 130
refl 7777
law 7797
subst 7796 195 423 4366 7798
subst 7780 7781 7776 7795 7799
subst 7779 7777 7776 7800 7798
+ 51 114
+ 7802 1
+ 51 129
+ 7804 5
= 7805 1
+ 7804 1
= 7807 7791
+ 4289 1
+ 51 8
= 7809 7810
all 7811
spec 23 51 1047
spec 7812 114 7813
spec 7808 1 7814
subst 7806 7784 7776 7789 7815
= 7768 13
= 437 1
spec 3446 51 3447
= 1 4268
= 4268 1
s 2505
s 6556
= 7823 195
refl 7822
law 7825
subst 7824 2505 114 2507 7826
addS 114 0
law 7828
subst 7821 7822 459 7827 7829
refl 4255
law 7831
subst 7820 4255 459 7830 7832
subst 7818 4255 7802 7819 7833
refl 460
law 7835
subst 7817 459 7802 7834 7836
subst 7769 7803 7776 7816 7837
subst 7769 7776 7777 7801 7838
subst 7775 195 5 4499 7839
subst 7769 137 17 7774 7840
mp 2107 7767 7841
intro 7842
mp 7766 1047 7843
intro 7844
gen 7845
mp 198 7762 7846
intro 7847
dne 7848
mp 2110 1047 7849
intro 7850
= 114 115
= 1 2505
add0 17
law 7854
refl 4296
law 7856
subst 7853 4296 17 7855 7857
subst 7852 0 1 3038 7858
subst 2748 25 5 1047 7859
mp 37 1047 7860
intro 7861
dne 7862
mp 2110 1047 7863
intro 7864
mp 194 7851 7865
intro 7866
dne 7867
mp 2110 1047 7868
intro 7869
gen 7870
mp 109 1047 7871
intro 7872
dne 7873
intro 7874
intro 7875
gen 7876
gen 7877
mp 213 7761 7878
intro 7879
imp 188 86
= 8 170
imp 7882 86
all 7883
imp 7884 86
imp 7881 7885
all 7886
imp 208 7887
all 7888
imp 104 86
imp 7890 259
all 7891
ind 208
mp 104 1047 2970
intro 7894
dne 7895
intro 7896
gen 7897
mp 7892 7893 7898
= 8 437
imp 7900 86
all 7901
imp 7902 86
spec 177 1 1047
spec 176 17 7904
spec 7380 1 1047
imp 2104 5188
spec 177 17 1047
spec 7907 1 7908
mp 123 7909 1047
subst 4334 195 5 4499 7910
mp 2110 1047 7911
intro 7912
mp 5773 7906 7913
mp 5777 7905 7914
subst 7903 195 5 4499 7915
mp 2005 1047 7916
intro 7917
gen 7918
mp 198 7762 7919
intro 7920
dne 7921
mp 7885 1047 7922
intro 7923
= 8 459
imp 7925 86
all 7926
imp 7927 86
spec 104 6 1047
subst 7928 0 1 3038 7929
mp 7885 1047 7930
intro 7931
mp 194 7924 7932
intro 7933
dne 7934
intro 7935
gen 7936
intro 7937
gen 7938
mp 7889 7899 7939
mp 209 7880 7940
intro 7941
imp 7707 86
= 6 195
imp 7944 86
all 7945
imp 7946 86
imp 7943 7947
imp 200 7948
all 7949
imp 3016 86
= 0 195
imp 7952 86
all 7953
imp 7954 86
imp 7951 7955
ind 200
mp 3016 1047 2140
intro 7958
dne 7959
intro 7960
mp 7956 7957 7961
= 195 195
spec 7945 1 1047
refl 195
law 7965
mp 7963 7964 7966
intro 7967
intro 7968
intro 7969
gen 7970
mp 7950 7962 7971
mp 201 7942 7972
intro 7973
mp 188 7744 1047
spec 112 1 1047
spec 111 5 7976
subst 629 5 1 1047 1772
mp 2052 7977 7978
mp 206 7975 7979
mp 7741 7742 7980
intro 7981
intro 7982
gen 7983
gen 7984
mp 192 7974 7985
intro 7986
nz 1
law 7988
= 7705 4294
+ 1 6
= 7991 4354
= 6 0
imp 7992 7993
+ 1 170
= 7995 13
= 170 5
imp 7996 7997
all 7998
spec 46 195 1047
spec 7999 0 8000
spec 7994 5 8001
= 7720 1
+ 170 5
= 8004 1
subst 8005 5 4294 6500 1047
+ 51 13
= 1 8004
+ 7495 5
= 8009 1
+ 51 18
= 8011 423
refl 7810
law 8013
subst 8012 8 13 6970 8014
+ 7495 1
+ 51 25
= 8016 8017
spec 7812 5 7813
spec 8018 1 8019
subst 8010 7810 8007 8015 8020
= 8004 13
refl 7
law 8023
subst 8022 6 4289 4310 8024
subst 8005 7809 8007 8021 8025
subst 8008 7 8007 8026 8024
+ 5 423
+ 17 4289
= 8029 1
+ 17 423
= 8031 8017
+ 114 8
+ 5 115
= 8033 8034
all 8035
spec 34 5 1047
spec 8036 51 8037
spec 8032 1 8038
subst 8030 7810 8007 8015 8039
= 7720 25
subst 8041 195 423 4366 7725
subst 8003 8028 8007 8040 8042
subst 8003 8007 7 8027 8043
subst 8003 7 4294 8006 8044
mp 7990 8002 8045
mp 7707 7989 8046
mp 86 1047 8047
intro 8048
gen 8049
mp 181 1047 8050
intro 8051
dne 8052
intro 8053
gen 8054
mp 184 7987 8055
intro 8056
spec 4322 1 1047
+ 459 5
= 8059 195
subst 629 5 25 6384 1772
= 8059 1
+ 51 42
s 25
s 137
= 1 8065
= 8065 1
+ 42 51
+ 3798 51
= 8069 1
+ 1 7495
= 8028 7810
spec 34 1 1047
spec 33 51 8073
spec 8072 17 8074
+ 1 4225
+ 5 4255
= 8077 8
spec 3834 51 3835
refl 8076
law 8080
subst 8078 4225 7495 8079 8081
+ 3798 1
= 8083 8034
spec 22 17 7504
spec 8084 51 8085
subst 8070 8076 8071 8082 8086
subst 8070 8071 8063 8075 8087
s 42
= 1 8069
+ 42 0
s 8091
+ 3798 0
s 8093
= 8094 195
add0 42
law 8096
refl 8092
law 8098
subst 8095 8091 42 8097 8099
addS 42 0
law 8101
subst 8070 8092 8089 8100 8102
refl 8068
law 8104
subst 8090 8068 8089 8103 8105
= 8065 195
refl 8064
law 8108
subst 8107 25 42 3836 8109
subst 8067 8089 8068 8106 8110
subst 8067 8068 8063 8088 8111
subst 8066 8064 8063 8112 8109
+ 7802 5
= 8114 1
+ 51 137
= 8116 423
refl 8017
law 8118
subst 8117 25 42 3836 8119
= 7803 7784
spec 7812 17 7813
spec 8121 1 8122
subst 8115 8017 8063 8120 8123
= 8059 13
= 459 1
= 1 4255
= 4255 1
= 7822 195
refl 4297
law 8130
subst 8129 4296 17 7855 8131
addS 17 0
law 8133
subst 8128 4297 170 8132 8134
refl 4225
law 8136
subst 8127 4225 170 8135 8137
subst 8126 4225 7495 8079 8138
refl 171
law 8140
subst 8125 170 7495 8139 8141
subst 8062 8016 8063 8124 8142
subst 8062 8063 8064 8113 8143
subst 8060 25 5 8061 8144
mp 172 8058 8145
intro 8146
mp 4324 1047 8147
intro 8148
gen 8149
mp 109 1047 8150
intro 8151
dne 8152
intro 8153
gen 8154
gen 8155
mp 178 8057 8156
intro 8157
spec 132 1 1047
+ 115 5
= 8160 18
= 4233 115
= 4232 114
imp 8162 8163
+ 6344 1
= 8165 8
= 6344 5
imp 8166 8167
all 8168
spec 40 115 1047
spec 8169 17 8170
spec 8164 5 8171
+ 4232 17
= 8173 1
+ 1 3798
+ 135 5
= 1 8176
= 8176 1
+ 301 5
= 8179 1
+ 5 3833
spec 8036 1 8037
spec 32 114 8182
+ 17 4232
= 8184 25
refl 8034
law 8186
subst 8185 115 3833 6111 8187
+ 301 1
+ 17 130
= 8189 8190
= 161 8033
all 8192
spec 23 5 1047
spec 8193 114 8194
spec 8191 1 8195
subst 8180 8034 8181 8188 8196
subst 8180 8181 8175 8183 8197
= 8176 13
refl 161
law 8200
subst 8199 137 3798 4121 8201
subst 8178 8083 8175 8198 8202
subst 8177 161 8175 8203 8201
+ 3833 5
+ 6090 17
= 8206 1
+ 1 137
+ 5 135
= 8209 8
refl 8208
law 8211
subst 8210 137 3798 4121 8212
+ 6090 1
= 8214 6694
spec 22 114 7504
spec 8215 5 8216
subst 8207 8208 8175 8213 8217
= 8173 42
refl 8160
law 8220
subst 8219 115 3833 6111 8221
subst 8174 8205 8175 8218 8222
subst 8174 8175 161 8204 8223
subst 8174 161 18 1047 8224
mp 8161 8172 8225
mp 116 8159 8226
intro 8227
mp 134 1047 8228
intro 8229
gen 8230
mp 164 1047 8231
intro 8232
dne 8233
intro 8234
gen 8235
gen 8236
gen 8237
mp 169 8158 8238
intro 8239
= 4865 148
imp 8241 86
all 8242
imp 8243 86
* 369 129
+ 8245 1
= 8246 4864
imp 8247 86
all 8248
imp 8249 86
+ 1574 235
+ 4864 8251
= 8252 148
spec 8248 8251 1047
+ 864 61
+ 8245 8255
= 8256 1396
+ 369 17
= 1 8258
refl 6265
law 8260
subst 8259 6265 129 1047 8261
subst 1319 129 6265 8262 1334
* 8258 5
+ 864 8264
+ 8245 8265
* 8258 1
= 8266 8267
= 1 4232
refl 115
law 8270
subst 8269 115 17 1047 8271
subst 610 17 115 8272 4465
= 8266 1
+ 1574 368
+ 1503 8275
+ 61 8276
* 6265 115
* 8258 4232
= 1 8279
= 8279 1
* 6275 3833
+ 17 369
* 8283 6090
= 8284 1
+ 61 1574
+ 1503 368
+ 8286 8287
+ 1768 864
+ 3579 918
+ 8289 8290
= 8291 1
+ 1574 8287
+ 61 8293
+ 864 8290
+ 1768 8295
= 8296 7429
+ 864 6689
+ 3579 7611
= 8298 8299
spec 7617 1503 7618
spec 8300 368 8301
refl 8294
law 8303
subst 8297 8293 8276 8302 8304
+ 8289 1
= 8306 7612
+ 869 5
+ 8308 1
+ 869 8
= 8309 8310
all 8311
spec 23 61 1047
spec 8312 1574 8313
spec 8307 8287 8314
subst 8292 8294 8277 8305 8315
* 5 3833
* 302 3833
+ 8317 8318
* 17 6090
* 369 6090
+ 8320 8321
= 8322 1
+ 8286 8318
+ 8289 8321
= 8325 8306
= 8321 1
+ 306 4864
+ 370 8245
= 8329 1
+ 1503 4864
+ 3579 8245
= 8332 6689
spec 6720 114 6721
refl 8331
law 8335
subst 8333 4864 368 8334 8336
+ 1 8245
= 8329 8338
refl 8328
law 8340
subst 8339 306 1503 6722 8341
subst 8330 8331 8287 8337 8342
* 369 8
+ 370 373
= 8344 8345
spec 7280 1 7281
spec 8346 114 8347
subst 8327 8328 8287 8343 8348
refl 8324
law 8350
subst 8326 8318 8287 8349 8351
+ 1 8321
= 8322 8353
= 8320 1
+ 56 1574
+ 66 864
+ 1 864
= 8357 8358
= 67 1394
spec 63 5 1047
spec 8360 1 8361
refl 8356
law 8363
subst 8359 56 61 8362 8364
all 6102
spec 71 5 1047
spec 8366 1 8367
spec 69 114 8368
subst 8355 8356 8286 8365 8369
refl 8319
law 8371
subst 8354 8317 8286 8370 8372
subst 8323 8324 8288 8352 8373
* 8283 1
+ 67 373
= 8375 8376
* 137 1
+ 262 56
= 8378 8379
all 8380
spec 77 5 1047
spec 8381 302 8382
spec 8377 3833 8383
subst 8285 8319 8288 8374 8384
subst 8285 8288 8277 8316 8385
* 6275 115
* 8283 4232
= 8388 8375
refl 8387
law 8390
subst 8389 115 3833 6111 8391
* 1 4232
= 8279 8393
spec 3903 5 3904
refl 8278
law 8396
subst 8394 6265 6275 8395 8397
subst 8281 8387 8282 8392 8398
subst 8281 8282 8277 8386 8399
subst 8280 8278 8277 8400 8397
+ 1503 1574
+ 61 8402
+ 368 8403
+ 3579 864
+ 1768 8405
+ 918 8406
= 8407 1
+ 368 8402
+ 61 8409
+ 918 8405
+ 1768 8411
= 8412 7429
= 8411 1
+ 368 1574
+ 1503 8415
+ 918 864
+ 3579 8417
= 8418 6689
+ 1 918
= 6241 8420
spec 15 368 1047
spec 8421 1574 8422
refl 8416
law 8424
subst 8419 8415 8275 8423 8425
+ 918 6689
+ 3579 6241
= 8427 8428
+ 930 8
+ 930 1
+ 5 8431
= 8430 8432
all 8433
spec 34 368 1047
spec 8434 1503 8435
spec 8429 1574 8436
subst 8414 8416 8276 8426 8437
refl 8410
law 8439
subst 8413 8409 8276 8438 8440
+ 918 7429
+ 1768 6241
= 8442 8443
spec 8434 61 8435
spec 8444 8402 8445
subst 8408 8410 8277 8441 8446
* 6265 1
+ 1574 8448
+ 368 8449
+ 918 8265
= 8451 6241
= 8265 1
+ 61 1503
+ 1574 8454
+ 1768 3579
+ 864 8456
= 8457 1
+ 1574 1503
+ 61 8459
+ 864 3579
+ 1768 8461
= 8462 7429
= 7611 8358
spec 15 1574 1047
spec 8464 1503 8465
refl 8460
law 8467
subst 8463 8459 8402 8466 8468
spec 7613 1503 7619
subst 8458 8460 8403 8469 8470
= 8265 7611
= 8264 1
* 6275 1
* 8283 5
= 8475 1
+ 56 306
+ 66 370
= 8478 1
+ 61 306
+ 1768 370
= 8481 7429
refl 8480
law 8483
subst 8482 306 1503 6722 8484
= 8478 7249
refl 8477
law 8487
subst 8486 56 61 8362 8488
subst 8479 8480 8454 8485 8489
spec 8377 1 8383
subst 8476 8477 8454 8490 8491
= 8264 61
refl 8448
law 8494
subst 8493 6265 6275 8395 8495
subst 8473 8474 8454 8492 8496
refl 8449
law 8498
subst 8472 8448 8454 8497 8499
subst 8453 8455 8403 8471 8500
refl 8450
law 8502
subst 8452 8449 8403 8501 8503
+ 1 8265
= 8266 8505
+ 4864 8449
refl 8507
law 8508
subst 8506 4864 368 8334 8509
subst 8274 8450 8404 8504 8510
subst 8274 8404 8277 8447 8511
subst 8274 8277 8278 8401 8512
subst 8268 115 17 8273 8513
subst 8257 6265 129 8263 8514
mp 8253 8254 8515
intro 8516
mp 8250 1047 8517
intro 8518
gen 8519
mp 118 1047 8520
intro 8521
dne 8522
mp 8244 1047 8523
intro 8524
gen 8525
mp 133 1047 8526
intro 8527
dne 8528
intro 8529
intro 8530
gen 8531
gen 8532
gen 8533
gen 8534
mp 160 8240 8535
intro 8536
+ 302 114
+ 8538 1
= 8539 135
imp 8540 86
all 8541
imp 8542 86
+ 369 129
+ 8544 1
= 8545 8538
imp 8546 86
all 8547
imp 8548 86
+ 8538 8
= 8550 135
spec 8547 8 1047
+ 8544 18
= 8553 3833
+ 8258 1
= 8553 8555
= 8553 1
+ 5 6644
+ 1 8558
+ 6265 115
+ 8258 4232
= 1 8561
= 8561 1
+ 6275 3833
+ 8283 6090
= 8565 1
+ 1 6644
+ 5 8567
spec 32 6644 8182
+ 302 3833
+ 5 8570
+ 369 6090
+ 17 8572
= 8573 25
= 8572 1
+ 1 8538
+ 5 8544
= 8577 8
spec 3903 114 3904
refl 8576
law 8580
subst 8578 8538 6644 8579 8581
+ 910 8
+ 5 4031
= 8583 8584
all 8585
spec 34 302 1047
spec 8586 1 8587
spec 3789 114 8588
subst 8575 8576 8567 8582 8589
refl 8571
law 8591
subst 8574 8570 8567 8590 8592
+ 8283 1
+ 17 3787
= 8594 8595
spec 8193 302 8194
spec 8596 3833 8597
subst 8566 8571 8568 8593 8598
subst 8566 8568 8559 8569 8599
+ 6275 115
+ 8283 4232
= 8602 8594
refl 8601
law 8604
subst 8603 115 3833 6111 8605
+ 1 4232
= 8561 8607
refl 8560
law 8609
subst 8608 6265 6275 8395 8610
subst 8563 8601 8564 8606 8611
subst 8563 8564 8559 8600 8612
subst 8562 8560 8559 8613 8610
+ 6644 13
+ 6655 6948
= 8616 1
+ 1 6275
+ 114 8618
+ 5 8283
+ 129 8620
= 8621 1
+ 114 6275
+ 1 8623
+ 129 8283
+ 5 8625
= 8626 8
+ 129 25
= 8628 8190
spec 7648 5 7649
spec 8629 302 8630
refl 8624
law 8632
subst 8627 8623 8558 8631 8633
spec 6695 6275 7650
subst 8622 8624 8559 8634 8635
+ 302 13
+ 114 8637
+ 369 6948
+ 129 8639
= 8640 130
= 8639 1
+ 1 6265
+ 5 8258
= 8644 8
refl 8643
law 8646
subst 8645 6265 6275 8395 8647
spec 3789 5 8588
subst 8642 8643 8618 8648 8649
refl 8638
law 8651
subst 8641 8637 8618 8650 8652
+ 6655 1
+ 129 3787
= 8654 8655
= 7011 7645
all 8657
spec 23 114 1047
spec 8658 302 8659
spec 8656 13 8660
subst 8617 8638 8619 8653 8661
subst 8617 8619 8559 8636 8662
+ 6644 8
+ 6655 18
= 8665 8654
refl 8664
law 8667
subst 8666 8 13 6970 8668
+ 1 18
= 8553 8670
refl 8550
law 8672
subst 8671 8538 6644 8579 8673
subst 8557 8664 8615 8669 8674
subst 8557 8615 8559 8663 8675
subst 8557 8559 8560 8614 8676
subst 8556 115 17 8273 8677
subst 8554 6265 129 8263 8678
mp 8551 8552 8679
intro 8680
mp 8549 1047 8681
intro 8682
gen 8683
mp 118 1047 8684
intro 8685
dne 8686
mp 8543 1047 8687
intro 8688
gen 8689
mp 133 1047 8690
intro 8691
dne 8692
intro 8693
intro 8694
gen 8695
gen 8696
gen 8697
gen 8698
mp 147 8537 8699
intro 8700
= 6693 17
spec 5206 8 1047
+ 302 18
= 8704 1
= 8704 13
= 1 6344
refl 4232
law 8708
subst 8707 4232 114 1047 8709
subst 2428 114 4232 8710 5017
+ 1 6090
+ 6344 5
= 1 8713
= 8713 1
+ 17 302
+ 8716 5
= 8717 1
+ 5 3445
spec 32 129 8182
+ 17 6265
= 8721 25
refl 6694
law 8723
subst 8722 130 3445 6287 8724
+ 8716 1
+ 17 3569
= 8726 8727
spec 8193 129 8194
spec 8728 1 8729
subst 8718 6694 8719 8725 8730
subst 8718 8719 8712 8720 8731
= 8713 13
spec 3571 5 3572
refl 4233
law 8735
subst 8733 4232 6090 8734 8736
subst 8715 8214 8712 8732 8737
subst 8714 4233 8712 8738 8736
+ 129 13
+ 302 6948
= 8741 1
+ 5 6344
= 8743 8
refl 8607
law 8745
subst 8744 4232 6090 8734 8746
spec 3790 1 3791
spec 7647 5 8748
subst 8742 8607 8712 8747 8749
= 8704 3569
refl 6693
law 8752
subst 8751 8 13 6970 8753
subst 8705 8740 8712 8750 8754
subst 8705 8712 4233 8739 8755
subst 8706 4232 114 8711 8756
subst 8705 115 17 8273 8757
mp 8702 8703 8758
intro 8759
mp 5208 1047 8760
intro 8761
gen 8762
mp 118 1047 8763
intro 8764
dne 8765
mp 4241 1047 8766
intro 8767
gen 8768
mp 118 1047 8769
intro 8770
dne 8771
intro 8772
intro 8773
gen 8774
gen 8775
gen 8776
mp 128 8701 8777
intro 8778
= 4294 1
spec 108 0 1047
= 4296 1
subst 8782 5 1 1047 4300
mp 8780 8781 8783
intro 8784
intro 8785
gen 8786
gen 8787
mp 113 8779 8788
intro 8789
spec 102 1 1047
mp 3 8791 2696
intro 8792
gen 8793
mp 105 8790 8794
intro 8795
= 4354 1
spec 97 0 1047
mp 8797 8798 4358
intro 8799
gen 8800
mp 100 8796 8801
intro 8802
* 1 0
= 8804 0
spec 92 0 1047
mul0 1
law 8807
mp 8805 8806 8808
intro 8809
gen 8810
mp 95 8803 8811
intro 8812
spec 87 51 1047
mp 53 8814 7561
intro 8815
gen 8816
mp 90 8813 8817
intro 8818
* 66 195
* 17 223
= 8820 8821
imp 81 8822
all 8823
* 56 0
* 5 8804
= 8825 8826
ind 81
* 66 0
= 8829 1
= 2494 67
= 1 3018
refl 8804
law 8833
subst 8832 8804 0 8808 8834
refl 3018
law 8836
subst 8831 0 8804 8835 8837
= 1 2494
mul0 5
law 8840
subst 8839 3018 0 8841 8837
subst 1313 3018 8826 8838 8842
mul0 56
law 8844
subst 8830 0 8826 8843 8845
mp 8827 8828 8846
* 406 6
= 8848 1
+ 79 66
* 406 5
+ 8851 406
= 8852 1
+ 80 66
* 114 66
+ 8855 406
= 8856 1
+ 56 5
* 17 8858
+ 66 17
* 114 8860
= 8861 262
= 1 7469
mulS 5 1
law 8864
refl 223
law 8866
subst 8863 223 8858 8865 8867
refl 8859
law 8869
subst 8862 8858 223 8868 8870
= 1 8861
* 114 538
+ 8855 262
= 8873 8874
spec 6106 56 6107
spec 8875 5 8876
subst 8872 8859 8854 8877 8870
subst 8857 8859 8821 8871 8878
+ 1 406
= 8852 8880
refl 8850
law 8882
subst 8881 79 80 1047 8883
subst 8853 8854 8821 8879 8884
mulS 66 1
law 8886
subst 8849 8850 8821 8885 8887
intro 8888
gen 8889
mp 8824 8847 8890
gen 8891
gen 8892
mp 84 8819 8893
intro 8894
* 337 5
= 8896 1
* 1 18
* 5 337
= 8899 1
+ 1394 61
+ 1574 1768
= 8902 1
+ 67 61
+ 150 1768
= 8905 516
spec 63 1 1047
spec 62 5 8907
refl 8904
law 8909
subst 8906 61 56 8908 8910
= 8902 7559
spec 62 17 8907
refl 8901
law 8914
subst 8912 1394 67 8913 8915
subst 8903 8904 74 8911 8916
* 5 115
+ 1574 56
= 8918 8919
spec 70 17 7568
spec 8920 5 8921
subst 8900 8901 74 8917 8922
* 337 1
* 1 337
= 8924 8925
spec 63 18 1047
spec 8926 1 8927
subst 8897 8898 74 8923 8928
gen 8929
gen 8930
gen 8931
mp 78 8895 8932
intro 8933
* 17 7705
+ 66 222
= 8935 8936
imp 69 8937
all 8938
* 5 4354
+ 56 3018
= 8940 8941
ind 69
* 17 4294
= 8944 1
= 66 1
+ 56 0
+ 66 0
= 8948 538
refl 8947
law 8950
subst 8949 0 3018 8842 8951
= 1 8948
add0 56
law 8954
subst 8953 8947 56 8955 8951
subst 8946 8947 8941 8952 8956
= 8944 67
refl 8940
law 8959
subst 8958 4354 1 4358 8960
subst 8945 56 8941 8957 8961
mp 8942 8943 8962
* 114 7720
= 8964 1
* 17 9
* 114 7718
= 8967 1
+ 65 17
* 114 18
+ 8970 114
= 8971 1
+ 68 17
+ 406 150
+ 8974 114
= 8975 1
+ 67 17
+ 66 8977
+ 150 114
+ 406 8979
= 8980 503
mulS 17 1
law 8982
subst 7386 222 8977 8983 7388
refl 8978
law 8985
subst 8981 8977 222 8984 8986
+ 8974 1
+ 406 516
= 8988 8989
+ 2755 1
+ 465 8
= 8991 8992
all 8993
spec 23 66 1047
spec 8994 67 8995
spec 8990 17 8996
subst 8976 8978 8936 8987 8997
= 8971 3833
refl 8969
law 9000
subst 8999 65 68 1047 9001
subst 8972 8973 8936 8998 9002
mulS 17 8
law 9004
subst 8968 8969 8936 9003 9005
= 8964 262
refl 8935
law 9008
subst 9007 7705 9 7723 9009
subst 8965 8966 8936 9006 9010
intro 9011
gen 9012
mp 8939 8963 9013
gen 9014
gen 9015
mp 72 8934 9016
intro 9017
* 195 5
= 223 9019
imp 62 9020
all 9021
= 8804 48
ind 62
= 3018 1
subst 9025 0 48 5025 8808
mp 9023 9024 9026
= 7469 1
= 8860 1
+ 61 5
* 6 17
= 1 9031
spec 59 1 1047
spec 58 5 9033
refl 9019
law 9035
subst 9032 9019 9030 9034 9036
= 8860 42
refl 8858
law 9039
subst 9038 56 61 1047 9040
subst 9029 9030 9019 9037 9041
subst 9028 8858 9019 9042 8865
intro 9043
gen 9044
mp 9022 9027 9045
gen 9046
mp 64 9018 9047
intro 9048
* 6 195
+ 223 195
= 9050 9051
imp 58 9052
all 9053
+ 8804 0
= 4635 9055
ind 58
= 4639 1
+ 3018 0
= 1 9059
add0 8804
law 9061
refl 9055
law 9063
subst 9060 9055 8804 9062 9064
subst 1313 8804 9055 9065 8835
subst 9058 0 9055 9066 4643
mp 9056 9057 9067
* 170 6
= 9069 1
+ 5234 170
= 9071 1
+ 57 6
+ 66 5
+ 9074 170
= 9075 1
+ 57 5
s 9077
+ 9074 17
s 9079
= 9080 1
+ 8858 1
s 9082
+ 8860 5
s 9084
= 9085 1
+ 8858 195
+ 8860 6
= 9088 7991
refl 9087
law 9090
subst 9089 8858 223 8868 9091
= 1 9088
addS 8858 1
law 9094
subst 9093 9087 9083 9095 9091
subst 9086 9087 9051 9092 9096
= 9080 195
+ 9074 1
+ 538 5
= 9099 9100
+ 2687 1
+ 503 5
= 9102 9103
all 9104
spec 29 56 1047
spec 9105 1 9106
spec 9101 5 9107
refl 9078
law 9109
subst 9098 9077 9082 9108 9110
subst 9081 9083 9051 9097 9111
addS 57 5
law 9113
subst 9076 9078 9051 9112 9114
= 9071 7995
subst 9116 55 57 1047 4776
subst 9072 9073 9051 9115 9117
mulS 6 1
law 9119
subst 9070 4774 9051 9118 9120
intro 9121
gen 9122
mp 9054 9068 9123
gen 9124
mp 60 9049 9125
intro 9126
= 7557 1
+ 8804 1
+ 3018 5
= 9130 1
= 9130 13
refl 9129
law 9133
subst 9132 8804 0 8808 9134
subst 9131 2 1 2696 9135
mulS 1 0
law 9137
subst 9128 9129 1 9136 9138
gen 9139
mp 54 9127 9140
intro 9141
* 0 195
= 9143 0
imp 49 9144
all 9145
* 0 0
= 9147 0
ind 49
mul0 0
law 9150
mp 9148 9149 9151
* 0 6
= 9153 1
+ 48 0
+ 2699 0
= 9156 1
add0 48
law 9158
subst 9157 48 0 1047 9159
mulS 0 1
law 9161
subst 9154 9155 0 9160 9162
intro 9163
gen 9164
mp 9146 9152 9165
mp 50 9142 9166
intro 9167
= 115 25
imp 9169 5071
= 130 8
imp 9171 2773
all 9172
spec 40 17 1047
spec 9173 5 9174
spec 9170 1 9175
= 137 1
= 3798 1
spec 14 5 4348
subst 9178 13 8 9179 1047
subst 9177 42 8 9180 3836
mp 36 9176 9181
intro 9182
gen 9183
gen 9184
gen 9185
mp 47 9168 9186
intro 9187
+ 17 195
= 9189 7705
imp 9190 37
imp 38 9191
all 9192
= 4294 4354
imp 9194 106
ind 38
subst 8782 4354 1 4358 1047
subst 481 4294 1 9197 6500
intro 9198
mp 9195 9196 9199
= 8064 9
inj 25 8
law 9202
+ 114 6
= 9204 1
subst 9205 7705 9 7723 1047
= 1 9204
addS 17 1
law 9208
refl 9189
law 9210
subst 9207 9189 8064 9209 9211
subst 8067 9189 9 9206 9212
mp 9201 9203 9213
mp 36 1047 9214
intro 9215
intro 9216
gen 9217
mp 9193 9200 9218
gen 9219
gen 9220
mp 41 9188 9221
intro 9222
+ 114 18
= 9224 1
+ 337 5
= 9226 1
+ 6948 1
+ 305 1
+ 17 115
= 9229 9230
spec 8193 17 8194
spec 9231 1 9232
= 9226 13
spec 3834 5 3835
refl 19
law 9236
subst 9234 18 6948 9235 9237
subst 9227 9228 31 9233 9238
= 1 9226
+ 337 1
+ 114 25
= 9241 9242
spec 6713 5 6714
spec 9243 1 9244
subst 9240 19 20 9245 9237
subst 9225 19 31 9239 9246
gen 9247
gen 9248
gen 9249
mp 35 9223 9250
intro 9251
+ 17 13
+ 137 17
= 1 9254
spec 6713 1 6714
spec 8192 5 9256
refl 26
law 9258
subst 9255 26 9253 9257 9259
= 9224 115
refl 20
law 9262
subst 9261 8 13 6970 9263
subst 9225 9253 26 9260 9264
subst 9227 20 26 9265 9245
gen 9266
gen 9267
gen 9268
mp 30 9252 9269
intro 9270
+ 18 195
+ 17 7705
= 9272 9273
imp 21 9274
all 9275
+ 8 0
+ 5 4354
= 9277 9278
ind 21
+ 18 0
= 9281 1
= 18 25
= 1 4294
refl 4354
law 9285
subst 9284 4354 1 4358 9286
subst 9283 1 4354 9287 6509
add0 8
law 9289
subst 9282 8 9278 9288 9290
mp 9279 9280 9291
+ 337 6
= 9293 1
s 19
s 9226
= 9296 1
s 20
s 9224
= 9299 1
+ 17 9
+ 114 7718
= 9302 115
refl 9301
law 9304
subst 9303 9 7705 7726 9305
= 1 9302
addS 17 8
law 9308
subst 9307 9301 9298 9309 9305
subst 9300 9301 9273 9306 9310
= 9296 195
refl 9295
law 9313
subst 9312 19 20 1047 9314
subst 9297 9298 9273 9311 9315
addS 18 1
law 9317
subst 9294 9295 9273 9316 9318
intro 9319
gen 9320
mp 9276 9292 9321
gen 9322
gen 9323
mp 24 9271 9324
intro 9325
+ 195 5
= 7705 9327
imp 14 9328
all 9329
= 4354 2
ind 14
= 1 7001
refl 2
law 9334
subst 9333 2 1 2696 9335
subst 8780 1 2 9336 4358
mp 9331 9332 9337
s 13
+ 6 17
= 1 9340
spec 11 1 1047
spec 10 5 9342
refl 9327
law 9344
subst 9341 9327 9339 9343 9345
= 7718 195
refl 9
law 9348
subst 9347 8 13 1047 9349
subst 7719 9339 9327 9346 9350
subst 8003 9 9327 9351 7723
intro 9352
gen 9353
mp 9330 9338 9354
gen 9355
mp 16 9326 9356
intro 9357
+ 6 195
s 7705
= 9359 9360
imp 10 9361
all 9362
+ 195 0
= 9364 4355
ind 10
+ 6 0
= 9367 1
subst 7944 1 4354 9287 7966
add0 195
law 9370
subst 9368 195 4355 9369 9371
mp 9365 9366 9372
+ 170 6
= 9374 1
s 7
s 8004
= 9377 1
s 9
s 7718
= 9380 195
refl 9379
law 9382
subst 9381 9 7705 7726 9383
= 9377 195
refl 9376
law 9386
subst 9385 7 9 1047 9387
subst 9378 9379 9360 9384 9388
addS 6 1
law 9390
subst 9375 9376 9360 9389 9391
intro 9392
gen 9393
mp 9363 9373 9394
gen 9395
mp 12 9358 9396
intro 9397
+ 0 195
= 9399 195
imp 3 9400
all 9401
+ 0 0
= 9403 0
ind 3
add0 0
law 9406
mp 9404 9405 9407
+ 0 6
= 9409 1
s 2
s 7001
= 9412 195
refl 9411
law 9414
subst 9413 2 1 1047 9415
addS 0 1
law 9417
subst 9410 9411 195 9416 9418
intro 9419
gen 9420
mp 9402 9408 9421
mp 4 9398 9422"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 11
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 7
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 7
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 6
theorem result6 : part6.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part6.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 11 result3
    (link Peanis.Theory.pa target part3.rest 7 result4
    (link Peanis.Theory.pa target part4.rest 7 result5
    (link Peanis.Theory.pa target part5.rest 6 result6 bodyOk)))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, ((((n3 * n1) + (n0 * n6)) = ((n3 * n2) + (n0 * n7))) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((n4 * n6) = n0) → False)) → False) → (((((∀ n6 : Nat, (((n4 * n6) = n3) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n3) → False)) → False) → ((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False)))) → False)) → False) → False)) → False) → (((((n4 = 0) → (n5 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n4) → False)) → False) → ((((n4 * n5) + n6) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n1 + (n5 * n6)) = (n2 + (n5 * n7))) → False)) → False) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n0)) → ((∃ n6 : Nat, (∃ n7 : Nat, (((n3 * n1) + (n0 * n6)) = ((n3 * n2) + (n0 * n7))))) → (((∃ n6 : Nat, ((n4 * n6) = n0)) ∧ ((∃ n6 : Nat, ((n4 * n6) = n3)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n3)) → (∃ n7 : Nat, ((n6 * n7) = n4))))))) → ((((n4 = 0) → (n5 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n4)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n4)) ∧ (((n4 * n5) + n6) = n0))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n1 + (n5 * n6)) = (n2 + (n5 * n7))))))))))))))) :=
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
