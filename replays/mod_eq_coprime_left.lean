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
v n4
v n1
* 1 2
+ 0 3
v n2
v n0
* 1 6
+ 5 7
= 4 8
bot
imp 9 10
all 11
imp 12 10
imp 13 10
all 14
imp 15 10
* 2 6
= 17 0
imp 18 10
all 19
imp 20 10
= 17 1
imp 22 10
all 23
imp 24 10
z
s 26
= 6 27
imp 25 28
imp 21 29
all 30
= 17 5
imp 32 10
all 33
imp 34 10
imp 35 29
all 36
imp 31 37
imp 37 31
imp 39 10
imp 38 40
imp 41 10
imp 16 42
all 43
all 44
all 45"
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
* 6 1
* 5 1
+ 52 1
= 51 53
all 54
all 55
* 1 5
= 52 57
all 58
all 59
* 17 8
* 17 5
* 17 1
+ 62 63
= 61 64
all 65
all 66
all 67
* 18 1
+ 63 52
= 69 70
all 71
all 72
all 73
* 62 1
* 17 52
= 75 76
all 77
all 78
all 79
= 52 0
bot
imp 81 82
all 83
imp 84 82
all 85
= 8 5
imp 87 82
all 88
imp 89 82
all 90
= 2 5
imp 92 82
all 93
imp 94 82
all 95
= 5 1
= 25 5
imp 98 82
all 99
imp 100 82
imp 97 101
all 102
all 103
v n3
+ 105 1
= 106 17
imp 107 82
all 108
imp 109 82
= 106 5
imp 111 82
all 112
imp 113 82
imp 101 114
imp 110 115
all 116
all 117
all 118
v n4
+ 120 1
= 121 105
imp 122 82
all 123
imp 124 82
* 120 17
+ 126 1
* 105 5
= 127 128
imp 129 82
all 130
imp 131 82
imp 101 132
imp 125 133
all 134
all 135
all 136
all 137
+ 105 5
+ 139 1
= 140 18
imp 141 82
all 142
imp 143 82
imp 144 110
all 145
all 146
all 147
s 17
+ 149 1
= 150 6
imp 151 82
all 152
imp 153 82
imp 101 154
all 155
all 156
= 7 5
imp 158 82
all 159
imp 160 82
imp 161 82
all 162
= 1 0
imp 164 82
s 1
= 5 166
imp 167 82
all 168
imp 169 82
imp 165 170
all 171
imp 101 82
= 8 17
imp 174 82
all 175
imp 176 82
imp 173 177
all 178
all 179
imp 97 82
= 150 5
imp 182 82
all 183
imp 184 82
imp 181 185
imp 101 186
all 187
all 188
imp 177 97
imp 101 190
all 191
all 192
= 8 0
imp 194 82
all 195
imp 196 82
imp 197 164
all 198
* 105 1
= 200 17
imp 201 82
all 202
imp 203 82
= 200 18
imp 205 82
all 206
imp 207 82
= 200 5
imp 209 82
all 210
imp 211 82
imp 208 212
imp 204 213
all 214
all 215
all 216
imp 208 204
imp 212 218
all 219
all 220
all 221
+ 17 128
+ 0 200
= 223 224
imp 225 82
all 226
imp 227 82
imp 228 82
all 229
imp 230 82
= 63 5
imp 232 82
all 233
imp 234 82
imp 231 235
all 236
all 237
v n5
* 239 5
+ 120 240
* 239 1
+ 105 242
= 241 243
imp 244 82
all 245
imp 246 82
imp 247 82
all 248
imp 249 82
+ 105 240
+ 17 242
= 251 252
imp 253 82
all 254
imp 255 82
imp 256 82
all 257
imp 258 82
= 241 252
imp 260 82
all 261
imp 262 82
imp 263 82
all 264
imp 265 82
imp 259 266
imp 250 267
all 268
all 269
all 270
all 271
* 120 5
+ 105 273
* 120 1
+ 17 275
= 274 276
imp 277 82
all 278
imp 279 82
imp 280 82
all 281
imp 282 82
+ 17 273
+ 105 275
= 284 285
imp 286 82
all 287
imp 288 82
imp 289 82
all 290
imp 291 82
imp 283 292
all 293
all 294
all 295
= 275 105
imp 297 82
all 298
imp 299 82
imp 283 259
imp 300 301
all 302
all 303
all 304
all 305
imp 235 231
all 307
all 308
= 52 105
imp 310 82
all 311
imp 312 82
= 52 120
imp 314 82
all 315
imp 316 82
s 0
= 1 318
imp 317 319
imp 313 320
all 321
= 52 17
imp 323 82
all 324
imp 325 82
imp 326 320
all 327
imp 322 328
imp 283 329
all 330
all 331
all 332
imp 328 322
hyp
= 52 239
imp 336 82
all 337
imp 338 82
imp 339 319
imp 317 340
all 341
imp 326 340
all 343
imp 342 344
imp 266 345
v n6
* 347 5
+ 105 348
* 347 1
+ 17 350
= 349 351
imp 352 82
all 353
imp 354 82
imp 355 82
all 356
imp 357 82
= 52 347
imp 359 82
all 360
imp 361 82
imp 362 319
imp 313 363
all 364
imp 326 363
all 366
imp 365 367
imp 358 368
all 369
spec 332 17 335
spec 370 5 371
spec 346 1 372
mp 283 373 335
mp 322 374 335
intro 375
mp 329 335 376
imp 313 340
all 378
imp 379 344
imp 259 380
spec 370 1 371
spec 381 5 382
+ 17 240
+ 120 242
= 384 385
imp 386 82
all 387
imp 388 82
imp 389 82
all 390
imp 391 82
imp 266 392
+ 17 348
+ 105 350
= 394 395
imp 396 82
all 397
imp 398 82
imp 399 82
all 400
imp 401 82
imp 358 402
all 403
spec 295 17 335
spec 404 5 405
spec 393 1 406
mp 283 407 335
mp 292 383 408
mp 328 409 335
intro 410
mp 334 377 411
intro 412
intro 413
gen 414
gen 415
gen 416
intro 417
spec 341 1 335
+ 120 62
+ 0 63
= 420 421
imp 422 82
all 423
imp 424 82
imp 425 82
all 426
imp 427 82
spec 237 1 335
spec 236 17 429
+ 105 62
= 431 421
imp 432 82
all 433
imp 434 82
imp 435 82
all 436
imp 437 82
+ 105 63
= 420 439
imp 440 82
all 441
imp 442 82
imp 443 82
all 444
imp 445 82
+ 239 128
+ 120 200
= 447 448
imp 449 82
all 450
imp 451 82
imp 452 82
all 453
imp 454 82
+ 120 128
+ 17 200
= 456 457
imp 458 82
all 459
imp 460 82
imp 461 82
all 462
imp 463 82
= 447 457
imp 465 82
all 466
imp 467 82
imp 468 82
all 469
imp 470 82
imp 464 471
imp 455 472
+ 347 273
= 474 285
imp 475 82
all 476
imp 477 82
imp 478 82
all 479
imp 480 82
= 474 276
imp 482 82
all 483
imp 484 82
imp 485 82
all 486
imp 487 82
imp 283 488
imp 481 489
all 490
spec 271 1 335
spec 270 17 492
spec 491 5 493
spec 473 0 494
+ 120 63
= 431 496
imp 497 82
all 498
imp 499 82
imp 500 82
all 501
imp 502 82
= 223 448
imp 504 82
all 505
imp 506 82
imp 507 82
all 508
imp 509 82
imp 464 510
spec 295 1 335
spec 294 5 512
spec 511 17 513
= 251 385
imp 515 82
all 516
imp 517 82
imp 518 82
all 519
imp 520 82
= 63 239
imp 522 82
all 523
imp 524 82
+ 120 348
= 526 351
imp 527 82
all 528
imp 529 82
imp 530 82
all 531
imp 532 82
imp 533 464
imp 525 534
= 200 347
imp 536 82
all 537
imp 538 82
v n7
* 540 5
+ 105 541
* 540 1
+ 17 543
= 542 544
imp 545 82
all 546
imp 547 82
imp 548 82
all 549
imp 550 82
imp 551 283
imp 539 552
all 553
spec 305 1 335
spec 304 105 555
spec 554 5 556
spec 535 17 557
mp 317 558 335
+ 239 348
= 560 351
imp 561 82
all 562
imp 563 82
imp 564 82
all 565
imp 566 82
+ 239 350
= 394 568
imp 569 82
all 570
imp 571 82
imp 572 82
all 573
imp 574 82
imp 567 575
+ 17 541
+ 105 543
= 577 578
imp 579 82
all 580
imp 581 82
imp 582 82
all 583
imp 584 82
imp 551 585
all 586
spec 295 105 335
spec 587 17 588
spec 576 5 589
mp 250 590 335
mp 521 559 591
mp 503 514 592
mp 446 495 593
spec 308 1 335
spec 307 5 595
mp 326 596 335
mp 438 594 597
mp 428 430 598
mp 313 419 599
mp 317 600 335
intro 601
intro 602
gen 603
intro 604
intro 605
gen 606
gen 607
gen 608
mp 333 418 609
intro 610
+ 0 275
= 274 612
imp 613 82
all 614
imp 615 82
imp 616 82
all 617
imp 618 82
* 105 0
+ 17 620
= 621 224
imp 622 82
all 623
imp 624 82
spec 617 0 335
* 17 0
+ 5 627
= 628 421
spec 623 1 335
= 621 1
= 17 1
= 128 1
* 1 17
+ 0 128
= 1 635
= 635 1
+ 0 634
spec 3 634 335
= 635 2
* 1 105
= 200 641
spec 59 17 335
spec 642 1 643
refl 421
law 645
subst 640 63 634 644 646
subst 637 638 634 639 647
subst 636 421 634 648 646
subst 633 634 421 649 644
= 1 128
refl 63
law 652
subst 651 63 5 335 653
subst 632 63 421 650 654
+ 5 0
add0 5
law 657
= 621 25
mul0 17
law 660
refl 628
law 662
subst 659 627 0 661 663
subst 631 656 5 658 664
subst 631 5 421 655 665
mp 629 630 666
intro 667
mp 625 626 668
intro 669
mp 619 335 670
intro 671
gen 672
mp 234 335 673
intro 674
dne 675
intro 676
gen 677
gen 678
mp 309 611 679
intro 680
= 526 395
imp 682 82
all 683
imp 684 82
imp 685 82
all 686
imp 687 82
+ 239 541
+ 120 543
= 689 690
imp 691 82
all 692
imp 693 82
imp 694 82
all 695
imp 696 82
v n8
* 698 5
+ 347 699
* 698 1
+ 239 701
= 700 702
imp 703 82
all 704
imp 705 82
imp 706 82
all 707
imp 708 82
* 105 17
* 540 710
+ 239 711
= 712 690
imp 713 82
all 714
imp 715 82
spec 707 62 335
* 347 62
+ 120 718
* 347 63
+ 105 720
= 719 721
spec 714 63 335
= 712 1
* 347 17
* 725 5
+ 120 726
* 540 105
* 728 17
+ 239 729
= 730 1
+ 239 725
= 732 1
= 526 1
* 725 1
+ 105 735
* 728 5
+ 120 737
= 738 1
* 17 347
* 1 740
+ 741 105
* 540 128
+ 120 743
= 1 744
= 744 1
+ 105 741
+ 1 120
= 121 748
spec 15 105 335
spec 749 741 750
= 744 121
= 743 1
* 347 634
* 5 105
* 540 755
= 756 1
* 1 725
* 5 728
= 759 52
* 1 540
= 543 761
spec 59 347 335
spec 762 17 763
refl 758
law 765
subst 760 725 740 764 766
* 1 347
* 768 17
* 5 540
* 770 1
* 5 543
= 771 772
spec 79 1 335
spec 78 347 774
spec 773 17 775
* 350 17
* 541 105
= 778 641
spec 762 1 763
refl 777
law 781
subst 779 350 768 780 782
= 1 778
* 541 1
* 540 52
= 785 786
* 699 1
* 698 52
= 788 789
all 790
spec 79 347 335
spec 791 1 792
spec 787 17 793
subst 784 777 754 794 782
subst 757 777 769 783 795
subst 757 769 758 776 796
subst 757 758 741 767 797
= 743 543
refl 720
law 800
subst 799 63 634 644 801
subst 753 754 741 798 802
refl 721
law 804
subst 752 720 741 803 805
subst 746 747 742 751 806
subst 745 721 742 807 805
= 738 121
= 737 1
* 740 1
* 105 540
* 812 5
= 813 1
* 17 768
* 105 770
= 816 1
* 634 347
* 755 1
* 5 200
= 819 820
spec 78 17 774
spec 821 347 822
* 63 347
* 128 540
= 825 761
refl 824
law 827
subst 826 63 634 644 828
= 1 825
* 128 1
* 105 52
= 831 832
* 273 1
* 120 52
= 834 835
all 836
spec 79 17 335
spec 837 1 838
spec 833 347 839
subst 830 824 815 840 828
subst 817 824 818 829 841
subst 817 818 741 823 842
* 17 350
* 105 541
= 845 200
refl 844
law 847
subst 846 350 768 780 848
* 812 1
* 105 543
= 850 851
spec 837 347 838
spec 852 1 853
subst 814 844 815 849 854
subst 814 815 741 843 855
= 737 57
refl 735
law 858
subst 857 725 740 764 859
subst 810 811 741 856 860
refl 736
law 862
subst 809 735 741 861 863
subst 739 747 742 751 864
subst 739 742 721 808 865
+ 120 57
= 526 867
= 1 728
refl 725
law 870
subst 869 725 239 335 871
refl 243
law 873
subst 868 239 725 872 874
subst 734 736 721 866 875
subst 733 243 721 876 335
+ 239 634
= 730 878
refl 727
law 880
subst 879 725 239 335 881
subst 731 241 721 877 882
* 5 740
+ 884 120
= 1 730
+ 120 884
+ 239 1
+ 1 239
= 888 889
spec 15 120 335
spec 890 884 891
= 730 888
= 729 1
* 740 5
* 812 17
= 896 1
* 5 347
* 17 898
* 17 540
* 105 900
= 901 1
* 5 17
* 903 347
* 17 105
* 905 1
* 17 200
= 906 907
all 833
spec 79 5 335
spec 909 17 910
spec 908 347 911
* 62 347
* 710 540
= 914 761
spec 642 5 643
refl 913
law 917
subst 915 62 903 916 918
= 1 914
* 710 1
* 105 63
= 921 922
spec 837 5 838
spec 923 347 924
subst 920 913 899 925 918
subst 902 913 904 919 926
subst 902 904 884 912 927
* 17 348
* 540 17
* 105 930
= 931 200
spec 762 5 763
refl 929
law 934
subst 932 348 898 933 935
spec 852 5 853
subst 897 929 899 936 937
subst 897 899 884 928 938
= 729 634
refl 726
law 941
subst 940 725 740 764 942
subst 894 895 884 939 943
subst 893 726 884 944 881
subst 731 887 885 892 945
subst 886 727 885 946 881
= 712 888
= 711 1
* 347 903
* 540 905
= 951 1
* 5 725
* 17 728
= 954 63
refl 953
law 956
subst 955 725 740 764 957
* 898 17
* 900 1
* 17 543
= 960 961
spec 909 347 910
spec 962 17 963
* 348 17
* 930 105
= 966 641
refl 965
law 968
subst 967 348 898 933 969
= 1 966
* 930 1
* 540 63
= 972 973
spec 791 5 792
spec 974 17 975
subst 971 965 950 976 969
subst 952 965 959 970 977
subst 952 959 953 964 978
subst 952 953 884 958 979
= 711 543
refl 718
law 982
subst 981 62 903 916 983
subst 949 950 884 980 984
refl 719
law 986
subst 948 718 884 985 987
subst 724 887 885 892 988
subst 724 885 727 947 989
subst 724 727 721 883 990
mp 722 723 991
intro 992
mp 716 717 993
intro 994
mp 709 335 995
intro 996
gen 997
mp 246 335 998
intro 999
dne 1000
mp 697 335 1001
intro 1002
gen 1003
mp 249 335 1004
intro 1005
dne 1006
mp 688 335 1007
intro 1008
gen 1009
mp 299 335 1010
intro 1011
dne 1012
intro 1013
intro 1014
gen 1015
gen 1016
gen 1017
gen 1018
mp 306 681 1019
intro 1020
= 526 568
imp 1022 82
all 1023
imp 1024 82
imp 1025 82
all 1026
imp 1027 82
spec 1026 1 335
= 276 274
spec 516 5 335
* 239 17
+ 120 1032
= 1 1033
refl 274
law 1035
subst 1034 274 276 335 1036
mp 1030 1031 1037
intro 1038
mp 518 1029 1039
intro 1040
mp 1028 335 1041
intro 1042
gen 1043
mp 279 335 1044
intro 1045
dne 1046
mp 521 335 1047
intro 1048
gen 1049
mp 282 335 1050
intro 1051
dne 1052
intro 1053
gen 1054
gen 1055
gen 1056
mp 296 1021 1057
intro 1058
= 560 395
imp 1060 82
all 1061
imp 1062 82
imp 1063 82
all 1064
imp 1065 82
+ 347 541
= 1067 690
imp 1068 82
all 1069
imp 1070 82
imp 1071 82
all 1072
imp 1073 82
+ 540 699
= 1075 702
imp 1076 82
all 1077
imp 1078 82
imp 1079 82
all 1080
imp 1081 82
v n9
* 1083 5
+ 698 1084
* 1083 1
+ 347 1086
= 1085 1087
imp 1088 82
all 1089
imp 1090 82
imp 1091 82
all 1092
imp 1093 82
+ 120 17
* 698 1095
+ 540 1096
= 1097 702
imp 1098 82
all 1099
imp 1100 82
spec 1092 139 335
* 540 139
+ 347 1103
* 540 25
+ 120 1105
= 1104 1106
spec 1099 25 335
= 1097 1
+ 347 728
+ 1110 541
* 698 120
+ 540 1112
* 698 17
+ 1113 1114
= 1115 1
+ 239 930
+ 1117 541
* 698 105
+ 347 1119
+ 1120 1114
= 1121 1
+ 689 930
+ 347 1114
+ 1124 1119
= 1125 1
+ 690 930
+ 239 699
+ 1128 1119
= 1129 1
+ 900 120
+ 761 1131
* 698 139
+ 239 1133
= 1 1134
= 1134 1
+ 761 900
+ 120 1137
* 5 698
* 105 698
+ 1139 1140
+ 239 1141
= 1142 1
+ 120 900
+ 761 1144
+ 239 1140
+ 1139 1146
+ 1139 1
= 1147 1148
spec 890 900 891
refl 1145
law 1151
subst 1149 1144 1131 1150 1152
+ 239 1148
+ 1139 888
= 1154 1155
+ 347 8
+ 347 1
+ 5 1158
= 1157 1159
all 1160
spec 34 120 335
spec 1161 761 1162
spec 1156 900 1163
subst 1143 1145 1132 1153 1164
= 1134 888
= 1133 1
* 540 42
+ 5 105
* 698 1169
= 1170 1
+ 543 930
+ 699 1119
= 1173 1
+ 761 930
+ 1139 1119
= 1176 1148
* 1 698
= 701 1178
spec 59 540 335
spec 1179 17 1180
refl 1175
law 1182
subst 1177 930 900 1181 1183
+ 1 1119
= 1173 1185
spec 1179 1 1180
refl 1172
law 1188
subst 1186 543 761 1187 1189
subst 1174 1175 1137 1184 1190
* 698 8
+ 699 701
= 1192 1193
* 1083 8
+ 1084 1086
= 1195 1196
all 1197
spec 67 540 335
spec 1198 1 1199
spec 1194 17 1200
subst 1171 1172 1137 1191 1201
= 1133 701
+ 1 105
= 106 1204
spec 15 17 335
spec 1205 1 1206
refl 1105
law 1208
subst 1203 25 42 1207 1209
subst 1167 1168 1137 1202 1210
refl 1106
law 1212
subst 1166 1105 1137 1211 1213
subst 1136 1138 1132 1165 1214
subst 1135 1106 1132 1215 1213
+ 761 120
+ 1217 900
+ 1139 239
+ 1219 1140
= 1220 1
+ 1219 1
= 1222 1155
* 17 1083
+ 1224 5
+ 1225 1
+ 1224 8
= 1226 1227
all 1228
spec 23 761 335
spec 1229 120 1230
spec 1223 900 1231
subst 1221 1145 1132 1153 1232
+ 1217 930
+ 1219 1119
= 1235 1222
refl 1234
law 1237
subst 1236 930 900 1181 1238
= 1129 1185
= 1128 1
+ 120 761
spec 890 761 891
= 1128 888
refl 690
law 1245
subst 1244 543 761 1187 1246
subst 1241 1242 1217 1243 1247
refl 1127
law 1249
subst 1240 690 1217 1248 1250
subst 1130 1234 1218 1239 1251
subst 1130 1218 1132 1233 1252
subst 1130 1132 1106 1216 1253
= 1125 1185
refl 1123
law 1256
subst 1255 689 690 335 1257
subst 1126 1127 1106 1254 1258
+ 900 239
+ 770 1260
= 1 1125
+ 770 239
+ 1263 900
* 17 698
+ 1265 347
+ 1266 1140
= 1267 1
+ 239 900
+ 770 1269
+ 347 1140
+ 1265 1271
+ 1265 1
= 1272 1273
+ 1 347
= 1158 1275
spec 15 239 335
spec 1276 900 1277
refl 1270
law 1279
subst 1274 1269 1260 1278 1280
+ 1266 1
+ 1265 1158
= 1282 1283
* 105 1083
+ 1285 5
+ 1286 1
+ 1285 8
= 1287 1288
all 1289
spec 23 770 335
spec 1290 239 1291
spec 1284 900 1292
subst 1268 1270 1261 1281 1293
+ 1263 930
+ 1266 1119
= 1296 1282
refl 1295
law 1298
subst 1297 930 900 1181 1299
= 1124 1
+ 239 770
spec 1276 770 1277
= 1124 1158
spec 1179 5 1180
refl 689
law 1306
subst 1304 541 770 1305 1307
subst 1301 1302 1263 1303 1308
subst 1255 689 1263 1309 1257
subst 1126 1295 1264 1300 1310
subst 1126 1264 1261 1294 1311
subst 1262 1123 1261 1312 1257
+ 1260 770
+ 1140 347
+ 1315 1265
= 1316 1
+ 900 1263
+ 1140 1273
+ 1140 1
+ 1265 1320
= 1319 1321
* 120 1083
+ 1323 8
+ 1323 1
+ 5 1325
= 1324 1326
all 1327
spec 34 900 335
spec 1328 770 1329
spec 1322 239 1330
+ 900 1302
+ 347 1265
+ 1140 1333
= 1334 1320
refl 1332
law 1336
subst 1335 1302 1263 1303 1337
+ 1315 1
+ 1140 1158
= 1339 1340
+ 1323 5
+ 1342 1
= 1343 1324
all 1344
spec 23 900 335
spec 1345 239 1346
spec 1341 770 1347
subst 1317 1332 1318 1338 1348
subst 1317 1318 1261 1331 1349
+ 1260 541
+ 1315 1114
= 1352 1339
refl 1351
law 1354
subst 1353 541 770 1305 1355
+ 1 1114
= 1121 1357
= 1120 1
= 1120 1158
refl 1117
law 1361
subst 1360 930 900 1181 1362
subst 1359 1269 1260 1278 1363
refl 1118
law 1365
subst 1358 1117 1260 1364 1366
subst 1122 1351 1314 1356 1367
subst 1122 1314 1261 1350 1368
subst 1122 1261 1123 1313 1369
subst 1122 1123 1106 1259 1370
= 1115 1357
refl 1111
law 1373
subst 1372 1110 1117 335 1374
subst 1116 1118 1106 1371 1375
+ 812 347
+ 770 1377
= 1 1115
+ 1377 770
* 120 698
+ 1381 540
+ 1382 1265
= 1383 1
+ 770 347
+ 812 1385
+ 1381 1273
+ 1381 1
+ 1265 1388
= 1387 1389
* 239 1083
+ 1391 8
+ 1391 1
+ 5 1393
= 1392 1394
all 1395
spec 34 812 335
spec 1396 770 1397
spec 1390 347 1398
+ 347 770
+ 812 1400
+ 540 1265
+ 1381 1402
= 1403 1388
+ 540 1
+ 1 540
= 1405 1406
spec 15 347 335
spec 1407 770 1408
refl 1401
law 1410
subst 1404 1400 1385 1409 1411
+ 1382 1
+ 1381 1405
= 1413 1414
+ 1391 5
+ 1416 1
= 1417 1392
all 1418
spec 23 812 335
spec 1419 347 1420
spec 1415 770 1421
subst 1384 1401 1386 1412 1422
subst 1384 1386 1378 1399 1423
+ 1377 541
+ 1382 1114
= 1426 1413
refl 1425
law 1428
subst 1427 541 770 1305 1429
= 1113 1
+ 347 812
spec 1407 812 1408
= 1113 1405
spec 1179 105 1180
refl 1110
law 1436
subst 1434 728 812 1435 1437
subst 1431 1432 1377 1433 1438
subst 1372 1110 1377 1439 1374
subst 1116 1425 1380 1430 1440
subst 1116 1380 1378 1424 1441
subst 1379 1111 1378 1442 1374
+ 770 812
+ 347 1444
+ 1265 1381
+ 540 1446
= 1447 1
+ 770 1432
+ 540 1381
+ 1265 1450
= 1451 1273
refl 1449
law 1453
subst 1452 1432 1377 1433 1454
+ 540 1273
+ 1265 1405
= 1456 1457
+ 698 8
+ 698 1
+ 5 1460
= 1459 1461
all 1462
spec 34 347 335
spec 1463 770 1464
spec 1458 812 1465
subst 1448 1449 1378 1455 1466
= 1097 1405
= 1096 1
* 540 1169
+ 17 120
* 698 1471
= 1472 1
+ 541 728
+ 1114 1112
= 1475 1
+ 770 728
+ 1265 1112
= 1478 1273
refl 1477
law 1480
subst 1479 728 812 1435 1481
+ 1 1112
= 1475 1483
refl 1474
law 1485
subst 1484 541 770 1305 1486
subst 1476 1477 1444 1482 1487
* 698 25
+ 1114 701
= 1489 1490
spec 1198 5 1199
spec 1491 105 1492
subst 1473 1474 1444 1488 1493
= 1096 701
spec 749 5 750
refl 1103
law 1497
subst 1495 139 1169 1496 1498
subst 1469 1470 1444 1494 1499
refl 1104
law 1501
subst 1468 1103 1444 1500 1502
subst 1109 1445 1378 1467 1503
subst 1109 1378 1111 1443 1504
subst 1109 1111 1106 1376 1505
mp 1107 1108 1506
intro 1507
mp 1101 1102 1508
intro 1509
mp 1094 335 1510
intro 1511
gen 1512
mp 693 335 1513
intro 1514
dne 1515
mp 1082 335 1516
intro 1517
gen 1518
mp 696 335 1519
intro 1520
dne 1521
mp 1074 335 1522
intro 1523
gen 1524
mp 246 335 1525
intro 1526
dne 1527
mp 1066 335 1528
intro 1529
gen 1530
mp 249 335 1531
intro 1532
dne 1533
intro 1534
intro 1535
gen 1536
gen 1537
gen 1538
gen 1539
mp 272 1059 1540
intro 1541
+ 105 126
= 275 1543
imp 1544 82
all 1545
imp 1546 82
= 275 126
imp 1548 82
all 1549
imp 1550 82
= 242 5
imp 1552 82
all 1553
imp 1554 82
+ 120 5
= 242 1556
imp 1557 82
all 1558
imp 1559 82
= 242 120
imp 1561 82
all 1562
imp 1563 82
imp 1560 1564
imp 1555 1565
= 350 5
imp 1567 82
all 1568
imp 1569 82
= 350 18
imp 1571 82
all 1572
imp 1573 82
= 350 17
imp 1575 82
all 1576
imp 1577 82
imp 1574 1578
imp 1570 1579
all 1580
spec 221 105 335
spec 1581 17 1582
spec 1566 128 1583
= 128 128
spec 1549 5 335
refl 128
law 1587
mp 1585 1586 1588
intro 1589
mp 1551 1584 1590
= 200 223
spec 1545 1 335
= 273 1
= 1 1543
refl 223
law 1596
subst 1595 223 224 335 1597
+ 0 273
= 1 1599
= 1599 1
+ 0 641
spec 3 641 335
= 1599 2
* 1 120
= 275 1605
spec 59 105 335
spec 1606 1 1607
refl 224
law 1609
subst 1604 200 641 1608 1610
subst 1601 1602 641 1603 1611
subst 1600 224 641 1612 1610
subst 1594 641 224 1613 1608
subst 1594 224 223 1598 1614
mp 1592 1593 1615
intro 1616
mp 1547 1591 1617
mp 300 335 1618
intro 1619
gen 1620
mp 227 335 1621
intro 1622
dne 1623
mp 204 335 1624
intro 1625
gen 1626
mp 230 335 1627
intro 1628
dne 1629
intro 1630
gen 1631
gen 1632
mp 238 1542 1633
intro 1634
+ 5 17
= 200 1636
imp 1637 82
all 1638
imp 1639 82
= 275 17
imp 1641 82
all 1642
imp 1643 82
= 275 18
imp 1645 82
all 1646
imp 1647 82
= 275 5
imp 1649 82
all 1650
imp 1651 82
imp 1648 1652
imp 1644 1653
= 242 17
imp 1655 82
all 1656
imp 1657 82
= 242 18
imp 1659 82
all 1660
imp 1661 82
imp 1662 1555
imp 1658 1663
all 1664
spec 216 17 335
spec 1665 1 1666
spec 1654 5 1667
mp 212 1668 335
= 25 42
spec 15 5 335
spec 1670 1 1671
subst 1652 8 13 1672 335
mp 1640 1669 1673
intro 1674
intro 1675
gen 1676
gen 1677
gen 1678
mp 222 1635 1679
intro 1680
+ 105 17
= 275 1682
imp 1683 82
all 1684
= 242 105
imp 1686 82
all 1687
imp 1688 82
+ 120 105
+ 1690 1
= 1691 120
imp 1692 82
all 1693
imp 1694 82
= 17 0
= 1 105
refl 17
law 1698
subst 1697 17 0 335 1699
spec 85 120 335
subst 1570 0 17 1700 1701
intro 1702
= 106 0
imp 1704 82
all 1705
imp 1706 82
spec 198 17 335
+ 105 120
+ 1709 1
+ 0 120
= 1710 1711
imp 1712 82
all 1713
imp 1714 82
+ 1556 1
+ 0 5
= 1716 1717
imp 1718 82
all 1719
imp 1720 82
= 121 0
imp 1722 82
all 1723
imp 1724 82
imp 1721 1725
+ 239 5
+ 1727 1
= 1728 18
imp 1729 82
all 1730
imp 1731 82
= 888 17
imp 1733 82
all 1734
imp 1735 82
imp 1732 1736
all 1737
spec 147 17 335
spec 1738 0 1739
spec 1726 105 1740
= 1691 1711
imp 1742 82
all 1743
imp 1744 82
= 1710 1690
imp 1746 82
all 1747
imp 1748 82
+ 120 239
+ 1750 1
+ 239 120
= 1751 1752
imp 1753 82
all 1754
imp 1755 82
+ 1752 1
= 1757 5
imp 1758 82
all 1759
imp 1760 82
= 1751 5
imp 1762 82
all 1763
imp 1764 82
imp 1761 1765
imp 1756 1766
+ 0 105
+ 239 347
+ 1769 1
= 1770 17
imp 1771 82
all 1772
imp 1773 82
= 1770 5
imp 1775 82
all 1776
imp 1777 82
imp 101 1778
imp 1774 1779
all 1780
+ 17 105
spec 118 1782 335
spec 1781 1682 1783
spec 1767 1768 1784
= 1782 1682
= 1709 1
imp 1787 1765
spec 103 1782 335
spec 1788 1682 1789
= 1 1690
spec 749 17 750
refl 1682
law 1793
subst 1791 1682 1782 1792 1794
mp 1786 1790 1795
mp 1749 1785 1796
= 121 1711
imp 1798 82
all 1799
imp 1800 82
= 1757 239
imp 1802 82
all 1803
imp 1804 82
= 888 5
imp 1806 82
all 1807
imp 1808 82
imp 1809 1761
imp 1805 1810
+ 347 239
+ 1812 1
= 1813 17
imp 1814 82
all 1815
imp 1816 82
= 1813 5
imp 1818 82
all 1819
imp 1820 82
imp 101 1821
imp 1817 1822
all 1823
spec 118 1682 335
spec 1824 105 1825
spec 1811 1768 1826
mp 1695 1827 335
= 105 1768
= 120 1
imp 1830 1809
spec 103 105 335
spec 1831 1768 1832
= 1 1711
spec 3 105 335
refl 1768
law 1836
subst 1834 1768 105 1835 1837
mp 1829 1833 1838
mp 1801 1828 1839
mp 1745 1797 1840
mp 1715 1741 1841
mp 1707 1708 1842
mp 1696 1703 1843
intro 1844
+ 240 1
= 1846 120
imp 1847 82
all 1848
imp 1849 82
= 1691 240
imp 1851 82
all 1852
imp 1853 82
= 1757 725
imp 1855 82
all 1856
imp 1857 82
+ 725 1
= 1859 5
imp 1860 82
all 1861
imp 1862 82
imp 1863 1761
imp 1858 1864
spec 1824 275 1825
spec 1865 105 1866
= 1682 275
= 1690 1
imp 1869 1761
spec 103 1682 335
spec 1870 275 1871
= 1 240
refl 275
law 1874
subst 1873 275 1682 335 1875
mp 1868 1872 1876
mp 1854 1867 1877
+ 1032 1
= 1879 120
imp 1880 82
all 1881
imp 1882 82
= 1846 1032
imp 1884 82
all 1885
imp 1886 82
* 347 105
= 1859 1888
imp 1889 82
all 1890
imp 1891 82
+ 1888 1
= 1893 5
imp 1894 82
all 1895
imp 1896 82
imp 1897 1863
imp 1892 1898
+ 728 1
= 1900 17
imp 1901 82
all 1902
imp 1903 82
= 1900 5
imp 1905 82
all 1906
imp 1907 82
imp 101 1908
imp 1904 1909
all 1910
spec 118 275 335
spec 1911 273 1912
spec 1899 105 1913
= 888 239
imp 1915 82
all 1916
imp 1917 82
= 1158 347
imp 1919 82
all 1920
imp 1921 82
= 1859 348
imp 1923 82
all 1924
imp 1925 82
imp 101 1926
imp 1922 1927
= 1405 540
imp 1929 82
all 1930
imp 1931 82
+ 930 1
= 1933 541
imp 1934 82
all 1935
imp 1936 82
imp 101 1937
imp 1932 1938
all 1939
= 1460 105
imp 1941 82
all 1942
imp 1943 82
+ 1114 1
= 1945 128
imp 1946 82
all 1947
imp 1948 82
imp 101 1949
imp 1944 1950
all 1951
all 1952
spec 137 120 335
spec 1953 120 1954
spec 1940 1 1955
spec 1928 5 1956
spec 90 120 335
mp 1918 1957 1958
imp 114 82
= 8 105
imp 1961 82
all 1962
imp 1963 82
imp 1960 1964
spec 179 5 335
spec 1965 1 1966
mp 173 1967 335
mp 177 1959 1968
mp 1887 1914 1969
= 273 105
= 1032 1
imp 1972 1897
spec 103 273 335
spec 1973 105 1974
mp 1971 1975 335
mp 1883 1970 1976
mp 1850 1878 1977
mp 1695 1845 1978
mp 1689 335 1979
intro 1980
= 350 120
imp 1982 82
all 1983
imp 1984 82
spec 1983 1 335
= 385 1690
+ 1 348
= 1988 748
= 348 120
imp 1989 1990
+ 1 930
= 1992 13
= 930 5
imp 1993 1994
all 1995
spec 46 242 335
spec 1996 105 1997
spec 1991 120 1998
= 560 1
+ 1032 242
+ 1888 348
= 2002 1
* 239 25
* 347 139
= 2005 1
= 2005 350
refl 2004
law 2008
subst 2007 25 5 335 2009
subst 2006 240 1690 335 2010
= 1 2005
* 347 106
+ 1888 350
= 2013 2014
* 540 8
+ 541 543
= 2016 2017
all 2018
spec 67 239 335
spec 2019 17 2020
spec 2015 1 2021
subst 2012 2004 2001 2022 2009
subst 2003 2004 1690 2011 2023
= 560 1988
= 1 1888
refl 1032
law 2027
subst 2026 1032 120 335 2028
refl 385
law 2030
subst 2025 120 1032 2029 2031
subst 2000 2001 1690 2024 2032
mp 1987 1999 2033
mp 1686 1986 2034
intro 2035
mp 1985 335 2036
intro 2037
gen 2038
mp 100 335 2039
intro 2040
dne 2041
mp 1689 335 2042
intro 2043
mp 173 1981 2044
intro 2045
dne 2046
mp 1689 335 2047
intro 2048
gen 2049
mp 1685 335 2050
intro 2051
dne 2052
mp 1644 335 2053
intro 2054
gen 2055
mp 203 335 2056
intro 2057
dne 2058
intro 2059
intro 2060
gen 2061
gen 2062
gen 2063
mp 217 1681 2064
intro 2065
spec 192 1 335
spec 191 0 2067
mp 197 2068 335
spec 95 1 335
mp 95 2069 2070
intro 2071
gen 2072
mp 199 2066 2073
intro 2074
= 150 17
imp 2076 82
all 2077
imp 2078 82
spec 162 5 335
s 105
+ 2081 1
= 2082 17
imp 2083 82
all 2084
imp 2085 82
= 2082 5
imp 2087 82
all 2088
imp 2089 82
imp 101 2090
imp 2086 2091
s 120
+ 2093 1
= 2094 17
imp 2095 82
all 2096
imp 2097 82
= 2094 5
imp 2099 82
all 2100
imp 2101 82
imp 101 2102
imp 2098 2103
all 2104
spec 118 6 335
spec 2105 1 2106
spec 2092 5 2107
imp 632 82
imp 2109 2090
imp 114 2110
spec 188 5 335
spec 2111 1 2112
mp 101 2113 335
mp 181 2114 335
mp 185 2108 2115
mp 177 2116 335
mp 2079 2080 2117
intro 2118
dne 2119
intro 2120
intro 2121
gen 2122
gen 2123
mp 193 2075 2124
intro 2125
spec 171 1 335
mp 165 2127 335
= 2094 105
imp 2129 82
all 2130
imp 2131 82
spec 2130 1 335
+ 2093 5
= 2134 1
= 1 1095
refl 139
law 2137
subst 2136 139 17 335 2138
subst 1697 17 139 2139 1699
= 2134 121
= 1 17
refl 5
law 2143
subst 2142 5 166 335 2144
+ 318 1204
+ 105 166
+ 120 6
= 1 2148
= 2148 1
+ 318 1
+ 105 2151
+ 318 5
+ 120 2153
= 2154 1
+ 318 106
+ 318 1556
= 2157 2151
spec 749 1 750
refl 2156
law 2160
subst 2158 106 1204 2159 2161
+ 120 2151
+ 318 121
= 2163 2164
+ 239 8
+ 5 888
= 2166 2167
all 2168
spec 34 105 335
spec 2169 318 2170
spec 2165 1 2171
subst 2155 2156 2146 2162 2172
= 2148 121
= 6 1
+ 1 318
spec 15 1 335
spec 14 318 2177
+ 5 318
= 1 2179
= 2179 1
+ 1 0
s 2182
s 656
= 2184 166
add0 1
law 2186
refl 2183
law 2188
subst 2185 2182 1 2187 2189
addS 1 0
law 2191
subst 2181 2183 166 2190 2192
refl 2176
law 2194
subst 2180 2176 166 2193 2195
subst 2175 2176 2151 2178 2196
refl 2147
law 2198
subst 2174 166 2151 2197 2199
subst 2150 2152 2146 2173 2200
subst 2149 2147 2146 2201 2199
+ 318 105
+ 2203 1
+ 318 120
+ 2205 5
= 2206 1
+ 2205 1
= 2208 2164
+ 2153 1
+ 318 8
= 2210 2211
all 2212
spec 23 318 335
spec 2213 105 2214
spec 2209 1 2215
subst 2207 2156 2146 2162 2216
= 2134 13
= 2093 1
+ 105 318
spec 749 318 750
+ 120 318
= 1 2222
= 2222 1
+ 105 0
s 2225
+ 120 0
s 2227
= 2228 166
add0 105
law 2230
refl 2226
law 2232
subst 2229 2225 105 2231 2233
addS 105 0
law 2235
subst 2224 2226 2081 2234 2236
refl 2220
law 2238
subst 2223 2220 2081 2237 2239
subst 2219 2220 2203 2221 2240
refl 2082
law 2242
subst 2218 2081 2203 2241 2243
subst 2135 2204 2146 2217 2244
subst 2135 2146 2147 2202 2245
subst 2141 166 5 2145 2246
subst 2135 139 17 2140 2247
mp 2083 2133 2248
intro 2249
mp 2132 335 2250
intro 2251
gen 2252
mp 169 2128 2253
intro 2254
dne 2255
mp 2086 335 2256
intro 2257
= 105 1
= 105 106
= 1 5
refl 1
law 2262
subst 2261 1 0 335 2263
= 1 2225
+ 17 0
add0 17
law 2267
refl 2266
law 2269
subst 2265 2266 17 2268 2270
subst 2260 0 1 2264 2271
subst 2259 25 5 335 2272
mp 37 335 2273
intro 2274
dne 2275
mp 2086 335 2276
intro 2277
mp 165 2258 2278
intro 2279
dne 2280
mp 2086 335 2281
intro 2282
gen 2283
mp 100 335 2284
intro 2285
dne 2286
intro 2287
intro 2288
gen 2289
gen 2290
mp 189 2126 2291
intro 2292
imp 185 82
= 8 149
imp 2295 82
all 2296
imp 2297 82
imp 2294 2298
all 2299
imp 179 2300
all 2301
imp 95 82
imp 2303 197
all 2304
ind 179
mp 95 335 2070
intro 2307
dne 2308
intro 2309
gen 2310
mp 2305 2306 2311
= 25 2081
imp 2313 82
all 2314
imp 2315 82
= 8 2093
imp 2317 82
all 2318
imp 2319 82
spec 156 1 335
spec 155 17 2321
= 121 5
imp 2323 82
all 2324
imp 2325 82
imp 2326 82
= 8 120
imp 2328 82
all 2329
imp 2330 82
imp 2327 2331
spec 2332 1 335
= 2094 6
imp 2334 82
all 2335
imp 2336 82
imp 2326 2337
spec 156 17 335
spec 2338 1 2339
mp 114 2340 335
subst 2102 166 5 2145 2341
mp 2086 335 2342
intro 2343
mp 1960 2333 2344
mp 1964 2322 2345
subst 2320 166 5 2145 2346
mp 2316 335 2347
intro 2348
gen 2349
mp 169 2128 2350
intro 2351
dne 2352
mp 2298 335 2353
intro 2354
= 8 2081
imp 2356 82
all 2357
imp 2358 82
spec 95 6 335
subst 2359 0 1 2264 2360
mp 2298 335 2361
intro 2362
mp 165 2355 2363
intro 2364
dne 2365
intro 2366
gen 2367
intro 2368
gen 2369
mp 2302 2312 2370
mp 180 2293 2371
intro 2372
= 166 0
imp 2374 82
= 6 166
imp 2376 82
all 2377
imp 2378 82
imp 2375 2379
imp 171 2380
all 2381
= 0 0
imp 2383 82
= 0 166
imp 2385 82
all 2386
imp 2387 82
imp 2384 2388
ind 171
refl 0
law 2391
mp 2383 335 2392
intro 2393
dne 2394
intro 2395
mp 2389 2390 2396
= 166 166
spec 2377 1 335
refl 166
law 2400
mp 2398 2399 2401
intro 2402
intro 2403
intro 2404
gen 2405
mp 2382 2397 2406
mp 172 2373 2407
intro 2408
nz 1
law 2410
+ 5 166
= 2412 656
+ 1 6
= 2414 2182
= 6 0
imp 2415 2416
+ 1 149
= 2418 13
= 149 5
imp 2419 2420
all 2421
spec 46 166 335
spec 2422 0 2423
spec 2417 5 2424
+ 17 6
= 2426 1
+ 149 5
= 2428 1
= 1 2266
refl 656
law 2431
subst 2430 656 5 658 2432
subst 2429 5 656 2433 335
+ 318 13
= 1 2428
+ 318 17
+ 2437 5
= 2438 1
+ 318 18
= 2440 2151
refl 2211
law 2442
subst 2441 8 13 1672 2443
+ 2437 1
+ 318 25
= 2445 2446
spec 2213 5 2214
spec 2447 1 2448
subst 2439 2211 2435 2444 2449
= 2428 13
= 149 1
spec 1670 318 1671
+ 17 318
= 1 2454
= 2454 1
s 2266
= 2457 166
refl 2184
law 2459
subst 2458 656 5 658 2460
addS 5 0
law 2462
subst 2456 2184 6 2461 2463
refl 2179
law 2465
subst 2455 2179 6 2464 2466
subst 2452 2179 2153 2453 2467
refl 7
law 2469
subst 2451 6 2153 2468 2470
subst 2429 2210 2435 2450 2471
subst 2436 7 2435 2472 2470
+ 5 2151
+ 17 2153
= 2475 1
+ 17 2151
= 2477 2446
+ 105 8
+ 5 106
= 2479 2480
all 2481
spec 34 5 335
spec 2482 318 2483
spec 2478 1 2484
subst 2476 2211 2435 2444 2485
= 2426 25
refl 2412
law 2488
subst 2487 166 2151 2197 2489
subst 2427 2474 2435 2486 2490
subst 2427 2435 7 2473 2491
subst 2427 7 656 2434 2492
mp 2413 2425 2493
mp 2374 2411 2494
mp 82 335 2495
intro 2496
gen 2497
mp 160 335 2498
intro 2499
dne 2500
intro 2501
gen 2502
mp 163 2409 2503
intro 2504
= 2082 149
imp 2506 82
all 2507
imp 2508 82
spec 2507 1 335
+ 2081 5
= 2511 166
= 1 139
refl 25
law 2514
subst 2513 25 5 335 2515
subst 2142 5 25 2516 2144
= 2511 1
+ 318 42
s 25
s 139
= 1 2521
= 2521 1
+ 42 318
+ 1169 318
= 2525 1
+ 1 2437
= 2474 2211
spec 34 1 335
spec 33 318 2529
spec 2528 17 2530
+ 1 2454
+ 5 2220
= 2533 8
spec 1205 318 1206
refl 2532
law 2536
subst 2534 2454 2437 2535 2537
+ 1169 1
= 2539 2480
spec 23 1 335
spec 22 17 2541
spec 2540 318 2542
subst 2526 2532 2527 2538 2543
subst 2526 2527 2519 2531 2544
s 42
= 1 2525
+ 42 0
s 2548
+ 1169 0
s 2550
= 2551 166
add0 42
law 2553
refl 2549
law 2555
subst 2552 2548 42 2554 2556
addS 42 0
law 2558
subst 2526 2549 2546 2557 2559
refl 2524
law 2561
subst 2547 2524 2546 2560 2562
= 2521 166
refl 2520
law 2565
subst 2564 25 42 1207 2566
subst 2523 2546 2524 2563 2567
subst 2523 2524 2519 2545 2568
subst 2522 2520 2519 2569 2566
+ 2203 5
= 2571 1
+ 318 139
= 2573 2151
refl 2446
law 2575
subst 2574 25 42 1207 2576
= 2204 2156
spec 2213 17 2214
spec 2578 1 2579
subst 2572 2446 2519 2577 2580
= 2511 13
= 2081 1
= 1 2220
= 2220 1
= 2226 166
refl 2457
law 2587
subst 2586 2266 17 2268 2588
addS 17 0
law 2590
subst 2585 2457 149 2589 2591
refl 2454
law 2593
subst 2584 2454 149 2592 2594
subst 2583 2454 2437 2535 2595
refl 150
law 2597
subst 2582 149 2437 2596 2598
subst 2518 2445 2519 2581 2599
subst 2518 2519 2520 2570 2600
subst 2512 25 5 2517 2601
mp 151 2510 2602
intro 2603
mp 2509 335 2604
intro 2605
gen 2606
mp 100 335 2607
intro 2608
dne 2609
intro 2610
gen 2611
gen 2612
mp 157 2505 2613
intro 2614
spec 123 1 335
+ 106 5
= 2617 18
= 1716 106
= 1556 105
imp 2619 2620
+ 239 17
+ 2622 1
= 2623 8
= 2622 5
imp 2624 2625
all 2626
spec 40 106 335
spec 2627 17 2628
spec 2621 5 2629
+ 1556 17
= 2631 1
+ 1 1169
+ 1095 5
= 1 2634
= 2634 1
+ 1471 5
= 2637 1
+ 5 1204
spec 2482 1 2483
spec 32 105 2640
+ 17 1556
= 2642 25
refl 2480
law 2644
subst 2643 106 1204 2159 2645
+ 1471 1
+ 17 121
= 2647 2648
= 140 2479
all 2650
spec 23 5 335
spec 2651 105 2652
spec 2649 1 2653
subst 2638 2480 2639 2646 2654
subst 2638 2639 2633 2641 2655
= 2634 13
refl 140
law 2658
subst 2657 139 1169 1496 2659
subst 2636 2539 2633 2656 2660
subst 2635 140 2633 2661 2659
+ 1204 5
+ 5 120
+ 2664 17
= 2665 1
+ 1 139
+ 5 1095
= 2668 8
refl 2667
law 2670
subst 2669 139 1169 1496 2671
+ 2664 1
+ 5 121
= 2673 2674
spec 22 105 2541
spec 2675 5 2676
subst 2666 2667 2633 2672 2677
= 2631 42
refl 2617
law 2680
subst 2679 106 1204 2159 2681
subst 2632 2663 2633 2678 2682
subst 2632 2633 140 2662 2683
subst 2632 140 18 335 2684
mp 2618 2630 2685
mp 107 2616 2686
intro 2687
mp 125 335 2688
intro 2689
gen 2690
mp 143 335 2691
intro 2692
dne 2693
intro 2694
gen 2695
gen 2696
gen 2697
mp 148 2615 2698
intro 2699
* 239 105
+ 2701 1
= 2702 126
imp 2703 82
all 2704
imp 2705 82
* 347 120
+ 2707 1
= 2708 2701
imp 2709 82
all 2710
imp 2711 82
+ 755 275
+ 2701 2713
= 2714 126
spec 2710 2713 335
* 17 120
+ 2717 57
+ 2707 2718
= 2719 641
= 1 239
+ 347 17
= 1 2722
refl 1727
law 2724
subst 2723 1727 120 335 2725
refl 120
law 2727
subst 2721 120 1727 2726 2728
* 2722 5
+ 2717 2730
+ 2707 2731
* 2722 1
= 2732 2733
= 1 1556
refl 106
law 2736
subst 2735 106 17 335 2737
subst 1697 17 106 2738 1699
= 2732 1
* 1 239
* 105 239
+ 755 2742
+ 2741 2743
+ 57 2744
* 1727 106
* 2722 1556
= 1 2747
= 2747 1
+ 5 239
* 2750 1204
+ 17 347
* 2752 2664
= 2753 1
+ 57 755
+ 2741 2742
+ 2755 2756
+ 903 2717
* 120 347
+ 898 2759
+ 2758 2760
= 2761 1
+ 755 2756
+ 57 2763
+ 2717 2760
+ 903 2765
+ 903 1
= 2766 2767
+ 898 1
+ 2717 2769
+ 2717 1
+ 898 2771
= 2770 2772
+ 2742 8
+ 2742 1
+ 5 2775
= 2774 2776
all 2777
spec 34 755 335
spec 2778 2741 2779
spec 2773 2742 2780
refl 2764
law 2782
subst 2768 2763 2744 2781 2783
+ 2758 1
+ 903 2771
= 2785 2786
+ 905 5
+ 2788 1
+ 905 8
= 2789 2790
all 2791
spec 23 57 335
spec 2792 755 2793
spec 2787 2756 2794
subst 2762 2764 2745 2784 2795
* 5 1204
* 239 1204
+ 2797 2798
* 17 2664
* 347 2664
+ 2800 2801
= 2802 1
+ 2755 2798
+ 2758 2801
= 2805 2785
= 2801 1
+ 242 2701
+ 348 2707
= 2809 1
+ 2741 2701
+ 898 2707
= 2812 2769
= 350 768
spec 59 239 335
spec 2814 105 2815
refl 2811
law 2817
subst 2813 2701 2742 2816 2818
+ 1 2707
= 2809 2820
spec 2814 1 2815
refl 2808
law 2823
subst 2821 242 2741 2822 2824
subst 2810 2811 2756 2819 2825
* 347 8
+ 348 350
= 2827 2828
spec 2019 1 2020
spec 2829 105 2830
subst 2807 2808 2756 2826 2831
refl 2804
law 2833
subst 2806 2798 2756 2832 2834
+ 1 2801
= 2802 2836
= 2800 1
+ 52 755
+ 62 2717
+ 1 2717
= 2840 2841
= 63 634
spec 59 5 335
spec 2843 1 2844
refl 2839
law 2846
subst 2842 52 57 2845 2847
* 105 8
+ 128 200
= 2849 2850
all 2851
spec 67 5 335
spec 2852 1 2853
spec 65 105 2854
subst 2838 2839 2755 2848 2855
refl 2799
law 2857
subst 2837 2797 2755 2856 2858
subst 2803 2804 2757 2835 2859
* 2752 1
+ 63 350
= 2861 2862
* 139 1
+ 200 52
= 2864 2865
all 2866
spec 73 5 335
spec 2867 239 2868
spec 2863 1204 2869
subst 2754 2799 2757 2860 2870
subst 2754 2757 2745 2796 2871
* 2750 106
* 2752 1556
= 2874 2861
refl 2873
law 2876
subst 2875 106 1204 2159 2877
* 1 1556
= 2747 2879
spec 1276 5 1277
refl 2746
law 2882
subst 2880 1727 2750 2881 2883
subst 2749 2873 2751 2878 2884
subst 2749 2751 2745 2872 2885
subst 2748 2746 2745 2886 2883
+ 2741 755
+ 57 2888
+ 2742 2889
+ 898 2717
+ 903 2891
+ 2759 2892
= 2893 1
+ 2742 2888
+ 57 2895
+ 2759 2891
+ 903 2897
= 2898 2767
= 2897 1
+ 2742 755
+ 2741 2901
+ 2759 2717
+ 898 2903
= 2904 2769
+ 2759 1
+ 1 2759
= 2906 2907
spec 15 2742 335
spec 2908 755 2909
refl 2902
law 2911
subst 2905 2901 2743 2910 2912
+ 2759 2769
+ 898 2906
= 2914 2915
* 239 540
+ 2917 8
+ 2917 1
+ 5 2919
= 2918 2920
all 2921
spec 34 2742 335
spec 2922 2741 2923
spec 2916 755 2924
subst 2900 2902 2744 2913 2925
refl 2896
law 2927
subst 2899 2895 2744 2926 2928
+ 2759 2767
+ 903 2906
= 2930 2931
spec 2922 57 2923
spec 2932 2888 2933
subst 2894 2896 2745 2929 2934
* 1727 1
+ 755 2936
+ 2742 2937
+ 2759 2731
= 2939 2906
= 2731 1
+ 57 2741
+ 755 2942
+ 903 898
+ 2717 2944
= 2945 1
+ 755 2741
+ 57 2947
+ 2717 898
+ 903 2949
= 2950 2767
= 2771 2841
spec 15 755 335
spec 2952 2741 2953
refl 2948
law 2955
subst 2951 2947 2888 2954 2956
+ 2717 2767
= 2958 2786
spec 2778 57 2779
spec 2959 2741 2960
subst 2946 2948 2889 2957 2961
= 2731 2771
= 2730 1
* 2750 1
* 2752 5
= 2966 1
+ 52 242
+ 62 348
= 2969 1
+ 57 242
+ 903 348
= 2972 2767
refl 2971
law 2974
subst 2973 242 2741 2822 2975
= 2969 1988
refl 2968
law 2978
subst 2977 52 57 2845 2979
subst 2970 2971 2942 2976 2980
spec 2863 1 2869
subst 2967 2968 2942 2981 2982
= 2730 57
refl 2936
law 2985
subst 2984 1727 2750 2881 2986
subst 2964 2965 2942 2983 2987
refl 2937
law 2989
subst 2963 2936 2942 2988 2990
subst 2941 2943 2889 2962 2991
refl 2938
law 2993
subst 2940 2937 2889 2992 2994
+ 1 2731
= 2732 2996
+ 2701 2937
refl 2998
law 2999
subst 2997 2701 2742 2816 3000
subst 2740 2938 2890 2995 3001
subst 2740 2890 2745 2935 3002
subst 2740 2745 2746 2887 3003
subst 2734 106 17 2739 3004
subst 2720 1727 120 2729 3005
mp 2715 2716 3006
intro 3007
mp 2712 335 3008
intro 3009
gen 3010
mp 109 335 3011
intro 3012
dne 3013
mp 2706 335 3014
intro 3015
gen 3016
mp 124 335 3017
intro 3018
dne 3019
intro 3020
intro 3021
gen 3022
gen 3023
gen 3024
gen 3025
mp 138 2700 3026
intro 3027
= 121 17
imp 3029 82
all 3030
imp 3031 82
= 888 105
imp 3033 82
all 3034
imp 3035 82
+ 120 8
= 3037 17
spec 3034 8 335
+ 239 18
= 3040 1
= 3040 13
= 1 120
= 1 2622
refl 1556
law 3045
subst 3044 1556 105 335 3046
refl 105
law 3048
subst 3043 105 1556 3047 3049
+ 1 2664
+ 2622 5
= 1 3052
= 3052 1
+ 17 239
+ 3055 5
= 3056 1
+ 5 748
spec 32 120 2640
+ 17 1727
= 3060 25
spec 890 1 891
refl 2674
law 3063
subst 3061 121 748 3062 3064
+ 3055 1
+ 17 888
= 3066 3067
spec 2651 120 2652
spec 3068 1 3069
subst 3057 2674 3058 3065 3070
subst 3057 3058 3051 3059 3071
= 3052 13
spec 890 5 891
refl 1716
law 3075
subst 3073 1556 2664 3074 3076
subst 3054 2673 3051 3072 3077
subst 3053 1716 3051 3078 3076
+ 120 13
+ 239 1636
= 3081 1
+ 1 1556
+ 5 2622
= 3084 8
refl 3083
law 3086
subst 3085 1556 2664 3074 3087
spec 1161 1 1162
spec 2168 5 3089
subst 3082 3083 3051 3088 3090
= 3040 888
refl 3037
law 3093
subst 3092 8 13 1672 3094
subst 3041 3080 3051 3091 3095
subst 3041 3051 1716 3079 3096
subst 3042 1556 105 3050 3097
subst 3041 106 17 2739 3098
mp 3038 3039 3099
intro 3100
mp 3036 335 3101
intro 3102
gen 3103
mp 109 335 3104
intro 3105
dne 3106
mp 3032 335 3107
intro 3108
gen 3109
mp 109 335 3110
intro 3111
dne 3112
intro 3113
intro 3114
gen 3115
gen 3116
gen 3117
mp 119 3028 3118
intro 3119
= 656 1
spec 99 0 335
= 2266 1
subst 3123 5 1 335 658
mp 3121 3122 3124
intro 3125
intro 3126
gen 3127
gen 3128
mp 104 3120 3129
intro 3130
spec 93 1 335
spec 3 1 335
mp 3 3132 3133
intro 3134
gen 3135
mp 96 3131 3136
intro 3137
= 2182 1
spec 88 0 335
mp 3139 3140 2187
intro 3141
gen 3142
mp 91 3138 3143
intro 3144
* 1 0
= 3146 0
spec 83 0 335
mul0 1
law 3149
mp 3147 3148 3150
intro 3151
gen 3152
mp 86 3145 3153
intro 3154
* 62 166
* 5 166
* 17 3157
= 3156 3158
imp 77 3159
all 3160
* 52 0
* 5 3146
= 3162 3163
ind 77
* 62 0
= 3166 1
= 0 1
* 5 0
= 627 63
= 1 3169
refl 3146
law 3172
subst 3171 3146 0 3150 3173
refl 3169
law 3175
subst 3170 0 3146 3174 3176
= 1 627
mul0 5
law 3179
subst 3178 3169 0 3180 3176
subst 3168 3169 3163 3177 3181
mul0 52
law 3183
subst 3167 0 3163 3182 3184
mp 3164 3165 3185
* 710 6
= 3187 1
+ 75 62
* 710 5
+ 3190 710
= 3191 1
+ 76 62
* 105 62
+ 3194 710
= 3195 1
+ 52 5
* 17 3197
+ 62 17
* 105 3199
= 3200 200
* 17 6
= 1 3202
mulS 5 1
law 3204
refl 3157
law 3206
subst 3203 3157 3197 3205 3207
refl 3198
law 3209
subst 3201 3197 3157 3208 3210
= 1 3200
+ 62 1
* 105 3213
+ 3194 200
= 3214 3215
* 120 8
+ 273 275
= 3217 3218
all 3219
spec 67 17 335
spec 3220 52 3221
spec 3216 5 3222
subst 3212 3198 3193 3223 3210
subst 3196 3198 3158 3211 3224
+ 1 710
= 3191 3226
refl 3189
law 3228
subst 3227 75 76 335 3229
subst 3192 3193 3158 3225 3230
mulS 62 1
law 3232
subst 3188 3189 3158 3231 3233
intro 3234
gen 3235
mp 3161 3186 3236
gen 3237
gen 3238
mp 80 3155 3239
intro 3240
* 1682 5
= 3242 1
* 1 18
* 5 1682
= 3245 1
+ 634 57
+ 755 903
= 3248 1
+ 63 57
+ 128 903
+ 128 1
= 3251 3252
spec 59 1 335
spec 58 5 3254
refl 3250
law 3256
subst 3253 57 52 3255 3257
+ 1 903
= 3248 3259
spec 58 17 3254
refl 3247
law 3262
subst 3260 634 63 3261 3263
subst 3249 3250 70 3258 3264
* 5 106
+ 755 52
= 3266 3267
spec 67 1 335
spec 66 17 3269
spec 3268 5 3270
subst 3246 3247 70 3265 3271
* 1682 1
* 1 1682
= 3273 3274
spec 59 18 335
spec 3275 1 3276
subst 3243 3244 70 3272 3277
gen 3278
gen 3279
gen 3280
mp 74 3241 3281
intro 3282
* 17 2412
* 17 166
+ 62 3285
= 3284 3286
imp 65 3287
all 3288
* 5 2182
+ 52 3169
= 3290 3291
ind 65
* 17 656
= 3294 1
= 62 1
+ 52 0
+ 62 0
= 3298 3213
refl 3297
law 3300
subst 3299 0 3169 3181 3301
= 1 3298
add0 52
law 3304
subst 3303 3297 52 3305 3301
subst 3296 3297 3291 3302 3306
= 3294 63
refl 3290
law 3309
subst 3308 2182 1 2187 3310
subst 3295 52 3291 3307 3311
mp 3292 3293 3312
* 105 2426
= 3314 1
* 17 9
s 18
* 105 3317
= 3318 1
+ 61 17
* 105 18
+ 3321 105
= 3322 1
+ 64 17
+ 710 128
+ 3325 105
= 3326 1
+ 63 17
+ 62 3328
+ 128 105
+ 710 3330
+ 710 1
= 3331 3332
* 105 6
= 1 3334
mulS 17 1
law 3336
refl 3285
law 3338
subst 3335 3285 3328 3337 3339
refl 3329
law 3341
subst 3333 3328 3285 3340 3342
+ 3325 1
+ 710 3252
= 3344 3345
* 120 105
+ 3347 5
+ 3348 1
+ 3347 8
= 3349 3350
all 3351
spec 23 62 335
spec 3352 63 3353
spec 3346 17 3354
subst 3327 3329 3286 3343 3355
= 3322 1204
refl 3320
law 3358
subst 3357 61 64 335 3359
subst 3323 3324 3286 3356 3360
mulS 17 8
law 3362
subst 3319 3320 3286 3361 3363
= 3314 200
addS 5 1
law 3366
refl 3284
law 3368
subst 3365 2412 9 3367 3369
subst 3315 3316 3286 3364 3370
intro 3371
gen 3372
mp 3289 3313 3373
gen 3374
gen 3375
mp 68 3283 3376
intro 3377
* 166 5
= 3157 3379
imp 58 3380
all 3381
= 3146 48
ind 58
= 3169 1
* 0 5
= 1 3386
spec 49 1 335
refl 48
law 3389
subst 3387 48 0 3388 3390
subst 3385 0 48 3391 3150
mp 3383 3384 3392
= 3202 1
= 3199 1
+ 57 5
* 6 17
= 1 3397
spec 55 1 335
spec 54 5 3399
refl 3379
law 3401
subst 3398 3379 3396 3400 3402
= 3199 42
refl 3197
law 3405
subst 3404 52 57 335 3406
subst 3395 3396 3379 3403 3407
subst 3394 3197 3379 3408 3205
intro 3409
gen 3410
mp 3382 3393 3411
gen 3412
mp 60 3378 3413
intro 3414
* 6 166
+ 3157 166
= 3416 3417
imp 54 3418
all 3419
* 166 0
+ 3146 0
= 3421 3422
ind 54
* 6 0
= 3425 1
+ 3169 0
= 1 3427
add0 3146
law 3429
refl 3422
law 3431
subst 3428 3422 3146 3430 3432
subst 3168 3146 3422 3433 3174
mul0 166
law 3435
subst 3426 0 3422 3434 3436
mp 3423 3424 3437
* 149 6
= 3439 1
+ 51 6
* 149 5
+ 3442 149
= 3443 1
+ 53 6
+ 62 5
+ 3446 149
= 3447 1
+ 53 5
s 3449
+ 3446 17
s 3451
= 3452 1
+ 3197 1
s 3454
+ 3199 5
s 3456
= 3457 1
+ 3197 166
+ 3199 6
= 3460 2414
refl 3459
law 3462
subst 3461 3197 3157 3208 3463
= 1 3460
addS 3197 1
law 3466
subst 3465 3459 3455 3467 3463
subst 3458 3459 3417 3464 3468
= 3452 166
+ 3446 1
+ 3213 5
= 3471 3472
+ 710 5
+ 3474 1
+ 3332 5
= 3475 3476
all 3477
spec 29 52 335
spec 3478 1 3479
spec 3473 5 3480
refl 3450
law 3482
subst 3470 3449 3454 3481 3483
subst 3453 3455 3417 3469 3484
addS 53 5
law 3486
subst 3448 3450 3417 3485 3487
= 3443 2418
refl 3441
law 3490
subst 3489 51 53 335 3491
subst 3444 3445 3417 3488 3492
mulS 6 1
law 3494
subst 3440 3441 3417 3493 3495
intro 3496
gen 3497
mp 3420 3438 3498
gen 3499
mp 56 3415 3500
intro 3501
* 0 166
= 3503 0
imp 49 3504
all 3505
* 0 0
= 3507 0
ind 49
mul0 0
law 3510
mp 3508 3509 3511
* 0 6
= 3513 1
+ 48 0
+ 3386 0
= 3516 1
add0 48
law 3518
subst 3517 48 0 335 3519
mulS 0 1
law 3521
subst 3514 3515 0 3520 3522
intro 3523
gen 3524
mp 3506 3512 3525
mp 50 3502 3526
intro 3527
= 106 25
= 105 17
imp 3529 3530
= 121 8
= 120 5
imp 3532 3533
all 3534
spec 40 17 335
spec 3535 5 3536
spec 3531 1 3537
= 139 1
= 1169 1
spec 14 5 2177
subst 3540 13 8 3541 335
subst 3539 42 8 3542 1207
mp 36 3538 3543
intro 3544
gen 3545
gen 3546
gen 3547
mp 47 3528 3548
intro 3549
+ 17 166
= 3551 2412
imp 3552 37
imp 38 3553
all 3554
= 656 2182
imp 3556 97
ind 38
subst 3123 2182 1 2187 335
subst 632 656 1 3559 2433
intro 3560
mp 3557 3558 3561
= 2520 9
inj 25 8
law 3564
+ 105 6
= 3566 1
subst 3567 2412 9 3367 335
= 1 3566
addS 17 1
law 3570
refl 3551
law 3572
subst 3569 3551 2520 3571 3573
subst 2523 3551 9 3568 3574
mp 3563 3565 3575
mp 36 335 3576
intro 3577
intro 3578
gen 3579
mp 3555 3562 3580
gen 3581
gen 3582
mp 41 3550 3583
intro 3584
+ 105 18
= 3586 1
+ 1682 5
= 3588 1
+ 1636 1
+ 1782 1
+ 17 106
= 3591 3592
spec 2651 17 2652
spec 3593 1 3594
= 3588 13
spec 1205 5 1206
refl 19
law 3598
subst 3596 18 1636 3597 3599
subst 3589 3590 31 3595 3600
= 1 3588
+ 1682 1
+ 105 25
= 3603 3604
= 1716 3037
all 3606
spec 23 17 335
spec 3607 5 3608
spec 3605 1 3609
subst 3602 19 20 3610 3599
subst 3587 19 31 3601 3611
gen 3612
gen 3613
gen 3614
mp 35 3585 3615
intro 3616
+ 17 13
+ 139 17
= 1 3619
spec 3607 1 3608
spec 2650 5 3621
refl 26
law 3623
subst 3620 26 3618 3622 3624
= 3586 106
refl 20
law 3627
subst 3626 8 13 1672 3628
subst 3587 3618 26 3625 3629
subst 3589 20 26 3630 3610
gen 3631
gen 3632
gen 3633
mp 30 3617 3634
intro 3635
+ 18 166
+ 17 2412
= 3637 3638
imp 21 3639
all 3640
+ 8 0
+ 5 2182
= 3642 3643
ind 21
+ 18 0
= 3646 1
= 18 25
= 1 656
refl 2182
law 3650
subst 3649 2182 1 2187 3651
refl 8
law 3653
subst 3648 1 2182 3652 3654
add0 8
law 3656
subst 3647 8 3643 3655 3657
mp 3644 3645 3658
+ 1682 6
= 3660 1
s 19
s 3588
= 3663 1
s 20
s 3586
= 3666 1
+ 17 9
+ 105 3317
= 3669 106
= 1 2426
subst 3671 2412 9 3367 2489
refl 3668
law 3673
subst 3670 9 2412 3672 3674
= 1 3669
addS 17 8
law 3677
subst 3676 3668 3665 3678 3674
subst 3667 3668 3638 3675 3679
= 3663 166
refl 3662
law 3682
subst 3681 19 20 335 3683
subst 3664 3665 3638 3680 3684
addS 18 1
law 3686
subst 3661 3662 3638 3685 3687
intro 3688
gen 3689
mp 3641 3659 3690
gen 3691
gen 3692
mp 24 3636 3693
intro 3694
+ 166 5
= 2412 3696
imp 14 3697
all 3698
= 2182 2
ind 14
= 1 1717
refl 2
law 3703
subst 3702 2 1 3133 3704
subst 3121 1 2 3705 2187
mp 3700 3701 3706
= 3317 1
s 13
+ 6 17
= 1 3710
spec 11 1 335
spec 10 5 3712
refl 3696
law 3714
subst 3711 3696 3709 3713 3715
= 3317 166
refl 9
law 3718
subst 3717 8 13 335 3719
subst 3708 3709 3696 3716 3720
subst 2427 9 3696 3721 3367
intro 3722
gen 3723
mp 3699 3707 3724
gen 3725
mp 16 3695 3726
intro 3727
+ 6 166
s 2412
= 3729 3730
imp 10 3731
all 3732
+ 166 0
= 3734 2183
ind 10
+ 6 0
= 3737 1
subst 2376 1 2182 3652 2401
add0 166
law 3740
subst 3738 166 2183 3739 3741
mp 3735 3736 3742
+ 149 6
= 3744 1
s 7
s 2428
= 3747 1
s 9
s 3317
= 3750 166
refl 3749
law 3752
subst 3751 9 2412 3672 3753
= 3747 166
refl 3746
law 3756
subst 3755 7 9 335 3757
subst 3748 3749 3730 3754 3758
addS 6 1
law 3760
subst 3745 3746 3730 3759 3761
intro 3762
gen 3763
mp 3733 3743 3764
gen 3765
mp 12 3728 3766
intro 3767
+ 0 166
= 3769 166
imp 3 3770
all 3771
+ 0 0
= 3773 0
ind 3
add0 0
law 3776
mp 3774 3775 3777
+ 0 6
= 3779 1
s 2
s 1717
= 3782 166
refl 3781
law 3784
subst 3783 2 1 335 3785
addS 0 1
law 3787
subst 3780 3781 166 3786 3788
intro 3789
gen 3790
mp 3772 3778 3791
mp 4 3768 3792"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 4
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 4 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((n1 + (n0 * n3)) = (n2 + (n0 * n4))) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (n3 = (Nat.succ 0)))))) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (n3 = (Nat.succ 0)))))) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, ((n1 + (n0 * n3)) = (n2 + (n0 * n4))))) → (((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → ((∃ n4 : Nat, ((n3 * n4) = n0)) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → ((∃ n4 : Nat, ((n3 * n4) = n0)) → (n3 = (Nat.succ 0)))))) ∧ ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → ((∃ n4 : Nat, ((n3 * n4) = n0)) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → ((∃ n4 : Nat, ((n3 * n4) = n0)) → (n3 = (Nat.succ 0))))))))))) :=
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
