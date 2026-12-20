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
= 17 1
imp 18 10
all 19
imp 20 10
= 17 0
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
imp 35 28
imp 21 36
all 37
imp 31 38
imp 38 31
imp 40 10
imp 39 41
imp 42 10
imp 16 43
all 44
all 45
all 46"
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
= 52 105
imp 194 82
all 195
imp 196 82
= 52 17
imp 198 82
all 199
imp 200 82
s 0
= 1 202
imp 201 203
imp 197 204
all 205
imp 197 203
imp 201 207
all 208
imp 206 209
all 210
all 211
= 8 0
imp 213 82
all 214
imp 215 82
imp 216 164
all 217
* 105 1
= 219 17
imp 220 82
all 221
imp 222 82
= 219 18
imp 224 82
all 225
imp 226 82
= 219 5
imp 228 82
all 229
imp 230 82
imp 227 231
imp 223 232
all 233
all 234
all 235
imp 227 223
imp 231 237
all 238
all 239
all 240
+ 17 128
+ 0 219
= 242 243
imp 244 82
all 245
imp 246 82
imp 247 82
all 248
imp 249 82
= 63 5
imp 251 82
all 252
imp 253 82
imp 250 254
all 255
all 256
v n5
* 258 5
+ 120 259
* 258 1
+ 105 261
= 260 262
imp 263 82
all 264
imp 265 82
imp 266 82
all 267
imp 268 82
+ 105 259
+ 17 261
= 270 271
imp 272 82
all 273
imp 274 82
imp 275 82
all 276
imp 277 82
= 260 271
imp 279 82
all 280
imp 281 82
imp 282 82
all 283
imp 284 82
imp 278 285
imp 269 286
all 287
all 288
all 289
all 290
* 120 5
+ 105 292
* 120 1
+ 17 294
= 293 295
imp 296 82
all 297
imp 298 82
imp 299 82
all 300
imp 301 82
+ 17 292
+ 105 294
= 303 304
imp 305 82
all 306
imp 307 82
imp 308 82
all 309
imp 310 82
imp 302 311
all 312
all 313
all 314
= 294 105
imp 316 82
all 317
imp 318 82
imp 302 278
imp 319 320
all 321
all 322
all 323
all 324
imp 254 250
all 326
all 327
= 52 120
imp 329 82
all 330
imp 331 82
imp 332 203
imp 197 333
all 334
imp 201 333
all 336
imp 335 337
imp 302 338
all 339
all 340
all 341
imp 332 204
all 343
imp 332 207
all 345
imp 344 346
imp 346 344
hyp
spec 211 1 349
spec 210 17 350
= 52 258
imp 352 82
all 353
imp 354 82
imp 355 203
imp 332 356
all 357
imp 201 356
all 359
imp 358 360
imp 285 361
v n6
* 363 5
+ 105 364
* 363 1
+ 17 366
= 365 367
imp 368 82
all 369
imp 370 82
imp 371 82
all 372
imp 373 82
= 52 363
imp 375 82
all 376
imp 377 82
imp 378 203
imp 197 379
all 380
imp 201 379
all 382
imp 381 383
imp 374 384
all 385
spec 341 17 349
spec 386 5 387
spec 362 1 388
mp 302 389 349
imp 355 204
all 391
imp 392 360
spec 211 17 349
spec 393 5 394
mp 346 395 349
mp 335 390 396
mp 337 351 397
intro 398
mp 348 349 399
imp 344 337
spec 211 5 349
spec 401 17 402
imp 197 356
all 404
imp 405 360
imp 278 406
spec 386 1 387
spec 407 5 408
+ 17 259
+ 120 261
= 410 411
imp 412 82
all 413
imp 414 82
imp 415 82
all 416
imp 417 82
imp 285 418
+ 17 364
+ 105 366
= 420 421
imp 422 82
all 423
imp 424 82
imp 425 82
all 426
imp 427 82
imp 374 428
all 429
spec 314 17 349
spec 430 5 431
spec 419 1 432
mp 302 433 349
mp 311 409 434
spec 393 1 394
mp 344 436 349
mp 337 435 437
mp 335 403 438
intro 439
mp 347 400 440
intro 441
intro 442
gen 443
gen 444
gen 445
intro 446
spec 357 1 349
+ 120 62
+ 0 63
= 449 450
imp 451 82
all 452
imp 453 82
imp 454 82
all 455
imp 456 82
spec 256 1 349
spec 255 17 458
+ 105 62
= 460 450
imp 461 82
all 462
imp 463 82
imp 464 82
all 465
imp 466 82
+ 105 63
= 449 468
imp 469 82
all 470
imp 471 82
imp 472 82
all 473
imp 474 82
+ 258 128
+ 120 219
= 476 477
imp 478 82
all 479
imp 480 82
imp 481 82
all 482
imp 483 82
+ 120 128
+ 17 219
= 485 486
imp 487 82
all 488
imp 489 82
imp 490 82
all 491
imp 492 82
= 476 486
imp 494 82
all 495
imp 496 82
imp 497 82
all 498
imp 499 82
imp 493 500
imp 484 501
+ 363 292
= 503 304
imp 504 82
all 505
imp 506 82
imp 507 82
all 508
imp 509 82
= 503 295
imp 511 82
all 512
imp 513 82
imp 514 82
all 515
imp 516 82
imp 302 517
imp 510 518
all 519
spec 290 1 349
spec 289 17 521
spec 520 5 522
spec 502 0 523
+ 120 63
= 460 525
imp 526 82
all 527
imp 528 82
imp 529 82
all 530
imp 531 82
= 242 477
imp 533 82
all 534
imp 535 82
imp 536 82
all 537
imp 538 82
imp 493 539
spec 314 1 349
spec 313 5 541
spec 540 17 542
= 270 411
imp 544 82
all 545
imp 546 82
imp 547 82
all 548
imp 549 82
= 63 258
imp 551 82
all 552
imp 553 82
+ 120 364
= 555 367
imp 556 82
all 557
imp 558 82
imp 559 82
all 560
imp 561 82
imp 562 493
imp 554 563
= 219 363
imp 565 82
all 566
imp 567 82
v n7
* 569 5
+ 105 570
* 569 1
+ 17 572
= 571 573
imp 574 82
all 575
imp 576 82
imp 577 82
all 578
imp 579 82
imp 580 302
imp 568 581
all 582
spec 324 1 349
spec 323 105 584
spec 583 5 585
spec 564 17 586
mp 332 587 349
+ 258 364
= 589 367
imp 590 82
all 591
imp 592 82
imp 593 82
all 594
imp 595 82
+ 258 366
= 420 597
imp 598 82
all 599
imp 600 82
imp 601 82
all 602
imp 603 82
imp 596 604
+ 17 570
+ 105 572
= 606 607
imp 608 82
all 609
imp 610 82
imp 611 82
all 612
imp 613 82
imp 580 614
all 615
spec 314 105 349
spec 616 17 617
spec 605 5 618
mp 269 619 349
mp 550 588 620
mp 532 543 621
mp 475 524 622
spec 327 1 349
spec 326 5 624
mp 201 625 349
mp 467 623 626
mp 457 459 627
mp 197 448 628
mp 332 629 349
intro 630
intro 631
gen 632
intro 633
intro 634
gen 635
gen 636
gen 637
mp 342 447 638
intro 639
+ 0 294
= 293 641
imp 642 82
all 643
imp 644 82
imp 645 82
all 646
imp 647 82
* 105 0
+ 17 649
= 650 243
imp 651 82
all 652
imp 653 82
spec 646 0 349
* 17 0
+ 5 656
= 657 450
spec 652 1 349
= 650 1
= 17 1
= 128 1
* 1 17
+ 0 128
= 1 664
= 664 1
+ 0 663
spec 3 663 349
= 664 2
* 1 105
= 219 670
spec 59 17 349
spec 671 1 672
refl 450
law 674
subst 669 63 663 673 675
subst 666 667 663 668 676
subst 665 450 663 677 675
subst 662 663 450 678 673
= 1 128
refl 63
law 681
subst 680 63 5 349 682
subst 661 63 450 679 683
+ 5 0
add0 5
law 686
= 650 25
mul0 17
law 689
refl 657
law 691
subst 688 656 0 690 692
subst 660 685 5 687 693
subst 660 5 450 684 694
mp 658 659 695
intro 696
mp 654 655 697
intro 698
mp 648 349 699
intro 700
gen 701
mp 253 349 702
intro 703
dne 704
intro 705
gen 706
gen 707
mp 328 640 708
intro 709
= 555 421
imp 711 82
all 712
imp 713 82
imp 714 82
all 715
imp 716 82
+ 258 570
+ 120 572
= 718 719
imp 720 82
all 721
imp 722 82
imp 723 82
all 724
imp 725 82
v n8
* 727 5
+ 363 728
* 727 1
+ 258 730
= 729 731
imp 732 82
all 733
imp 734 82
imp 735 82
all 736
imp 737 82
* 105 17
* 569 739
+ 258 740
= 741 719
imp 742 82
all 743
imp 744 82
spec 736 62 349
* 363 62
+ 120 747
* 363 63
+ 105 749
= 748 750
spec 743 63 349
= 741 1
* 363 17
* 754 5
+ 120 755
* 569 105
* 757 17
+ 258 758
= 759 1
+ 258 754
= 761 1
= 555 1
* 754 1
+ 105 764
* 757 5
+ 120 766
= 767 1
* 17 363
* 1 769
+ 770 105
* 569 128
+ 120 772
= 1 773
= 773 1
+ 105 770
+ 1 120
= 121 777
spec 15 105 349
spec 778 770 779
= 773 121
= 772 1
* 363 663
* 5 105
* 569 784
= 785 1
* 1 754
* 5 757
= 788 52
* 1 569
= 572 790
spec 59 363 349
spec 791 17 792
refl 787
law 794
subst 789 754 769 793 795
* 1 363
* 797 17
* 5 569
* 799 1
* 5 572
= 800 801
spec 79 1 349
spec 78 363 803
spec 802 17 804
* 366 17
* 570 105
= 807 670
spec 791 1 792
refl 806
law 810
subst 808 366 797 809 811
= 1 807
* 570 1
* 569 52
= 814 815
* 728 1
* 727 52
= 817 818
all 819
spec 79 363 349
spec 820 1 821
spec 816 17 822
subst 813 806 783 823 811
subst 786 806 798 812 824
subst 786 798 787 805 825
subst 786 787 770 796 826
= 772 572
refl 749
law 829
subst 828 63 663 673 830
subst 782 783 770 827 831
refl 750
law 833
subst 781 749 770 832 834
subst 775 776 771 780 835
subst 774 750 771 836 834
= 767 121
= 766 1
* 769 1
* 105 569
* 841 5
= 842 1
* 17 797
* 105 799
= 845 1
* 663 363
* 784 1
* 5 219
= 848 849
spec 78 17 803
spec 850 363 851
* 63 363
* 128 569
= 854 790
refl 853
law 856
subst 855 63 663 673 857
= 1 854
* 128 1
* 105 52
= 860 861
* 292 1
* 120 52
= 863 864
all 865
spec 79 17 349
spec 866 1 867
spec 862 363 868
subst 859 853 844 869 857
subst 846 853 847 858 870
subst 846 847 770 852 871
* 17 366
* 105 570
= 874 219
refl 873
law 876
subst 875 366 797 809 877
* 841 1
* 105 572
= 879 880
spec 866 363 867
spec 881 1 882
subst 843 873 844 878 883
subst 843 844 770 872 884
= 766 57
refl 764
law 887
subst 886 754 769 793 888
subst 839 840 770 885 889
refl 765
law 891
subst 838 764 770 890 892
subst 768 776 771 780 893
subst 768 771 750 837 894
+ 120 57
= 555 896
= 1 757
refl 754
law 899
subst 898 754 258 349 900
refl 262
law 902
subst 897 258 754 901 903
subst 763 765 750 895 904
subst 762 262 750 905 349
+ 258 663
= 759 907
refl 756
law 909
subst 908 754 258 349 910
subst 760 260 750 906 911
* 5 769
+ 913 120
= 1 759
+ 120 913
+ 258 1
+ 1 258
= 917 918
spec 15 120 349
spec 919 913 920
= 759 917
= 758 1
* 769 5
* 841 17
= 925 1
* 5 363
* 17 927
* 17 569
* 105 929
= 930 1
* 5 17
* 932 363
* 17 105
* 934 1
* 17 219
= 935 936
all 862
spec 79 5 349
spec 938 17 939
spec 937 363 940
* 62 363
* 739 569
= 943 790
spec 671 5 672
refl 942
law 946
subst 944 62 932 945 947
= 1 943
* 739 1
* 105 63
= 950 951
spec 866 5 867
spec 952 363 953
subst 949 942 928 954 947
subst 931 942 933 948 955
subst 931 933 913 941 956
* 17 364
* 569 17
* 105 959
= 960 219
spec 791 5 792
refl 958
law 963
subst 961 364 927 962 964
spec 881 5 882
subst 926 958 928 965 966
subst 926 928 913 957 967
= 758 663
refl 755
law 970
subst 969 754 769 793 971
subst 923 924 913 968 972
subst 922 755 913 973 910
subst 760 916 914 921 974
subst 915 756 914 975 910
= 741 917
= 740 1
* 363 932
* 569 934
= 980 1
* 5 754
* 17 757
= 983 63
refl 982
law 985
subst 984 754 769 793 986
* 927 17
* 929 1
* 17 572
= 989 990
spec 938 363 939
spec 991 17 992
* 364 17
* 959 105
= 995 670
refl 994
law 997
subst 996 364 927 962 998
= 1 995
* 959 1
* 569 63
= 1001 1002
spec 820 5 821
spec 1003 17 1004
subst 1000 994 979 1005 998
subst 981 994 988 999 1006
subst 981 988 982 993 1007
subst 981 982 913 987 1008
= 740 572
refl 747
law 1011
subst 1010 62 932 945 1012
subst 978 979 913 1009 1013
refl 748
law 1015
subst 977 747 913 1014 1016
subst 753 916 914 921 1017
subst 753 914 756 976 1018
subst 753 756 750 912 1019
mp 751 752 1020
intro 1021
mp 745 746 1022
intro 1023
mp 738 349 1024
intro 1025
gen 1026
mp 265 349 1027
intro 1028
dne 1029
mp 726 349 1030
intro 1031
gen 1032
mp 268 349 1033
intro 1034
dne 1035
mp 717 349 1036
intro 1037
gen 1038
mp 318 349 1039
intro 1040
dne 1041
intro 1042
intro 1043
gen 1044
gen 1045
gen 1046
gen 1047
mp 325 710 1048
intro 1049
= 555 597
imp 1051 82
all 1052
imp 1053 82
imp 1054 82
all 1055
imp 1056 82
spec 1055 1 349
= 295 293
spec 545 5 349
* 258 17
+ 120 1061
= 1 1062
refl 293
law 1064
subst 1063 293 295 349 1065
mp 1059 1060 1066
intro 1067
mp 547 1058 1068
intro 1069
mp 1057 349 1070
intro 1071
gen 1072
mp 298 349 1073
intro 1074
dne 1075
mp 550 349 1076
intro 1077
gen 1078
mp 301 349 1079
intro 1080
dne 1081
intro 1082
gen 1083
gen 1084
gen 1085
mp 315 1050 1086
intro 1087
= 589 421
imp 1089 82
all 1090
imp 1091 82
imp 1092 82
all 1093
imp 1094 82
+ 363 570
= 1096 719
imp 1097 82
all 1098
imp 1099 82
imp 1100 82
all 1101
imp 1102 82
+ 569 728
= 1104 731
imp 1105 82
all 1106
imp 1107 82
imp 1108 82
all 1109
imp 1110 82
v n9
* 1112 5
+ 727 1113
* 1112 1
+ 363 1115
= 1114 1116
imp 1117 82
all 1118
imp 1119 82
imp 1120 82
all 1121
imp 1122 82
+ 120 17
* 727 1124
+ 569 1125
= 1126 731
imp 1127 82
all 1128
imp 1129 82
spec 1121 139 349
* 569 139
+ 363 1132
* 569 25
+ 120 1134
= 1133 1135
spec 1128 25 349
= 1126 1
+ 363 757
+ 1139 570
* 727 120
+ 569 1141
* 727 17
+ 1142 1143
= 1144 1
+ 258 959
+ 1146 570
* 727 105
+ 363 1148
+ 1149 1143
= 1150 1
+ 718 959
+ 363 1143
+ 1153 1148
= 1154 1
+ 719 959
+ 258 728
+ 1157 1148
= 1158 1
+ 929 120
+ 790 1160
* 727 139
+ 258 1162
= 1 1163
= 1163 1
+ 790 929
+ 120 1166
* 5 727
* 105 727
+ 1168 1169
+ 258 1170
= 1171 1
+ 120 929
+ 790 1173
+ 258 1169
+ 1168 1175
+ 1168 1
= 1176 1177
spec 919 929 920
refl 1174
law 1180
subst 1178 1173 1160 1179 1181
+ 258 1177
+ 1168 917
= 1183 1184
+ 363 8
+ 363 1
+ 5 1187
= 1186 1188
all 1189
spec 34 120 349
spec 1190 790 1191
spec 1185 929 1192
subst 1172 1174 1161 1182 1193
= 1163 917
= 1162 1
* 569 42
+ 5 105
* 727 1198
= 1199 1
+ 572 959
+ 728 1148
= 1202 1
+ 790 959
+ 1168 1148
= 1205 1177
* 1 727
= 730 1207
spec 59 569 349
spec 1208 17 1209
refl 1204
law 1211
subst 1206 959 929 1210 1212
+ 1 1148
= 1202 1214
spec 1208 1 1209
refl 1201
law 1217
subst 1215 572 790 1216 1218
subst 1203 1204 1166 1213 1219
* 727 8
+ 728 730
= 1221 1222
* 1112 8
+ 1113 1115
= 1224 1225
all 1226
spec 67 569 349
spec 1227 1 1228
spec 1223 17 1229
subst 1200 1201 1166 1220 1230
= 1162 730
+ 1 105
= 106 1233
spec 15 17 349
spec 1234 1 1235
refl 1134
law 1237
subst 1232 25 42 1236 1238
subst 1196 1197 1166 1231 1239
refl 1135
law 1241
subst 1195 1134 1166 1240 1242
subst 1165 1167 1161 1194 1243
subst 1164 1135 1161 1244 1242
+ 790 120
+ 1246 929
+ 1168 258
+ 1248 1169
= 1249 1
+ 1248 1
= 1251 1184
* 17 1112
+ 1253 5
+ 1254 1
+ 1253 8
= 1255 1256
all 1257
spec 23 790 349
spec 1258 120 1259
spec 1252 929 1260
subst 1250 1174 1161 1182 1261
+ 1246 959
+ 1248 1148
= 1264 1251
refl 1263
law 1266
subst 1265 959 929 1210 1267
= 1158 1214
= 1157 1
+ 120 790
spec 919 790 920
= 1157 917
refl 719
law 1274
subst 1273 572 790 1216 1275
subst 1270 1271 1246 1272 1276
refl 1156
law 1278
subst 1269 719 1246 1277 1279
subst 1159 1263 1247 1268 1280
subst 1159 1247 1161 1262 1281
subst 1159 1161 1135 1245 1282
= 1154 1214
refl 1152
law 1285
subst 1284 718 719 349 1286
subst 1155 1156 1135 1283 1287
+ 929 258
+ 799 1289
= 1 1154
+ 799 258
+ 1292 929
* 17 727
+ 1294 363
+ 1295 1169
= 1296 1
+ 258 929
+ 799 1298
+ 363 1169
+ 1294 1300
+ 1294 1
= 1301 1302
+ 1 363
= 1187 1304
spec 15 258 349
spec 1305 929 1306
refl 1299
law 1308
subst 1303 1298 1289 1307 1309
+ 1295 1
+ 1294 1187
= 1311 1312
* 105 1112
+ 1314 5
+ 1315 1
+ 1314 8
= 1316 1317
all 1318
spec 23 799 349
spec 1319 258 1320
spec 1313 929 1321
subst 1297 1299 1290 1310 1322
+ 1292 959
+ 1295 1148
= 1325 1311
refl 1324
law 1327
subst 1326 959 929 1210 1328
= 1153 1
+ 258 799
spec 1305 799 1306
= 1153 1187
spec 1208 5 1209
refl 718
law 1335
subst 1333 570 799 1334 1336
subst 1330 1331 1292 1332 1337
subst 1284 718 1292 1338 1286
subst 1155 1324 1293 1329 1339
subst 1155 1293 1290 1323 1340
subst 1291 1152 1290 1341 1286
+ 1289 799
+ 1169 363
+ 1344 1294
= 1345 1
+ 929 1292
+ 1169 1302
+ 1169 1
+ 1294 1349
= 1348 1350
* 120 1112
+ 1352 8
+ 1352 1
+ 5 1354
= 1353 1355
all 1356
spec 34 929 349
spec 1357 799 1358
spec 1351 258 1359
+ 929 1331
+ 363 1294
+ 1169 1362
= 1363 1349
refl 1361
law 1365
subst 1364 1331 1292 1332 1366
+ 1344 1
+ 1169 1187
= 1368 1369
+ 1352 5
+ 1371 1
= 1372 1353
all 1373
spec 23 929 349
spec 1374 258 1375
spec 1370 799 1376
subst 1346 1361 1347 1367 1377
subst 1346 1347 1290 1360 1378
+ 1289 570
+ 1344 1143
= 1381 1368
refl 1380
law 1383
subst 1382 570 799 1334 1384
+ 1 1143
= 1150 1386
= 1149 1
= 1149 1187
refl 1146
law 1390
subst 1389 959 929 1210 1391
subst 1388 1298 1289 1307 1392
refl 1147
law 1394
subst 1387 1146 1289 1393 1395
subst 1151 1380 1343 1385 1396
subst 1151 1343 1290 1379 1397
subst 1151 1290 1152 1342 1398
subst 1151 1152 1135 1288 1399
= 1144 1386
refl 1140
law 1402
subst 1401 1139 1146 349 1403
subst 1145 1147 1135 1400 1404
+ 841 363
+ 799 1406
= 1 1144
+ 1406 799
* 120 727
+ 1410 569
+ 1411 1294
= 1412 1
+ 799 363
+ 841 1414
+ 1410 1302
+ 1410 1
+ 1294 1417
= 1416 1418
* 258 1112
+ 1420 8
+ 1420 1
+ 5 1422
= 1421 1423
all 1424
spec 34 841 349
spec 1425 799 1426
spec 1419 363 1427
+ 363 799
+ 841 1429
+ 569 1294
+ 1410 1431
= 1432 1417
+ 569 1
+ 1 569
= 1434 1435
spec 15 363 349
spec 1436 799 1437
refl 1430
law 1439
subst 1433 1429 1414 1438 1440
+ 1411 1
+ 1410 1434
= 1442 1443
+ 1420 5
+ 1445 1
= 1446 1421
all 1447
spec 23 841 349
spec 1448 363 1449
spec 1444 799 1450
subst 1413 1430 1415 1441 1451
subst 1413 1415 1407 1428 1452
+ 1406 570
+ 1411 1143
= 1455 1442
refl 1454
law 1457
subst 1456 570 799 1334 1458
= 1142 1
+ 363 841
spec 1436 841 1437
= 1142 1434
spec 1208 105 1209
refl 1139
law 1465
subst 1463 757 841 1464 1466
subst 1460 1461 1406 1462 1467
subst 1401 1139 1406 1468 1403
subst 1145 1454 1409 1459 1469
subst 1145 1409 1407 1453 1470
subst 1408 1140 1407 1471 1403
+ 799 841
+ 363 1473
+ 1294 1410
+ 569 1475
= 1476 1
+ 799 1461
+ 569 1410
+ 1294 1479
= 1480 1302
refl 1478
law 1482
subst 1481 1461 1406 1462 1483
+ 569 1302
+ 1294 1434
= 1485 1486
+ 727 8
+ 727 1
+ 5 1489
= 1488 1490
all 1491
spec 34 363 349
spec 1492 799 1493
spec 1487 841 1494
subst 1477 1478 1407 1484 1495
= 1126 1434
= 1125 1
* 569 1198
+ 17 120
* 727 1500
= 1501 1
+ 570 757
+ 1143 1141
= 1504 1
+ 799 757
+ 1294 1141
= 1507 1302
refl 1506
law 1509
subst 1508 757 841 1464 1510
+ 1 1141
= 1504 1512
refl 1503
law 1514
subst 1513 570 799 1334 1515
subst 1505 1506 1473 1511 1516
* 727 25
+ 1143 730
= 1518 1519
spec 1227 5 1228
spec 1520 105 1521
subst 1502 1503 1473 1517 1522
= 1125 730
spec 778 5 779
refl 1132
law 1526
subst 1524 139 1198 1525 1527
subst 1498 1499 1473 1523 1528
refl 1133
law 1530
subst 1497 1132 1473 1529 1531
subst 1138 1474 1407 1496 1532
subst 1138 1407 1140 1472 1533
subst 1138 1140 1135 1405 1534
mp 1136 1137 1535
intro 1536
mp 1130 1131 1537
intro 1538
mp 1123 349 1539
intro 1540
gen 1541
mp 722 349 1542
intro 1543
dne 1544
mp 1111 349 1545
intro 1546
gen 1547
mp 725 349 1548
intro 1549
dne 1550
mp 1103 349 1551
intro 1552
gen 1553
mp 265 349 1554
intro 1555
dne 1556
mp 1095 349 1557
intro 1558
gen 1559
mp 268 349 1560
intro 1561
dne 1562
intro 1563
intro 1564
gen 1565
gen 1566
gen 1567
gen 1568
mp 291 1088 1569
intro 1570
+ 105 126
= 294 1572
imp 1573 82
all 1574
imp 1575 82
= 294 126
imp 1577 82
all 1578
imp 1579 82
= 261 5
imp 1581 82
all 1582
imp 1583 82
+ 120 5
= 261 1585
imp 1586 82
all 1587
imp 1588 82
= 261 120
imp 1590 82
all 1591
imp 1592 82
imp 1589 1593
imp 1584 1594
= 366 5
imp 1596 82
all 1597
imp 1598 82
= 366 18
imp 1600 82
all 1601
imp 1602 82
= 366 17
imp 1604 82
all 1605
imp 1606 82
imp 1603 1607
imp 1599 1608
all 1609
spec 240 105 349
spec 1610 17 1611
spec 1595 128 1612
= 128 128
spec 1578 5 349
refl 128
law 1616
mp 1614 1615 1617
intro 1618
mp 1580 1613 1619
= 219 242
spec 1574 1 349
= 292 1
= 1 1572
refl 242
law 1625
subst 1624 242 243 349 1626
+ 0 292
= 1 1628
= 1628 1
+ 0 670
spec 3 670 349
= 1628 2
* 1 120
= 294 1634
spec 59 105 349
spec 1635 1 1636
refl 243
law 1638
subst 1633 219 670 1637 1639
subst 1630 1631 670 1632 1640
subst 1629 243 670 1641 1639
subst 1623 670 243 1642 1637
subst 1623 243 242 1627 1643
mp 1621 1622 1644
intro 1645
mp 1576 1620 1646
mp 319 349 1647
intro 1648
gen 1649
mp 246 349 1650
intro 1651
dne 1652
mp 223 349 1653
intro 1654
gen 1655
mp 249 349 1656
intro 1657
dne 1658
intro 1659
gen 1660
gen 1661
mp 257 1571 1662
intro 1663
+ 5 17
= 219 1665
imp 1666 82
all 1667
imp 1668 82
= 294 17
imp 1670 82
all 1671
imp 1672 82
= 294 18
imp 1674 82
all 1675
imp 1676 82
= 294 5
imp 1678 82
all 1679
imp 1680 82
imp 1677 1681
imp 1673 1682
= 261 17
imp 1684 82
all 1685
imp 1686 82
= 261 18
imp 1688 82
all 1689
imp 1690 82
imp 1691 1584
imp 1687 1692
all 1693
spec 235 17 349
spec 1694 1 1695
spec 1683 5 1696
mp 231 1697 349
= 25 42
spec 15 5 349
spec 1699 1 1700
subst 1681 8 13 1701 349
mp 1669 1698 1702
intro 1703
intro 1704
gen 1705
gen 1706
gen 1707
mp 241 1664 1708
intro 1709
+ 105 17
= 294 1711
imp 1712 82
all 1713
= 261 105
imp 1715 82
all 1716
imp 1717 82
+ 120 105
+ 1719 1
= 1720 120
imp 1721 82
all 1722
imp 1723 82
= 17 0
= 1 105
refl 17
law 1727
subst 1726 17 0 349 1728
spec 85 120 349
subst 1599 0 17 1729 1730
intro 1731
= 106 0
imp 1733 82
all 1734
imp 1735 82
spec 217 17 349
+ 105 120
+ 1738 1
+ 0 120
= 1739 1740
imp 1741 82
all 1742
imp 1743 82
+ 1585 1
+ 0 5
= 1745 1746
imp 1747 82
all 1748
imp 1749 82
= 121 0
imp 1751 82
all 1752
imp 1753 82
imp 1750 1754
+ 258 5
+ 1756 1
= 1757 18
imp 1758 82
all 1759
imp 1760 82
= 917 17
imp 1762 82
all 1763
imp 1764 82
imp 1761 1765
all 1766
spec 147 17 349
spec 1767 0 1768
spec 1755 105 1769
= 1720 1740
imp 1771 82
all 1772
imp 1773 82
= 1739 1719
imp 1775 82
all 1776
imp 1777 82
+ 120 258
+ 1779 1
+ 258 120
= 1780 1781
imp 1782 82
all 1783
imp 1784 82
+ 1781 1
= 1786 5
imp 1787 82
all 1788
imp 1789 82
= 1780 5
imp 1791 82
all 1792
imp 1793 82
imp 1790 1794
imp 1785 1795
+ 0 105
+ 258 363
+ 1798 1
= 1799 17
imp 1800 82
all 1801
imp 1802 82
= 1799 5
imp 1804 82
all 1805
imp 1806 82
imp 101 1807
imp 1803 1808
all 1809
+ 17 105
spec 118 1811 349
spec 1810 1711 1812
spec 1796 1797 1813
= 1811 1711
= 1738 1
imp 1816 1794
spec 103 1811 349
spec 1817 1711 1818
= 1 1719
spec 778 17 779
refl 1711
law 1822
subst 1820 1711 1811 1821 1823
mp 1815 1819 1824
mp 1778 1814 1825
= 121 1740
imp 1827 82
all 1828
imp 1829 82
= 1786 258
imp 1831 82
all 1832
imp 1833 82
= 917 5
imp 1835 82
all 1836
imp 1837 82
imp 1838 1790
imp 1834 1839
+ 363 258
+ 1841 1
= 1842 17
imp 1843 82
all 1844
imp 1845 82
= 1842 5
imp 1847 82
all 1848
imp 1849 82
imp 101 1850
imp 1846 1851
all 1852
spec 118 1711 349
spec 1853 105 1854
spec 1840 1797 1855
mp 1724 1856 349
= 105 1797
= 120 1
imp 1859 1838
spec 103 105 349
spec 1860 1797 1861
= 1 1740
spec 3 105 349
refl 1797
law 1865
subst 1863 1797 105 1864 1866
mp 1858 1862 1867
mp 1830 1857 1868
mp 1774 1826 1869
mp 1744 1770 1870
mp 1736 1737 1871
mp 1725 1732 1872
intro 1873
+ 259 1
= 1875 120
imp 1876 82
all 1877
imp 1878 82
= 1720 259
imp 1880 82
all 1881
imp 1882 82
= 1786 754
imp 1884 82
all 1885
imp 1886 82
+ 754 1
= 1888 5
imp 1889 82
all 1890
imp 1891 82
imp 1892 1790
imp 1887 1893
spec 1853 294 1854
spec 1894 105 1895
= 1711 294
= 1719 1
imp 1898 1790
spec 103 1711 349
spec 1899 294 1900
= 1 259
refl 294
law 1903
subst 1902 294 1711 349 1904
mp 1897 1901 1905
mp 1883 1896 1906
+ 1061 1
= 1908 120
imp 1909 82
all 1910
imp 1911 82
= 1875 1061
imp 1913 82
all 1914
imp 1915 82
* 363 105
= 1888 1917
imp 1918 82
all 1919
imp 1920 82
+ 1917 1
= 1922 5
imp 1923 82
all 1924
imp 1925 82
imp 1926 1892
imp 1921 1927
+ 757 1
= 1929 17
imp 1930 82
all 1931
imp 1932 82
= 1929 5
imp 1934 82
all 1935
imp 1936 82
imp 101 1937
imp 1933 1938
all 1939
spec 118 294 349
spec 1940 292 1941
spec 1928 105 1942
= 917 258
imp 1944 82
all 1945
imp 1946 82
= 1187 363
imp 1948 82
all 1949
imp 1950 82
= 1888 364
imp 1952 82
all 1953
imp 1954 82
imp 101 1955
imp 1951 1956
= 1434 569
imp 1958 82
all 1959
imp 1960 82
+ 959 1
= 1962 570
imp 1963 82
all 1964
imp 1965 82
imp 101 1966
imp 1961 1967
all 1968
= 1489 105
imp 1970 82
all 1971
imp 1972 82
+ 1143 1
= 1974 128
imp 1975 82
all 1976
imp 1977 82
imp 101 1978
imp 1973 1979
all 1980
all 1981
spec 137 120 349
spec 1982 120 1983
spec 1969 1 1984
spec 1957 5 1985
spec 90 120 349
mp 1947 1986 1987
imp 114 82
= 8 105
imp 1990 82
all 1991
imp 1992 82
imp 1989 1993
spec 179 5 349
spec 1994 1 1995
mp 173 1996 349
mp 177 1988 1997
mp 1916 1943 1998
= 292 105
= 1061 1
imp 2001 1926
spec 103 292 349
spec 2002 105 2003
mp 2000 2004 349
mp 1912 1999 2005
mp 1879 1907 2006
mp 1724 1874 2007
mp 1718 349 2008
intro 2009
= 366 120
imp 2011 82
all 2012
imp 2013 82
spec 2012 1 349
= 411 1719
+ 1 364
= 2017 777
= 364 120
imp 2018 2019
+ 1 959
= 2021 13
= 959 5
imp 2022 2023
all 2024
spec 46 261 349
spec 2025 105 2026
spec 2020 120 2027
= 589 1
+ 1061 261
+ 1917 364
= 2031 1
* 258 25
* 363 139
= 2034 1
= 2034 366
refl 2033
law 2037
subst 2036 25 5 349 2038
subst 2035 259 1719 349 2039
= 1 2034
* 363 106
+ 1917 366
= 2042 2043
* 569 8
+ 570 572
= 2045 2046
all 2047
spec 67 258 349
spec 2048 17 2049
spec 2044 1 2050
subst 2041 2033 2030 2051 2038
subst 2032 2033 1719 2040 2052
= 589 2017
= 1 1917
refl 1061
law 2056
subst 2055 1061 120 349 2057
refl 411
law 2059
subst 2054 120 1061 2058 2060
subst 2029 2030 1719 2053 2061
mp 2016 2028 2062
mp 1715 2015 2063
intro 2064
mp 2014 349 2065
intro 2066
gen 2067
mp 100 349 2068
intro 2069
dne 2070
mp 1718 349 2071
intro 2072
mp 173 2010 2073
intro 2074
dne 2075
mp 1718 349 2076
intro 2077
gen 2078
mp 1714 349 2079
intro 2080
dne 2081
mp 1673 349 2082
intro 2083
gen 2084
mp 222 349 2085
intro 2086
dne 2087
intro 2088
intro 2089
gen 2090
gen 2091
gen 2092
mp 236 1710 2093
intro 2094
spec 192 1 349
spec 191 0 2096
mp 216 2097 349
spec 95 1 349
mp 95 2098 2099
intro 2100
gen 2101
mp 218 2095 2102
intro 2103
spec 345 1 349
mp 197 2105 349
mp 201 2106 349
intro 2107
intro 2108
gen 2109
intro 2110
gen 2111
gen 2112
mp 212 2104 2113
intro 2114
= 150 17
imp 2116 82
all 2117
imp 2118 82
spec 162 5 349
s 105
+ 2121 1
= 2122 17
imp 2123 82
all 2124
imp 2125 82
= 2122 5
imp 2127 82
all 2128
imp 2129 82
imp 101 2130
imp 2126 2131
s 120
+ 2133 1
= 2134 17
imp 2135 82
all 2136
imp 2137 82
= 2134 5
imp 2139 82
all 2140
imp 2141 82
imp 101 2142
imp 2138 2143
all 2144
spec 118 6 349
spec 2145 1 2146
spec 2132 5 2147
imp 661 82
imp 2149 2130
imp 114 2150
spec 188 5 349
spec 2151 1 2152
mp 101 2153 349
mp 181 2154 349
mp 185 2148 2155
mp 177 2156 349
mp 2119 2120 2157
intro 2158
dne 2159
intro 2160
intro 2161
gen 2162
gen 2163
mp 193 2115 2164
intro 2165
spec 171 1 349
mp 165 2167 349
= 2134 105
imp 2169 82
all 2170
imp 2171 82
spec 2170 1 349
+ 2133 5
= 2174 1
= 1 1124
refl 139
law 2177
subst 2176 139 17 349 2178
subst 1726 17 139 2179 1728
= 2174 121
= 1 17
refl 5
law 2183
subst 2182 5 166 349 2184
+ 202 1233
+ 105 166
+ 120 6
= 1 2188
= 2188 1
+ 202 1
+ 105 2191
+ 202 5
+ 120 2193
= 2194 1
+ 202 106
+ 202 1585
= 2197 2191
spec 778 1 779
refl 2196
law 2200
subst 2198 106 1233 2199 2201
+ 120 2191
+ 202 121
= 2203 2204
+ 258 8
+ 5 917
= 2206 2207
all 2208
spec 34 105 349
spec 2209 202 2210
spec 2205 1 2211
subst 2195 2196 2186 2202 2212
= 2188 121
= 6 1
+ 1 202
spec 15 1 349
spec 14 202 2217
+ 5 202
= 1 2219
= 2219 1
+ 1 0
s 2222
s 685
= 2224 166
add0 1
law 2226
refl 2223
law 2228
subst 2225 2222 1 2227 2229
addS 1 0
law 2231
subst 2221 2223 166 2230 2232
refl 2216
law 2234
subst 2220 2216 166 2233 2235
subst 2215 2216 2191 2218 2236
refl 2187
law 2238
subst 2214 166 2191 2237 2239
subst 2190 2192 2186 2213 2240
subst 2189 2187 2186 2241 2239
+ 202 105
+ 2243 1
+ 202 120
+ 2245 5
= 2246 1
+ 2245 1
= 2248 2204
+ 2193 1
+ 202 8
= 2250 2251
all 2252
spec 23 202 349
spec 2253 105 2254
spec 2249 1 2255
subst 2247 2196 2186 2202 2256
= 2174 13
= 2133 1
+ 105 202
spec 778 202 779
+ 120 202
= 1 2262
= 2262 1
+ 105 0
s 2265
+ 120 0
s 2267
= 2268 166
add0 105
law 2270
refl 2266
law 2272
subst 2269 2265 105 2271 2273
addS 105 0
law 2275
subst 2264 2266 2121 2274 2276
refl 2260
law 2278
subst 2263 2260 2121 2277 2279
subst 2259 2260 2243 2261 2280
refl 2122
law 2282
subst 2258 2121 2243 2281 2283
subst 2175 2244 2186 2257 2284
subst 2175 2186 2187 2242 2285
subst 2181 166 5 2185 2286
subst 2175 139 17 2180 2287
mp 2123 2173 2288
intro 2289
mp 2172 349 2290
intro 2291
gen 2292
mp 169 2168 2293
intro 2294
dne 2295
mp 2126 349 2296
intro 2297
= 105 1
= 105 106
= 1 5
refl 1
law 2302
subst 2301 1 0 349 2303
= 1 2265
+ 17 0
add0 17
law 2307
refl 2306
law 2309
subst 2305 2306 17 2308 2310
subst 2300 0 1 2304 2311
subst 2299 25 5 349 2312
mp 37 349 2313
intro 2314
dne 2315
mp 2126 349 2316
intro 2317
mp 165 2298 2318
intro 2319
dne 2320
mp 2126 349 2321
intro 2322
gen 2323
mp 100 349 2324
intro 2325
dne 2326
intro 2327
intro 2328
gen 2329
gen 2330
mp 189 2166 2331
intro 2332
imp 185 82
= 8 149
imp 2335 82
all 2336
imp 2337 82
imp 2334 2338
all 2339
imp 179 2340
all 2341
imp 95 82
imp 2343 216
all 2344
ind 179
mp 95 349 2099
intro 2347
dne 2348
intro 2349
gen 2350
mp 2345 2346 2351
= 25 2121
imp 2353 82
all 2354
imp 2355 82
= 8 2133
imp 2357 82
all 2358
imp 2359 82
spec 156 1 349
spec 155 17 2361
= 121 5
imp 2363 82
all 2364
imp 2365 82
imp 2366 82
= 8 120
imp 2368 82
all 2369
imp 2370 82
imp 2367 2371
spec 2372 1 349
= 2134 6
imp 2374 82
all 2375
imp 2376 82
imp 2366 2377
spec 156 17 349
spec 2378 1 2379
mp 114 2380 349
subst 2142 166 5 2185 2381
mp 2126 349 2382
intro 2383
mp 1989 2373 2384
mp 1993 2362 2385
subst 2360 166 5 2185 2386
mp 2356 349 2387
intro 2388
gen 2389
mp 169 2168 2390
intro 2391
dne 2392
mp 2338 349 2393
intro 2394
= 8 2121
imp 2396 82
all 2397
imp 2398 82
spec 95 6 349
subst 2399 0 1 2304 2400
mp 2338 349 2401
intro 2402
mp 165 2395 2403
intro 2404
dne 2405
intro 2406
gen 2407
intro 2408
gen 2409
mp 2342 2352 2410
mp 180 2333 2411
intro 2412
= 166 0
imp 2414 82
= 6 166
imp 2416 82
all 2417
imp 2418 82
imp 2415 2419
imp 171 2420
all 2421
= 0 0
imp 2423 82
= 0 166
imp 2425 82
all 2426
imp 2427 82
imp 2424 2428
ind 171
refl 0
law 2431
mp 2423 349 2432
intro 2433
dne 2434
intro 2435
mp 2429 2430 2436
= 166 166
spec 2417 1 349
refl 166
law 2440
mp 2438 2439 2441
intro 2442
intro 2443
intro 2444
gen 2445
mp 2422 2437 2446
mp 172 2413 2447
intro 2448
nz 1
law 2450
+ 5 166
= 2452 685
+ 1 6
= 2454 2222
= 6 0
imp 2455 2456
+ 1 149
= 2458 13
= 149 5
imp 2459 2460
all 2461
spec 46 166 349
spec 2462 0 2463
spec 2457 5 2464
+ 17 6
= 2466 1
+ 149 5
= 2468 1
= 1 2306
refl 685
law 2471
subst 2470 685 5 687 2472
subst 2469 5 685 2473 349
+ 202 13
= 1 2468
+ 202 17
+ 2477 5
= 2478 1
+ 202 18
= 2480 2191
refl 2251
law 2482
subst 2481 8 13 1701 2483
+ 2477 1
+ 202 25
= 2485 2486
spec 2253 5 2254
spec 2487 1 2488
subst 2479 2251 2475 2484 2489
= 2468 13
= 149 1
spec 1699 202 1700
+ 17 202
= 1 2494
= 2494 1
s 2306
= 2497 166
refl 2224
law 2499
subst 2498 685 5 687 2500
addS 5 0
law 2502
subst 2496 2224 6 2501 2503
refl 2219
law 2505
subst 2495 2219 6 2504 2506
subst 2492 2219 2193 2493 2507
refl 7
law 2509
subst 2491 6 2193 2508 2510
subst 2469 2250 2475 2490 2511
subst 2476 7 2475 2512 2510
+ 5 2191
+ 17 2193
= 2515 1
+ 17 2191
= 2517 2486
+ 105 8
+ 5 106
= 2519 2520
all 2521
spec 34 5 349
spec 2522 202 2523
spec 2518 1 2524
subst 2516 2251 2475 2484 2525
= 2466 25
refl 2452
law 2528
subst 2527 166 2191 2237 2529
subst 2467 2514 2475 2526 2530
subst 2467 2475 7 2513 2531
subst 2467 7 685 2474 2532
mp 2453 2465 2533
mp 2414 2451 2534
mp 82 349 2535
intro 2536
gen 2537
mp 160 349 2538
intro 2539
dne 2540
intro 2541
gen 2542
mp 163 2449 2543
intro 2544
= 2122 149
imp 2546 82
all 2547
imp 2548 82
spec 2547 1 349
+ 2121 5
= 2551 166
= 1 139
refl 25
law 2554
subst 2553 25 5 349 2555
subst 2182 5 25 2556 2184
= 2551 1
+ 202 42
s 25
s 139
= 1 2561
= 2561 1
+ 42 202
+ 1198 202
= 2565 1
+ 1 2477
= 2514 2251
spec 34 1 349
spec 33 202 2569
spec 2568 17 2570
+ 1 2494
+ 5 2260
= 2573 8
spec 1234 202 1235
refl 2572
law 2576
subst 2574 2494 2477 2575 2577
+ 1198 1
= 2579 2520
spec 23 1 349
spec 22 17 2581
spec 2580 202 2582
subst 2566 2572 2567 2578 2583
subst 2566 2567 2559 2571 2584
s 42
= 1 2565
+ 42 0
s 2588
+ 1198 0
s 2590
= 2591 166
add0 42
law 2593
refl 2589
law 2595
subst 2592 2588 42 2594 2596
addS 42 0
law 2598
subst 2566 2589 2586 2597 2599
refl 2564
law 2601
subst 2587 2564 2586 2600 2602
= 2561 166
refl 2560
law 2605
subst 2604 25 42 1236 2606
subst 2563 2586 2564 2603 2607
subst 2563 2564 2559 2585 2608
subst 2562 2560 2559 2609 2606
+ 2243 5
= 2611 1
+ 202 139
= 2613 2191
refl 2486
law 2615
subst 2614 25 42 1236 2616
= 2244 2196
spec 2253 17 2254
spec 2618 1 2619
subst 2612 2486 2559 2617 2620
= 2551 13
= 2121 1
= 1 2260
= 2260 1
= 2266 166
refl 2497
law 2627
subst 2626 2306 17 2308 2628
addS 17 0
law 2630
subst 2625 2497 149 2629 2631
refl 2494
law 2633
subst 2624 2494 149 2632 2634
subst 2623 2494 2477 2575 2635
refl 150
law 2637
subst 2622 149 2477 2636 2638
subst 2558 2485 2559 2621 2639
subst 2558 2559 2560 2610 2640
subst 2552 25 5 2557 2641
mp 151 2550 2642
intro 2643
mp 2549 349 2644
intro 2645
gen 2646
mp 100 349 2647
intro 2648
dne 2649
intro 2650
gen 2651
gen 2652
mp 157 2545 2653
intro 2654
spec 123 1 349
+ 106 5
= 2657 18
= 1745 106
= 1585 105
imp 2659 2660
+ 258 17
+ 2662 1
= 2663 8
= 2662 5
imp 2664 2665
all 2666
spec 40 106 349
spec 2667 17 2668
spec 2661 5 2669
+ 1585 17
= 2671 1
+ 1 1198
+ 1124 5
= 1 2674
= 2674 1
+ 1500 5
= 2677 1
+ 5 1233
spec 2522 1 2523
spec 32 105 2680
+ 17 1585
= 2682 25
refl 2520
law 2684
subst 2683 106 1233 2199 2685
+ 1500 1
+ 17 121
= 2687 2688
= 140 2519
all 2690
spec 23 5 349
spec 2691 105 2692
spec 2689 1 2693
subst 2678 2520 2679 2686 2694
subst 2678 2679 2673 2681 2695
= 2674 13
refl 140
law 2698
subst 2697 139 1198 1525 2699
subst 2676 2579 2673 2696 2700
subst 2675 140 2673 2701 2699
+ 1233 5
+ 5 120
+ 2704 17
= 2705 1
+ 1 139
+ 5 1124
= 2708 8
refl 2707
law 2710
subst 2709 139 1198 1525 2711
+ 2704 1
+ 5 121
= 2713 2714
spec 22 105 2581
spec 2715 5 2716
subst 2706 2707 2673 2712 2717
= 2671 42
refl 2657
law 2720
subst 2719 106 1233 2199 2721
subst 2672 2703 2673 2718 2722
subst 2672 2673 140 2702 2723
subst 2672 140 18 349 2724
mp 2658 2670 2725
mp 107 2656 2726
intro 2727
mp 125 349 2728
intro 2729
gen 2730
mp 143 349 2731
intro 2732
dne 2733
intro 2734
gen 2735
gen 2736
gen 2737
mp 148 2655 2738
intro 2739
* 258 105
+ 2741 1
= 2742 126
imp 2743 82
all 2744
imp 2745 82
* 363 120
+ 2747 1
= 2748 2741
imp 2749 82
all 2750
imp 2751 82
+ 784 294
+ 2741 2753
= 2754 126
spec 2750 2753 349
* 17 120
+ 2757 57
+ 2747 2758
= 2759 670
= 1 258
+ 363 17
= 1 2762
refl 1756
law 2764
subst 2763 1756 120 349 2765
refl 120
law 2767
subst 2761 120 1756 2766 2768
* 2762 5
+ 2757 2770
+ 2747 2771
* 2762 1
= 2772 2773
= 1 1585
refl 106
law 2776
subst 2775 106 17 349 2777
subst 1726 17 106 2778 1728
= 2772 1
* 1 258
* 105 258
+ 784 2782
+ 2781 2783
+ 57 2784
* 1756 106
* 2762 1585
= 1 2787
= 2787 1
+ 5 258
* 2790 1233
+ 17 363
* 2792 2704
= 2793 1
+ 57 784
+ 2781 2782
+ 2795 2796
+ 932 2757
* 120 363
+ 927 2799
+ 2798 2800
= 2801 1
+ 784 2796
+ 57 2803
+ 2757 2800
+ 932 2805
+ 932 1
= 2806 2807
+ 927 1
+ 2757 2809
+ 2757 1
+ 927 2811
= 2810 2812
+ 2782 8
+ 2782 1
+ 5 2815
= 2814 2816
all 2817
spec 34 784 349
spec 2818 2781 2819
spec 2813 2782 2820
refl 2804
law 2822
subst 2808 2803 2784 2821 2823
+ 2798 1
+ 932 2811
= 2825 2826
+ 934 5
+ 2828 1
+ 934 8
= 2829 2830
all 2831
spec 23 57 349
spec 2832 784 2833
spec 2827 2796 2834
subst 2802 2804 2785 2824 2835
* 5 1233
* 258 1233
+ 2837 2838
* 17 2704
* 363 2704
+ 2840 2841
= 2842 1
+ 2795 2838
+ 2798 2841
= 2845 2825
= 2841 1
+ 261 2741
+ 364 2747
= 2849 1
+ 2781 2741
+ 927 2747
= 2852 2809
= 366 797
spec 59 258 349
spec 2854 105 2855
refl 2851
law 2857
subst 2853 2741 2782 2856 2858
+ 1 2747
= 2849 2860
spec 2854 1 2855
refl 2848
law 2863
subst 2861 261 2781 2862 2864
subst 2850 2851 2796 2859 2865
* 363 8
+ 364 366
= 2867 2868
spec 2048 1 2049
spec 2869 105 2870
subst 2847 2848 2796 2866 2871
refl 2844
law 2873
subst 2846 2838 2796 2872 2874
+ 1 2841
= 2842 2876
= 2840 1
+ 52 784
+ 62 2757
+ 1 2757
= 2880 2881
= 63 663
spec 59 5 349
spec 2883 1 2884
refl 2879
law 2886
subst 2882 52 57 2885 2887
* 105 8
+ 128 219
= 2889 2890
all 2891
spec 67 5 349
spec 2892 1 2893
spec 65 105 2894
subst 2878 2879 2795 2888 2895
refl 2839
law 2897
subst 2877 2837 2795 2896 2898
subst 2843 2844 2797 2875 2899
* 2792 1
+ 63 366
= 2901 2902
* 139 1
+ 219 52
= 2904 2905
all 2906
spec 73 5 349
spec 2907 258 2908
spec 2903 1233 2909
subst 2794 2839 2797 2900 2910
subst 2794 2797 2785 2836 2911
* 2790 106
* 2792 1585
= 2914 2901
refl 2913
law 2916
subst 2915 106 1233 2199 2917
* 1 1585
= 2787 2919
spec 1305 5 1306
refl 2786
law 2922
subst 2920 1756 2790 2921 2923
subst 2789 2913 2791 2918 2924
subst 2789 2791 2785 2912 2925
subst 2788 2786 2785 2926 2923
+ 2781 784
+ 57 2928
+ 2782 2929
+ 927 2757
+ 932 2931
+ 2799 2932
= 2933 1
+ 2782 2928
+ 57 2935
+ 2799 2931
+ 932 2937
= 2938 2807
= 2937 1
+ 2782 784
+ 2781 2941
+ 2799 2757
+ 927 2943
= 2944 2809
+ 2799 1
+ 1 2799
= 2946 2947
spec 15 2782 349
spec 2948 784 2949
refl 2942
law 2951
subst 2945 2941 2783 2950 2952
+ 2799 2809
+ 927 2946
= 2954 2955
* 258 569
+ 2957 8
+ 2957 1
+ 5 2959
= 2958 2960
all 2961
spec 34 2782 349
spec 2962 2781 2963
spec 2956 784 2964
subst 2940 2942 2784 2953 2965
refl 2936
law 2967
subst 2939 2935 2784 2966 2968
+ 2799 2807
+ 932 2946
= 2970 2971
spec 2962 57 2963
spec 2972 2928 2973
subst 2934 2936 2785 2969 2974
* 1756 1
+ 784 2976
+ 2782 2977
+ 2799 2771
= 2979 2946
= 2771 1
+ 57 2781
+ 784 2982
+ 932 927
+ 2757 2984
= 2985 1
+ 784 2781
+ 57 2987
+ 2757 927
+ 932 2989
= 2990 2807
= 2811 2881
spec 15 784 349
spec 2992 2781 2993
refl 2988
law 2995
subst 2991 2987 2928 2994 2996
+ 2757 2807
= 2998 2826
spec 2818 57 2819
spec 2999 2781 3000
subst 2986 2988 2929 2997 3001
= 2771 2811
= 2770 1
* 2790 1
* 2792 5
= 3006 1
+ 52 261
+ 62 364
= 3009 1
+ 57 261
+ 932 364
= 3012 2807
refl 3011
law 3014
subst 3013 261 2781 2862 3015
= 3009 2017
refl 3008
law 3018
subst 3017 52 57 2885 3019
subst 3010 3011 2982 3016 3020
spec 2903 1 2909
subst 3007 3008 2982 3021 3022
= 2770 57
refl 2976
law 3025
subst 3024 1756 2790 2921 3026
subst 3004 3005 2982 3023 3027
refl 2977
law 3029
subst 3003 2976 2982 3028 3030
subst 2981 2983 2929 3002 3031
refl 2978
law 3033
subst 2980 2977 2929 3032 3034
+ 1 2771
= 2772 3036
+ 2741 2977
refl 3038
law 3039
subst 3037 2741 2782 2856 3040
subst 2780 2978 2930 3035 3041
subst 2780 2930 2785 2975 3042
subst 2780 2785 2786 2927 3043
subst 2774 106 17 2779 3044
subst 2760 1756 120 2769 3045
mp 2755 2756 3046
intro 3047
mp 2752 349 3048
intro 3049
gen 3050
mp 109 349 3051
intro 3052
dne 3053
mp 2746 349 3054
intro 3055
gen 3056
mp 124 349 3057
intro 3058
dne 3059
intro 3060
intro 3061
gen 3062
gen 3063
gen 3064
gen 3065
mp 138 2740 3066
intro 3067
= 121 17
imp 3069 82
all 3070
imp 3071 82
= 917 105
imp 3073 82
all 3074
imp 3075 82
+ 120 8
= 3077 17
spec 3074 8 349
+ 258 18
= 3080 1
= 3080 13
= 1 120
= 1 2662
refl 1585
law 3085
subst 3084 1585 105 349 3086
refl 105
law 3088
subst 3083 105 1585 3087 3089
+ 1 2704
+ 2662 5
= 1 3092
= 3092 1
+ 17 258
+ 3095 5
= 3096 1
+ 5 777
spec 32 120 2680
+ 17 1756
= 3100 25
spec 919 1 920
refl 2714
law 3103
subst 3101 121 777 3102 3104
+ 3095 1
+ 17 917
= 3106 3107
spec 2691 120 2692
spec 3108 1 3109
subst 3097 2714 3098 3105 3110
subst 3097 3098 3091 3099 3111
= 3092 13
spec 919 5 920
refl 1745
law 3115
subst 3113 1585 2704 3114 3116
subst 3094 2713 3091 3112 3117
subst 3093 1745 3091 3118 3116
+ 120 13
+ 258 1665
= 3121 1
+ 1 1585
+ 5 2662
= 3124 8
refl 3123
law 3126
subst 3125 1585 2704 3114 3127
spec 1190 1 1191
spec 2208 5 3129
subst 3122 3123 3091 3128 3130
= 3080 917
refl 3077
law 3133
subst 3132 8 13 1701 3134
subst 3081 3120 3091 3131 3135
subst 3081 3091 1745 3119 3136
subst 3082 1585 105 3090 3137
subst 3081 106 17 2779 3138
mp 3078 3079 3139
intro 3140
mp 3076 349 3141
intro 3142
gen 3143
mp 109 349 3144
intro 3145
dne 3146
mp 3072 349 3147
intro 3148
gen 3149
mp 109 349 3150
intro 3151
dne 3152
intro 3153
intro 3154
gen 3155
gen 3156
gen 3157
mp 119 3068 3158
intro 3159
= 685 1
spec 99 0 349
= 2306 1
subst 3163 5 1 349 687
mp 3161 3162 3164
intro 3165
intro 3166
gen 3167
gen 3168
mp 104 3160 3169
intro 3170
spec 93 1 349
spec 3 1 349
mp 3 3172 3173
intro 3174
gen 3175
mp 96 3171 3176
intro 3177
= 2222 1
spec 88 0 349
mp 3179 3180 2227
intro 3181
gen 3182
mp 91 3178 3183
intro 3184
* 1 0
= 3186 0
spec 83 0 349
mul0 1
law 3189
mp 3187 3188 3190
intro 3191
gen 3192
mp 86 3185 3193
intro 3194
* 62 166
* 5 166
* 17 3197
= 3196 3198
imp 77 3199
all 3200
* 52 0
* 5 3186
= 3202 3203
ind 77
* 62 0
= 3206 1
= 0 1
* 5 0
= 656 63
= 1 3209
refl 3186
law 3212
subst 3211 3186 0 3190 3213
refl 3209
law 3215
subst 3210 0 3186 3214 3216
= 1 656
mul0 5
law 3219
subst 3218 3209 0 3220 3216
subst 3208 3209 3203 3217 3221
mul0 52
law 3223
subst 3207 0 3203 3222 3224
mp 3204 3205 3225
* 739 6
= 3227 1
+ 75 62
* 739 5
+ 3230 739
= 3231 1
+ 76 62
* 105 62
+ 3234 739
= 3235 1
+ 52 5
* 17 3237
+ 62 17
* 105 3239
= 3240 219
* 17 6
= 1 3242
mulS 5 1
law 3244
refl 3197
law 3246
subst 3243 3197 3237 3245 3247
refl 3238
law 3249
subst 3241 3237 3197 3248 3250
= 1 3240
+ 62 1
* 105 3253
+ 3234 219
= 3254 3255
* 120 8
+ 292 294
= 3257 3258
all 3259
spec 67 17 349
spec 3260 52 3261
spec 3256 5 3262
subst 3252 3238 3233 3263 3250
subst 3236 3238 3198 3251 3264
+ 1 739
= 3231 3266
refl 3229
law 3268
subst 3267 75 76 349 3269
subst 3232 3233 3198 3265 3270
mulS 62 1
law 3272
subst 3228 3229 3198 3271 3273
intro 3274
gen 3275
mp 3201 3226 3276
gen 3277
gen 3278
mp 80 3195 3279
intro 3280
* 1711 5
= 3282 1
* 1 18
* 5 1711
= 3285 1
+ 663 57
+ 784 932
= 3288 1
+ 63 57
+ 128 932
+ 128 1
= 3291 3292
spec 59 1 349
spec 58 5 3294
refl 3290
law 3296
subst 3293 57 52 3295 3297
+ 1 932
= 3288 3299
spec 58 17 3294
refl 3287
law 3302
subst 3300 663 63 3301 3303
subst 3289 3290 70 3298 3304
* 5 106
+ 784 52
= 3306 3307
spec 67 1 349
spec 66 17 3309
spec 3308 5 3310
subst 3286 3287 70 3305 3311
* 1711 1
* 1 1711
= 3313 3314
spec 59 18 349
spec 3315 1 3316
subst 3283 3284 70 3312 3317
gen 3318
gen 3319
gen 3320
mp 74 3281 3321
intro 3322
* 17 2452
* 17 166
+ 62 3325
= 3324 3326
imp 65 3327
all 3328
* 5 2222
+ 52 3209
= 3330 3331
ind 65
* 17 685
= 3334 1
= 62 1
+ 52 0
+ 62 0
= 3338 3253
refl 3337
law 3340
subst 3339 0 3209 3221 3341
= 1 3338
add0 52
law 3344
subst 3343 3337 52 3345 3341
subst 3336 3337 3331 3342 3346
= 3334 63
refl 3330
law 3349
subst 3348 2222 1 2227 3350
subst 3335 52 3331 3347 3351
mp 3332 3333 3352
* 105 2466
= 3354 1
* 17 9
s 18
* 105 3357
= 3358 1
+ 61 17
* 105 18
+ 3361 105
= 3362 1
+ 64 17
+ 739 128
+ 3365 105
= 3366 1
+ 63 17
+ 62 3368
+ 128 105
+ 739 3370
+ 739 1
= 3371 3372
* 105 6
= 1 3374
mulS 17 1
law 3376
refl 3325
law 3378
subst 3375 3325 3368 3377 3379
refl 3369
law 3381
subst 3373 3368 3325 3380 3382
+ 3365 1
+ 739 3292
= 3384 3385
* 120 105
+ 3387 5
+ 3388 1
+ 3387 8
= 3389 3390
all 3391
spec 23 62 349
spec 3392 63 3393
spec 3386 17 3394
subst 3367 3369 3326 3383 3395
= 3362 1233
refl 3360
law 3398
subst 3397 61 64 349 3399
subst 3363 3364 3326 3396 3400
mulS 17 8
law 3402
subst 3359 3360 3326 3401 3403
= 3354 219
addS 5 1
law 3406
refl 3324
law 3408
subst 3405 2452 9 3407 3409
subst 3355 3356 3326 3404 3410
intro 3411
gen 3412
mp 3329 3353 3413
gen 3414
gen 3415
mp 68 3323 3416
intro 3417
* 166 5
= 3197 3419
imp 58 3420
all 3421
= 3186 48
ind 58
= 3209 1
* 0 5
= 1 3426
spec 49 1 349
refl 48
law 3429
subst 3427 48 0 3428 3430
subst 3425 0 48 3431 3190
mp 3423 3424 3432
= 3242 1
= 3239 1
+ 57 5
* 6 17
= 1 3437
spec 55 1 349
spec 54 5 3439
refl 3419
law 3441
subst 3438 3419 3436 3440 3442
= 3239 42
refl 3237
law 3445
subst 3444 52 57 349 3446
subst 3435 3436 3419 3443 3447
subst 3434 3237 3419 3448 3245
intro 3449
gen 3450
mp 3422 3433 3451
gen 3452
mp 60 3418 3453
intro 3454
* 6 166
+ 3197 166
= 3456 3457
imp 54 3458
all 3459
* 166 0
+ 3186 0
= 3461 3462
ind 54
* 6 0
= 3465 1
+ 3209 0
= 1 3467
add0 3186
law 3469
refl 3462
law 3471
subst 3468 3462 3186 3470 3472
subst 3208 3186 3462 3473 3214
mul0 166
law 3475
subst 3466 0 3462 3474 3476
mp 3463 3464 3477
* 149 6
= 3479 1
+ 51 6
* 149 5
+ 3482 149
= 3483 1
+ 53 6
+ 62 5
+ 3486 149
= 3487 1
+ 53 5
s 3489
+ 3486 17
s 3491
= 3492 1
+ 3237 1
s 3494
+ 3239 5
s 3496
= 3497 1
+ 3237 166
+ 3239 6
= 3500 2454
refl 3499
law 3502
subst 3501 3237 3197 3248 3503
= 1 3500
addS 3237 1
law 3506
subst 3505 3499 3495 3507 3503
subst 3498 3499 3457 3504 3508
= 3492 166
+ 3486 1
+ 3253 5
= 3511 3512
+ 739 5
+ 3514 1
+ 3372 5
= 3515 3516
all 3517
spec 29 52 349
spec 3518 1 3519
spec 3513 5 3520
refl 3490
law 3522
subst 3510 3489 3494 3521 3523
subst 3493 3495 3457 3509 3524
addS 53 5
law 3526
subst 3488 3490 3457 3525 3527
= 3483 2458
refl 3481
law 3530
subst 3529 51 53 349 3531
subst 3484 3485 3457 3528 3532
mulS 6 1
law 3534
subst 3480 3481 3457 3533 3535
intro 3536
gen 3537
mp 3460 3478 3538
gen 3539
mp 56 3455 3540
intro 3541
* 0 166
= 3543 0
imp 49 3544
all 3545
* 0 0
= 3547 0
ind 49
mul0 0
law 3550
mp 3548 3549 3551
* 0 6
= 3553 1
+ 48 0
+ 3426 0
= 3556 1
add0 48
law 3558
subst 3557 48 0 349 3559
mulS 0 1
law 3561
subst 3554 3555 0 3560 3562
intro 3563
gen 3564
mp 3546 3552 3565
mp 50 3542 3566
intro 3567
= 106 25
= 105 17
imp 3569 3570
= 121 8
= 120 5
imp 3572 3573
all 3574
spec 40 17 349
spec 3575 5 3576
spec 3571 1 3577
= 139 1
= 1198 1
spec 14 5 2217
subst 3580 13 8 3581 349
subst 3579 42 8 3582 1236
mp 36 3578 3583
intro 3584
gen 3585
gen 3586
gen 3587
mp 47 3568 3588
intro 3589
+ 17 166
= 3591 2452
imp 3592 37
imp 38 3593
all 3594
= 685 2222
imp 3596 97
ind 38
subst 3163 2222 1 2227 349
subst 661 685 1 3599 2473
intro 3600
mp 3597 3598 3601
= 2560 9
inj 25 8
law 3604
+ 105 6
= 3606 1
subst 3607 2452 9 3407 349
= 1 3606
addS 17 1
law 3610
refl 3591
law 3612
subst 3609 3591 2560 3611 3613
subst 2563 3591 9 3608 3614
mp 3603 3605 3615
mp 36 349 3616
intro 3617
intro 3618
gen 3619
mp 3595 3602 3620
gen 3621
gen 3622
mp 41 3590 3623
intro 3624
+ 105 18
= 3626 1
+ 1711 5
= 3628 1
+ 1665 1
+ 1811 1
+ 17 106
= 3631 3632
spec 2691 17 2692
spec 3633 1 3634
= 3628 13
spec 1234 5 1235
refl 19
law 3638
subst 3636 18 1665 3637 3639
subst 3629 3630 31 3635 3640
= 1 3628
+ 1711 1
+ 105 25
= 3643 3644
= 1745 3077
all 3646
spec 23 17 349
spec 3647 5 3648
spec 3645 1 3649
subst 3642 19 20 3650 3639
subst 3627 19 31 3641 3651
gen 3652
gen 3653
gen 3654
mp 35 3625 3655
intro 3656
+ 17 13
+ 139 17
= 1 3659
spec 3647 1 3648
spec 2690 5 3661
refl 26
law 3663
subst 3660 26 3658 3662 3664
= 3626 106
refl 20
law 3667
subst 3666 8 13 1701 3668
subst 3627 3658 26 3665 3669
subst 3629 20 26 3670 3650
gen 3671
gen 3672
gen 3673
mp 30 3657 3674
intro 3675
+ 18 166
+ 17 2452
= 3677 3678
imp 21 3679
all 3680
+ 8 0
+ 5 2222
= 3682 3683
ind 21
+ 18 0
= 3686 1
= 18 25
= 1 685
refl 2222
law 3690
subst 3689 2222 1 2227 3691
refl 8
law 3693
subst 3688 1 2222 3692 3694
add0 8
law 3696
subst 3687 8 3683 3695 3697
mp 3684 3685 3698
+ 1711 6
= 3700 1
s 19
s 3628
= 3703 1
s 20
s 3626
= 3706 1
+ 17 9
+ 105 3357
= 3709 106
= 1 2466
subst 3711 2452 9 3407 2529
refl 3708
law 3713
subst 3710 9 2452 3712 3714
= 1 3709
addS 17 8
law 3717
subst 3716 3708 3705 3718 3714
subst 3707 3708 3678 3715 3719
= 3703 166
refl 3702
law 3722
subst 3721 19 20 349 3723
subst 3704 3705 3678 3720 3724
addS 18 1
law 3726
subst 3701 3702 3678 3725 3727
intro 3728
gen 3729
mp 3681 3699 3730
gen 3731
gen 3732
mp 24 3676 3733
intro 3734
+ 166 5
= 2452 3736
imp 14 3737
all 3738
= 2222 2
ind 14
= 1 1746
refl 2
law 3743
subst 3742 2 1 3173 3744
subst 3161 1 2 3745 2227
mp 3740 3741 3746
= 3357 1
s 13
+ 6 17
= 1 3750
spec 11 1 349
spec 10 5 3752
refl 3736
law 3754
subst 3751 3736 3749 3753 3755
= 3357 166
refl 9
law 3758
subst 3757 8 13 349 3759
subst 3748 3749 3736 3756 3760
subst 2467 9 3736 3761 3407
intro 3762
gen 3763
mp 3739 3747 3764
gen 3765
mp 16 3735 3766
intro 3767
+ 6 166
s 2452
= 3769 3770
imp 10 3771
all 3772
+ 166 0
= 3774 2223
ind 10
+ 6 0
= 3777 1
subst 2416 1 2222 3692 2441
add0 166
law 3780
subst 3778 166 2223 3779 3781
mp 3775 3776 3782
+ 149 6
= 3784 1
s 7
s 2468
= 3787 1
s 9
s 3357
= 3790 166
refl 3789
law 3792
subst 3791 9 2452 3712 3793
= 3787 166
refl 3786
law 3796
subst 3795 7 9 349 3797
subst 3788 3789 3770 3794 3798
addS 6 1
law 3800
subst 3785 3786 3770 3799 3801
intro 3802
gen 3803
mp 3773 3783 3804
gen 3805
mp 12 3768 3806
intro 3807
+ 0 166
= 3809 166
imp 3 3810
all 3811
+ 0 0
= 3813 0
ind 3
add0 0
law 3816
mp 3814 3815 3817
+ 0 6
= 3819 1
s 2
s 1746
= 3822 166
refl 3821
law 3824
subst 3823 2 1 349 3825
addS 0 1
law 3827
subst 3820 3821 166 3826 3828
intro 3829
gen 3830
mp 3812 3818 3831
mp 4 3808 3832"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 4
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 4 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((n1 + (n0 * n3)) = (n2 + (n0 * n4))) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0)))))) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0)))))) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, ((n1 + (n0 * n3)) = (n2 + (n0 * n4))))) → (((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0)))))) ∧ ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))))))))) :=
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
