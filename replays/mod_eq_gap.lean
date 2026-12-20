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
v n0
+ 0 1
v n1
= 2 3
v n4
v n5
* 6 3
+ 5 7
v n3
* 6 1
+ 9 10
= 8 11
bot
imp 12 13
all 14
imp 15 13
imp 16 13
all 17
imp 18 13
* 5 1
= 20 3
imp 21 13
all 22
imp 23 13
imp 19 24
imp 24 19
imp 26 13
imp 25 27
imp 28 13
imp 4 29
all 30
all 31
all 32
all 33"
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
= 52 0
bot
imp 75 76
all 77
imp 78 76
all 79
= 8 5
imp 81 76
all 82
imp 83 76
all 84
= 2 5
imp 86 76
all 87
imp 88 76
all 89
= 5 1
= 25 5
imp 92 76
all 93
imp 94 76
imp 91 95
all 96
all 97
v n3
+ 99 1
= 100 17
imp 101 76
all 102
imp 103 76
= 100 5
imp 105 76
all 106
imp 107 76
imp 95 108
imp 104 109
all 110
all 111
all 112
v n4
+ 114 1
= 115 99
imp 116 76
all 117
imp 118 76
* 114 17
+ 120 1
* 99 5
= 121 122
imp 123 76
all 124
imp 125 76
imp 95 126
imp 119 127
all 128
all 129
all 130
all 131
+ 99 5
+ 133 1
= 134 18
imp 135 76
all 136
imp 137 76
imp 138 104
all 139
all 140
all 141
s 17
+ 143 1
= 144 6
imp 145 76
all 146
imp 147 76
imp 95 148
all 149
all 150
= 7 5
imp 152 76
all 153
imp 154 76
imp 155 76
all 156
= 1 0
imp 158 76
s 1
= 5 160
imp 161 76
all 162
imp 163 76
imp 159 164
all 165
imp 95 76
= 8 17
imp 168 76
all 169
imp 170 76
imp 167 171
all 172
all 173
imp 91 76
= 144 5
imp 176 76
all 177
imp 178 76
imp 175 179
imp 95 180
all 181
all 182
imp 171 91
imp 95 184
all 185
all 186
= 8 0
imp 188 76
all 189
imp 190 76
imp 191 158
all 192
* 99 1
= 194 17
imp 195 76
all 196
imp 197 76
= 194 18
imp 199 76
all 200
imp 201 76
= 194 5
imp 203 76
all 204
imp 205 76
imp 202 206
imp 198 207
all 208
all 209
all 210
imp 202 198
imp 206 212
all 213
all 214
all 215
+ 17 122
+ 0 194
= 217 218
imp 219 76
all 220
imp 221 76
imp 222 76
all 223
imp 224 76
= 63 5
imp 226 76
all 227
imp 228 76
imp 225 229
all 230
all 231
+ 17 114
v n5
* 234 5
+ 233 235
+ 17 99
* 234 1
+ 237 238
= 236 239
imp 240 76
all 241
imp 242 76
imp 243 76
all 244
imp 245 76
+ 114 235
+ 99 238
= 247 248
imp 249 76
all 250
imp 251 76
imp 252 76
all 253
imp 254 76
imp 246 255
all 256
all 257
all 258
all 259
* 114 5
+ 99 261
* 114 1
+ 17 263
= 262 264
imp 265 76
all 266
imp 267 76
imp 268 76
all 269
imp 270 76
+ 17 261
+ 99 263
= 272 273
imp 274 76
all 275
imp 276 76
imp 277 76
all 278
imp 279 76
imp 271 280
all 281
all 282
all 283
imp 255 246
all 285
all 286
all 287
all 288
imp 229 225
all 290
all 291
+ 99 17
+ 293 263
= 262 294
imp 295 76
all 296
imp 297 76
imp 298 76
all 299
imp 300 76
imp 301 206
imp 206 301
imp 303 76
imp 302 304
imp 305 76
all 306
all 307
all 308
= 263 5
imp 310 76
all 311
imp 312 76
imp 313 255
imp 255 313
hyp
+ 114 17
+ 317 238
= 247 318
imp 319 76
all 320
imp 321 76
imp 322 76
all 323
imp 324 76
imp 325 313
imp 313 325
imp 327 76
imp 326 328
v n6
* 330 5
+ 234 331
+ 234 17
* 330 1
+ 333 334
= 332 335
imp 336 76
all 337
imp 338 76
imp 339 76
all 340
imp 341 76
= 238 5
imp 343 76
all 344
imp 345 76
imp 342 346
imp 346 342
imp 348 76
imp 347 349
imp 350 76
v n7
* 352 5
+ 99 353
* 352 1
+ 293 355
= 354 356
imp 357 76
all 358
imp 359 76
imp 360 76
all 361
imp 362 76
= 334 5
imp 364 76
all 365
imp 366 76
imp 363 367
imp 367 363
imp 369 76
imp 368 370
imp 371 76
all 372
spec 308 99 316
spec 373 17 374
spec 351 1 375
mp 326 316 316
intro 377
intro 378
mp 329 376 379
intro 380
dne 381
+ 17 334
= 332 383
imp 384 76
all 385
imp 386 76
imp 387 76
all 388
imp 389 76
= 1 133
refl 25
law 392
subst 391 25 5 316 393
subst 390 5 25 394 316
mp 325 382 395
intro 396
mp 315 316 397
mp 327 316 316
intro 399
intro 400
mp 329 376 401
intro 402
dne 403
mp 313 404 316
subst 390 25 5 316 405
intro 406
mp 314 398 407
intro 408
intro 409
gen 410
gen 411
gen 412
gen 413
intro 414
+ 0 263
= 272 416
imp 417 76
all 418
imp 419 76
imp 420 76
all 421
imp 422 76
+ 17 235
+ 0 238
= 424 425
imp 426 76
all 427
imp 428 76
imp 429 76
all 430
imp 431 76
imp 432 313
spec 231 17 316
spec 433 1 434
+ 293 261
+ 99 0
+ 437 263
= 436 438
imp 439 76
all 440
imp 441 76
imp 442 76
all 443
imp 444 76
+ 237 235
+ 17 0
+ 447 238
= 446 448
imp 449 76
all 450
imp 451 76
imp 452 76
all 453
imp 454 76
+ 99 235
= 456 425
imp 457 76
all 458
imp 459 76
imp 460 76
all 461
imp 462 76
imp 455 463
+ 233 331
+ 237 334
= 465 466
imp 467 76
all 468
imp 469 76
imp 470 76
all 471
imp 472 76
+ 114 331
+ 99 334
= 474 475
imp 476 76
all 477
imp 478 76
imp 479 76
all 480
imp 481 76
imp 473 482
all 483
+ 233 353
+ 237 355
= 485 486
imp 487 76
all 488
imp 489 76
imp 490 76
all 491
imp 492 76
+ 114 353
+ 99 355
= 494 495
imp 496 76
all 497
imp 498 76
imp 499 76
all 500
imp 501 76
imp 493 502
all 503
all 504
spec 259 17 316
spec 505 1 506
spec 484 0 507
spec 464 5 508
+ 114 99
+ 510 235
+ 17 238
= 511 512
imp 513 76
all 514
imp 515 76
imp 516 76
all 517
imp 518 76
+ 5 0
= 1 447
add0 5
law 522
refl 520
law 524
subst 521 520 5 523 525
+ 114 238
= 424 527
imp 528 76
all 529
imp 530 76
imp 531 76
all 532
imp 533 76
refl 8
law 535
= 247 512
imp 537 76
all 538
imp 539 76
imp 540 76
all 541
imp 542 76
imp 543 534
+ 99 331
= 545 383
imp 546 76
all 547
imp 548 76
imp 549 76
all 550
imp 551 76
+ 17 331
= 553 475
imp 554 76
all 555
imp 556 76
imp 557 76
all 558
imp 559 76
imp 552 560
all 561
spec 283 17 316
spec 562 5 563
spec 544 8 564
mp 301 565 316
subst 534 8 8 536 566
subst 519 5 520 526 567
mp 445 509 568
mp 423 435 569
intro 570
mp 302 316 571
= 436 273
imp 573 76
all 574
imp 575 76
imp 576 76
all 577
imp 578 76
+ 510 238
= 424 580
imp 581 76
all 582
imp 583 76
imp 584 76
all 585
imp 586 76
imp 519 587
spec 562 8 563
spec 588 5 589
+ 114 0
+ 591 238
= 424 592
imp 593 76
all 594
imp 595 76
imp 596 76
all 597
imp 598 76
imp 463 455
imp 482 473
all 601
imp 502 493
all 603
all 604
spec 288 17 316
spec 605 1 606
spec 602 0 607
spec 600 5 608
imp 313 432
spec 291 17 316
spec 610 1 611
mp 206 612 316
mp 423 609 613
subst 599 8 8 536 614
subst 519 520 5 523 615
mp 579 590 616
intro 617
mp 303 572 618
intro 619
gen 620
gen 621
gen 622
mp 309 415 623
intro 624
= 262 416
imp 626 76
all 627
imp 628 76
imp 629 76
all 630
imp 631 76
* 99 0
+ 17 633
= 634 218
imp 635 76
all 636
imp 637 76
spec 630 0 316
* 17 0
+ 5 640
+ 0 63
= 641 642
spec 636 1 316
= 634 1
= 17 1
= 122 1
* 1 17
+ 0 122
= 1 649
= 649 1
+ 0 648
spec 3 648 316
= 649 2
* 1 99
= 194 655
spec 59 17 316
spec 656 1 657
refl 642
law 659
subst 654 63 648 658 660
subst 651 652 648 653 661
subst 650 642 648 662 660
subst 647 648 642 663 658
= 1 122
refl 63
law 666
subst 665 63 5 316 667
subst 646 63 642 664 668
= 634 25
mul0 17
law 671
refl 641
law 673
subst 670 640 0 672 674
subst 645 520 5 523 675
subst 645 5 642 669 676
mp 643 644 677
intro 678
mp 638 639 679
intro 680
mp 632 316 681
intro 682
gen 683
mp 228 316 684
intro 685
dne 686
intro 687
gen 688
gen 689
mp 292 625 690
intro 691
+ 99 234
+ 693 331
+ 99 114
+ 695 334
= 694 696
imp 697 76
all 698
imp 699 76
imp 700 76
all 701
imp 702 76
+ 114 330
+ 704 353
+ 114 234
+ 706 355
= 705 707
imp 708 76
all 709
imp 710 76
imp 711 76
all 712
imp 713 76
* 330 17
+ 693 715
= 716 696
imp 717 76
all 718
imp 719 76
spec 712 5 316
spec 718 1 316
= 716 1
+ 17 247
+ 234 715
+ 99 725
= 726 1
+ 17 248
+ 99 474
= 729 1
* 1 234
+ 731 237
+ 695 331
= 1 733
= 733 1
+ 237 731
* 5 330
+ 695 737
= 738 1
+ 731 99
+ 17 740
+ 737 1
+ 99 742
+ 737 100
= 743 744
+ 114 8
+ 5 115
= 746 747
all 748
spec 34 17 316
spec 749 731 750
spec 745 99 751
+ 99 731
+ 17 753
+ 114 737
+ 99 755
= 756 100
+ 1 114
= 115 758
spec 15 99 316
spec 759 731 760
refl 754
law 762
subst 757 753 740 761 763
+ 695 1
+ 99 115
= 765 766
+ 114 5
+ 768 1
= 769 746
all 770
spec 23 17 316
spec 771 99 772
spec 767 731 773
subst 739 754 741 764 774
subst 739 741 732 752 775
= 733 765
* 1 330
= 334 778
spec 59 234 316
spec 779 1 780
refl 239
law 782
subst 777 238 731 781 783
subst 735 736 732 776 784
subst 734 239 732 785 783
= 729 100
= 474 1
= 474 115
refl 248
law 790
subst 789 238 731 781 791
subst 788 753 740 761 792
refl 728
law 794
subst 787 248 740 793 795
subst 730 741 732 752 796
subst 730 732 239 786 797
= 726 100
refl 724
law 800
subst 799 247 248 316 801
subst 727 728 239 798 802
* 5 234
+ 804 233
= 1 726
+ 804 114
+ 17 807
* 17 330
+ 809 1
+ 99 810
+ 809 100
= 811 812
spec 749 804 750
spec 813 114 814
= 725 1
+ 114 804
+ 234 1
+ 1 234
= 818 819
spec 15 114 316
spec 820 804 821
= 725 818
spec 779 5 780
refl 247
law 825
subst 823 235 804 824 826
subst 816 817 807 822 827
subst 799 247 807 828 801
subst 727 808 805 815 829
subst 806 724 805 830 801
+ 233 804
+ 693 809
= 833 1
+ 17 817
+ 234 809
+ 99 836
= 837 100
refl 835
law 839
subst 838 817 807 822 840
+ 693 1
+ 99 818
= 842 843
spec 771 114 772
spec 844 804 845
subst 834 835 808 841 846
subst 834 808 805 815 847
= 716 842
refl 236
law 850
subst 849 235 804 824 851
subst 723 832 805 848 852
subst 723 805 724 831 853
subst 723 724 239 803 854
mp 240 722 855
intro 856
mp 720 721 857
intro 858
mp 714 316 859
intro 860
gen 861
mp 251 316 862
intro 863
dne 864
mp 703 316 865
intro 866
gen 867
mp 254 316 868
intro 869
dne 870
intro 871
gen 872
gen 873
gen 874
gen 875
mp 289 692 876
intro 877
= 456 527
imp 879 76
all 880
imp 881 76
imp 882 76
all 883
imp 884 76
+ 234 334
= 474 886
imp 887 76
all 888
imp 889 76
imp 890 76
all 891
imp 892 76
spec 891 1 316
= 264 262
spec 880 5 316
* 234 17
+ 114 897
= 1 898
refl 262
law 900
subst 899 262 264 316 901
mp 895 896 902
intro 903
mp 882 894 904
intro 905
mp 893 316 906
intro 907
gen 908
mp 267 316 909
intro 910
dne 911
mp 885 316 912
intro 913
gen 914
mp 270 316 915
intro 916
dne 917
intro 918
gen 919
gen 920
gen 921
mp 284 878 922
intro 923
+ 114 334
= 332 925
imp 926 76
all 927
imp 928 76
imp 929 76
all 930
imp 931 76
+ 330 353
+ 234 355
= 933 934
imp 935 76
all 936
imp 937 76
imp 938 76
all 939
imp 940 76
= 725 925
imp 942 76
all 943
imp 944 76
spec 939 5 316
spec 943 1 316
= 724 728
+ 1 725
+ 1 474
= 949 950
= 725 474
imp 951 952
* 352 99
+ 330 954
+ 1 955
= 956 13
= 955 5
imp 957 958
all 959
spec 46 247 316
spec 960 248 961
spec 953 17 962
= 1 729
subst 964 728 732 797 795
subst 735 732 728 965 785
subst 723 239 728 966 316
= 1 716
subst 968 236 805 853 851
subst 727 805 236 969 830
subst 727 236 728 967 970
mp 948 963 971
mp 249 947 972
intro 973
mp 945 946 974
intro 975
mp 941 316 976
intro 977
gen 978
mp 242 316 979
intro 980
dne 981
mp 932 316 982
intro 983
gen 984
mp 245 316 985
intro 986
dne 987
intro 988
gen 989
gen 990
gen 991
gen 992
mp 260 924 993
intro 994
= 263 99
imp 996 76
all 997
imp 998 76
+ 99 120
= 263 1000
imp 1001 76
all 1002
imp 1003 76
= 263 120
imp 1005 76
all 1006
imp 1007 76
= 238 768
imp 1009 76
all 1010
imp 1011 76
= 238 114
imp 1013 76
all 1014
imp 1015 76
imp 1012 1016
imp 346 1017
= 334 18
imp 1019 76
all 1020
imp 1021 76
= 334 17
imp 1023 76
all 1024
imp 1025 76
imp 1022 1026
imp 367 1027
all 1028
spec 215 99 316
spec 1029 17 1030
spec 1018 122 1031
= 122 122
spec 1006 5 316
refl 122
law 1035
mp 1033 1034 1036
intro 1037
mp 1008 1032 1038
= 194 217
spec 1002 1 316
= 261 1
= 1 1000
refl 217
law 1044
subst 1043 217 218 316 1045
+ 0 261
= 1 1047
= 1047 1
+ 0 655
spec 3 655 316
= 1047 2
* 1 114
= 263 1053
spec 59 99 316
spec 1054 1 1055
refl 218
law 1057
subst 1052 194 655 1056 1058
subst 1049 1050 655 1051 1059
subst 1048 218 655 1060 1058
subst 1042 655 218 1061 1056
subst 1042 218 217 1046 1062
mp 1040 1041 1063
intro 1064
mp 1004 1039 1065
mp 999 316 1066
intro 1067
gen 1068
mp 221 316 1069
intro 1070
dne 1071
mp 198 316 1072
intro 1073
gen 1074
mp 224 316 1075
intro 1076
dne 1077
intro 1078
gen 1079
gen 1080
mp 232 995 1081
intro 1082
+ 5 17
= 194 1084
imp 1085 76
all 1086
imp 1087 76
= 263 17
imp 1089 76
all 1090
imp 1091 76
= 263 18
imp 1093 76
all 1094
imp 1095 76
imp 1096 313
imp 1092 1097
= 238 17
imp 1099 76
all 1100
imp 1101 76
= 238 18
imp 1103 76
all 1104
imp 1105 76
imp 1106 346
imp 1102 1107
all 1108
spec 210 17 316
spec 1109 1 1110
spec 1098 5 1111
mp 206 1112 316
= 25 42
spec 15 5 316
spec 1114 1 1115
subst 313 8 13 1116 316
mp 1088 1113 1117
intro 1118
intro 1119
gen 1120
gen 1121
gen 1122
mp 216 1083 1123
intro 1124
= 263 293
imp 1126 76
all 1127
= 238 99
imp 1129 76
all 1130
imp 1131 76
+ 510 1
= 1133 114
imp 1134 76
all 1135
imp 1136 76
= 17 0
= 1 99
refl 17
law 1140
subst 1139 17 0 316 1141
spec 79 114 316
subst 367 0 17 1142 1143
intro 1144
= 100 0
imp 1146 76
all 1147
imp 1148 76
spec 192 17 316
+ 0 114
= 765 1151
imp 1152 76
all 1153
imp 1154 76
+ 0 5
= 769 1156
imp 1157 76
all 1158
imp 1159 76
= 115 0
imp 1161 76
all 1162
imp 1163 76
imp 1160 1164
+ 234 5
+ 1166 1
= 1167 18
imp 1168 76
all 1169
imp 1170 76
= 818 17
imp 1172 76
all 1173
imp 1174 76
imp 1171 1175
all 1176
spec 141 17 316
spec 1177 0 1178
spec 1165 99 1179
= 1133 1151
imp 1181 76
all 1182
imp 1183 76
= 765 510
imp 1185 76
all 1186
imp 1187 76
+ 706 1
+ 234 114
= 1189 1190
imp 1191 76
all 1192
imp 1193 76
+ 1190 1
= 1195 5
imp 1196 76
all 1197
imp 1198 76
= 1189 5
imp 1200 76
all 1201
imp 1202 76
imp 1199 1203
imp 1194 1204
+ 0 99
+ 234 330
+ 1207 1
= 1208 17
imp 1209 76
all 1210
imp 1211 76
= 1208 5
imp 1213 76
all 1214
imp 1215 76
imp 95 1216
imp 1212 1217
all 1218
spec 112 237 316
spec 1219 293 1220
spec 1205 1206 1221
= 237 293
= 695 1
imp 1224 1203
spec 97 237 316
spec 1225 293 1226
= 1 510
spec 759 17 760
refl 293
law 1230
subst 1228 293 237 1229 1231
mp 1223 1227 1232
mp 1188 1222 1233
= 115 1151
imp 1235 76
all 1236
imp 1237 76
= 1195 234
imp 1239 76
all 1240
imp 1241 76
= 818 5
imp 1243 76
all 1244
imp 1245 76
imp 1246 1199
imp 1242 1247
+ 330 234
+ 1249 1
= 1250 17
imp 1251 76
all 1252
imp 1253 76
= 1250 5
imp 1255 76
all 1256
imp 1257 76
imp 95 1258
imp 1254 1259
all 1260
spec 112 293 316
spec 1261 99 1262
spec 1248 1206 1263
mp 1137 1264 316
= 99 1206
= 114 1
imp 1267 1246
spec 97 99 316
spec 1268 1206 1269
= 1 1151
spec 3 99 316
refl 1206
law 1273
subst 1271 1206 99 1272 1274
mp 1266 1270 1275
mp 1238 1265 1276
mp 1184 1234 1277
mp 1155 1180 1278
mp 1149 1150 1279
mp 1138 1145 1280
intro 1281
+ 235 1
= 1283 114
imp 1284 76
all 1285
imp 1286 76
= 1133 235
imp 1288 76
all 1289
imp 1290 76
= 1195 715
imp 1292 76
all 1293
imp 1294 76
+ 715 1
= 1296 5
imp 1297 76
all 1298
imp 1299 76
imp 1300 1199
imp 1295 1301
spec 1261 263 1262
spec 1302 99 1303
= 293 263
= 510 1
imp 1306 1199
spec 97 293 316
spec 1307 263 1308
= 1 235
refl 263
law 1311
subst 1310 263 293 316 1312
mp 1305 1309 1313
mp 1291 1304 1314
+ 897 1
= 1316 114
imp 1317 76
all 1318
imp 1319 76
= 1283 897
imp 1321 76
all 1322
imp 1323 76
* 330 99
= 1296 1325
imp 1326 76
all 1327
imp 1328 76
+ 1325 1
= 1330 5
imp 1331 76
all 1332
imp 1333 76
imp 1334 1300
imp 1329 1335
+ 954 1
= 1337 17
imp 1338 76
all 1339
imp 1340 76
= 1337 5
imp 1342 76
all 1343
imp 1344 76
imp 95 1345
imp 1341 1346
all 1347
spec 112 263 316
spec 1348 261 1349
spec 1336 99 1350
= 818 234
imp 1352 76
all 1353
imp 1354 76
+ 330 1
= 1356 330
imp 1357 76
all 1358
imp 1359 76
= 1296 331
imp 1361 76
all 1362
imp 1363 76
imp 95 1364
imp 1360 1365
+ 352 1
= 1367 352
imp 1368 76
all 1369
imp 1370 76
* 352 17
+ 1372 1
= 1373 353
imp 1374 76
all 1375
imp 1376 76
imp 95 1377
imp 1371 1378
all 1379
v n8
+ 1381 1
= 1382 99
imp 1383 76
all 1384
imp 1385 76
* 1381 17
+ 1387 1
= 1388 122
imp 1389 76
all 1390
imp 1391 76
imp 95 1392
imp 1386 1393
all 1394
all 1395
spec 131 114 316
spec 1396 114 1397
spec 1380 1 1398
spec 1366 5 1399
spec 84 114 316
mp 1355 1400 1401
imp 108 76
= 8 99
imp 1404 76
all 1405
imp 1406 76
imp 1403 1407
spec 173 5 316
spec 1408 1 1409
mp 167 1410 316
mp 171 1402 1411
mp 1324 1351 1412
= 261 99
= 897 1
imp 1415 1334
spec 97 261 316
spec 1416 99 1417
mp 1414 1418 316
mp 1320 1413 1419
mp 1287 1315 1420
mp 1137 1282 1421
mp 1132 316 1422
intro 1423
= 334 114
imp 1425 76
all 1426
imp 1427 76
spec 1426 1 316
= 527 510
+ 1 331
= 1431 758
= 331 114
imp 1432 1433
+ 1 1372
= 1435 13
= 1372 5
imp 1436 1437
all 1438
spec 46 238 316
spec 1439 99 1440
spec 1434 114 1441
= 332 1
+ 897 238
+ 1325 331
= 1445 1
* 234 25
* 330 133
= 1448 1
= 1448 334
refl 1447
law 1451
subst 1450 25 5 316 1452
subst 1449 235 510 316 1453
= 1 1448
* 330 100
+ 1325 334
= 1456 1457
* 352 8
+ 353 355
= 1459 1460
all 1461
spec 67 234 316
spec 1462 17 1463
spec 1458 1 1464
subst 1455 1447 1444 1465 1452
subst 1446 1447 510 1454 1466
= 332 1431
= 1 1325
refl 897
law 1470
subst 1469 897 114 316 1471
refl 527
law 1473
subst 1468 114 897 1472 1474
subst 1443 1444 510 1467 1475
mp 1430 1442 1476
mp 1129 1429 1477
intro 1478
mp 1428 316 1479
intro 1480
gen 1481
mp 94 316 1482
intro 1483
dne 1484
mp 1132 316 1485
intro 1486
mp 167 1424 1487
intro 1488
dne 1489
mp 1132 316 1490
intro 1491
gen 1492
mp 1128 316 1493
intro 1494
dne 1495
mp 1092 316 1496
intro 1497
gen 1498
mp 197 316 1499
intro 1500
dne 1501
intro 1502
intro 1503
gen 1504
gen 1505
gen 1506
mp 211 1125 1507
intro 1508
spec 186 1 316
spec 185 0 1510
mp 191 1511 316
spec 89 1 316
mp 89 1512 1513
intro 1514
gen 1515
mp 193 1509 1516
intro 1517
= 144 17
imp 1519 76
all 1520
imp 1521 76
spec 156 5 316
s 99
+ 1524 1
= 1525 17
imp 1526 76
all 1527
imp 1528 76
= 1525 5
imp 1530 76
all 1531
imp 1532 76
imp 95 1533
imp 1529 1534
s 114
+ 1536 1
= 1537 17
imp 1538 76
all 1539
imp 1540 76
= 1537 5
imp 1542 76
all 1543
imp 1544 76
imp 95 1545
imp 1541 1546
all 1547
spec 112 6 316
spec 1548 1 1549
spec 1535 5 1550
imp 646 76
imp 1552 1533
imp 108 1553
spec 182 5 316
spec 1554 1 1555
mp 95 1556 316
mp 175 1557 316
mp 179 1551 1558
mp 171 1559 316
mp 1522 1523 1560
intro 1561
dne 1562
intro 1563
intro 1564
gen 1565
gen 1566
mp 187 1518 1567
intro 1568
spec 165 1 316
mp 159 1570 316
= 1537 99
imp 1572 76
all 1573
imp 1574 76
spec 1573 1 316
+ 1536 5
= 1577 1
= 1 317
refl 133
law 1580
subst 1579 133 17 316 1581
subst 1139 17 133 1582 1141
= 1577 115
= 1 17
refl 5
law 1586
subst 1585 5 160 316 1587
s 0
+ 1 99
+ 1589 1590
+ 99 160
+ 114 6
= 1 1593
= 1593 1
+ 1589 1
+ 99 1596
+ 1589 5
+ 114 1598
= 1599 1
+ 1589 100
+ 1589 768
= 1602 1596
spec 759 1 760
refl 1601
law 1605
subst 1603 100 1590 1604 1606
+ 114 1596
+ 1589 115
= 1608 1609
+ 234 8
+ 5 818
= 1611 1612
all 1613
spec 34 99 316
spec 1614 1589 1615
spec 1610 1 1616
subst 1600 1601 1591 1607 1617
= 1593 115
= 6 1
+ 1 1589
spec 15 1 316
spec 14 1589 1622
+ 5 1589
= 1 1624
= 1624 1
+ 1 0
s 1627
s 520
= 1629 160
add0 1
law 1631
refl 1628
law 1633
subst 1630 1627 1 1632 1634
addS 1 0
law 1636
subst 1626 1628 160 1635 1637
refl 1621
law 1639
subst 1625 1621 160 1638 1640
subst 1620 1621 1596 1623 1641
refl 1592
law 1643
subst 1619 160 1596 1642 1644
subst 1595 1597 1591 1618 1645
subst 1594 1592 1591 1646 1644
+ 1589 99
+ 1648 1
+ 1589 114
+ 1650 5
= 1651 1
+ 1650 1
= 1653 1609
+ 1598 1
+ 1589 8
= 1655 1656
all 1657
spec 23 1589 316
spec 1658 99 1659
spec 1654 1 1660
subst 1652 1601 1591 1607 1661
= 1577 13
= 1536 1
+ 99 1589
spec 759 1589 760
+ 114 1589
= 1 1667
= 1667 1
s 437
s 591
= 1671 160
add0 99
law 1673
refl 1670
law 1675
subst 1672 437 99 1674 1676
addS 99 0
law 1678
subst 1669 1670 1524 1677 1679
refl 1665
law 1681
subst 1668 1665 1524 1680 1682
subst 1664 1665 1648 1666 1683
refl 1525
law 1685
subst 1663 1524 1648 1684 1686
subst 1578 1649 1591 1662 1687
subst 1578 1591 1592 1647 1688
subst 1584 160 5 1588 1689
subst 1578 133 17 1583 1690
mp 1526 1576 1691
intro 1692
mp 1575 316 1693
intro 1694
gen 1695
mp 163 1571 1696
intro 1697
dne 1698
mp 1529 316 1699
intro 1700
= 99 1
= 99 100
= 1 5
refl 1
law 1705
subst 1704 1 0 316 1706
= 1 437
add0 17
law 1709
refl 447
law 1711
subst 1708 447 17 1710 1712
subst 1703 0 1 1707 1713
subst 1702 25 5 316 1714
mp 37 316 1715
intro 1716
dne 1717
mp 1529 316 1718
intro 1719
mp 159 1701 1720
intro 1721
dne 1722
mp 1529 316 1723
intro 1724
gen 1725
mp 94 316 1726
intro 1727
dne 1728
intro 1729
intro 1730
gen 1731
gen 1732
mp 183 1569 1733
intro 1734
imp 179 76
= 8 143
imp 1737 76
all 1738
imp 1739 76
imp 1736 1740
all 1741
imp 173 1742
all 1743
imp 89 76
imp 1745 191
all 1746
ind 173
mp 89 316 1513
intro 1749
dne 1750
intro 1751
gen 1752
mp 1747 1748 1753
= 25 1524
imp 1755 76
all 1756
imp 1757 76
= 8 1536
imp 1759 76
all 1760
imp 1761 76
spec 150 1 316
spec 149 17 1763
= 115 5
imp 1765 76
all 1766
imp 1767 76
imp 1768 76
= 8 114
imp 1770 76
all 1771
imp 1772 76
imp 1769 1773
spec 1774 1 316
= 1537 6
imp 1776 76
all 1777
imp 1778 76
imp 1768 1779
spec 150 17 316
spec 1780 1 1781
mp 108 1782 316
subst 1545 160 5 1588 1783
mp 1529 316 1784
intro 1785
mp 1403 1775 1786
mp 1407 1764 1787
subst 1762 160 5 1588 1788
mp 1758 316 1789
intro 1790
gen 1791
mp 163 1571 1792
intro 1793
dne 1794
mp 1740 316 1795
intro 1796
= 8 1524
imp 1798 76
all 1799
imp 1800 76
spec 89 6 316
subst 1801 0 1 1707 1802
mp 1740 316 1803
intro 1804
mp 159 1797 1805
intro 1806
dne 1807
intro 1808
gen 1809
intro 1810
gen 1811
mp 1744 1754 1812
mp 174 1735 1813
intro 1814
= 160 0
imp 1816 76
= 6 160
imp 1818 76
all 1819
imp 1820 76
imp 1817 1821
imp 165 1822
all 1823
= 0 0
imp 1825 76
= 0 160
imp 1827 76
all 1828
imp 1829 76
imp 1826 1830
ind 165
refl 0
law 1833
mp 1825 316 1834
intro 1835
dne 1836
intro 1837
mp 1831 1832 1838
= 160 160
spec 1819 1 316
refl 160
law 1842
mp 1840 1841 1843
intro 1844
intro 1845
intro 1846
gen 1847
mp 1824 1839 1848
mp 166 1815 1849
intro 1850
nz 1
law 1852
+ 5 160
= 1854 520
+ 1 6
= 1856 1627
= 6 0
imp 1857 1858
+ 1 143
= 1860 13
= 143 5
imp 1861 1862
all 1863
spec 46 160 316
spec 1864 0 1865
spec 1859 5 1866
+ 17 6
= 1868 1
+ 143 5
= 1870 1
subst 1871 5 520 526 316
+ 1589 13
= 1 1870
+ 1589 17
+ 1875 5
= 1876 1
+ 1589 18
= 1878 1596
refl 1656
law 1880
subst 1879 8 13 1116 1881
+ 1875 1
+ 1589 25
= 1883 1884
spec 1658 5 1659
spec 1885 1 1886
subst 1877 1656 1873 1882 1887
= 1870 13
= 143 1
spec 1114 1589 1115
+ 17 1589
= 1 1892
= 1892 1
s 447
= 1895 160
refl 1629
law 1897
subst 1896 520 5 523 1898
addS 5 0
law 1900
subst 1894 1629 6 1899 1901
refl 1624
law 1903
subst 1893 1624 6 1902 1904
subst 1890 1624 1598 1891 1905
refl 7
law 1907
subst 1889 6 1598 1906 1908
subst 1871 1655 1873 1888 1909
subst 1874 7 1873 1910 1908
+ 5 1596
+ 17 1598
= 1913 1
+ 17 1596
= 1915 1884
+ 99 8
+ 5 100
= 1917 1918
all 1919
spec 34 5 316
spec 1920 1589 1921
spec 1916 1 1922
subst 1914 1656 1873 1882 1923
= 1868 25
refl 1854
law 1926
subst 1925 160 1596 1642 1927
subst 1869 1912 1873 1924 1928
subst 1869 1873 7 1911 1929
subst 1869 7 520 1872 1930
mp 1855 1867 1931
mp 1816 1853 1932
mp 76 316 1933
intro 1934
gen 1935
mp 154 316 1936
intro 1937
dne 1938
intro 1939
gen 1940
mp 157 1851 1941
intro 1942
= 1525 143
imp 1944 76
all 1945
imp 1946 76
spec 1945 1 316
+ 1524 5
= 1949 160
subst 1585 5 25 394 1587
= 1949 1
+ 1589 42
s 25
s 133
= 1 1955
= 1955 1
+ 42 1589
+ 5 99
+ 1959 1589
= 1960 1
+ 1 1875
= 1912 1656
spec 34 1 316
spec 33 1589 1964
spec 1963 17 1965
+ 1 1892
+ 5 1665
= 1968 8
= 100 1590
spec 15 17 316
spec 1970 1589 1971
refl 1967
law 1973
subst 1969 1892 1875 1972 1974
+ 1959 1
= 1976 1918
spec 23 1 316
spec 22 17 1978
spec 1977 1589 1979
subst 1961 1967 1962 1975 1980
subst 1961 1962 1953 1966 1981
s 42
= 1 1960
+ 42 0
s 1985
+ 1959 0
s 1987
= 1988 160
add0 42
law 1990
refl 1986
law 1992
subst 1989 1985 42 1991 1993
addS 42 0
law 1995
subst 1961 1986 1983 1994 1996
refl 1958
law 1998
subst 1984 1958 1983 1997 1999
= 1955 160
spec 1970 1 1971
refl 1954
law 2003
subst 2001 25 42 2002 2004
subst 1957 1983 1958 2000 2005
subst 1957 1958 1953 1982 2006
subst 1956 1954 1953 2007 2004
+ 1648 5
= 2009 1
+ 1589 133
= 2011 1596
refl 1884
law 2013
subst 2012 25 42 2002 2014
= 1649 1601
spec 1658 17 1659
spec 2016 1 2017
subst 2010 1884 1953 2015 2018
= 1949 13
= 1524 1
= 1 1665
= 1665 1
= 1670 160
refl 1895
law 2025
subst 2024 447 17 1710 2026
addS 17 0
law 2028
subst 2023 1895 143 2027 2029
refl 1892
law 2031
subst 2022 1892 143 2030 2032
subst 2021 1892 1875 1972 2033
refl 144
law 2035
subst 2020 143 1875 2034 2036
subst 1952 1883 1953 2019 2037
subst 1952 1953 1954 2008 2038
subst 1950 25 5 1951 2039
mp 145 1948 2040
intro 2041
mp 1947 316 2042
intro 2043
gen 2044
mp 94 316 2045
intro 2046
dne 2047
intro 2048
gen 2049
gen 2050
mp 151 1943 2051
intro 2052
spec 117 1 316
+ 100 5
= 2055 18
= 769 100
= 768 99
imp 2057 2058
+ 333 1
= 2060 8
= 333 5
imp 2061 2062
all 2063
spec 40 100 316
spec 2064 17 2065
spec 2059 5 2066
+ 768 17
= 2068 1
+ 1 1959
+ 317 5
= 1 2071
= 2071 1
+ 233 5
= 2074 1
+ 5 1590
spec 1920 1 1921
spec 32 99 2077
+ 17 768
= 2079 25
refl 1918
law 2081
subst 2080 100 1590 1604 2082
+ 233 1
+ 17 115
= 2084 2085
= 134 1917
all 2087
spec 23 5 316
spec 2088 99 2089
spec 2086 1 2090
subst 2075 1918 2076 2083 2091
subst 2075 2076 2070 2078 2092
= 2071 13
spec 759 5 760
refl 134
law 2096
subst 2094 133 1959 2095 2097
subst 2073 1976 2070 2093 2098
subst 2072 134 2070 2099 2097
+ 1590 5
+ 5 114
+ 2102 17
= 2103 1
+ 1 133
+ 5 317
= 2106 8
refl 2105
law 2108
subst 2107 133 1959 2095 2109
+ 2102 1
= 2111 747
spec 22 99 1978
spec 2112 5 2113
subst 2104 2105 2070 2110 2114
= 2068 42
refl 2055
law 2117
subst 2116 100 1590 1604 2118
subst 2069 2101 2070 2115 2119
subst 2069 2070 134 2100 2120
subst 2069 134 18 316 2121
mp 2056 2067 2122
mp 101 2054 2123
intro 2124
mp 119 316 2125
intro 2126
gen 2127
mp 137 316 2128
intro 2129
dne 2130
intro 2131
gen 2132
gen 2133
gen 2134
mp 142 2053 2135
intro 2136
* 234 99
+ 2138 1
= 2139 120
imp 2140 76
all 2141
imp 2142 76
* 330 114
+ 2144 1
= 2145 2138
imp 2146 76
all 2147
imp 2148 76
* 5 99
+ 2150 263
+ 2138 2151
= 2152 120
spec 2147 2151 316
* 17 114
+ 2155 57
+ 2144 2156
= 2157 655
= 1 234
+ 330 17
= 1 2160
refl 1166
law 2162
subst 2161 1166 114 316 2163
refl 114
law 2165
subst 2159 114 1166 2164 2166
* 2160 5
+ 2155 2168
+ 2144 2169
* 2160 1
= 2170 2171
= 1 768
refl 100
law 2174
subst 2173 100 17 316 2175
subst 1139 17 100 2176 1141
= 2170 1
* 99 234
+ 2150 2179
+ 731 2180
+ 57 2181
* 1166 100
* 2160 768
= 1 2184
= 2184 1
+ 5 234
* 2187 1590
+ 17 330
* 2189 2102
= 2190 1
+ 57 2150
+ 731 2179
+ 2192 2193
* 5 17
+ 2195 2155
* 114 330
+ 737 2197
+ 2196 2198
= 2199 1
+ 2150 2193
+ 57 2201
+ 2155 2198
+ 2195 2203
+ 2195 1
= 2204 2205
+ 2155 742
+ 2155 1
+ 737 2208
= 2207 2209
+ 2179 8
+ 2179 1
+ 5 2212
= 2211 2213
all 2214
spec 34 2150 316
spec 2215 731 2216
spec 2210 2179 2217
refl 2202
law 2219
subst 2206 2201 2181 2218 2220
+ 2196 1
+ 2195 2208
= 2222 2223
* 17 99
+ 2225 5
+ 2226 1
+ 2225 8
= 2227 2228
all 2229
spec 23 57 316
spec 2230 2150 2231
spec 2224 2193 2232
subst 2200 2202 2182 2221 2233
* 5 1590
* 234 1590
+ 2235 2236
* 17 2102
* 330 2102
+ 2238 2239
= 2240 1
+ 2192 2236
+ 2196 2239
= 2243 2222
= 2239 1
+ 238 2138
+ 331 2144
= 2247 1
+ 731 2138
+ 737 2144
= 2250 742
spec 779 99 780
refl 2249
law 2253
subst 2251 2138 2179 2252 2254
+ 1 2144
= 2247 2256
refl 2246
law 2258
subst 2257 238 731 781 2259
subst 2248 2249 2193 2255 2260
* 330 8
+ 331 334
= 2262 2263
spec 1462 1 1463
spec 2264 99 2265
subst 2245 2246 2193 2261 2266
refl 2242
law 2268
subst 2244 2236 2193 2267 2269
+ 1 2239
= 2240 2271
= 2238 1
+ 52 2150
+ 62 2155
+ 1 2155
= 2275 2276
= 63 648
spec 59 5 316
spec 2278 1 2279
refl 2274
law 2281
subst 2277 52 57 2280 2282
* 99 8
+ 122 194
= 2284 2285
all 2286
spec 67 5 316
spec 2287 1 2288
spec 65 99 2289
subst 2273 2274 2192 2283 2290
refl 2237
law 2292
subst 2272 2235 2192 2291 2293
subst 2241 2242 2194 2270 2294
* 2189 1
+ 63 334
= 2296 2297
* 133 1
+ 194 52
= 2299 2300
all 2301
spec 73 5 316
spec 2302 234 2303
spec 2298 1590 2304
subst 2191 2237 2194 2295 2305
subst 2191 2194 2182 2234 2306
* 2187 100
* 2189 768
= 2309 2296
refl 2308
law 2311
subst 2310 100 1590 1604 2312
* 1 768
= 2184 2314
+ 1 330
= 1356 2316
spec 15 234 316
spec 2317 5 2318
refl 2183
law 2320
subst 2315 1166 2187 2319 2321
subst 2186 2308 2188 2313 2322
subst 2186 2188 2182 2307 2323
subst 2185 2183 2182 2324 2321
+ 731 2150
+ 57 2326
+ 2179 2327
+ 737 2155
+ 2195 2329
+ 2197 2330
= 2331 1
+ 2179 2326
+ 57 2333
+ 2197 2329
+ 2195 2335
= 2336 2205
= 2335 1
+ 2179 2150
+ 731 2339
+ 2197 2155
+ 737 2341
= 2342 742
+ 2197 1
+ 1 2197
= 2344 2345
spec 15 2179 316
spec 2346 2150 2347
refl 2340
law 2349
subst 2343 2339 2180 2348 2350
+ 2197 742
+ 737 2344
= 2352 2353
* 234 352
+ 2355 8
+ 2355 1
+ 5 2357
= 2356 2358
all 2359
spec 34 2179 316
spec 2360 731 2361
spec 2354 2150 2362
subst 2338 2340 2181 2351 2363
refl 2334
law 2365
subst 2337 2333 2181 2364 2366
+ 2197 2205
+ 2195 2344
= 2368 2369
spec 2360 57 2361
spec 2370 2326 2371
subst 2332 2334 2182 2367 2372
* 1166 1
+ 2150 2374
+ 2179 2375
+ 2197 2169
= 2377 2344
= 2169 1
+ 57 731
+ 2150 2380
+ 2195 737
+ 2155 2382
= 2383 1
+ 2150 731
+ 57 2385
+ 2155 737
+ 2195 2387
= 2388 2205
= 2208 2276
spec 15 2150 316
spec 2390 731 2391
refl 2386
law 2393
subst 2389 2385 2326 2392 2394
+ 2155 2205
= 2396 2223
spec 2215 57 2216
spec 2397 731 2398
subst 2384 2386 2327 2395 2399
= 2169 2208
= 2168 1
* 2187 1
* 2189 5
= 2404 1
+ 52 238
+ 62 331
= 2407 1
+ 57 238
+ 2195 331
= 2410 2205
refl 2409
law 2412
subst 2411 238 731 781 2413
= 2407 1431
refl 2406
law 2416
subst 2415 52 57 2280 2417
subst 2408 2409 2380 2414 2418
spec 2298 1 2304
subst 2405 2406 2380 2419 2420
= 2168 57
refl 2374
law 2423
subst 2422 1166 2187 2319 2424
subst 2402 2403 2380 2421 2425
refl 2375
law 2427
subst 2401 2374 2380 2426 2428
subst 2379 2381 2327 2400 2429
refl 2376
law 2431
subst 2378 2375 2327 2430 2432
+ 1 2169
= 2170 2434
+ 2138 2375
refl 2436
law 2437
subst 2435 2138 2179 2252 2438
subst 2178 2376 2328 2433 2439
subst 2178 2328 2182 2373 2440
subst 2178 2182 2183 2325 2441
subst 2172 100 17 2177 2442
subst 2158 1166 114 2167 2443
mp 2153 2154 2444
intro 2445
mp 2149 316 2446
intro 2447
gen 2448
mp 103 316 2449
intro 2450
dne 2451
mp 2143 316 2452
intro 2453
gen 2454
mp 118 316 2455
intro 2456
dne 2457
intro 2458
intro 2459
gen 2460
gen 2461
gen 2462
gen 2463
mp 132 2137 2464
intro 2465
= 115 17
imp 2467 76
all 2468
imp 2469 76
= 818 99
imp 2471 76
all 2472
imp 2473 76
= 746 17
spec 2472 8 316
+ 234 18
= 2477 1
= 2477 13
= 1 114
= 1 333
refl 768
law 2482
subst 2481 768 99 316 2483
refl 99
law 2485
subst 2480 99 768 2484 2486
+ 1 2102
+ 333 5
= 1 2489
= 2489 1
+ 17 234
+ 2492 5
= 2493 1
+ 5 758
spec 32 114 2077
+ 17 1166
= 2497 25
spec 820 1 821
refl 747
law 2500
subst 2498 115 758 2499 2501
+ 2492 1
+ 17 818
= 2503 2504
spec 2088 114 2089
spec 2505 1 2506
subst 2494 747 2495 2502 2507
subst 2494 2495 2488 2496 2508
= 2489 13
spec 820 5 821
refl 769
law 2512
subst 2510 768 2102 2511 2513
subst 2491 2111 2488 2509 2514
subst 2490 769 2488 2515 2513
+ 114 13
+ 234 1084
= 2518 1
+ 1 768
+ 5 333
= 2521 8
refl 2520
law 2523
subst 2522 768 2102 2511 2524
+ 330 8
+ 5 1356
= 2526 2527
all 2528
spec 34 114 316
spec 2529 1 2530
spec 1613 5 2531
subst 2519 2520 2488 2525 2532
= 2477 818
refl 746
law 2535
subst 2534 8 13 1116 2536
subst 2478 2517 2488 2533 2537
subst 2478 2488 769 2516 2538
subst 2479 768 99 2487 2539
subst 2478 100 17 2177 2540
mp 2475 2476 2541
intro 2542
mp 2474 316 2543
intro 2544
gen 2545
mp 103 316 2546
intro 2547
dne 2548
mp 2470 316 2549
intro 2550
gen 2551
mp 103 316 2552
intro 2553
dne 2554
intro 2555
intro 2556
gen 2557
gen 2558
gen 2559
mp 113 2466 2560
intro 2561
= 520 1
spec 93 0 316
= 447 1
subst 2565 5 1 316 523
mp 2563 2564 2566
intro 2567
intro 2568
gen 2569
gen 2570
mp 98 2562 2571
intro 2572
spec 87 1 316
spec 3 1 316
mp 3 2574 2575
intro 2576
gen 2577
mp 90 2573 2578
intro 2579
= 1627 1
spec 82 0 316
mp 2581 2582 1632
intro 2583
gen 2584
mp 85 2580 2585
intro 2586
* 1 0
= 2588 0
spec 77 0 316
mul0 1
law 2591
mp 2589 2590 2592
intro 2593
gen 2594
mp 80 2587 2595
intro 2596
* 293 5
= 2598 1
* 1 18
* 5 293
= 2601 1
+ 648 57
+ 2150 2195
= 2604 1
+ 63 57
+ 122 2195
+ 122 1
= 2607 2608
spec 59 1 316
spec 58 5 2610
refl 2606
law 2612
subst 2609 57 52 2611 2613
+ 1 2195
= 2604 2615
spec 58 17 2610
refl 2603
law 2618
subst 2616 648 63 2617 2619
subst 2605 2606 70 2614 2620
* 5 100
+ 2150 52
= 2622 2623
spec 67 1 316
spec 66 17 2625
spec 2624 5 2626
subst 2602 2603 70 2621 2627
* 293 1
* 1 293
= 2629 2630
spec 59 18 316
spec 2631 1 2632
subst 2599 2600 70 2628 2633
gen 2634
gen 2635
gen 2636
mp 74 2597 2637
intro 2638
* 17 1854
* 17 160
+ 62 2641
= 2640 2642
imp 65 2643
all 2644
* 5 1627
* 5 0
+ 52 2647
= 2646 2648
ind 65
* 17 520
= 2651 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 2655 2656
= 1 640
mul0 5
law 2659
refl 2647
law 2661
subst 2658 2647 0 2660 2662
refl 2654
law 2664
subst 2657 0 2647 2663 2665
= 1 2655
add0 52
law 2668
subst 2667 2654 52 2669 2665
subst 2653 2654 2648 2666 2670
= 2651 63
refl 2646
law 2673
subst 2672 1627 1 1632 2674
subst 2652 52 2648 2671 2675
mp 2649 2650 2676
* 99 1868
= 2678 1
* 17 9
s 18
* 99 2681
= 2682 1
+ 61 17
* 99 18
+ 2685 99
= 2686 1
+ 64 17
* 99 17
+ 2689 122
+ 2690 99
= 2691 1
+ 63 17
+ 62 2693
+ 122 99
+ 2689 2695
+ 2689 1
= 2696 2697
* 99 6
= 1 2699
mulS 17 1
law 2701
refl 2641
law 2703
subst 2700 2641 2693 2702 2704
refl 2694
law 2706
subst 2698 2693 2641 2705 2707
+ 2690 1
+ 2689 2608
= 2709 2710
* 114 99
+ 2712 5
+ 2713 1
+ 2712 8
= 2714 2715
all 2716
spec 23 62 316
spec 2717 63 2718
spec 2711 17 2719
subst 2692 2694 2642 2708 2720
= 2686 1590
refl 2684
law 2723
subst 2722 61 64 316 2724
subst 2687 2688 2642 2721 2725
mulS 17 8
law 2727
subst 2683 2684 2642 2726 2728
= 2678 194
addS 5 1
law 2731
refl 2640
law 2733
subst 2730 1854 9 2732 2734
subst 2679 2680 2642 2729 2735
intro 2736
gen 2737
mp 2645 2677 2738
gen 2739
gen 2740
mp 68 2639 2741
intro 2742
* 5 160
* 160 5
= 2744 2745
imp 58 2746
all 2747
= 2588 48
ind 58
= 2647 1
* 0 5
= 1 2752
spec 49 1 316
refl 48
law 2755
subst 2753 48 0 2754 2756
subst 2751 0 48 2757 2592
mp 2749 2750 2758
* 17 6
= 2760 1
+ 52 5
+ 62 17
= 2763 1
+ 57 5
* 6 17
= 1 2766
spec 55 1 316
spec 54 5 2768
refl 2745
law 2770
subst 2767 2745 2765 2769 2771
= 2763 42
refl 2762
law 2774
subst 2773 52 57 316 2775
subst 2764 2765 2745 2772 2776
mulS 5 1
law 2778
subst 2761 2762 2745 2777 2779
intro 2780
gen 2781
mp 2748 2759 2782
gen 2783
mp 60 2743 2784
intro 2785
* 6 160
+ 2744 160
= 2787 2788
imp 54 2789
all 2790
* 160 0
+ 2588 0
= 2792 2793
ind 54
* 6 0
= 2796 1
= 0 1
+ 2647 0
= 1 2799
add0 2588
law 2801
refl 2793
law 2803
subst 2800 2793 2588 2802 2804
= 1 2647
refl 2588
law 2807
subst 2806 2588 0 2592 2808
subst 2798 2588 2793 2805 2809
mul0 160
law 2811
subst 2797 0 2793 2810 2812
mp 2794 2795 2813
* 143 6
= 2815 1
+ 51 6
* 143 5
+ 2818 143
= 2819 1
+ 53 6
+ 62 5
+ 2822 143
= 2823 1
+ 53 5
s 2825
+ 2822 17
s 2827
= 2828 1
+ 2762 1
s 2830
+ 2763 5
s 2832
= 2833 1
+ 2762 160
+ 2763 6
= 2836 1856
= 1 2760
refl 2744
law 2839
subst 2838 2744 2762 2779 2840
refl 2835
law 2842
subst 2837 2762 2744 2841 2843
= 1 2836
addS 2762 1
law 2846
subst 2845 2835 2831 2847 2843
subst 2834 2835 2788 2844 2848
= 2828 160
+ 2822 1
+ 2656 5
= 2851 2852
+ 2689 5
+ 2854 1
+ 2697 5
= 2855 2856
all 2857
spec 29 52 316
spec 2858 1 2859
spec 2853 5 2860
refl 2826
law 2862
subst 2850 2825 2830 2861 2863
subst 2829 2831 2788 2849 2864
addS 53 5
law 2866
subst 2824 2826 2788 2865 2867
= 2819 1860
refl 2817
law 2870
subst 2869 51 53 316 2871
subst 2820 2821 2788 2868 2872
mulS 6 1
law 2874
subst 2816 2817 2788 2873 2875
intro 2876
gen 2877
mp 2791 2814 2878
gen 2879
mp 56 2786 2880
intro 2881
* 0 160
= 2883 0
imp 49 2884
all 2885
* 0 0
= 2887 0
ind 49
mul0 0
law 2890
mp 2888 2889 2891
* 0 6
= 2893 1
+ 48 0
+ 2752 0
= 2896 1
add0 48
law 2898
subst 2897 48 0 316 2899
mulS 0 1
law 2901
subst 2894 2895 0 2900 2902
intro 2903
gen 2904
mp 2886 2892 2905
mp 50 2882 2906
intro 2907
= 100 25
= 99 17
imp 2909 2910
= 115 8
= 114 5
imp 2912 2913
all 2914
spec 40 17 316
spec 2915 5 2916
spec 2911 1 2917
= 133 1
= 1959 1
spec 14 5 1622
subst 2920 13 8 2921 316
subst 2919 42 8 2922 2002
mp 36 2918 2923
intro 2924
gen 2925
gen 2926
gen 2927
mp 47 2908 2928
intro 2929
+ 17 160
= 2931 1854
imp 2932 37
imp 38 2933
all 2934
= 520 1627
imp 2936 91
ind 38
subst 2565 1627 1 1632 316
subst 646 520 1 2939 526
intro 2940
mp 2937 2938 2941
= 1954 9
inj 25 8
law 2944
+ 99 6
= 2946 1
subst 2947 1854 9 2732 316
= 1 2946
addS 17 1
law 2950
refl 2931
law 2952
subst 2949 2931 1954 2951 2953
subst 1957 2931 9 2948 2954
mp 2943 2945 2955
mp 36 316 2956
intro 2957
intro 2958
gen 2959
mp 2935 2942 2960
gen 2961
gen 2962
mp 41 2930 2963
intro 2964
+ 99 18
= 2966 1
+ 293 5
= 2968 1
+ 1084 1
+ 237 1
+ 17 100
= 2971 2972
spec 2088 17 2089
spec 2973 1 2974
= 2968 13
spec 1970 5 1971
refl 19
law 2978
subst 2976 18 1084 2977 2979
subst 2969 2970 31 2975 2980
= 1 2968
+ 293 1
+ 99 25
= 2983 2984
spec 771 5 772
spec 2985 1 2986
subst 2982 19 20 2987 2979
subst 2967 19 31 2981 2988
gen 2989
gen 2990
gen 2991
mp 35 2965 2992
intro 2993
+ 17 13
+ 133 17
= 1 2996
spec 771 1 772
spec 2087 5 2998
refl 26
law 3000
subst 2997 26 2995 2999 3001
= 2966 100
refl 20
law 3004
subst 3003 8 13 1116 3005
subst 2967 2995 26 3002 3006
subst 2969 20 26 3007 2987
gen 3008
gen 3009
gen 3010
mp 30 2994 3011
intro 3012
+ 18 160
+ 17 1854
= 3014 3015
imp 21 3016
all 3017
+ 8 0
+ 5 1627
= 3019 3020
ind 21
+ 18 0
= 3023 1
= 18 25
= 1 520
refl 1627
law 3027
subst 3026 1627 1 1632 3028
subst 3025 1 1627 3029 536
add0 8
law 3031
subst 3024 8 3020 3030 3032
mp 3021 3022 3033
+ 293 6
= 3035 1
s 19
s 2968
= 3038 1
s 20
s 2966
= 3041 1
+ 17 9
+ 99 2681
= 3044 100
= 1 1868
subst 3046 1854 9 2732 1927
refl 3043
law 3048
subst 3045 9 1854 3047 3049
= 1 3044
addS 17 8
law 3052
subst 3051 3043 3040 3053 3049
subst 3042 3043 3015 3050 3054
= 3038 160
refl 3037
law 3057
subst 3056 19 20 316 3058
subst 3039 3040 3015 3055 3059
addS 18 1
law 3061
subst 3036 3037 3015 3060 3062
intro 3063
gen 3064
mp 3018 3034 3065
gen 3066
gen 3067
mp 24 3013 3068
intro 3069
+ 160 5
= 1854 3071
imp 14 3072
all 3073
= 1627 2
ind 14
= 1 1156
refl 2
law 3078
subst 3077 2 1 2575 3079
subst 2563 1 2 3080 1632
mp 3075 3076 3081
= 2681 1
s 13
+ 6 17
= 1 3085
spec 11 1 316
spec 10 5 3087
refl 3071
law 3089
subst 3086 3071 3084 3088 3090
= 2681 160
refl 9
law 3093
subst 3092 8 13 316 3094
subst 3083 3084 3071 3091 3095
subst 1869 9 3071 3096 2732
intro 3097
gen 3098
mp 3074 3082 3099
gen 3100
mp 16 3070 3101
intro 3102
+ 6 160
s 1854
= 3104 3105
imp 10 3106
all 3107
+ 160 0
= 3109 1628
ind 10
+ 6 0
= 3112 1
subst 1818 1 1627 3029 1843
add0 160
law 3115
subst 3113 160 1628 3114 3116
mp 3110 3111 3117
+ 143 6
= 3119 1
s 7
s 1870
= 3122 1
s 9
s 2681
= 3125 160
refl 3124
law 3127
subst 3126 9 1854 3047 3128
= 3122 160
refl 3121
law 3131
subst 3130 7 9 316 3132
subst 3123 3124 3105 3129 3133
addS 6 1
law 3135
subst 3120 3121 3105 3134 3136
intro 3137
gen 3138
mp 3108 3118 3139
gen 3140
mp 12 3103 3141
intro 3142
+ 0 160
= 3144 160
imp 3 3145
all 3146
+ 0 0
= 3148 0
ind 3
add0 0
law 3151
mp 3149 3150 3152
+ 0 6
= 3154 1
s 2
s 1156
= 3157 160
refl 3156
law 3159
subst 3158 2 1 316 3160
addS 0 1
law 3162
subst 3155 3156 160 3161 3163
intro 3164
gen 3165
mp 3147 3153 3166
mp 4 3143 3167"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 13 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n1 + n3) = n2) → (((((∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + (n0 * n4)) = (n2 + (n0 * n5))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False)) → ((((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + (n0 * n4)) = (n2 + (n0 * n5))) → False)) → False) → False)) → False)) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n1 + n3) = n2) → (((∃ n4 : Nat, (∃ n5 : Nat, ((n1 + (n0 * n4)) = (n2 + (n0 * n5))))) → (∃ n4 : Nat, ((n0 * n4) = n3))) ∧ ((∃ n4 : Nat, ((n0 * n4) = n3)) → (∃ n4 : Nat, (∃ n5 : Nat, ((n1 + (n0 * n4)) = (n2 + (n0 * n5)))))))))))) :=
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
