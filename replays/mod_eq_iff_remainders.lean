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
  peanis_table% "v n4
z
= 0 1
v n1
v n3
= 3 4
imp 2 5
s 1
v n0
+ 7 8
v n5
= 9 10
bot
imp 11 12
all 13
imp 14 12
v n2
s 16
+ 17 8
= 18 10
imp 19 12
all 20
imp 21 12
* 10 8
+ 23 16
= 24 0
imp 25 12
all 26
imp 27 12
imp 28 12
imp 22 29
imp 30 12
imp 15 31
imp 32 12
imp 6 33
imp 34 12
= 8 16
imp 2 36
s 3
+ 38 8
= 39 10
imp 40 12
all 41
imp 42 12
+ 23 3
= 44 4
imp 45 12
all 46
imp 47 12
imp 48 12
imp 43 49
imp 50 12
imp 15 51
imp 52 12
imp 37 53
imp 54 12
v n6
* 56 3
+ 10 57
* 56 8
+ 0 59
= 58 60
imp 61 12
all 62
imp 63 12
imp 64 12
all 65
imp 66 12
= 3 8
imp 67 68
imp 68 67
imp 70 12
imp 69 71
imp 72 12
imp 55 73
imp 35 74
all 75
all 76
all 77
all 78
all 79"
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
= 56 0
bot
imp 79 80
all 81
imp 82 80
all 83
= 8 5
imp 85 80
all 86
imp 87 80
all 88
= 2 5
imp 90 80
all 91
imp 92 80
all 93
= 8 6
imp 95 80
all 96
imp 97 80
all 98
= 5 1
= 25 5
imp 101 80
all 102
imp 103 80
imp 100 104
all 105
all 106
v n3
+ 108 1
= 109 17
imp 110 80
all 111
imp 112 80
= 109 5
imp 114 80
all 115
imp 116 80
imp 104 117
imp 113 118
all 119
all 120
all 121
v n4
+ 123 1
= 124 108
imp 125 80
all 126
imp 127 80
+ 123 17
+ 129 1
+ 108 5
= 130 131
imp 132 80
all 133
imp 134 80
imp 104 135
imp 128 136
all 137
all 138
all 139
all 140
* 123 17
+ 142 1
* 108 5
= 143 144
imp 145 80
all 146
imp 147 80
imp 104 148
imp 128 149
all 150
all 151
all 152
all 153
+ 131 1
= 155 18
imp 156 80
all 157
imp 158 80
imp 159 113
all 160
all 161
all 162
s 17
+ 164 1
= 165 6
imp 166 80
all 167
imp 168 80
imp 104 169
all 170
all 171
= 7 5
imp 173 80
all 174
imp 175 80
imp 176 80
all 177
= 165 5
imp 179 80
all 180
imp 181 80
imp 100 80
imp 182 183
all 184
all 185
= 1 0
imp 187 80
s 1
= 5 189
imp 190 80
all 191
imp 192 80
imp 188 193
all 194
imp 104 80
= 8 17
imp 197 80
all 198
imp 199 80
imp 196 200
all 201
all 202
imp 183 182
imp 104 204
all 205
all 206
imp 200 100
imp 104 208
all 209
all 210
+ 51 1
= 212 5
imp 213 80
all 214
imp 215 80
= 25 66
imp 217 80
all 218
imp 219 80
imp 216 220
all 221
all 222
= 67 5
imp 224 80
all 225
imp 226 80
imp 188 104
imp 227 228
all 229
all 230
= 8 0
imp 232 80
all 233
imp 234 80
imp 235 187
all 236
* 108 1
= 238 17
imp 239 80
all 240
imp 241 80
= 238 18
imp 243 80
all 244
imp 245 80
= 238 5
imp 247 80
all 248
imp 249 80
imp 246 250
imp 242 251
all 252
all 253
all 254
imp 246 242
imp 250 256
all 257
all 258
all 259
+ 17 144
+ 0 238
= 261 262
imp 263 80
all 264
imp 265 80
imp 266 80
all 267
imp 268 80
imp 269 227
all 270
all 271
+ 17 123
v n5
* 274 5
+ 273 275
+ 17 108
* 274 1
+ 277 278
= 276 279
imp 280 80
all 281
imp 282 80
imp 283 80
all 284
imp 285 80
+ 123 275
+ 108 278
= 287 288
imp 289 80
all 290
imp 291 80
imp 292 80
all 293
imp 294 80
imp 286 295
all 296
all 297
all 298
all 299
* 123 5
+ 108 301
* 123 1
+ 17 303
= 302 304
imp 305 80
all 306
imp 307 80
imp 308 80
all 309
imp 310 80
+ 17 301
+ 108 303
= 312 313
imp 314 80
all 315
imp 316 80
imp 317 80
all 318
imp 319 80
imp 311 320
all 321
all 322
all 323
imp 295 286
all 325
all 326
all 327
all 328
imp 227 269
all 330
all 331
+ 108 17
+ 333 303
= 302 334
imp 335 80
all 336
imp 337 80
imp 338 80
all 339
imp 340 80
imp 341 250
imp 250 341
imp 343 80
imp 342 344
imp 345 80
all 346
all 347
all 348
+ 277 1
= 350 5
imp 351 80
all 352
imp 353 80
imp 182 354
imp 311 355
all 356
all 357
all 358
= 7 17
imp 360 80
all 361
imp 362 80
imp 196 363
all 364
all 365
+ 5 108
= 165 367
imp 368 80
all 369
imp 370 80
imp 371 104
imp 311 372
all 373
all 374
all 375
= 165 108
imp 377 80
all 378
imp 379 80
= 7 108
imp 381 80
all 382
imp 383 80
imp 384 100
imp 380 385
imp 311 386
all 387
all 388
all 389
+ 108 275
+ 17 278
= 391 392
imp 393 80
all 394
imp 395 80
imp 396 80
all 397
imp 398 80
= 287 392
imp 400 80
all 401
imp 402 80
imp 403 80
all 404
imp 405 80
imp 399 406
imp 295 407
all 408
all 409
all 410
all 411
imp 216 193
all 413
= 212 6
imp 415 80
all 416
imp 417 80
all 418
s 108
= 7 420
imp 421 80
all 422
imp 423 80
* 420 1
+ 425 5
= 426 17
imp 427 80
all 428
imp 429 80
imp 430 80
imp 424 431
imp 432 80
imp 433 80
all 434
imp 435 80
all 436
all 437
+ 66 1
= 439 108
imp 440 80
imp 384 441
imp 442 80
imp 443 80
all 444
imp 445 80
imp 446 80
all 447
imp 448 80
imp 216 449
all 450
all 451
= 17 0
= 5 0
imp 453 454
= 212 108
imp 456 80
all 457
imp 458 80
= 7 123
imp 460 80
all 461
imp 462 80
* 108 17
+ 464 1
= 465 123
imp 466 80
imp 463 467
imp 468 80
imp 469 80
all 470
imp 471 80
imp 459 472
imp 473 80
imp 455 474
imp 475 80
imp 443 476
all 477
all 478
all 479
all 480
imp 454 187
= 212 17
imp 483 80
all 484
imp 485 80
imp 486 446
imp 487 80
imp 482 488
imp 489 80
imp 490 80
all 491
imp 492 80
all 493
all 494
s 123
+ 496 1
s 274
= 497 498
imp 499 80
all 500
imp 501 80
* 496 5
+ 503 108
= 504 274
* 496 1
+ 506 17
= 507 274
imp 508 200
imp 505 509
imp 502 510
all 511
all 512
all 513
all 514
all 515
all 516
+ 420 1
= 518 274
imp 519 80
all 520
imp 521 80
* 123 108
+ 523 17
= 524 274
imp 525 80
imp 522 526
imp 527 80
= 7 274
imp 529 80
all 530
imp 531 80
+ 301 1
= 533 274
imp 534 80
imp 532 535
imp 536 80
= 108 5
= 17 1
imp 539 80
imp 538 540
imp 541 80
imp 537 542
imp 528 543
all 544
all 545
all 546
all 547
all 548
all 549
= 1 108
imp 453 551
+ 238 5
= 553 123
imp 554 80
all 555
imp 556 80
imp 557 80
imp 384 558
imp 559 80
imp 459 560
imp 561 80
imp 552 562
imp 563 80
imp 564 443
imp 476 565
imp 459 566
all 567
all 568
all 569
all 570
imp 564 440
imp 476 572
all 573
all 574
all 575
all 576
= 1 17
imp 454 578
+ 67 5
= 580 108
imp 581 80
all 582
imp 583 80
imp 584 80
imp 363 585
imp 586 80
imp 486 587
imp 588 80
imp 579 589
imp 590 80
+ 123 238
= 261 592
imp 593 80
all 594
imp 595 80
imp 596 80
all 597
imp 598 80
imp 591 599
all 600
all 601
all 602
+ 17 238
= 261 604
imp 605 80
all 606
imp 607 80
imp 608 80
all 609
imp 610 80
all 611
all 612
* 0 5
+ 108 614
+ 17 48
= 615 616
imp 617 80
all 618
imp 619 80
imp 620 80
all 621
imp 622 80
imp 623 100
imp 100 623
imp 625 80
imp 624 626
imp 627 80
all 628
all 629
v n6
* 631 5
+ 274 632
* 631 1
+ 123 634
= 633 635
imp 636 80
all 637
imp 638 80
imp 639 80
all 640
imp 641 80
imp 100 642
imp 642 100
hyp
= 123 0
imp 646 80
= 165 274
imp 648 80
all 649
imp 650 80
+ 108 632
+ 17 634
= 652 653
imp 654 80
all 655
imp 656 80
imp 657 80
all 658
imp 659 80
v n7
* 661 5
+ 123 662
* 661 1
+ 17 664
= 663 665
imp 666 80
all 667
imp 668 80
imp 669 80
all 670
imp 671 80
= 518 631
imp 673 80
all 674
imp 675 80
= 7 631
imp 677 80
all 678
imp 679 80
imp 680 539
imp 676 681
imp 672 682
v n8
* 684 5
+ 108 685
* 684 1
+ 17 687
= 686 688
imp 689 80
all 690
imp 691 80
imp 692 80
all 693
imp 694 80
= 165 661
imp 696 80
all 697
imp 698 80
= 7 661
imp 700 80
all 701
imp 702 80
imp 703 100
imp 699 704
imp 695 705
all 706
spec 389 123 645
spec 707 5 708
spec 683 1 709
= 633 653
imp 711 80
all 712
imp 713 80
imp 714 80
all 715
imp 716 80
+ 274 634
= 652 718
imp 719 80
all 720
imp 721 80
imp 722 80
all 723
imp 724 80
+ 631 664
= 663 726
imp 727 80
all 728
imp 729 80
imp 730 80
all 731
imp 732 80
+ 631 662
= 734 665
imp 735 80
all 736
imp 737 80
imp 738 80
all 739
imp 740 80
imp 741 672
imp 733 742
+ 274 685
+ 108 687
= 744 745
imp 746 80
all 747
imp 748 80
imp 749 80
all 750
imp 751 80
= 744 688
imp 753 80
all 754
imp 755 80
imp 756 80
all 757
imp 758 80
imp 695 759
imp 752 760
all 761
v n9
* 763 5
+ 123 764
* 763 1
+ 108 766
= 765 767
imp 768 80
all 769
imp 770 80
imp 771 80
all 772
imp 773 80
+ 108 764
+ 17 766
= 775 776
imp 777 80
all 778
imp 779 80
imp 780 80
all 781
imp 782 80
= 765 776
imp 784 80
all 785
imp 786 80
imp 787 80
all 788
imp 789 80
imp 783 790
imp 774 791
all 792
all 793
spec 411 123 645
spec 794 5 795
spec 762 108 796
spec 743 1 797
= 5 108
imp 646 799
= 212 274
imp 801 80
all 802
imp 803 80
+ 278 17
= 805 123
imp 806 80
all 807
imp 808 80
imp 809 80
imp 651 810
imp 811 80
imp 804 812
imp 813 80
imp 800 814
imp 815 80
= 274 0
= 1 123
imp 817 818
= 212 631
imp 820 80
all 821
imp 822 80
+ 634 5
= 824 274
imp 825 80
all 826
imp 827 80
imp 828 80
imp 680 829
imp 830 80
imp 823 831
imp 832 80
imp 819 833
imp 834 80
+ 17 662
= 836 726
imp 837 80
all 838
imp 839 80
imp 840 80
all 841
imp 842 80
imp 835 843
= 1 274
imp 454 845
= 580 631
imp 847 80
all 848
imp 849 80
imp 850 80
imp 363 851
imp 852 80
imp 486 853
imp 854 80
imp 846 855
imp 856 80
+ 661 238
= 261 858
imp 859 80
all 860
imp 861 80
imp 862 80
all 863
imp 864 80
imp 857 865
all 866
spec 602 108 645
spec 867 123 868
spec 844 5 869
mp 816 870 645
mp 725 798 871
+ 123 632
= 873 653
imp 874 80
all 875
imp 876 80
imp 877 80
all 878
imp 879 80
+ 274 664
= 734 881
imp 882 80
all 883
imp 884 80
imp 885 80
all 886
imp 887 80
+ 274 662
= 889 665
imp 890 80
all 891
imp 892 80
imp 893 80
all 894
imp 895 80
imp 896 741
imp 888 897
+ 661 685
= 899 745
imp 900 80
all 901
imp 902 80
imp 903 80
all 904
imp 905 80
= 899 688
imp 907 80
all 908
imp 909 80
imp 910 80
all 911
imp 912 80
imp 695 913
imp 906 914
all 915
spec 794 108 795
spec 916 17 917
spec 898 1 918
mp 642 919 645
+ 17 632
= 921 635
imp 922 80
all 923
imp 924 80
imp 925 80
all 926
imp 927 80
+ 108 662
= 929 665
imp 930 80
all 931
imp 932 80
imp 933 80
all 934
imp 935 80
+ 108 664
= 836 937
imp 938 80
all 939
imp 940 80
imp 941 80
all 942
imp 943 80
imp 936 944
+ 17 685
= 946 745
imp 947 80
all 948
imp 949 80
imp 950 80
all 951
imp 952 80
imp 695 953
all 954
spec 323 123 645
spec 955 1 956
spec 945 17 957
imp 646 578
+ 278 5
= 960 108
imp 961 80
all 962
imp 963 80
imp 964 80
imp 532 965
imp 966 80
imp 804 967
imp 968 80
imp 959 969
imp 970 80
imp 817 551
= 824 123
imp 973 80
all 974
imp 975 80
imp 976 80
imp 680 977
imp 978 80
imp 823 979
imp 980 80
imp 972 981
imp 982 80
= 836 881
imp 984 80
all 985
imp 986 80
imp 987 80
all 988
imp 989 80
imp 983 990
imp 454 818
= 580 274
imp 993 80
all 994
imp 995 80
imp 996 80
imp 363 997
imp 998 80
imp 486 999
imp 1000 80
imp 992 1001
imp 1002 80
+ 631 238
= 261 1004
imp 1005 80
all 1006
imp 1007 80
imp 1008 80
all 1009
imp 1010 80
imp 1003 1011
all 1012
spec 602 17 645
spec 1013 123 1014
spec 991 1 1015
mp 971 1016 645
mp 928 958 1017
mp 880 920 1018
mp 717 872 1019
mp 660 710 1020
mp 813 645 645
intro 1022
intro 1023
mp 815 645 1024
intro 1025
dne 1026
= 0 123
imp 1028 80
= 2 274
imp 1030 80
all 1031
imp 1032 80
= 0 1
imp 1034 80
imp 1035 216
imp 93 1036
spec 206 0 645
spec 1037 123 1038
spec 93 123 645
mp 1033 1039 1040
refl 0
law 1042
subst 187 0 123 645 1043
mp 646 645 1044
intro 1045
mp 1029 1041 1046
mp 804 1027 1047
mp 651 645 645
intro 1049
intro 1050
mp 811 1048 1051
intro 1052
dne 1053
mp 651 1021 1054
mp 968 645 645
intro 1056
intro 1057
mp 970 645 1058
intro 1059
dne 1060
mp 804 1061 1047
mp 532 645 645
intro 1063
intro 1064
mp 966 1062 1065
intro 1066
dne 1067
mp 532 1055 1068
mp 100 645 1069
intro 1070
= 123 1
= 1 5
mp 959 645 645
intro 1074
intro 1075
mp 970 645 1076
intro 1077
dne 1078
mp 646 1079 645
refl 1
law 1081
subst 1073 1 17 1080 1082
+ 274 614
+ 123 48
= 1084 1085
imp 1086 80
all 1087
imp 1088 80
imp 1089 80
all 1090
imp 1091 80
= 108 17
imp 1092 1093
imp 1093 1092
imp 1095 80
imp 1094 1096
+ 631 614
= 1098 616
imp 1099 80
all 1100
imp 1101 80
imp 1102 80
all 1103
imp 1104 80
imp 1105 1072
imp 1072 1105
imp 1107 80
imp 1106 1108
imp 1109 80
spec 629 108 645
spec 1110 17 1111
mp 1094 645 645
intro 1113
intro 1114
mp 1097 1112 1115
intro 1116
dne 1117
+ 631 66
+ 274 67
= 1119 1120
imp 1121 80
all 1122
imp 1123 80
imp 1124 80
all 1125
imp 1126 80
subst 1127 123 0 645 645
mp 1092 1118 1128
subst 1072 17 1 1083 1129
mp 800 645 645
intro 1131
intro 1132
mp 815 645 1133
intro 1134
dne 1135
mp 646 1136 645
subst 539 108 1 1130 1137
mp 100 645 1138
intro 1139
mp 647 1071 1140
intro 1141
dne 1142
intro 1143
mp 644 645 1144
= 652 635
imp 1146 80
all 1147
imp 1148 80
imp 1149 80
all 1150
imp 1151 80
+ 108 634
= 633 1153
imp 1154 80
all 1155
imp 1156 80
imp 1157 80
all 1158
imp 1159 80
+ 123 664
= 734 1161
imp 1162 80
all 1163
imp 1164 80
imp 1165 80
all 1166
imp 1167 80
imp 672 741
imp 1168 1169
spec 916 5 917
spec 1170 17 1171
= 836 1161
imp 1173 80
all 1174
imp 1175 80
imp 1176 80
all 1177
imp 1178 80
imp 672 1179
spec 955 5 956
spec 1180 108 1181
mp 725 1182 871
mp 1160 1172 1183
refl 5
law 1185
subst 578 5 1 645 1186
subst 990 1 5 1187 1017
mp 1152 1184 1188
intro 1189
mp 643 1145 1190
intro 1191
intro 1192
intro 1193
gen 1194
gen 1195
gen 1196
gen 1197
gen 1198
intro 1199
* 0 17
+ 123 1201
= 1202 1
= 615 1
+ 17 0
add0 17
law 1206
= 615 109
spec 49 1 645
refl 616
law 1210
subst 1208 48 0 1209 1211
subst 1204 1205 17 1207 1212
subst 1203 616 17 1213 645
= 1 1202
+ 108 0
add0 108
law 1217
= 1202 124
spec 49 5 645
refl 615
law 1221
subst 1219 614 0 1220 1222
subst 1203 1216 108 1218 1223
subst 1215 615 108 1224 1222
subst 1072 615 17 1214 1225
mp 1093 645 1226
intro 1227
gen 1228
mp 619 645 1229
intro 1230
dne 1231
mp 37 645 1232
intro 1233
gen 1234
mp 622 645 1235
intro 1236
dne 1237
intro 1238
mp 624 645 1239
+ 123 614
= 1241 616
imp 1242 80
all 1243
imp 1244 80
imp 1245 80
all 1246
imp 1247 80
+ 17 614
= 1249 616
imp 1250 80
all 1251
imp 1252 80
imp 1253 80
all 1254
imp 1255 80
spec 612 0 645
spec 1256 5 1257
subst 1248 5 1 645 1258
intro 1259
mp 625 1240 1260
intro 1261
gen 1262
gen 1263
mp 630 1200 1264
intro 1265
* 17 0
+ 5 1267
+ 5 67
= 1268 1269
imp 1270 80
all 1271
imp 1272 80
spec 609 0 645
* 5 0
+ 1 1275
= 1276 1276
spec 1271 0 645
refl 1276
law 1279
mp 1277 1278 1280
intro 1281
mp 1273 1274 1282
intro 1283
gen 1284
gen 1285
mp 613 1266 1286
intro 1287
imp 453 187
+ 144 1
= 1290 123
imp 1291 80
imp 463 1292
imp 1293 80
imp 1294 80
all 1295
imp 1296 80
imp 459 1297
imp 1298 80
imp 1289 1299
imp 1300 80
imp 1301 80
all 1302
= 439 274
imp 1304 80
imp 384 1305
imp 1306 80
imp 1307 80
all 1308
imp 1309 80
imp 486 1310
imp 1311 80
imp 482 1312
imp 1313 80
imp 1314 80
all 1315
imp 1316 80
spec 494 17 645
spec 1317 5 1318
+ 274 303
= 302 1320
imp 1321 80
all 1322
imp 1323 80
imp 1324 80
all 1325
imp 1326 80
spec 1325 1 645
+ 108 1267
= 1269 1329
spec 594 0 645
= 261 1
+ 144 17
= 1333 1
* 108 0
+ 123 1335
= 1 1336
= 1336 1
= 1336 124
mul0 17
law 1340
refl 1329
law 1342
subst 1339 1267 0 1341 1343
subst 1338 1216 108 1218 1344
subst 1337 1329 108 1345 1343
imp 453 799
+ 238 17
= 1348 123
imp 1349 80
all 1350
imp 1351 80
imp 1352 80
imp 380 1353
imp 1354 80
imp 459 1355
imp 1356 80
imp 1347 1357
imp 1358 80
= 108 0
imp 1360 454
= 212 123
imp 1362 80
all 1363
imp 1364 80
= 143 274
imp 1366 80
imp 532 1367
imp 1368 80
imp 1369 80
all 1370
imp 1371 80
imp 1365 1372
imp 1373 80
imp 1361 1374
imp 1375 80
imp 1360 818
+ 303 5
= 1378 274
imp 1379 80
all 1380
imp 1381 80
imp 1382 80
imp 463 1383
imp 1384 80
imp 1365 1385
imp 1386 80
imp 1377 1387
imp 1388 80
imp 1389 1291
imp 1376 1390
imp 646 454
* 274 17
+ 1393 1
= 1394 631
imp 1395 80
imp 680 1396
imp 1397 80
imp 1398 80
all 1399
imp 1400 80
imp 804 1401
imp 1402 80
imp 1392 1403
imp 1404 80
imp 646 845
= 960 631
imp 1407 80
all 1408
imp 1409 80
imp 1410 80
imp 532 1411
imp 1412 80
imp 804 1413
imp 1414 80
imp 1406 1415
imp 1416 80
imp 1417 534
imp 1405 1418
all 1419
= 465 661
imp 1421 80
imp 463 1422
imp 1423 80
imp 1424 80
all 1425
imp 1426 80
imp 459 1427
imp 1428 80
imp 455 1429
imp 1430 80
= 1 631
imp 453 1432
= 553 661
imp 1434 80
all 1435
imp 1436 80
imp 1437 80
imp 384 1438
imp 1439 80
imp 459 1440
imp 1441 80
imp 1433 1442
imp 1443 80
= 439 631
imp 1444 1445
imp 1431 1446
all 1447
all 1448
spec 576 108 645
spec 1449 17 1450
spec 1420 1 1451
spec 1391 5 1452
mp 1301 1453 645
mp 1359 1454 645
subst 1334 108 1329 1346 1455
* 1 17
+ 1457 5
= 1 1333
= 1333 42
* 1 108
= 238 1461
spec 63 17 645
spec 1462 1 1463
refl 580
law 1465
subst 1460 67 1457 1464 1466
subst 1459 580 1458 1467 1466
+ 5 1457
= 25 42
spec 15 5 645
spec 1470 1457 1471
= 261 25
refl 1269
law 1474
subst 1473 67 1457 1464 1475
subst 1332 1469 1458 1472 1476
subst 1332 1458 580 1468 1477
subst 1332 580 1329 1456 1478
mp 1330 1331 1479
intro 1480
mp 596 1328 1481
intro 1482
mp 1327 645 1483
intro 1484
gen 1485
mp 1303 1319 1486
intro 1487
dne 1488
intro 1489
gen 1490
gen 1491
gen 1492
mp 603 1288 1493
intro 1494
imp 453 80
imp 1360 453
+ 523 1
= 1498 274
imp 1499 80
imp 532 1500
imp 1501 80
imp 1502 80
all 1503
imp 1504 80
imp 1365 1505
imp 1506 80
imp 1497 1507
imp 1508 80
imp 1389 469
imp 1509 1510
imp 1365 1511
imp 1417 537
imp 1405 1513
imp 804 1514
all 1515
imp 1445 80
imp 384 1517
imp 1518 80
imp 1444 1519
imp 1431 1520
imp 459 1521
all 1522
all 1523
spec 570 108 645
spec 1524 17 1525
spec 1516 5 1526
spec 1512 1 1527
= 0 17
imp 1529 80
= 2 108
imp 1531 80
all 1532
imp 1533 80
spec 1037 17 1038
spec 93 17 645
mp 1534 1535 1536
subst 187 0 17 645 1043
mp 453 645 1538
intro 1539
mp 1530 1537 1540
mp 459 1528 1541
mp 476 1542 645
mp 564 1543 645
mp 440 645 645
intro 1545
intro 1546
mp 442 1544 1547
intro 1548
dne 1549
mp 440 645 1550
intro 1551
+ 464 5
= 1553 1
mp 552 645 645
intro 1555
intro 1556
mp 563 645 1557
intro 1558
dne 1559
mp 453 1560 645
spec 3 1 645
= 1553 13
= 464 1
= 464 1457
refl 66
law 1566
subst 1565 17 0 645 1567
subst 1564 614 0 1220 1568
refl 439
law 1570
subst 1563 66 0 1569 1571
subst 1554 2 1 1562 1572
subst 1554 1 108 1561 1573
mp 440 645 1574
intro 1575
mp 1496 1552 1576
intro 1577
dne 1578
intro 1579
intro 1580
gen 1581
gen 1582
gen 1583
gen 1584
mp 577 1495 1585
intro 1586
mp 473 645 645
intro 1588
intro 1589
mp 475 645 1590
intro 1591
dne 1592
mp 459 1593 645
= 165 123
imp 1595 80
all 1596
imp 1597 80
= 1553 123
imp 1599 80
imp 1598 1600
imp 1601 80
+ 303 17
= 1603 274
imp 1604 80
all 1605
imp 1606 80
imp 1607 80
imp 1598 1608
imp 1609 80
imp 522 1605
imp 1611 80
* 274 123
+ 1613 1
= 1614 631
imp 1615 80
imp 680 1616
imp 1617 80
= 108 1
= 5 17
imp 1620 80
imp 1619 1621
+ 523 5
= 1623 274
imp 1624 80
imp 651 1625
imp 1626 80
+ 1613 17
= 1628 631
imp 1629 80
imp 676 1630
imp 1631 80
+ 275 1
= 1633 631
imp 1634 80
imp 680 1635
imp 1636 80
= 123 5
imp 1638 540
imp 1639 80
imp 1637 1640
imp 1632 1641
= 497 661
imp 1643 80
all 1644
imp 1645 80
* 631 274
+ 1647 108
= 1648 661
imp 1649 80
imp 1646 1650
imp 1651 80
+ 632 1
= 1653 661
imp 1654 80
imp 703 1655
imp 1656 80
= 274 5
imp 1619 80
imp 1658 1659
imp 1660 80
imp 1657 1661
imp 1652 1662
all 1663
= 518 684
imp 1665 80
all 1666
imp 1667 80
* 661 631
+ 1669 17
= 1670 684
imp 1671 80
imp 1668 1672
imp 1673 80
= 7 684
imp 1675 80
all 1676
imp 1677 80
+ 662 1
= 1679 684
imp 1680 80
imp 1678 1681
imp 1682 80
= 631 5
imp 1684 540
imp 1685 80
imp 1683 1686
imp 1674 1687
all 1688
all 1689
= 518 763
imp 1691 80
all 1692
imp 1693 80
* 684 108
+ 1695 17
= 1696 763
imp 1697 80
imp 1694 1698
imp 1699 80
= 7 763
imp 1701 80
all 1702
imp 1703 80
+ 685 1
= 1705 763
imp 1706 80
imp 1704 1707
imp 1708 80
imp 1709 542
imp 1700 1710
all 1711
all 1712
all 1713
v n10
= 524 1715
imp 1716 80
imp 522 1717
imp 1718 80
= 533 1715
imp 1720 80
imp 532 1721
imp 1722 80
imp 1723 542
imp 1719 1724
all 1725
all 1726
all 1727
all 1728
spec 549 274 645
spec 1729 123 1730
spec 1714 108 1731
spec 1690 5 1732
spec 1664 1 1733
spec 1642 17 1734
mp 1627 1735 645
mp 1612 1736 645
mp 1620 645 645
intro 1738
intro 1739
mp 1622 1737 1740
intro 1741
dne 1742
subst 1618 5 17 1743 645
intro 1744
mp 522 645 645
mp 1604 1746 645
intro 1747
mp 1612 1745 1748
mp 528 645 1749
intro 1750
gen 1751
mp 1606 645 1752
intro 1753
dne 1754
intro 1755
mp 1607 645 645
intro 1757
intro 1758
mp 1609 645 1759
intro 1760
dne 1761
mp 1607 1756 1762
intro 1763
mp 1598 645 645
intro 1765
intro 1766
mp 1609 645 1767
intro 1768
dne 1769
mp 1598 1764 1770
intro 1771
= 5 123
imp 1360 1773
imp 1365 1610
imp 1775 80
imp 1774 1776
mp 1775 645 645
intro 1778
intro 1779
mp 1777 645 1780
intro 1781
dne 1782
mp 1365 1783 645
mp 1610 1772 1784
intro 1785
mp 466 645 645
intro 1787
intro 1788
mp 468 645 1789
intro 1790
dne 1791
mp 466 1786 1792
intro 1793
mp 463 645 645
intro 1795
intro 1796
mp 468 645 1797
intro 1798
dne 1799
mp 463 1794 1800
intro 1801
mp 469 1802 645
mp 1602 645 1803
intro 1804
gen 1805
mp 471 1594 1806
intro 1807
dne 1808
intro 1809
intro 1810
intro 1811
gen 1812
gen 1813
gen 1814
gen 1815
mp 571 1587 1816
intro 1817
= 274 189
imp 1819 80
all 1820
spec 413 123 645
= 212 420
imp 1823 80
all 1824
imp 1825 80
= 212 496
imp 1827 80
all 1828
imp 1829 80
= 497 5
imp 1831 80
all 1832
imp 1833 80
imp 1834 216
imp 1830 1835
imp 104 216
imp 486 1837
all 1838
spec 121 51 645
spec 1839 164 1840
spec 1836 123 1841
imp 93 418
spec 171 0 645
spec 1843 17 1844
mp 1534 1845 1536
mp 1826 1842 1846
intro 1746
intro 1848
mp 527 645 1849
intro 1850
dne 1851
mp 522 1847 1852
mp 804 1822 1853
= 123 17
imp 538 80
imp 1855 1856
imp 1857 80
= 497 6
imp 1859 80
all 1860
imp 1861 80
* 189 123
+ 1863 108
= 1864 631
imp 1865 80
imp 1862 1866
imp 1867 80
* 189 17
+ 1869 5
= 1870 631
imp 1871 80
imp 169 1872
imp 1873 80
= 109 274
imp 1875 80
all 1876
imp 1877 80
+ 274 1
= 1879 108
imp 1880 80
all 1881
imp 1882 80
+ 631 1
= 1884 5
imp 1885 80
all 1886
imp 1887 80
= 8 631
imp 1889 80
all 1890
imp 1891 80
= 274 1
imp 1892 1893
imp 1888 1894
spec 210 123 645
spec 1895 17 1896
= 518 164
imp 1898 80
all 1899
imp 1900 80
* 6 108
+ 1902 17
= 1903 661
+ 55 123
= 1905 661
= 8 123
imp 1907 80
all 1908
imp 1909 80
imp 1906 1910
imp 1904 1911
imp 1901 1912
= 497 420
imp 1914 80
all 1915
imp 1916 80
* 164 5
+ 1918 108
= 1919 684
* 164 1
+ 1921 274
= 1922 684
imp 1923 200
imp 1920 1924
imp 1917 1925
all 1926
+ 498 1
= 1928 496
imp 1929 80
all 1930
imp 1931 80
* 420 5
+ 1933 123
= 1934 763
+ 425 17
= 1936 763
imp 1937 200
imp 1935 1938
imp 1932 1939
all 1940
all 1941
= 504 1715
= 507 1715
imp 1944 200
imp 1943 1945
imp 502 1946
all 1947
all 1948
all 1949
v n11
= 504 1951
= 507 1951
imp 1953 200
imp 1952 1954
imp 502 1955
all 1956
all 1957
all 1958
all 1959
spec 516 631 645
spec 1960 1 1961
spec 1950 5 1962
spec 1942 108 1963
spec 1927 17 1964
spec 1913 123 1965
mp 169 1966 645
mp 1871 1967 645
mp 1865 1968 645
mp 1883 1897 1969
= 1928 164
imp 1971 80
all 1972
imp 1973 80
* 6 274
+ 1975 123
= 1976 661
+ 55 17
= 1978 661
imp 1979 1892
imp 1977 1980
imp 1974 1981
s 631
+ 1983 1
= 1984 420
imp 1985 80
all 1986
imp 1987 80
+ 1918 274
= 1989 684
+ 1921 108
= 1991 684
imp 1992 200
imp 1990 1993
imp 1988 1994
all 1995
s 661
+ 1997 1
= 1998 496
imp 1999 80
all 2000
imp 2001 80
+ 1933 631
= 2003 763
imp 2004 1938
imp 2002 2005
all 2006
all 2007
spec 1950 108 1962
spec 2008 5 2009
spec 1996 123 2010
spec 1982 17 2011
mp 1862 2012 645
mp 1865 2013 645
mp 1871 2014 645
mp 1878 1970 2015
mp 1855 645 2016
+ 1863 5
= 1864 2018
+ 1 123
= 2020 42
imp 2021 1855
+ 1 274
= 2023 13
imp 2024 1658
all 2025
spec 46 108 645
spec 2026 5 2027
spec 2022 1863 2028
= 1976 1
= 661 1
= 1903 1978
refl 123
law 2033
subst 845 123 17 2016 2034
refl 1870
law 2036
subst 2032 17 123 2035 2037
= 1 1903
subst 2039 1870 631 645 2037
subst 2031 1870 2018 2038 2040
subst 2030 631 2018 2041 645
mp 2019 2029 2042
mp 538 2017 2043
intro 2044
intro 2045
mp 1871 645 645
intro 2047
intro 2048
mp 1873 645 2049
intro 2050
dne 2051
mp 1871 2046 2052
intro 2053
mp 169 645 645
intro 2055
intro 2056
mp 1873 645 2057
intro 2058
dne 2059
mp 169 2054 2060
intro 2061
= 518 5
imp 2063 80
all 2064
imp 2065 80
+ 1461 17
= 2067 661
imp 2068 80
imp 2066 2069
imp 2070 80
subst 2071 274 189 645 645
mp 1874 2062 2072
intro 2073
mp 1865 645 645
intro 2075
intro 2076
mp 1867 645 2077
intro 2078
dne 2079
mp 1865 2074 2080
intro 2081
mp 1862 645 645
intro 2083
intro 2084
mp 1867 645 2085
intro 2086
dne 2087
mp 1862 2082 2088
intro 2089
= 1928 5
imp 2091 80
all 2092
imp 2093 80
* 1 274
+ 2095 123
= 2096 661
imp 2097 80
imp 2094 2098
imp 2099 80
subst 2100 274 189 645 645
mp 1868 2090 2101
mp 1858 645 2102
intro 2103
gen 2104
mp 1821 1854 2105
intro 2106
dne 2107
intro 2108
intro 2109
gen 2110
gen 2111
gen 2112
gen 2113
gen 2114
gen 2115
mp 550 1818 2116
intro 2117
* 498 17
+ 2119 123
s 2120
+ 2121 1
= 2122 2120
imp 2123 80
all 2124
imp 2125 80
spec 177 504 645
* 498 5
+ 2128 108
+ 2129 1
= 2130 2120
imp 2131 80
all 2132
imp 2133 80
= 2122 2129
imp 2135 80
all 2136
imp 2137 80
* 1983 108
+ 2139 274
s 2140
+ 2141 1
* 1983 17
+ 2143 123
= 2142 2144
imp 2145 80
all 2146
imp 2147 80
+ 2144 1
= 2149 5
imp 2150 80
all 2151
imp 2152 80
= 2142 5
imp 2154 80
all 2155
imp 2156 80
imp 2153 2157
imp 2148 2158
* 1997 123
+ 2160 631
s 2161
+ 2162 1
= 2163 17
imp 2164 80
all 2165
imp 2166 80
= 2163 5
imp 2168 80
all 2169
imp 2170 80
imp 104 2171
imp 2167 2172
all 2173
s 504
spec 121 2175 645
spec 2174 507 2176
spec 2159 504 2177
+ 2119 498
+ 2179 1
= 2180 2129
imp 2181 80
all 2182
imp 2183 80
= 2122 2179
imp 2185 80
all 2186
imp 2187 80
+ 2139 1983
= 2142 2189
imp 2190 80
all 2191
imp 2192 80
+ 2189 1
= 2194 5
imp 2195 80
all 2196
imp 2197 80
imp 2198 2157
imp 2193 2199
+ 503 496
spec 2174 2201 2176
spec 2200 507 2202
+ 2119 496
+ 2204 1
= 2205 2179
imp 2206 80
all 2207
imp 2208 80
= 2122 2204
imp 2210 80
all 2211
imp 2212 80
+ 2139 498
= 2142 2214
imp 2215 80
all 2216
imp 2217 80
+ 2214 1
= 2219 5
imp 2220 80
all 2221
imp 2222 80
imp 2223 2157
imp 2218 2224
+ 503 420
spec 2174 2226 2176
spec 2225 2201 2227
= 2175 2226
= 2121 1
imp 2230 2157
spec 106 2175 645
spec 2231 2226 2232
= 1 2204
addS 503 108
law 2235
refl 2226
law 2237
subst 2234 2226 2175 2236 2238
mp 2229 2233 2239
mp 2213 2228 2240
+ 2119 1
= 2242 2119
imp 2243 80
all 2244
imp 2245 80
+ 2139 1
= 2247 2139
imp 2248 80
all 2249
imp 2250 80
+ 2139 5
= 2219 2252
imp 2253 80
all 2254
imp 2255 80
imp 2094 2256
imp 2251 2257
+ 2160 1
= 2259 2160
imp 2260 80
all 2261
imp 2262 80
+ 2160 17
+ 2264 1
+ 2160 5
= 2265 2266
imp 2267 80
all 2268
imp 2269 80
imp 104 2270
imp 2263 2271
all 2272
s 684
* 2274 274
+ 2275 1
= 2276 108
imp 2277 80
all 2278
imp 2279 80
+ 2275 17
+ 2281 1
= 2282 131
imp 2283 80
all 2284
imp 2285 80
imp 104 2286
imp 2280 2287
all 2288
all 2289
spec 140 503 645
spec 2290 503 2291
spec 2273 420 2292
spec 2258 496 2293
spec 88 503 645
mp 2246 2294 2295
mp 502 2296 645
mp 2209 2241 2297
mp 2188 2203 2298
+ 2128 1
= 2300 2129
imp 2301 80
all 2302
imp 2303 80
= 2180 2128
imp 2305 80
all 2306
imp 2307 80
= 2194 2143
imp 2309 80
all 2310
imp 2311 80
+ 2143 1
= 2313 5
imp 2314 80
all 2315
imp 2316 80
imp 2317 2198
imp 2312 2318
+ 2160 1997
+ 2320 1
= 2321 17
imp 2322 80
all 2323
imp 2324 80
= 2321 5
imp 2326 80
all 2327
imp 2328 80
imp 104 2329
imp 2325 2330
all 2331
spec 121 2201 645
spec 2332 506 2333
spec 2319 507 2334
* 498 164
+ 2336 1
= 2337 2128
imp 2338 80
all 2339
imp 2340 80
= 2180 2336
imp 2342 80
all 2343
imp 2344 80
* 1983 420
= 2194 2346
imp 2347 80
all 2348
imp 2349 80
+ 2346 1
= 2351 5
imp 2352 80
all 2353
imp 2354 80
imp 2355 2198
imp 2350 2356
* 496 6
spec 2332 2358 2333
spec 2357 506 2359
= 2201 2358
= 2179 1
imp 2362 2198
spec 106 2201 645
spec 2363 2358 2364
= 1 2336
mulS 496 5
law 2367
refl 2358
law 2369
subst 2366 2358 2201 2368 2370
mp 2361 2365 2371
mp 2345 2360 2372
= 1928 498
imp 2374 80
all 2375
imp 2376 80
= 1984 1983
imp 2378 80
all 2379
imp 2380 80
* 1983 5
= 2351 2382
imp 2383 80
all 2384
imp 2385 80
imp 2066 2386
imp 2381 2387
= 1998 1997
imp 2389 80
all 2390
imp 2391 80
* 1997 17
+ 2393 1
* 1997 5
= 2394 2395
imp 2396 80
all 2397
imp 2398 80
imp 104 2399
imp 2392 2400
all 2401
+ 2274 1
= 2403 108
imp 2404 80
all 2405
imp 2406 80
* 2274 17
+ 2408 1
= 2409 144
imp 2410 80
all 2411
imp 2412 80
imp 104 2413
imp 2407 2414
all 2415
all 2416
spec 153 496 645
spec 2417 496 2418
spec 2402 6 2419
spec 2388 1 2420
spec 88 496 645
mp 2377 2421 2422
mp 182 2423 645
mp 2341 2373 2424
mp 2308 2335 2425
= 507 507
spec 2302 17 645
refl 507
law 2429
mp 2427 2428 2430
intro 2431
mp 2304 2426 2432
mp 2184 2299 2433
mp 2138 2178 2434
= 507 504
= 2129 1
imp 2437 2153
spec 106 507 645
spec 2438 504 2439
= 1 2120
refl 504
law 2442
subst 2441 504 274 645 2443
subst 2437 274 504 2444 645
mp 2436 2440 2445
mp 2134 2435 2446
mp 2126 2127 2447
intro 2448
imp 200 80
spec 365 1 645
spec 364 5 2451
mp 2450 2452 645
mp 182 2449 2453
intro 2454
dne 2455
intro 2456
intro 2457
intro 2458
gen 2459
gen 2460
gen 2461
gen 2462
gen 2463
gen 2464
mp 517 2118 2465
intro 2466
= 439 123
imp 2468 80
imp 384 2469
imp 2470 80
imp 2471 80
all 2472
imp 2473 80
imp 2474 80
all 2475
imp 2476 80
imp 216 2477
spec 451 5 645
spec 2478 1 2479
spec 1037 1 1038
spec 93 1 645
mp 93 2481 2482
subst 187 0 1 645 1043
mp 187 645 2484
intro 2485
mp 1035 2483 2486
mp 216 2480 2487
imp 1303 80
imp 1360 187
imp 537 80
all 2491
imp 2492 80
imp 1365 2493
imp 2494 80
imp 2490 2495
imp 2496 80
imp 2497 80
all 2498
imp 2499 80
spec 2498 5 645
imp 469 1509
imp 537 1405
all 2503
imp 1519 1431
all 2505
all 2506
spec 480 108 645
spec 2507 17 2508
spec 2504 5 2509
spec 2502 1 2510
mp 443 2511 645
mp 476 2501 2512
intro 2513
mp 2500 645 2514
intro 2515
gen 2516
mp 445 645 2517
intro 2518
dne 2519
mp 2489 645 2520
intro 2521
gen 2522
mp 448 2488 2523
intro 2524
dne 2525
mp 493 645 2526
intro 2527
= 0 0
imp 187 2529
+ 1275 1
= 2531 17
imp 2532 80
imp 363 2533
imp 2534 80
imp 2535 80
all 2536
imp 2537 80
imp 216 2538
imp 2539 80
imp 2530 2540
imp 2541 80
spec 491 0 645
intro 1043
mp 2530 645 2544
imp 216 1035
spec 185 0 645
spec 2546 1 2547
mp 216 2548 645
subst 1073 1 0 645 1082
mp 1034 2549 2550
intro 2551
dne 2552
intro 2553
mp 2539 2545 2554
intro 2555
mp 2542 2543 2556
intro 2557
mp 493 645 2558
intro 2559
mp 188 2528 2560
intro 2561
dne 2562
gen 2563
gen 2564
mp 495 2467 2565
intro 2566
spec 2546 17 2547
= 212 164
imp 2569 80
all 2570
imp 2571 80
imp 182 216
imp 2572 2573
spec 1839 189 1840
spec 2574 17 2575
spec 1843 1 1844
mp 93 2577 2482
mp 418 2576 2578
mp 384 645 645
intro 2580
intro 2581
mp 442 645 2582
intro 2583
dne 2584
mp 384 2579 2585
mp 459 2568 2586
refl 17
law 2588
subst 551 17 0 645 2589
mp 1529 2587 2590
intro 2591
dne 2592
intro 2593
mp 455 645 2594
spec 470 1 645
mp 443 2596 645
intro 2597
intro 2598
mp 473 2595 2599
intro 2600
intro 2601
gen 2602
gen 2603
gen 2604
gen 2605
mp 481 2567 2606
intro 2607
spec 413 1 645
mp 216 2609 645
imp 1297 80
all 2611
imp 2612 80
imp 1310 80
all 2614
imp 2615 80
subst 578 5 189 645 1186
= 7 164
imp 2618 80
all 2619
imp 2620 80
+ 1921 5
= 2622 123
imp 2623 80
all 2624
imp 2625 80
imp 2626 80
imp 2621 2627
imp 2628 80
imp 2629 80
all 2630
spec 437 1 645
spec 436 17 2632
= 7 496
imp 2634 80
all 2635
imp 2636 80
+ 1933 1
= 2638 274
imp 2639 80
imp 2637 2640
imp 2641 80
imp 2642 80
all 2643
imp 2644 80
imp 2645 80
all 2646
imp 2647 80
= 7 498
imp 2649 80
all 2650
imp 2651 80
+ 503 1
= 2653 631
imp 2654 80
imp 2652 2655
imp 2656 80
imp 2657 80
all 2658
imp 2659 80
imp 2660 80
all 2661
imp 2662 80
spec 2661 1 645
= 165 420
imp 2665 80
all 2666
imp 2667 80
imp 2668 2624
imp 2669 80
spec 2643 5 645
mp 2668 645 645
mp 2623 2672 645
intro 2673
mp 2670 2671 2674
intro 2675
mp 2645 2664 2676
intro 2677
mp 2663 645 2678
intro 2679
gen 2680
mp 2625 645 2681
intro 2682
dne 2683
intro 2684
mp 2626 645 645
intro 2686
intro 2687
mp 2628 645 2688
intro 2689
dne 2690
mp 2626 2685 2691
intro 2692
mp 2621 645 645
intro 2694
intro 2695
mp 2628 645 2696
intro 2697
dne 2698
mp 2621 2693 2699
intro 2700
mp 2629 2701 645
mp 2648 645 2702
intro 2703
gen 2704
mp 2631 2633 2705
intro 2706
dne 2707
subst 2616 189 5 2617 2708
mp 2613 645 2709
intro 2710
gen 2711
mp 192 2610 2712
intro 2713
dne 2714
intro 2715
gen 2716
gen 2717
mp 452 2608 2718
intro 2719
= 426 164
imp 2721 80
all 2722
imp 2723 80
imp 2724 80
imp 424 2725
imp 2726 80
imp 2727 80
all 2728
imp 2729 80
imp 436 2730
all 2731
= 2622 0
imp 2733 80
all 2734
imp 2735 80
imp 2736 80
imp 2621 2737
imp 2738 80
imp 2739 80
all 2740
imp 2741 80
ind 436
+ 55 0
= 2744 0
imp 2745 80
all 2746
imp 2747 80
imp 2748 80
imp 418 2749
imp 2750 80
spec 2740 0 645
spec 418 1 645
mp 418 645 2753
* 189 0
+ 2755 0
= 2756 0
spec 2746 0 645
* 6 0
+ 2759 0
= 2760 1
mul0 189
law 2762
add0 2755
law 2764
subst 2761 2755 0 2763 2765
mp 2757 2758 2766
intro 2767
mp 2748 2754 2768
intro 2769
mp 2751 2752 2770
intro 2771
mp 2742 2743 2772
+ 506 5
= 2774 420
imp 2775 80
all 2776
imp 2777 80
imp 2778 80
imp 2637 2779
imp 2780 80
imp 2781 80
all 2782
imp 2783 80
mp 430 645 645
intro 2785
intro 2786
mp 432 645 2787
intro 2788
dne 2789
* 498 1
+ 2791 5
= 2792 496
imp 2793 80
all 2794
imp 2795 80
imp 2796 80
imp 2652 2797
imp 2798 80
imp 2799 80
all 2800
imp 2801 80
= 6 420
imp 2803 80
s 164
+ 2805 1
= 2806 496
imp 2807 80
all 2808
imp 2809 80
+ 506 164
= 2811 420
imp 2812 80
all 2813
imp 2814 80
imp 2815 80
imp 2810 2816
imp 2817 80
spec 2800 6 645
= 165 496
imp 2820 80
all 2821
imp 2822 80
= 164 1
imp 2824 80
s 420
+ 2826 1
= 2827 5
imp 2828 80
all 2829
imp 2830 80
imp 2825 2831
imp 2066 2832
spec 206 6 645
spec 2833 420 2834
mp 2823 2835 645
mp 2804 2836 645
mp 2810 645 2837
+ 425 6
= 2839 164
spec 2813 1 645
+ 503 164
= 2842 1
s 426
+ 503 17
s 2845
= 2846 189
refl 2844
law 2848
subst 2847 426 17 645 2849
addS 425 5
law 2851
subst 2843 2844 164 2850 2852
mp 2840 2841 2853
intro 2854
mp 2815 2838 2855
intro 2856
mp 2818 2819 2857
intro 2858
mp 2802 645 2859
intro 2860
+ 506 0
= 2862 420
imp 2863 80
all 2864
imp 2865 80
imp 2866 80
imp 1830 2867
imp 2868 80
spec 2800 0 645
spec 418 108 645
mp 1830 645 2871
* 420 189
+ 2873 0
= 2874 164
spec 2864 189 645
+ 2358 0
= 2877 1
+ 425 420
= 2201 1
+ 61 1
+ 61 164
= 2881 2882
= 1 496
= 1 164
refl 6
law 2886
subst 2885 6 420 645 2887
refl 420
law 2889
subst 2884 420 6 2888 2890
+ 55 6
refl 2892
law 2893
subst 2883 6 420 2891 2894
subst 2880 2839 164 2853 2895
mulS 420 1
law 2897
add0 2873
law 2899
subst 2878 2873 2879 2898 2900
subst 2878 2879 164 2896 2901
mp 2875 2876 2902
intro 2903
mp 2866 2872 2904
intro 2905
mp 2869 2870 2906
intro 2907
mp 2802 645 2908
intro 2909
mp 2804 2861 2910
intro 2911
dne 2912
mp 2802 645 2913
intro 2914
gen 2915
mp 429 2790 2916
intro 2917
dne 2918
intro 2919
mp 424 645 645
intro 2921
intro 2922
mp 432 645 2923
intro 2924
dne 2925
mp 424 2920 2926
mp 2784 645 2927
intro 2928
gen 2929
mp 435 645 2930
intro 2931
dne 2932
intro 2933
gen 2934
mp 2732 2773 2935
gen 2936
mp 438 2720 2937
intro 2938
gen 2578
mp 419 2939 2940
intro 2941
spec 194 1 645
mp 188 2943 2552
intro 2944
gen 2945
mp 414 2942 2946
intro 2947
= 889 1161
imp 2949 80
all 2950
imp 2951 80
imp 2952 80
all 2953
+ 274 687
= 899 2955
imp 2956 80
all 2957
imp 2958 80
imp 2959 80
all 2960
imp 2961 80
+ 684 764
+ 631 766
= 2963 2964
imp 2965 80
all 2966
imp 2967 80
imp 2968 80
all 2969
imp 2970 80
* 684 129
+ 661 2972
= 2973 2955
imp 2974 80
all 2975
imp 2976 80
spec 2969 131 645
* 661 131
+ 631 2979
* 661 25
+ 123 2981
= 2980 2982
spec 2975 25 645
= 2973 1
* 661 108
+ 631 2986
+ 2987 662
* 684 123
+ 661 2989
* 684 17
+ 2990 2991
= 2992 1
* 661 17
+ 274 2994
+ 2995 662
+ 631 1695
+ 2997 2991
= 2998 1
+ 889 2994
+ 631 2991
+ 3001 1695
= 3002 1
+ 1161 2994
+ 744 1695
= 3005 1
* 1 661
* 17 661
+ 3008 123
+ 3007 3009
* 684 131
+ 274 3011
= 1 3012
= 3012 1
+ 3007 3008
+ 123 3015
* 5 684
* 108 684
+ 3017 3018
+ 274 3019
= 3020 1
+ 123 3008
+ 3007 3022
+ 274 3018
+ 3017 3024
+ 3017 1
= 3025 3026
= 1879 2023
spec 15 123 645
spec 3028 3008 3029
refl 3023
law 3031
subst 3027 3022 3009 3030 3032
+ 274 3026
+ 3017 1879
= 3034 3035
+ 631 8
+ 5 1884
= 3037 3038
all 3039
spec 34 123 645
spec 3040 3007 3041
spec 3036 3008 3042
subst 3021 3023 3010 3033 3043
= 3012 1879
= 3011 1
* 661 42
* 684 367
= 3048 1
+ 664 2994
+ 685 1695
= 3051 1
+ 3007 2994
+ 3017 1695
= 3054 3026
* 1 684
= 687 3056
spec 63 661 645
spec 3057 17 3058
refl 3053
law 3060
subst 3055 2994 3008 3059 3061
+ 1 1695
= 3051 3063
spec 3057 1 3058
refl 3050
law 3066
subst 3064 664 3007 3065 3067
subst 3052 3053 3015 3062 3068
* 684 8
+ 685 687
= 3070 3071
* 763 8
+ 764 766
= 3073 3074
all 3075
spec 71 661 645
spec 3076 1 3077
spec 3072 17 3078
subst 3049 3050 3015 3069 3079
= 3011 687
+ 1 108
= 109 3082
spec 15 17 645
spec 3083 1 3084
refl 2981
law 3086
subst 3081 25 42 3085 3087
subst 3046 3047 3015 3080 3088
refl 2982
law 3090
subst 3045 2981 3015 3089 3091
subst 3014 3016 3010 3044 3092
subst 3013 2982 3010 3093 3091
+ 3007 123
+ 3095 3008
+ 3017 274
+ 3097 3018
= 3098 1
+ 3097 1
= 3100 3035
* 17 763
+ 3102 5
+ 3103 1
+ 3102 8
= 3104 3105
all 3106
spec 23 3007 645
spec 3107 123 3108
spec 3101 3008 3109
subst 3099 3023 3010 3033 3110
+ 3095 2994
+ 3097 1695
= 3113 3100
refl 3112
law 3115
subst 3114 2994 3008 3059 3116
= 3005 3063
= 744 1
+ 123 3007
spec 3028 3007 3029
= 744 1879
refl 1161
law 3123
subst 3122 664 3007 3065 3124
subst 3119 3120 3095 3121 3125
refl 3004
law 3127
subst 3118 1161 3095 3126 3128
subst 3006 3112 3096 3117 3129
subst 3006 3096 3010 3111 3130
subst 3006 3010 2982 3094 3131
= 3002 3063
refl 3000
law 3134
subst 3133 889 1161 645 3135
subst 3003 3004 2982 3132 3136
* 5 661
+ 3008 274
+ 3138 3139
= 1 3002
+ 3138 274
+ 3142 3008
* 17 684
+ 3144 631
+ 3145 3018
= 3146 1
+ 274 3008
+ 3138 3148
+ 631 3018
+ 3144 3150
+ 3144 1
= 3151 3152
+ 1 631
= 1884 3154
spec 15 274 645
spec 3155 3008 3156
refl 3149
law 3158
subst 3153 3148 3139 3157 3159
+ 3145 1
+ 3144 1884
= 3161 3162
* 108 763
+ 3164 5
+ 3165 1
+ 3164 8
= 3166 3167
all 3168
spec 23 3138 645
spec 3169 274 3170
spec 3163 3008 3171
subst 3147 3149 3140 3160 3172
+ 3142 2994
+ 3145 1695
= 3175 3161
refl 3174
law 3177
subst 3176 2994 3008 3059 3178
= 3001 1
+ 274 3138
spec 3155 3138 3156
= 3001 1884
spec 3057 5 3058
refl 889
law 3185
subst 3183 662 3138 3184 3186
subst 3180 3181 3142 3182 3187
subst 3133 889 3142 3188 3135
subst 3003 3174 3143 3179 3189
subst 3003 3143 3140 3173 3190
subst 3141 3000 3140 3191 3135
+ 3139 3138
+ 3018 631
+ 3194 3144
= 3195 1
+ 3008 3142
+ 3018 3152
+ 3018 1
+ 3144 3199
= 3198 3200
* 123 763
+ 3202 8
+ 3202 1
+ 5 3204
= 3203 3205
all 3206
spec 34 3008 645
spec 3207 3138 3208
spec 3201 274 3209
+ 3008 3181
+ 631 3144
+ 3018 3212
= 3213 3199
refl 3211
law 3215
subst 3214 3181 3142 3182 3216
+ 3194 1
+ 3018 1884
= 3218 3219
+ 3202 5
+ 3221 1
= 3222 3203
all 3223
spec 23 3008 645
spec 3224 274 3225
spec 3220 3138 3226
subst 3196 3211 3197 3217 3227
subst 3196 3197 3140 3210 3228
+ 3139 662
+ 3194 2991
= 3231 3218
refl 3230
law 3233
subst 3232 662 3138 3184 3234
+ 1 2991
= 2998 3236
= 2997 1
= 2997 1884
refl 2995
law 3240
subst 3239 2994 3008 3059 3241
subst 3238 3148 3139 3157 3242
refl 2996
law 3244
subst 3237 2995 3139 3243 3245
subst 2999 3230 3193 3235 3246
subst 2999 3193 3140 3229 3247
subst 2999 3140 3000 3192 3248
subst 2999 3000 2982 3137 3249
= 2992 3236
refl 2988
law 3252
subst 3251 2987 2995 645 3253
subst 2993 2996 2982 3250 3254
* 108 661
+ 3256 631
+ 3138 3257
= 1 2992
+ 3257 3138
* 123 684
+ 3261 661
+ 3262 3144
= 3263 1
+ 3138 631
+ 3256 3265
+ 3261 3152
+ 3261 1
+ 3144 3268
= 3267 3269
* 274 763
+ 3271 8
+ 3271 1
+ 5 3273
= 3272 3274
all 3275
spec 34 3256 645
spec 3276 3138 3277
spec 3270 631 3278
+ 631 3138
+ 3256 3280
+ 661 3144
+ 3261 3282
= 3283 3268
+ 661 1
+ 1 661
= 3285 3286
spec 15 631 645
spec 3287 3138 3288
refl 3281
law 3290
subst 3284 3280 3265 3289 3291
+ 3262 1
+ 3261 3285
= 3293 3294
+ 3271 5
+ 3296 1
= 3297 3272
all 3298
spec 23 3256 645
spec 3299 631 3300
spec 3295 3138 3301
subst 3264 3281 3266 3292 3302
subst 3264 3266 3258 3279 3303
+ 3257 662
+ 3262 2991
= 3306 3293
refl 3305
law 3308
subst 3307 662 3138 3184 3309
= 2990 1
+ 631 3256
spec 3287 3256 3288
= 2990 3285
spec 3057 108 3058
refl 2987
law 3316
subst 3314 2986 3256 3315 3317
subst 3311 3312 3257 3313 3318
subst 3251 2987 3257 3319 3253
subst 2993 3305 3260 3310 3320
subst 2993 3260 3258 3304 3321
subst 3259 2988 3258 3322 3253
+ 3138 3256
+ 631 3324
+ 3144 3261
+ 661 3326
= 3327 1
+ 3138 3312
+ 661 3261
+ 3144 3330
= 3331 3152
refl 3329
law 3333
subst 3332 3312 3257 3313 3334
+ 661 3152
+ 3144 3285
= 3336 3337
+ 684 8
+ 684 1
+ 5 3340
= 3339 3341
all 3342
spec 34 631 645
spec 3343 3138 3344
spec 3338 3256 3345
subst 3328 3329 3258 3335 3346
= 2973 3285
= 2972 1
* 661 367
* 684 273
= 3351 1
+ 662 2986
+ 2991 2989
= 3354 1
+ 3138 2986
+ 3144 2989
= 3357 3152
refl 3356
law 3359
subst 3358 2986 3256 3315 3360
+ 1 2989
= 3354 3362
refl 3353
law 3364
subst 3363 662 3138 3184 3365
subst 3355 3356 3324 3361 3366
* 684 25
+ 2991 687
= 3368 3369
spec 3076 5 3077
spec 3370 108 3371
subst 3352 3353 3324 3367 3372
= 2972 687
= 124 2020
spec 15 108 645
spec 3375 5 3376
refl 2979
law 3378
subst 3374 131 367 3377 3379
subst 3349 3350 3324 3373 3380
refl 2980
law 3382
subst 3348 2979 3324 3381 3383
subst 2985 3325 3258 3347 3384
subst 2985 3258 2988 3323 3385
subst 2985 2988 2982 3255 3386
mp 2983 2984 3387
intro 3388
mp 2977 2978 3389
intro 3390
mp 2971 645 3391
intro 3392
gen 3393
mp 2951 645 3394
intro 3395
dne 3396
mp 2962 645 3397
intro 3398
gen 3399
mp 2954 645 3400
intro 3401
dne 3402
mp 1168 645 3403
intro 3404
gen 3405
mp 291 645 3406
intro 3407
dne 3408
mp 1160 645 3409
intro 3410
gen 3411
mp 294 645 3412
intro 3413
dne 3414
intro 3415
intro 3416
gen 3417
gen 3418
gen 3419
gen 3420
mp 412 2948 3421
intro 3422
= 8 108
imp 3424 80
all 3425
imp 3426 80
imp 3427 539
imp 117 3428
spec 210 5 645
spec 3429 1 3430
+ 5 123
= 518 3432
imp 3433 80
all 3434
imp 3435 80
imp 3436 117
imp 406 3437
+ 5 274
= 165 3439
imp 3440 80
all 3441
imp 3442 80
imp 3443 104
imp 660 3444
all 3445
spec 375 17 645
spec 3446 5 3447
spec 3438 1 3448
mp 311 3449 645
= 109 367
imp 3451 80
all 3452
imp 3453 80
= 518 123
imp 3455 80
all 3456
imp 3457 80
= 124 5
imp 3459 80
all 3460
imp 3461 80
imp 3462 2066
imp 3458 3463
= 497 17
imp 3465 80
all 3466
imp 3467 80
imp 104 1834
imp 3468 3469
all 3470
spec 121 6 645
spec 3471 17 3472
spec 3464 42 3473
mp 380 3474 645
spec 3452 1 645
mp 1470 3476 3085
intro 3477
mp 3454 3475 3478
mp 371 3450 3479
mp 104 3431 3480
= 7 277
imp 3482 80
all 3483
imp 3484 80
= 165 3432
imp 3486 80
all 3487
imp 3488 80
imp 3489 104
imp 399 3490
spec 3446 1 3447
spec 3491 5 3492
+ 17 275
+ 123 278
= 3494 3495
imp 3496 80
all 3497
imp 3498 80
imp 3499 80
all 3500
imp 3501 80
imp 406 3502
= 921 1153
imp 3504 80
all 3505
imp 3506 80
imp 3507 80
all 3508
imp 3509 80
imp 660 3510
all 3511
spec 323 17 645
spec 3512 5 3513
spec 3503 1 3514
mp 311 3515 645
mp 320 3493 3516
= 109 277
imp 3518 80
all 3519
imp 3520 80
imp 3462 182
imp 1598 3522
+ 5 17
= 518 17
imp 3525 80
all 3526
imp 3527 80
imp 104 2066
imp 3528 3529
all 3530
spec 121 189 645
spec 3531 17 3532
spec 3523 3524 3533
mp 384 3534 645
= 18 3524
spec 3519 5 645
spec 3083 5 3084
mp 3536 3537 3538
intro 3539
mp 3521 3535 3540
mp 3485 3517 3541
mp 200 3481 3542
intro 3543
intro 3544
intro 3545
gen 3546
gen 3547
gen 3548
mp 390 3423 3549
intro 3550
= 165 17
imp 3552 80
all 3553
imp 3554 80
spec 177 5 645
+ 367 1
= 3557 17
imp 3558 80
all 3559
imp 3560 80
= 518 273
imp 3562 80
all 3563
imp 3564 80
+ 273 1
= 3566 5
imp 3567 80
all 3568
imp 3569 80
imp 3570 2066
imp 3565 3571
spec 3471 42 3472
spec 3572 5 3573
mp 371 3574 645
imp 182 3570
imp 399 3576
+ 17 274
+ 3578 1
= 3579 5
imp 3580 80
all 3581
imp 3582 80
imp 182 3583
imp 660 3584
all 3585
spec 358 17 645
spec 3586 1 3587
spec 3577 5 3588
mp 320 3589 3516
imp 117 80
imp 3591 384
spec 365 5 645
spec 3592 1 3593
mp 196 3594 645
mp 363 3590 3595
mp 3561 3575 3596
mp 3555 3556 3597
intro 3598
dne 3599
intro 3600
intro 3601
gen 3602
gen 3603
gen 3604
mp 376 3551 3605
intro 3606
imp 1073 80
spec 206 1 645
spec 205 5 3609
imp 3591 3427
spec 202 5 645
spec 3611 1 3612
mp 196 3613 645
mp 200 3610 3614
imp 539 117
spec 106 5 645
spec 3616 1 3617
subst 1073 1 5 645 1082
mp 100 3618 3619
mp 104 645 3620
intro 3621
mp 3608 3615 3622
intro 3623
gen 3624
gen 3625
mp 366 3607 3626
intro 3627
= 25 164
imp 3629 80
all 3630
imp 3631 80
= 109 420
imp 3633 80
all 3634
imp 3635 80
imp 2066 117
imp 3636 3637
= 124 17
imp 3639 80
all 3640
imp 3641 80
imp 104 3462
imp 3642 3643
all 3644
spec 121 5 645
spec 3645 6 3646
spec 3638 1 3647
spec 98 5 645
mp 3632 3648 3649
mp 182 3650 645
+ 108 123
+ 3652 1
= 3653 17
imp 3654 80
all 3655
imp 3656 80
= 155 17
imp 3658 80
all 3659
imp 3660 80
= 3653 131
imp 3662 80
all 3663
imp 3664 80
+ 123 274
+ 3666 1
= 3667 129
imp 3668 80
all 3669
imp 3670 80
= 130 5
imp 3672 80
all 3673
imp 3674 80
= 3667 5
imp 3676 80
all 3677
imp 3678 80
imp 3675 3679
imp 3671 3680
+ 274 631
+ 3682 1
= 3683 17
imp 3684 80
all 3685
imp 3686 80
= 3683 5
imp 3688 80
all 3689
imp 3690 80
imp 104 3691
imp 3687 3692
all 3693
spec 121 277 645
spec 3694 25 3695
spec 3681 5 3696
= 109 108
imp 3698 80
all 3699
imp 3700 80
= 124 123
imp 3702 80
all 3703
imp 3704 80
= 1879 5
imp 3706 80
all 3707
imp 3708 80
+ 123 5
= 3667 3710
imp 3711 80
all 3712
imp 3713 80
imp 3709 3714
imp 3705 3715
= 1879 274
imp 3717 80
all 3718
imp 3719 80
+ 274 17
+ 3721 1
+ 274 5
= 3722 3723
imp 3724 80
all 3725
imp 3726 80
imp 104 3727
imp 3720 3728
all 3729
= 1884 108
imp 3731 80
all 3732
imp 3733 80
+ 631 17
+ 3735 1
= 3736 131
imp 3737 80
all 3738
imp 3739 80
imp 104 3740
imp 3734 3741
all 3742
all 3743
spec 140 17 645
spec 3744 17 3745
spec 3730 108 3746
spec 3716 1 3747
spec 88 17 645
mp 3701 3748 3749
= 303 5
imp 3751 80
all 3752
imp 3753 80
= 278 5
imp 3755 80
all 3756
imp 3757 80
imp 188 3709
imp 3758 3759
spec 230 108 645
spec 3760 1 3761
+ 129 278
= 287 3763
imp 3764 80
all 3765
imp 3766 80
imp 3767 80
all 3768
imp 3769 80
imp 3770 3754
imp 3754 3770
imp 3772 80
imp 3771 3773
+ 3721 634
= 633 3775
imp 3776 80
all 3777
imp 3778 80
imp 3779 80
all 3780
imp 3781 80
imp 3782 3758
imp 3758 3782
imp 3784 80
imp 3783 3785
imp 3786 80
+ 333 664
= 929 3788
imp 3789 80
all 3790
imp 3791 80
imp 3792 80
all 3793
imp 3794 80
= 634 5
imp 3796 80
all 3797
imp 3798 80
imp 3795 3799
imp 3799 3795
imp 3801 80
imp 3800 3802
imp 3803 80
all 3804
spec 348 108 645
spec 3805 17 3806
spec 3787 1 3807
mp 3771 645 645
intro 3809
intro 3810
mp 3774 3808 3811
intro 3812
dne 3813
= 1 131
refl 25
law 3816
subst 3815 25 5 645 3817
subst 717 5 25 3818 645
mp 3770 3814 3819
mp 3754 3762 3820
mp 188 3821 645
mp 3462 3750 3822
mp 3665 3697 3823
= 131 1
imp 3825 3675
spec 106 25 645
spec 3826 5 3827
mp 101 3828 645
mp 3661 3824 3829
intro 3830
imp 1834 1659
spec 185 17 645
spec 3832 5 3833
mp 3528 3834 645
= 1216 1
= 1216 109
refl 1205
law 3838
subst 3837 0 1 2550 3839
subst 3836 25 5 645 3840
= 1 1216
subst 3842 1205 17 1207 3839
subst 1619 1205 5 3841 3843
mp 37 3835 3844
intro 3845
mp 188 3831 3846
mp 3657 645 3847
intro 3848
gen 3849
mp 103 3651 3850
intro 3851
dne 3852
intro 3853
intro 3854
gen 3855
gen 3856
gen 3857
mp 359 3628 3858
intro 3859
+ 0 303
= 312 3861
imp 3862 80
all 3863
imp 3864 80
imp 3865 80
all 3866
imp 3867 80
+ 0 278
= 3494 3869
imp 3870 80
all 3871
imp 3872 80
imp 3873 80
all 3874
imp 3875 80
imp 3876 3754
spec 271 17 645
spec 3877 1 3878
+ 333 301
+ 1216 303
= 3880 3881
imp 3882 80
all 3883
imp 3884 80
imp 3885 80
all 3886
imp 3887 80
+ 277 275
+ 1205 278
= 3889 3890
imp 3891 80
all 3892
imp 3893 80
imp 3894 80
all 3895
imp 3896 80
= 391 3869
imp 3898 80
all 3899
imp 3900 80
imp 3901 80
all 3902
imp 3903 80
imp 3897 3904
+ 273 632
+ 277 634
= 3906 3907
imp 3908 80
all 3909
imp 3910 80
imp 3911 80
all 3912
imp 3913 80
= 873 1153
imp 3915 80
all 3916
imp 3917 80
imp 3918 80
all 3919
imp 3920 80
imp 3914 3921
all 3922
+ 273 662
+ 277 664
= 3924 3925
imp 3926 80
all 3927
imp 3928 80
imp 3929 80
all 3930
imp 3931 80
= 663 937
imp 3933 80
all 3934
imp 3935 80
imp 3936 80
all 3937
imp 3938 80
imp 3932 3939
all 3940
all 3941
spec 299 17 645
spec 3942 1 3943
spec 3923 0 3944
spec 3905 5 3945
+ 123 108
+ 3947 275
= 3948 392
imp 3949 80
all 3950
imp 3951 80
imp 3952 80
all 3953
imp 3954 80
+ 5 0
= 1 1205
add0 5
law 3958
refl 3956
law 3960
subst 3957 3956 5 3959 3961
refl 8
law 3963
spec 3503 8 3514
mp 341 3965 645
subst 3502 8 8 3964 3966
subst 3955 5 3956 3962 3967
mp 3888 3946 3968
mp 3868 3879 3969
intro 3970
mp 342 645 3971
= 3880 313
imp 3973 80
all 3974
imp 3975 80
imp 3976 80
all 3977
imp 3978 80
+ 3947 278
= 3494 3980
imp 3981 80
all 3982
imp 3983 80
imp 3984 80
all 3985
imp 3986 80
imp 3955 3987
spec 3512 8 3513
spec 3988 5 3989
+ 123 0
+ 3991 278
= 3494 3992
imp 3993 80
all 3994
imp 3995 80
imp 3996 80
all 3997
imp 3998 80
imp 3904 3897
imp 3921 3914
all 4001
imp 3939 3932
all 4003
all 4004
spec 328 17 645
spec 4005 1 4006
spec 4002 0 4007
spec 4000 5 4008
imp 3754 3876
spec 331 17 645
spec 4010 1 4011
mp 250 4012 645
mp 3868 4009 4013
subst 3999 8 8 3964 4014
subst 3955 3956 5 3959 4015
mp 3979 3990 4016
intro 4017
mp 343 3972 4018
intro 4019
gen 4020
gen 4021
gen 4022
mp 349 3860 4023
intro 4024
= 302 3861
imp 4026 80
all 4027
imp 4028 80
imp 4029 80
all 4030
imp 4031 80
+ 17 1335
= 4033 262
imp 4034 80
all 4035
imp 4036 80
spec 4030 0 645
+ 0 67
= 1268 4039
spec 4035 1 645
= 4033 1
= 144 1
+ 0 144
= 1 4044
= 4044 1
+ 0 1457
spec 3 1457 645
= 4044 2
refl 4039
law 4050
subst 4049 67 1457 1464 4051
subst 4046 4047 1457 4048 4052
subst 4045 4039 1457 4053 4051
subst 4043 1457 4039 4054 1464
= 1 144
refl 67
law 4057
subst 4056 67 5 645 4058
subst 539 67 4039 4055 4059
= 4033 25
refl 1268
law 4062
subst 4061 1267 0 1341 4063
subst 4042 3956 5 3959 4064
subst 4042 5 4039 4060 4065
mp 4040 4041 4066
intro 4067
mp 4037 4038 4068
intro 4069
mp 4032 645 4070
intro 4071
gen 4072
mp 226 645 4073
intro 4074
dne 4075
intro 4076
gen 4077
gen 4078
mp 332 4025 4079
intro 4080
+ 108 274
+ 4082 632
+ 3652 634
= 4083 4084
imp 4085 80
all 4086
imp 4087 80
imp 4088 80
all 4089
imp 4090 80
+ 123 631
+ 4092 662
+ 3666 664
= 4093 4094
imp 4095 80
all 4096
imp 4097 80
imp 4098 80
all 4099
imp 4100 80
* 631 17
+ 4082 4102
= 4103 4084
imp 4104 80
all 4105
imp 4106 80
spec 4099 5 645
spec 4105 1 645
= 4103 1
+ 17 287
+ 274 4102
+ 108 4112
= 4113 1
+ 17 288
+ 108 873
= 4116 1
+ 2095 277
+ 3652 632
= 1 4119
= 4119 1
+ 277 2095
* 5 631
+ 3652 4123
= 4124 1
+ 2095 108
+ 17 4126
+ 4123 1
+ 108 4128
+ 4123 109
= 4129 4130
+ 123 8
+ 5 124
= 4132 4133
all 4134
spec 34 17 645
spec 4135 2095 4136
spec 4131 108 4137
+ 108 2095
+ 17 4139
+ 123 4123
+ 108 4141
= 4142 109
spec 3375 2095 3376
refl 4140
law 4145
subst 4143 4139 4126 4144 4146
+ 108 124
= 3653 4148
+ 3710 1
= 4150 4132
all 4151
spec 23 17 645
spec 4152 108 4153
spec 4149 2095 4154
subst 4125 4140 4127 4147 4155
subst 4125 4127 4118 4138 4156
= 4119 3653
* 1 631
= 634 4159
spec 63 274 645
spec 4160 1 4161
refl 279
law 4163
subst 4158 278 2095 4162 4164
subst 4121 4122 4118 4157 4165
subst 4120 279 4118 4166 4164
= 4116 109
= 873 1
= 873 124
refl 288
law 4171
subst 4170 278 2095 4162 4172
subst 4169 4139 4126 4144 4173
refl 4115
law 4175
subst 4168 288 4126 4174 4176
subst 4117 4127 4118 4138 4177
subst 4117 4118 279 4167 4178
= 4113 109
refl 4111
law 4181
subst 4180 287 288 645 4182
subst 4114 4115 279 4179 4183
* 5 274
+ 4185 273
= 1 4113
+ 4185 123
+ 17 4188
* 17 631
+ 4190 1
+ 108 4191
+ 4190 109
= 4192 4193
spec 4135 4185 4136
spec 4194 123 4195
= 4112 1
+ 123 4185
spec 3028 4185 3029
= 4112 1879
spec 4160 5 4161
refl 287
law 4202
subst 4200 275 4185 4201 4203
subst 4197 4198 4188 4199 4204
subst 4180 287 4188 4205 4182
subst 4114 4189 4186 4196 4206
subst 4187 4111 4186 4207 4182
+ 273 4185
+ 4082 4190
= 4210 1
+ 17 4198
+ 274 4190
+ 108 4213
= 4214 109
refl 4212
law 4216
subst 4215 4198 4188 4199 4217
+ 4082 1
+ 108 1879
= 4219 4220
spec 4152 123 4153
spec 4221 4185 4222
subst 4211 4212 4189 4218 4223
subst 4211 4189 4186 4196 4224
= 4103 4219
refl 276
law 4227
subst 4226 275 4185 4201 4228
subst 4110 4209 4186 4225 4229
subst 4110 4186 4111 4208 4230
subst 4110 4111 279 4184 4231
mp 280 4109 4232
intro 4233
mp 4107 4108 4234
intro 4235
mp 4101 645 4236
intro 4237
gen 4238
mp 291 645 4239
intro 4240
dne 4241
mp 4091 645 4242
intro 4243
gen 4244
mp 294 645 4245
intro 4246
dne 4247
intro 4248
gen 4249
gen 4250
gen 4251
gen 4252
mp 329 4081 4253
intro 4254
= 391 3495
imp 4256 80
all 4257
imp 4258 80
imp 4259 80
all 4260
imp 4261 80
= 873 718
imp 4263 80
all 4264
imp 4265 80
imp 4266 80
all 4267
imp 4268 80
spec 4267 1 645
= 304 302
spec 4257 5 645
+ 123 1393
= 1 4273
refl 302
law 4275
subst 4274 302 304 645 4276
mp 4271 4272 4277
intro 4278
mp 4259 4270 4279
intro 4280
mp 4269 645 4281
intro 4282
gen 4283
mp 307 645 4284
intro 4285
dne 4286
mp 4262 645 4287
intro 4288
gen 4289
mp 310 645 4290
intro 4291
dne 4292
intro 4293
gen 4294
gen 4295
gen 4296
mp 324 4255 4297
intro 4298
= 4112 635
imp 4300 80
all 4301
imp 4302 80
spec 886 5 645
spec 4301 1 645
= 4111 4115
+ 1 4112
+ 1 873
= 4307 4308
= 4112 873
imp 4309 4310
+ 1 2987
= 4312 13
= 2987 5
imp 4313 4314
all 4315
spec 46 287 645
spec 4316 288 4317
spec 4311 17 4318
= 1 4116
subst 4320 4115 4118 4178 4176
subst 4121 4118 4115 4321 4166
subst 4110 279 4115 4322 645
= 1 4103
subst 4324 276 4186 4230 4228
subst 4114 4186 276 4325 4207
subst 4114 276 4115 4323 4326
mp 4306 4319 4327
mp 289 4305 4328
intro 4329
mp 4303 4304 4330
intro 4331
mp 888 645 4332
intro 4333
gen 4334
mp 282 645 4335
intro 4336
dne 4337
mp 642 645 4338
intro 4339
gen 4340
mp 285 645 4341
intro 4342
dne 4343
intro 4344
gen 4345
gen 4346
gen 4347
gen 4348
mp 300 4299 4349
intro 4350
= 303 108
imp 4352 80
all 4353
imp 4354 80
+ 108 142
= 303 4356
imp 4357 80
all 4358
imp 4359 80
= 303 142
imp 4361 80
all 4362
imp 4363 80
= 278 3710
imp 4365 80
all 4366
imp 4367 80
= 278 123
imp 4369 80
all 4370
imp 4371 80
imp 4368 4372
imp 3758 4373
= 634 18
imp 4375 80
all 4376
imp 4377 80
= 634 17
imp 4379 80
all 4380
imp 4381 80
imp 4378 4382
imp 3799 4383
all 4384
spec 259 108 645
spec 4385 17 4386
spec 4374 144 4387
= 144 144
spec 4362 5 645
refl 144
law 4391
mp 4389 4390 4392
intro 4393
mp 4364 4388 4394
= 238 261
spec 4358 1 645
= 301 1
= 1 4356
refl 261
law 4400
subst 4399 261 262 645 4401
+ 0 301
= 1 4403
= 4403 1
+ 0 1461
spec 3 1461 645
= 4403 2
* 1 123
= 303 4409
spec 63 108 645
spec 4410 1 4411
refl 262
law 4413
subst 4408 238 1461 4412 4414
subst 4405 4406 1461 4407 4415
subst 4404 262 1461 4416 4414
subst 4398 1461 262 4417 4412
subst 4398 262 261 4402 4418
mp 4396 4397 4419
intro 4420
mp 4360 4395 4421
mp 4355 645 4422
intro 4423
gen 4424
mp 265 645 4425
intro 4426
dne 4427
mp 242 645 4428
intro 4429
gen 4430
mp 268 645 4431
intro 4432
dne 4433
intro 4434
gen 4435
gen 4436
mp 272 4351 4437
intro 4438
= 238 3524
imp 4440 80
all 4441
imp 4442 80
= 303 17
imp 4444 80
all 4445
imp 4446 80
= 303 18
imp 4448 80
all 4449
imp 4450 80
imp 4451 3754
imp 4447 4452
= 278 17
imp 4454 80
all 4455
imp 4456 80
= 278 18
imp 4458 80
all 4459
imp 4460 80
imp 4461 3758
imp 4457 4462
all 4463
spec 254 17 645
spec 4464 1 4465
spec 4453 5 4466
mp 250 4467 645
spec 1470 1 1471
subst 3754 8 13 4469 645
mp 4443 4468 4470
intro 4471
intro 4472
gen 4473
gen 4474
gen 4475
mp 260 4439 4476
intro 4477
= 303 333
imp 4479 80
all 4480
= 278 108
imp 4482 80
all 4483
imp 4484 80
+ 3947 1
= 4486 123
imp 4487 80
all 4488
imp 4489 80
spec 83 123 645
subst 3799 0 17 2590 4491
intro 4492
= 109 0
imp 4494 80
all 4495
imp 4496 80
spec 236 17 645
+ 0 123
= 3653 4499
imp 4500 80
all 4501
imp 4502 80
+ 0 5
= 4150 4504
imp 4505 80
all 4506
imp 4507 80
= 124 0
imp 4509 80
all 4510
imp 4511 80
imp 4508 4512
+ 3723 1
= 4514 18
imp 4515 80
all 4516
imp 4517 80
= 1879 17
imp 4519 80
all 4520
imp 4521 80
imp 4518 4522
all 4523
spec 162 17 645
spec 4524 0 4525
spec 4513 108 4526
= 4486 4499
imp 4528 80
all 4529
imp 4530 80
= 3653 3947
imp 4532 80
all 4533
imp 4534 80
+ 274 123
= 3667 4536
imp 4537 80
all 4538
imp 4539 80
+ 4536 1
= 4541 5
imp 4542 80
all 4543
imp 4544 80
imp 4545 3679
imp 4540 4546
+ 0 108
spec 3694 333 3695
spec 4547 4548 4549
= 277 333
= 3652 1
imp 4552 3679
spec 106 277 645
spec 4553 333 4554
= 1 3947
spec 3375 17 3376
refl 333
law 4558
subst 4556 333 277 4557 4559
mp 4551 4555 4560
mp 4535 4550 4561
= 124 4499
imp 4563 80
all 4564
imp 4565 80
= 4541 274
imp 4567 80
all 4568
imp 4569 80
imp 3709 4545
imp 4570 4571
+ 631 274
+ 4573 1
= 4574 17
imp 4575 80
all 4576
imp 4577 80
= 4574 5
imp 4579 80
all 4580
imp 4581 80
imp 104 4582
imp 4578 4583
all 4584
spec 121 333 645
spec 4585 108 4586
spec 4572 4548 4587
mp 4490 4588 645
= 108 4548
imp 1072 3709
spec 106 108 645
spec 4591 4548 4592
= 1 4499
spec 3 108 645
refl 4548
law 4596
subst 4594 4548 108 4595 4597
mp 4590 4593 4598
mp 4566 4589 4599
mp 4531 4562 4600
mp 4503 4527 4601
mp 4497 4498 4602
mp 453 4493 4603
intro 4604
= 1633 123
imp 4606 80
all 4607
imp 4608 80
= 4486 275
imp 4610 80
all 4611
imp 4612 80
= 4541 4102
imp 4614 80
all 4615
imp 4616 80
+ 4102 1
= 4618 5
imp 4619 80
all 4620
imp 4621 80
imp 4622 4545
imp 4617 4623
spec 4585 303 4586
spec 4624 108 4625
= 333 303
= 3947 1
imp 4628 4545
spec 106 333 645
spec 4629 303 4630
= 1 275
refl 303
law 4633
subst 4632 303 333 645 4634
mp 4627 4631 4635
mp 4613 4626 4636
= 1394 123
imp 4638 80
all 4639
imp 4640 80
= 1633 1393
imp 4642 80
all 4643
imp 4644 80
* 631 108
= 4618 4646
imp 4647 80
all 4648
imp 4649 80
+ 4646 1
= 4651 5
imp 4652 80
all 4653
imp 4654 80
imp 4655 4622
imp 4650 4656
+ 2986 1
= 4658 17
imp 4659 80
all 4660
imp 4661 80
= 4658 5
imp 4663 80
all 4664
imp 4665 80
imp 104 4666
imp 4662 4667
all 4668
spec 121 303 645
spec 4669 301 4670
spec 4657 108 4671
= 1884 631
imp 4673 80
all 4674
imp 4675 80
= 4618 632
imp 4677 80
all 4678
imp 4679 80
imp 104 4680
imp 4676 4681
= 3285 661
imp 4683 80
all 4684
imp 4685 80
+ 2994 1
= 4687 662
imp 4688 80
all 4689
imp 4690 80
imp 104 4691
imp 4686 4692
all 4693
= 3340 108
imp 4695 80
all 4696
imp 4697 80
+ 2991 1
= 4699 144
imp 4700 80
all 4701
imp 4702 80
imp 104 4703
imp 4698 4704
all 4705
all 4706
spec 153 123 645
spec 4707 123 4708
spec 4694 1 4709
spec 4682 5 4710
spec 88 123 645
mp 3720 4711 4712
mp 200 4713 3614
mp 4645 4672 4714
= 301 108
= 1393 1
imp 4717 4655
spec 106 301 645
spec 4718 108 4719
mp 4716 4720 645
mp 4641 4715 4721
mp 4609 4637 4722
mp 4490 4605 4723
mp 4485 645 4724
intro 4725
= 634 123
imp 4727 80
all 4728
imp 4729 80
spec 4728 1 645
= 3495 3947
+ 1 632
= 4733 2020
= 632 123
imp 4734 4735
+ 1 2994
= 4737 13
= 2994 5
imp 4738 4739
all 4740
spec 46 278 645
spec 4741 108 4742
spec 4736 123 4743
= 633 1
+ 1393 278
+ 4646 632
= 4747 1
* 274 25
* 631 131
= 4750 1
= 4750 634
refl 4749
law 4753
subst 4752 25 5 645 4754
subst 4751 275 3947 645 4755
= 1 4750
* 631 109
+ 4646 634
= 4758 4759
* 661 8
+ 662 664
= 4761 4762
all 4763
spec 71 274 645
spec 4764 17 4765
spec 4760 1 4766
subst 4757 4749 4746 4767 4754
subst 4748 4749 3947 4756 4768
= 633 4733
= 1 4646
refl 1393
law 4772
subst 4771 1393 123 645 4773
refl 3495
law 4775
subst 4770 123 1393 4774 4776
subst 4745 4746 3947 4769 4777
mp 4732 4744 4778
mp 4482 4731 4779
intro 4780
mp 4730 645 4781
intro 4782
gen 4783
mp 103 645 4784
intro 4785
dne 4786
mp 4485 645 4787
intro 4788
mp 196 4726 4789
intro 4790
dne 4791
mp 4485 645 4792
intro 4793
gen 4794
mp 4481 645 4795
intro 4796
dne 4797
mp 4447 645 4798
intro 4799
gen 4800
mp 241 645 4801
intro 4802
dne 4803
intro 4804
intro 4805
gen 4806
gen 4807
gen 4808
mp 255 4478 4809
intro 4810
spec 210 1 645
spec 209 0 4812
mp 235 4813 645
mp 93 4814 2482
intro 4815
gen 4816
mp 237 4811 4817
intro 4818
= 1290 17
imp 4820 80
all 4821
imp 4822 80
= 109 144
imp 4824 80
all 4825
imp 4826 80
= 124 142
imp 4828 80
all 4829
imp 4830 80
= 143 5
imp 4832 80
all 4833
imp 4834 80
imp 4835 3462
imp 4831 4836
imp 104 3709
imp 4522 4838
all 4839
spec 121 17 645
spec 4840 67 4841
spec 4837 5 4842
= 124 301
imp 4844 80
all 4845
imp 4846 80
imp 216 4847
spec 222 17 645
spec 4848 1 4849
mp 216 4850 2487
mp 4827 4843 4851
imp 4043 4835
spec 106 67 645
spec 4853 5 4854
mp 224 4855 645
mp 4823 4852 4856
intro 4857
= 144 238
subst 4859 1 0 645 4058
subst 4043 1267 0 1341 4860
subst 539 67 0 4861 4059
mp 454 645 4862
intro 4863
mp 188 4858 4864
mp 113 645 4865
intro 4866
gen 4867
mp 226 645 4868
intro 4869
dne 4870
intro 4871
intro 4872
gen 4873
gen 4874
mp 231 4819 4875
intro 4876
* 17 51
+ 4878 1
= 4879 66
imp 4880 80
all 4881
imp 4882 80
= 25 4878
imp 4884 80
all 4885
imp 4886 80
* 108 51
= 109 4888
imp 4889 80
all 4890
imp 4891 80
+ 4888 1
= 4893 5
imp 4894 80
all 4895
imp 4896 80
imp 4897 117
imp 4892 4898
* 5 51
spec 3645 4900 3646
spec 4899 56 4901
= 5 4900
spec 3616 4900 3617
= 1 4878
spec 53 5 645
refl 4900
law 4907
subst 4905 4900 5 4906 4908
mp 4903 4904 4909
mp 4887 4902 4910
= 25 17
imp 4912 80
all 4913
imp 4914 80
= 4893 144
imp 4916 80
all 4917
imp 4918 80
imp 216 4919
imp 3701 4920
= 143 301
imp 4922 80
all 4923
imp 4924 80
imp 104 4925
imp 3705 4926
all 4927
= 1394 144
imp 4929 80
all 4930
imp 4931 80
imp 104 4932
imp 1883 4933
all 4934
all 4935
spec 153 5 645
spec 4936 5 4937
spec 4928 51 4938
spec 4921 1 4939
spec 88 5 645
mp 4915 4940 4941
mp 216 4942 645
mp 4883 4911 4943
intro 4944
gen 4945
gen 4946
mp 223 4877 4947
intro 4948
spec 3471 1 3472
spec 3530 5 4950
imp 540 2066
imp 117 4952
spec 206 5 645
spec 4953 1 4954
mp 104 4955 645
mp 183 4956 645
mp 182 4951 4957
mp 200 4958 645
mp 3555 3556 4959
intro 4960
dne 4961
intro 4962
intro 4963
gen 4964
gen 4965
mp 211 4949 4966
intro 4967
mp 188 2943 645
= 497 108
imp 4970 80
all 4971
imp 4972 80
spec 4971 1 645
+ 496 5
= 4975 1
= 1 129
refl 131
law 4978
subst 4977 131 17 645 4979
subst 551 17 131 4980 2589
= 4975 124
+ 51 3082
+ 108 189
+ 123 6
= 1 4985
= 4985 1
+ 108 212
+ 51 5
+ 123 4989
= 4990 1
+ 51 109
+ 51 3710
= 4993 212
spec 3375 1 3376
refl 4992
law 4996
subst 4994 109 3082 4995 4997
+ 123 212
+ 51 124
= 4999 5000
+ 274 8
+ 5 1879
= 5002 5003
all 5004
spec 34 108 645
spec 5005 51 5006
spec 5001 1 5007
subst 4991 4992 4983 4998 5008
= 4985 124
= 6 1
+ 1 51
spec 15 1 645
spec 14 51 5013
+ 5 51
= 1 5015
= 5015 1
+ 1 0
s 5018
s 3956
= 5020 189
add0 1
law 5022
refl 5019
law 5024
subst 5021 5018 1 5023 5025
addS 1 0
law 5027
subst 5017 5019 189 5026 5028
refl 5012
law 5030
subst 5016 5012 189 5029 5031
subst 5011 5012 212 5014 5032
refl 4984
law 5034
subst 5010 189 212 5033 5035
subst 4987 4988 4983 5009 5036
subst 4986 4984 4983 5037 5035
+ 51 108
+ 5039 1
+ 51 123
+ 5041 5
= 5042 1
+ 5041 1
= 5044 5000
+ 4989 1
+ 51 8
= 5046 5047
all 5048
spec 23 51 645
spec 5049 108 5050
spec 5045 1 5051
subst 5043 4992 4983 4998 5052
= 4975 13
= 496 1
+ 108 51
spec 3375 51 3376
+ 123 51
= 1 5058
= 5058 1
s 1216
s 3991
= 5062 189
refl 5061
law 5064
subst 5063 1216 108 1218 5065
addS 108 0
law 5067
subst 5060 5061 420 5066 5068
refl 5056
law 5070
subst 5059 5056 420 5069 5071
subst 5055 5056 5039 5057 5072
refl 518
law 5074
subst 5054 420 5039 5073 5075
subst 4976 5040 4983 5053 5076
subst 4976 4983 4984 5038 5077
subst 4982 189 5 2617 5078
subst 4976 131 17 4981 5079
mp 3525 4974 5080
intro 5081
mp 4973 645 5082
intro 5083
gen 5084
mp 192 4969 5085
intro 5086
dne 5087
mp 3528 645 5088
intro 5089
= 108 109
subst 5091 0 1 2550 3843
subst 1619 25 5 645 5092
mp 37 645 5093
intro 5094
dne 5095
mp 3528 645 5096
intro 5097
mp 188 5090 5098
intro 5099
dne 5100
mp 3528 645 5101
intro 5102
gen 5103
mp 103 645 5104
intro 5105
dne 5106
intro 5107
intro 5108
gen 5109
gen 5110
mp 207 4968 5111
intro 5112
imp 182 80
= 8 164
imp 5115 80
all 5116
imp 5117 80
imp 5114 5118
all 5119
imp 202 5120
all 5121
imp 93 80
imp 5123 235
all 5124
ind 202
mp 93 645 2482
intro 5127
dne 5128
intro 5129
gen 5130
mp 5125 5126 5131
= 25 420
imp 5133 80
all 5134
imp 5135 80
= 8 496
imp 5137 80
all 5138
imp 5139 80
spec 171 1 645
spec 170 17 5141
imp 3462 80
imp 5143 1910
spec 5144 1 645
imp 3462 1862
spec 171 17 645
spec 5146 1 5147
mp 117 5148 645
subst 1834 189 5 2617 5149
mp 3528 645 5150
intro 5151
mp 3591 5145 5152
mp 3427 5142 5153
subst 5140 189 5 2617 5154
mp 5136 645 5155
intro 5156
gen 5157
mp 192 4969 5158
intro 5159
dne 5160
mp 5118 645 5161
intro 5162
= 8 420
imp 5164 80
all 5165
imp 5166 80
spec 93 6 645
subst 5167 0 1 2550 5168
mp 5118 645 5169
intro 5170
mp 188 5163 5171
intro 5172
dne 5173
intro 5174
gen 5175
intro 5176
gen 5177
mp 5122 5132 5178
mp 203 5113 5179
intro 5180
= 189 0
imp 5182 80
= 6 189
imp 5184 80
all 5185
imp 5186 80
imp 5183 5187
imp 194 5188
all 5189
imp 2529 80
= 0 189
imp 5192 80
all 5193
imp 5194 80
imp 5191 5195
ind 194
mp 2529 645 1043
intro 5198
dne 5199
intro 5200
mp 5196 5197 5201
= 189 189
spec 5185 1 645
refl 189
law 5205
mp 5203 5204 5206
intro 5207
intro 5208
intro 5209
gen 5210
mp 5190 5202 5211
mp 195 5181 5212
intro 5213
mp 182 4951 645
spec 106 1 645
spec 105 5 5216
mp 1073 5217 1187
mp 200 5215 5218
mp 3555 3556 5219
intro 5220
intro 5221
gen 5222
gen 5223
mp 186 5214 5224
intro 5225
nz 1
law 5227
+ 5 189
= 5229 3956
+ 1 6
= 5231 5018
= 6 0
imp 5232 5233
+ 1 164
= 5235 13
= 164 5
imp 5236 5237
all 5238
spec 46 189 645
spec 5239 0 5240
spec 5234 5 5241
+ 17 6
= 5243 1
+ 164 5
= 5245 1
subst 5246 5 3956 3962 645
+ 51 13
= 1 5245
+ 51 17
+ 5250 5
= 5251 1
+ 51 18
= 5253 212
refl 5047
law 5255
subst 5254 8 13 4469 5256
+ 5250 1
+ 51 25
= 5258 5259
spec 5049 5 5050
spec 5260 1 5261
subst 5252 5047 5248 5257 5262
= 5245 13
spec 1470 51 1471
+ 17 51
= 1 5266
= 5266 1
s 1205
= 5269 189
refl 5020
law 5271
subst 5270 3956 5 3959 5272
addS 5 0
law 5274
subst 5268 5020 6 5273 5275
refl 5015
law 5277
subst 5267 5015 6 5276 5278
subst 2824 5015 4989 5265 5279
refl 7
law 5281
subst 5264 6 4989 5280 5282
subst 5246 5046 5248 5263 5283
subst 5249 7 5248 5284 5282
+ 5 212
+ 17 4989
= 5287 1
+ 17 212
= 5289 5259
+ 108 8
+ 5 109
= 5291 5292
all 5293
spec 34 5 645
spec 5294 51 5295
spec 5290 1 5296
subst 5288 5047 5248 5257 5297
= 5243 25
refl 5229
law 5300
subst 5299 189 212 5033 5301
subst 5244 5286 5248 5298 5302
subst 5244 5248 7 5285 5303
subst 5244 7 3956 5247 5304
mp 5230 5242 5305
mp 5182 5228 5306
mp 80 645 5307
intro 5308
gen 5309
mp 175 645 5310
intro 5311
dne 5312
intro 5313
gen 5314
mp 178 5226 5315
intro 5316
spec 1899 1 645
+ 420 5
= 5319 189
subst 578 5 25 3818 1186
= 5319 1
+ 51 42
s 25
s 131
= 1 5325
= 5325 1
+ 42 51
+ 367 51
= 5329 1
+ 1 5250
= 5286 5047
spec 34 1 645
spec 33 51 5333
spec 5332 17 5334
+ 1 5266
+ 5 5056
= 5337 8
spec 3083 51 3084
refl 5336
law 5340
subst 5338 5266 5250 5339 5341
= 3557 5292
spec 23 1 645
spec 22 17 5344
spec 5343 51 5345
subst 5330 5336 5331 5342 5346
subst 5330 5331 5323 5335 5347
s 42
= 1 5329
+ 42 0
s 5351
+ 367 0
s 5353
= 5354 189
add0 42
law 5356
refl 5352
law 5358
subst 5355 5351 42 5357 5359
addS 42 0
law 5361
subst 5330 5352 5349 5360 5362
refl 5328
law 5364
subst 5350 5328 5349 5363 5365
= 5325 189
refl 5324
law 5368
subst 5367 25 42 3085 5369
subst 5327 5349 5328 5366 5370
subst 5327 5328 5323 5348 5371
subst 5326 5324 5323 5372 5369
+ 5039 5
= 5374 1
+ 51 131
= 5376 212
refl 5259
law 5378
subst 5377 25 42 3085 5379
= 5040 4992
spec 5049 17 5050
spec 5381 1 5382
subst 5375 5259 5323 5380 5383
= 5319 13
= 420 1
= 1 5056
= 5056 1
= 5061 189
refl 5269
law 5390
subst 5389 1205 17 1207 5391
addS 17 0
law 5393
subst 5388 5269 164 5392 5394
refl 5266
law 5396
subst 5387 5266 164 5395 5397
subst 5386 5266 5250 5339 5398
refl 165
law 5400
subst 5385 164 5250 5399 5401
subst 5322 5258 5323 5384 5402
subst 5322 5323 5324 5373 5403
subst 5320 25 5 5321 5404
mp 166 5318 5405
intro 5406
mp 1901 645 5407
intro 5408
gen 5409
mp 103 645 5410
intro 5411
dne 5412
intro 5413
gen 5414
gen 5415
mp 172 5317 5416
intro 5417
spec 126 1 645
+ 109 5
= 5420 18
= 4150 109
= 3710 108
imp 5422 5423
= 3722 8
= 3721 5
imp 5425 5426
all 5427
spec 40 109 645
spec 5428 17 5429
spec 5424 5 5430
+ 3710 17
= 5432 1
+ 1 367
+ 129 5
= 1 5435
= 5435 1
+ 273 5
= 5438 1
+ 5 3082
spec 5294 1 5295
spec 32 108 5441
+ 17 3710
= 5443 25
refl 5292
law 5445
subst 5444 109 3082 4995 5446
+ 17 124
= 3566 5448
= 155 5291
all 5450
spec 23 5 645
spec 5451 108 5452
spec 5449 1 5453
subst 5439 5292 5440 5447 5454
subst 5439 5440 5434 5442 5455
= 5435 13
refl 155
law 5458
subst 5457 131 367 3377 5459
subst 5437 3557 5434 5456 5460
subst 5436 155 5434 5461 5459
+ 3082 5
+ 3432 17
= 5464 1
+ 1 131
+ 5 129
= 5467 8
refl 5466
law 5469
subst 5468 131 367 3377 5470
+ 3432 1
= 5472 4133
spec 22 108 5344
spec 5473 5 5474
subst 5465 5466 5434 5471 5475
= 5432 42
refl 5420
law 5478
subst 5477 109 3082 4995 5479
subst 5433 5463 5434 5476 5480
subst 5433 5434 155 5462 5481
subst 5433 155 18 645 5482
mp 5421 5431 5483
mp 110 5419 5484
intro 5485
mp 128 645 5486
intro 5487
gen 5488
mp 158 645 5489
intro 5490
dne 5491
intro 5492
gen 5493
gen 5494
gen 5495
mp 163 5418 5496
intro 5497
* 274 108
+ 5499 1
= 5500 142
imp 5501 80
all 5502
imp 5503 80
* 631 123
+ 5505 1
= 5506 5499
imp 5507 80
all 5508
imp 5509 80
* 5 108
+ 5511 303
+ 5499 5512
= 5513 142
spec 5508 5512 645
* 17 123
+ 5516 61
+ 5505 5517
= 5518 1461
= 1 3735
refl 3723
law 5521
subst 5520 3723 123 645 5522
subst 845 123 3723 5523 2034
* 3735 5
+ 5516 5525
+ 5505 5526
* 3735 1
= 5527 5528
= 1 3710
refl 109
law 5531
subst 5530 109 17 645 5532
subst 551 17 109 5533 2589
= 5527 1
* 108 274
+ 5511 5536
+ 2095 5537
+ 61 5538
* 3723 109
* 3735 3710
= 1 5541
= 5541 1
* 3439 3082
+ 17 631
* 5545 3432
= 5546 1
+ 61 5511
+ 2095 5536
+ 5548 5549
* 5 17
+ 5551 5516
* 123 631
+ 4123 5553
+ 5552 5554
= 5555 1
+ 5511 5549
+ 61 5557
+ 5516 5554
+ 5551 5559
+ 5551 1
= 5560 5561
+ 5516 4128
+ 5516 1
+ 4123 5564
= 5563 5565
+ 5536 8
+ 5536 1
+ 5 5568
= 5567 5569
all 5570
spec 34 5511 645
spec 5571 2095 5572
spec 5566 5536 5573
refl 5558
law 5575
subst 5562 5557 5538 5574 5576
+ 5552 1
+ 5551 5564
= 5578 5579
* 17 108
+ 5581 5
+ 5582 1
+ 5581 8
= 5583 5584
all 5585
spec 23 61 645
spec 5586 5511 5587
spec 5580 5549 5588
subst 5556 5558 5539 5577 5589
* 5 3082
* 274 3082
+ 5591 5592
* 17 3432
* 631 3432
+ 5594 5595
= 5596 1
+ 5548 5592
+ 5552 5595
= 5599 5578
= 5595 1
+ 278 5499
+ 632 5505
= 5603 1
+ 2095 5499
+ 4123 5505
= 5606 4128
spec 4160 108 4161
refl 5605
law 5609
subst 5607 5499 5536 5608 5610
+ 1 5505
= 5603 5612
refl 5602
law 5614
subst 5613 278 2095 4162 5615
subst 5604 5605 5549 5611 5616
* 631 8
+ 632 634
= 5618 5619
spec 4764 1 4765
spec 5620 108 5621
subst 5601 5602 5549 5617 5622
refl 5598
law 5624
subst 5600 5592 5549 5623 5625
+ 1 5595
= 5596 5627
= 5594 1
+ 56 5511
+ 66 5516
+ 1 5516
= 5631 5632
= 67 1457
spec 63 5 645
spec 5634 1 5635
refl 5630
law 5637
subst 5633 56 61 5636 5638
* 108 8
+ 144 238
= 5640 5641
all 5642
spec 71 5 645
spec 5643 1 5644
spec 69 108 5645
subst 5629 5630 5548 5639 5646
refl 5593
law 5648
subst 5628 5591 5548 5647 5649
subst 5597 5598 5550 5626 5650
* 5545 1
+ 67 634
= 5652 5653
* 131 1
+ 238 56
= 5655 5656
all 5657
spec 77 5 645
spec 5658 274 5659
spec 5654 3082 5660
subst 5547 5593 5550 5651 5661
subst 5547 5550 5539 5590 5662
* 3439 109
* 5545 3710
= 5665 5652
refl 5664
law 5667
subst 5666 109 3082 4995 5668
* 1 3710
= 5541 5670
spec 3155 5 3156
refl 5540
law 5673
subst 5671 3723 3439 5672 5674
subst 5543 5664 5544 5669 5675
subst 5543 5544 5539 5663 5676
subst 5542 5540 5539 5677 5674
+ 2095 5511
+ 61 5679
+ 5536 5680
+ 4123 5516
+ 5551 5682
+ 5553 5683
= 5684 1
+ 5536 5679
+ 61 5686
+ 5553 5682
+ 5551 5688
= 5689 5561
= 5688 1
+ 5536 5511
+ 2095 5692
+ 5553 5516
+ 4123 5694
= 5695 4128
+ 5553 1
+ 1 5553
= 5697 5698
spec 15 5536 645
spec 5699 5511 5700
refl 5693
law 5702
subst 5696 5692 5537 5701 5703
+ 5553 4128
+ 4123 5697
= 5705 5706
* 274 661
+ 5708 8
+ 5708 1
+ 5 5710
= 5709 5711
all 5712
spec 34 5536 645
spec 5713 2095 5714
spec 5707 5511 5715
subst 5691 5693 5538 5704 5716
refl 5687
law 5718
subst 5690 5686 5538 5717 5719
+ 5553 5561
+ 5551 5697
= 5721 5722
spec 5713 61 5714
spec 5723 5679 5724
subst 5685 5687 5539 5720 5725
* 3723 1
+ 5511 5727
+ 5536 5728
+ 5553 5526
= 5730 5697
= 5526 1
+ 61 2095
+ 5511 5733
+ 5551 4123
+ 5516 5735
= 5736 1
+ 5511 2095
+ 61 5738
+ 5516 4123
+ 5551 5740
= 5741 5561
= 5564 5632
spec 15 5511 645
spec 5743 2095 5744
refl 5739
law 5746
subst 5742 5738 5679 5745 5747
+ 5516 5561
= 5749 5579
spec 5571 61 5572
spec 5750 2095 5751
subst 5737 5739 5680 5748 5752
= 5526 5564
= 5525 1
* 3439 1
* 5545 5
= 5757 1
+ 56 278
+ 66 632
= 5760 1
+ 61 278
+ 5551 632
= 5763 5561
refl 5762
law 5765
subst 5764 278 2095 4162 5766
= 5760 4733
refl 5759
law 5769
subst 5768 56 61 5636 5770
subst 5761 5762 5733 5767 5771
spec 5654 1 5660
subst 5758 5759 5733 5772 5773
= 5525 61
refl 5727
law 5776
subst 5775 3723 3439 5672 5777
subst 5755 5756 5733 5774 5778
refl 5728
law 5780
subst 5754 5727 5733 5779 5781
subst 5732 5734 5680 5753 5782
refl 5729
law 5784
subst 5731 5728 5680 5783 5785
+ 1 5526
= 5527 5787
+ 5499 5728
refl 5789
law 5790
subst 5788 5499 5536 5608 5791
subst 5535 5729 5681 5786 5792
subst 5535 5681 5539 5726 5793
subst 5535 5539 5540 5678 5794
subst 5529 109 17 5534 5795
subst 5519 3723 123 5524 5796
mp 5514 5515 5797
intro 5798
mp 5510 645 5799
intro 5800
gen 5801
mp 112 645 5802
intro 5803
dne 5804
mp 5504 645 5805
intro 5806
gen 5807
mp 127 645 5808
intro 5809
dne 5810
intro 5811
intro 5812
gen 5813
gen 5814
gen 5815
gen 5816
mp 154 5498 5817
intro 5818
+ 274 108
+ 5820 1
= 5821 129
imp 5822 80
all 5823
imp 5824 80
+ 631 123
+ 5826 1
= 5827 5820
imp 5828 80
all 5829
imp 5830 80
+ 5820 8
= 5832 129
spec 5829 8 645
+ 5826 18
= 5835 3082
= 5835 3736
= 5835 1
+ 5 4082
+ 1 5839
+ 3723 109
+ 3735 3710
= 1 5842
= 5842 1
+ 3439 3082
+ 5545 3432
= 5846 1
+ 1 4082
+ 5 5848
spec 32 4082 5441
+ 274 3082
+ 5 5851
+ 631 3432
+ 17 5853
= 5854 25
= 5853 1
+ 1 5820
+ 5 5826
= 5858 8
spec 3155 108 3156
refl 5857
law 5861
subst 5859 5820 4082 5860 5862
+ 661 8
+ 5 3285
= 5864 5865
all 5866
spec 34 274 645
spec 5867 1 5868
spec 3039 108 5869
subst 5856 5857 5848 5863 5870
refl 5852
law 5872
subst 5855 5851 5848 5871 5873
+ 5545 1
+ 17 1884
= 5875 5876
spec 5451 274 5452
spec 5877 3082 5878
subst 5847 5852 5849 5874 5879
subst 5847 5849 5840 5850 5880
+ 3439 109
+ 5545 3710
= 5883 5875
refl 5882
law 5885
subst 5884 109 3082 4995 5886
+ 1 3710
= 5842 5888
refl 5841
law 5890
subst 5889 3723 3439 5672 5891
subst 5844 5882 5845 5887 5892
subst 5844 5845 5840 5881 5893
subst 5843 5841 5840 5894 5891
+ 4082 13
+ 4092 3524
= 5897 1
+ 1 3439
+ 108 5899
+ 5 5545
+ 123 5901
= 5902 1
+ 108 3439
+ 1 5904
+ 123 5545
+ 5 5906
= 5907 8
+ 123 25
= 5909 5448
spec 5005 5 5006
spec 5910 274 5911
refl 5905
law 5913
subst 5908 5904 5839 5912 5914
spec 5005 1 5006
spec 4134 3439 5916
subst 5903 5905 5840 5915 5917
+ 274 13
+ 108 5919
+ 631 3524
+ 123 5921
= 5922 124
= 5921 1
+ 1 3723
+ 5 3735
= 5926 8
refl 5925
law 5928
subst 5927 3723 3439 5672 5929
spec 3039 5 5869
subst 5924 5925 5899 5930 5931
refl 5920
law 5933
subst 5923 5919 5899 5932 5934
+ 4092 1
+ 123 1884
= 5936 5937
= 4514 5002
all 5939
spec 23 108 645
spec 5940 274 5941
spec 5938 13 5942
subst 5898 5920 5900 5935 5943
subst 5898 5900 5840 5918 5944
+ 4082 8
+ 4092 18
= 5947 5936
refl 5946
law 5949
subst 5948 8 13 4469 5950
+ 1 18
= 5835 5952
refl 5832
law 5954
subst 5953 5820 4082 5860 5955
subst 5838 5946 5896 5951 5956
subst 5838 5896 5840 5945 5957
subst 5838 5840 5841 5895 5958
subst 5837 109 17 5534 5959
subst 5836 3723 123 5524 5960
mp 5833 5834 5961
intro 5962
mp 5831 645 5963
intro 5964
gen 5965
mp 112 645 5966
intro 5967
dne 5968
mp 5825 645 5969
intro 5970
gen 5971
mp 127 645 5972
intro 5973
dne 5974
intro 5975
intro 5976
gen 5977
gen 5978
gen 5979
gen 5980
mp 141 5819 5981
intro 5982
= 4132 17
spec 1881 8 645
+ 274 18
= 5986 1
= 5986 13
= 1 3721
refl 3710
law 5990
subst 5989 3710 108 645 5991
refl 108
law 5993
subst 818 108 3710 5992 5994
+ 1 3432
+ 3721 5
= 1 5997
= 5997 1
+ 3578 5
= 6000 1
+ 5 2020
spec 32 123 5441
+ 17 3723
= 6004 25
spec 3028 1 3029
refl 4133
law 6007
subst 6005 124 2020 6006 6008
+ 17 1879
= 3579 6010
spec 5451 123 5452
spec 6011 1 6012
subst 6001 4133 6002 6009 6013
subst 6001 6002 5996 6003 6014
= 5997 13
spec 3028 5 3029
refl 4150
law 6018
subst 6016 3710 3432 6017 6019
subst 5999 5472 5996 6015 6020
subst 5998 4150 5996 6021 6019
+ 123 13
+ 274 3524
= 6024 1
+ 5 3721
= 6026 8
refl 5888
law 6028
subst 6027 3710 3432 6017 6029
spec 3040 1 3041
spec 5004 5 6031
subst 6025 5888 5996 6030 6032
= 5986 1879
refl 4132
law 6035
subst 6034 8 13 4469 6036
subst 5987 6023 5996 6033 6037
subst 5987 5996 4150 6022 6038
subst 5988 3710 108 5995 6039
subst 5987 109 17 5534 6040
mp 5984 5985 6041
intro 6042
mp 1883 645 6043
intro 6044
gen 6045
mp 112 645 6046
intro 6047
dne 6048
mp 3642 645 6049
intro 6050
gen 6051
mp 112 645 6052
intro 6053
dne 6054
intro 6055
intro 6056
gen 6057
gen 6058
gen 6059
mp 122 5983 6060
intro 6061
= 3956 1
spec 102 0 645
= 1205 1
subst 6065 5 1 645 3959
mp 6063 6064 6066
intro 6067
intro 6068
gen 6069
gen 6070
mp 107 6062 6071
intro 6072
= 5012 189
spec 96 51 645
= 1 6
subst 6076 189 212 5033 5206
subst 5017 212 189 6077 5014
mp 6074 6075 6078
intro 6079
gen 6080
mp 99 6073 6081
intro 6082
spec 91 1 645
mp 3 6084 1562
intro 6085
gen 6086
mp 94 6083 6087
intro 6088
= 5018 1
spec 86 0 645
mp 6090 6091 5023
intro 6092
gen 6093
mp 89 6089 6094
intro 6095
* 1 0
= 6097 0
spec 81 0 645
mul0 1
law 6100
mp 6098 6099 6101
intro 6102
gen 6103
mp 84 6096 6104
intro 6105
* 333 5
= 6107 1
* 1 18
* 5 333
= 6110 1
+ 1457 61
+ 5511 5551
= 6113 1
+ 67 61
+ 144 5551
= 6116 1290
spec 63 1 645
spec 62 5 6118
refl 6115
law 6120
subst 6117 61 56 6119 6121
+ 1 5551
= 6113 6123
spec 62 17 6118
refl 6112
law 6126
subst 6124 1457 67 6125 6127
subst 6114 6115 74 6122 6128
* 5 109
+ 5511 56
= 6130 6131
spec 71 1 645
spec 70 17 6133
spec 6132 5 6134
subst 6111 6112 74 6129 6135
* 333 1
* 1 333
= 6137 6138
spec 63 18 645
spec 6139 1 6140
subst 6108 6109 74 6136 6141
gen 6142
gen 6143
gen 6144
mp 78 6106 6145
intro 6146
* 17 5229
* 17 189
+ 66 6149
= 6148 6150
imp 69 6151
all 6152
* 5 5018
+ 56 1275
= 6154 6155
ind 69
* 17 3956
= 6158 1
= 66 1
+ 56 0
+ 66 0
= 6162 439
= 1 1267
mul0 5
law 6165
refl 1275
law 6167
subst 6164 1275 0 6166 6168
refl 6161
law 6170
subst 6163 0 1275 6169 6171
= 1 6162
add0 56
law 6174
subst 6173 6161 56 6175 6171
subst 6160 6161 6155 6172 6176
= 6158 67
refl 6154
law 6179
subst 6178 5018 1 5023 6180
subst 6159 56 6155 6177 6181
mp 6156 6157 6182
* 108 5243
= 6184 1
* 17 9
s 18
* 108 6187
= 6188 1
+ 65 17
* 108 18
+ 6191 108
= 6192 1
+ 68 17
+ 464 144
+ 6195 108
= 6196 1
+ 67 17
+ 66 6198
+ 144 108
+ 464 6200
= 6201 465
* 108 6
= 1 6203
mulS 17 1
law 6205
refl 6149
law 6207
subst 6204 6149 6198 6206 6208
refl 6199
law 6210
subst 6202 6198 6149 6209 6211
+ 6195 1
+ 464 1290
= 6213 6214
+ 1623 1
+ 523 8
= 6216 6217
all 6218
spec 23 66 645
spec 6219 67 6220
spec 6215 17 6221
subst 6197 6199 6150 6212 6222
= 6192 3082
refl 6190
law 6225
subst 6224 65 68 645 6226
subst 6193 6194 6150 6223 6227
mulS 17 8
law 6229
subst 6189 6190 6150 6228 6230
= 6184 238
addS 5 1
law 6233
refl 6148
law 6235
subst 6232 5229 9 6234 6236
subst 6185 6186 6150 6231 6237
intro 6238
gen 6239
mp 6153 6183 6240
gen 6241
gen 6242
mp 72 6147 6243
intro 6244
* 5 189
* 189 5
= 6246 6247
imp 62 6248
all 6249
= 6097 48
ind 62
= 1275 1
= 1 614
refl 48
law 6255
subst 6254 48 0 1209 6256
subst 6253 0 48 6257 6101
mp 6251 6252 6258
* 17 6
= 6260 1
+ 56 5
+ 66 17
= 6263 1
+ 61 5
* 6 17
= 1 6266
spec 59 1 645
spec 58 5 6268
refl 6247
law 6270
subst 6267 6247 6265 6269 6271
= 6263 42
refl 6262
law 6274
subst 6273 56 61 645 6275
subst 6264 6265 6247 6272 6276
mulS 5 1
law 6278
subst 6261 6262 6247 6277 6279
intro 6280
gen 6281
mp 6250 6259 6282
gen 6283
mp 64 6245 6284
intro 6285
* 6 189
+ 6246 189
= 6287 6288
imp 58 6289
all 6290
+ 6097 0
= 2755 6292
ind 58
= 2759 1
+ 1275 0
= 1 6296
add0 6097
law 6298
refl 6292
law 6300
subst 6297 6292 6097 6299 6301
= 1 1275
refl 6097
law 6304
subst 6303 6097 0 6101 6305
subst 1034 6097 6292 6302 6306
subst 6295 0 6292 6307 2763
mp 6293 6294 6308
* 164 6
= 6310 1
+ 1918 164
= 6312 1
+ 57 6
+ 66 5
+ 6315 164
= 6316 1
+ 57 5
s 6318
+ 6315 17
s 6320
= 6321 1
+ 6262 1
s 6323
+ 6263 5
s 6325
= 6326 1
+ 6262 189
+ 6263 6
= 6329 5231
= 1 6260
refl 6246
law 6332
subst 6331 6246 6262 6279 6333
refl 6328
law 6335
subst 6330 6262 6246 6334 6336
= 1 6329
addS 6262 1
law 6339
subst 6338 6328 6324 6340 6336
subst 6327 6328 6288 6337 6341
= 6321 189
+ 6315 1
+ 439 5
= 6344 6345
+ 1553 1
+ 465 5
= 6347 6348
all 6349
spec 29 56 645
spec 6350 1 6351
spec 6346 5 6352
refl 6319
law 6354
subst 6343 6318 6323 6353 6355
subst 6322 6324 6288 6342 6356
addS 57 5
law 6358
subst 6317 6319 6288 6357 6359
= 6312 5235
subst 6361 55 57 645 2894
subst 6313 6314 6288 6360 6362
mulS 6 1
law 6364
subst 6311 2892 6288 6363 6365
intro 6366
gen 6367
mp 6291 6309 6368
gen 6369
mp 60 6286 6370
intro 6371
= 4900 1
+ 6097 1
+ 1275 5
= 6375 1
= 6375 13
refl 6374
law 6378
subst 6377 6097 0 6101 6379
subst 6376 2 1 1562 6380
mulS 1 0
law 6382
subst 6373 6374 1 6381 6383
gen 6384
mp 54 6372 6385
intro 6386
* 0 189
= 6388 0
imp 49 6389
all 6390
* 0 0
= 6392 0
ind 49
mul0 0
law 6395
mp 6393 6394 6396
* 0 6
= 6398 1
+ 48 0
+ 614 0
= 6401 1
add0 48
law 6403
subst 6402 48 0 645 6404
mulS 0 1
law 6406
subst 6399 6400 0 6405 6407
intro 6408
gen 6409
mp 6391 6397 6410
mp 50 6387 6411
intro 6412
= 109 25
imp 6414 1093
= 124 8
imp 6416 1638
all 6417
spec 40 17 645
spec 6418 5 6419
spec 6415 1 6420
= 367 1
spec 14 5 5013
subst 6422 13 8 6423 645
subst 3825 42 8 6424 3085
mp 36 6421 6425
intro 6426
gen 6427
gen 6428
gen 6429
mp 47 6413 6430
intro 6431
+ 17 189
= 6433 5229
imp 6434 37
imp 38 6435
all 6436
= 3956 5018
imp 6438 100
ind 38
subst 6065 5018 1 5023 645
subst 539 3956 1 6441 3962
intro 6442
mp 6439 6440 6443
= 5324 9
inj 25 8
law 6446
+ 108 6
= 6448 1
subst 6449 5229 9 6234 645
= 1 6448
addS 17 1
law 6452
refl 6433
law 6454
subst 6451 6433 5324 6453 6455
subst 5327 6433 9 6450 6456
mp 6445 6447 6457
mp 36 645 6458
intro 6459
intro 6460
gen 6461
mp 6437 6444 6462
gen 6463
gen 6464
mp 41 6432 6465
intro 6466
+ 108 18
= 6468 1
+ 333 5
= 6470 1
+ 3524 1
+ 17 109
= 350 6473
spec 5451 17 5452
spec 6474 1 6475
= 6470 13
refl 19
law 6478
subst 6477 18 3524 3538 6479
subst 6471 6472 31 6476 6480
= 1 6470
+ 333 1
+ 108 25
= 6483 6484
spec 4152 5 4153
spec 6485 1 6486
subst 6482 19 20 6487 6479
subst 6469 19 31 6481 6488
gen 6489
gen 6490
gen 6491
mp 35 6467 6492
intro 6493
+ 17 13
+ 131 17
= 1 6496
spec 4152 1 4153
spec 5450 5 6498
refl 26
law 6500
subst 6497 26 6495 6499 6501
= 6468 109
refl 20
law 6504
subst 6503 8 13 4469 6505
subst 6469 6495 26 6502 6506
subst 6471 20 26 6507 6487
gen 6508
gen 6509
gen 6510
mp 30 6494 6511
intro 6512
+ 18 189
+ 17 5229
= 6514 6515
imp 21 6516
all 6517
+ 8 0
+ 5 5018
= 6519 6520
ind 21
+ 18 0
= 6523 1
= 18 25
= 1 3956
refl 5018
law 6527
subst 6526 5018 1 5023 6528
subst 6525 1 5018 6529 3964
add0 8
law 6531
subst 6524 8 6520 6530 6532
mp 6521 6522 6533
+ 333 6
= 6535 1
s 19
s 6470
= 6538 1
s 20
s 6468
= 6541 1
+ 17 9
+ 108 6187
= 6544 109
= 1 5243
subst 6546 5229 9 6234 5301
refl 6543
law 6548
subst 6545 9 5229 6547 6549
= 1 6544
addS 17 8
law 6552
subst 6551 6543 6540 6553 6549
subst 6542 6543 6515 6550 6554
= 6538 189
refl 6537
law 6557
subst 6556 19 20 645 6558
subst 6539 6540 6515 6555 6559
addS 18 1
law 6561
subst 6536 6537 6515 6560 6562
intro 6563
gen 6564
mp 6518 6534 6565
gen 6566
gen 6567
mp 24 6513 6568
intro 6569
+ 189 5
= 5229 6571
imp 14 6572
all 6573
= 5018 2
ind 14
= 1 4504
refl 2
law 6578
subst 6577 2 1 1562 6579
subst 6063 1 2 6580 5023
mp 6575 6576 6581
= 6187 1
s 13
+ 6 17
= 1 6585
spec 11 1 645
spec 10 5 6587
refl 6571
law 6589
subst 6586 6571 6584 6588 6590
= 6187 189
refl 9
law 6593
subst 6592 8 13 645 6594
subst 6583 6584 6571 6591 6595
subst 5244 9 6571 6596 6234
intro 6597
gen 6598
mp 6574 6582 6599
gen 6600
mp 16 6570 6601
intro 6602
+ 6 189
s 5229
= 6604 6605
imp 10 6606
all 6607
+ 189 0
= 6609 5019
ind 10
+ 6 0
= 6612 1
subst 5184 1 5018 6529 5206
add0 189
law 6615
subst 6613 189 5019 6614 6616
mp 6610 6611 6617
+ 164 6
= 6619 1
s 7
s 5245
= 6622 1
s 9
s 6187
= 6625 189
refl 6624
law 6627
subst 6626 9 5229 6547 6628
= 6622 189
refl 6621
law 6631
subst 6630 7 9 645 6632
subst 6623 6624 6605 6629 6633
addS 6 1
law 6635
subst 6620 6621 6605 6634 6636
intro 6637
gen 6638
mp 6608 6618 6639
gen 6640
mp 12 6603 6641
intro 6642
+ 0 189
= 6644 189
imp 3 6645
all 6646
+ 0 0
= 6648 0
ind 3
add0 0
law 6651
mp 6649 6650 6652
+ 0 6
= 6654 1
s 2
s 4504
= 6657 189
refl 6656
law 6659
subst 6658 2 1 645 6660
addS 0 1
law 6662
subst 6655 6656 189 6661 6663
intro 6664
gen 6665
mp 6647 6653 6666
mp 4 6643 6667"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 8
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 6
theorem result4 : part4.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part4.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 8 result3
    (link Peanis.Theory.pa target part3.rest 6 result4 bodyOk)))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((n0 = 0) → (n3 = n1)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((n0 * n5) + n3) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n4 = n2)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((n0 * n5) + n4) = n2) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n5 : Nat, (((∀ n6 : Nat, (((n1 + (n0 * n5)) = (n2 + (n0 * n6))) → False)) → False) → False)) → False) → (n3 = n4)) → (((n3 = n4) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n1 + (n0 * n5)) = (n2 + (n0 * n6))) → False)) → False) → False)) → False)) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((n0 = 0) → (n3 = n1)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ n3) + n5) = n0)) ∧ (∃ n5 : Nat, (((n0 * n5) + n3) = n1))))) → ((((n0 = 0) → (n4 = n2)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n0)) ∧ (∃ n5 : Nat, (((n0 * n5) + n4) = n2))))) → (((∃ n5 : Nat, (∃ n6 : Nat, ((n1 + (n0 * n5)) = (n2 + (n0 * n6))))) → (n3 = n4)) ∧ ((n3 = n4) → (∃ n5 : Nat, (∃ n6 : Nat, ((n1 + (n0 * n5)) = (n2 + (n0 * n6)))))))))))))) :=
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
