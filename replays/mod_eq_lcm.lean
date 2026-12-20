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
v n6
v n1
* 1 2
+ 0 3
v n3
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
v n5
* 17 2
+ 0 18
* 17 6
+ 5 20
= 19 21
imp 22 10
all 23
imp 24 10
imp 25 10
all 26
imp 27 10
= 20 2
imp 29 10
all 30
imp 31 10
* 0 6
= 33 2
imp 34 10
all 35
imp 36 10
= 7 2
imp 38 10
all 39
imp 40 10
v n2
* 42 6
= 43 2
imp 44 10
all 45
imp 46 10
imp 32 47
imp 41 48
all 49
imp 50 10
imp 37 51
imp 52 10
imp 53 10
imp 32 54
imp 55 10
* 42 2
+ 0 57
+ 5 43
= 58 59
imp 60 10
all 61
imp 62 10
imp 63 10
all 64
imp 65 10
imp 56 66
imp 28 67
imp 16 68
all 69
all 70
all 71
all 72
all 73"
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
* 114 5
+ 99 188
* 114 1
+ 17 190
= 189 191
imp 192 76
all 193
imp 194 76
imp 195 76
all 196
imp 197 76
+ 17 188
+ 99 190
= 199 200
imp 201 76
all 202
imp 203 76
imp 204 76
all 205
imp 206 76
imp 198 207
all 208
all 209
all 210
= 8 0
imp 212 76
all 213
imp 214 76
imp 215 158
all 216
* 99 1
= 218 17
imp 219 76
all 220
imp 221 76
= 218 18
imp 223 76
all 224
imp 225 76
= 218 5
imp 227 76
all 228
imp 229 76
imp 226 230
imp 222 231
all 232
all 233
all 234
imp 226 222
imp 230 236
all 237
all 238
all 239
+ 17 122
+ 0 218
= 241 242
imp 243 76
all 244
imp 245 76
imp 246 76
all 247
imp 248 76
= 63 5
imp 250 76
all 251
imp 252 76
imp 249 253
all 254
all 255
+ 17 114
v n5
* 258 5
+ 257 259
+ 17 99
* 258 1
+ 261 262
= 260 263
imp 264 76
all 265
imp 266 76
imp 267 76
all 268
imp 269 76
+ 114 259
+ 99 262
= 271 272
imp 273 76
all 274
imp 275 76
imp 276 76
all 277
imp 278 76
imp 270 279
all 280
all 281
all 282
all 283
imp 279 270
all 285
all 286
all 287
all 288
imp 253 249
all 290
all 291
+ 99 17
+ 293 190
= 189 294
imp 295 76
all 296
imp 297 76
imp 298 76
all 299
imp 300 76
imp 301 230
imp 230 301
imp 303 76
imp 302 304
imp 305 76
all 306
all 307
all 308
= 190 5
imp 310 76
all 311
imp 312 76
imp 279 313
imp 313 279
imp 315 76
imp 314 316
imp 317 76
imp 92 318
all 319
all 320
all 321
all 322
imp 104 76
+ 114 62
+ 99 63
= 325 326
imp 327 76
all 328
imp 329 76
imp 330 76
all 331
imp 332 76
hyp
+ 99 62
+ 114 63
= 335 336
imp 337 76
all 338
imp 339 76
imp 340 76
all 341
imp 342 76
+ 114 122
+ 17 218
= 344 345
imp 346 76
all 347
imp 348 76
imp 349 76
all 350
imp 351 76
+ 114 218
= 241 353
imp 354 76
all 355
imp 356 76
imp 357 76
all 358
imp 359 76
imp 352 360
spec 210 1 334
spec 209 5 362
spec 361 17 363
= 25 99
imp 365 76
all 366
= 115 5
imp 368 76
all 369
imp 370 76
imp 371 76
= 8 114
imp 373 76
all 374
imp 375 76
imp 372 376
spec 173 17 334
spec 377 5 378
mp 324 379 334
+ 258 218
= 344 381
imp 382 76
all 383
imp 384 76
imp 385 76
all 386
imp 387 76
imp 388 253
imp 253 388
imp 390 76
imp 389 391
= 100 114
+ 258 188
v n6
+ 395 190
= 394 396
imp 397 76
all 398
imp 399 76
imp 400 76
all 401
imp 402 76
imp 403 230
imp 230 403
imp 405 76
imp 404 406
imp 407 76
imp 393 408
+ 395 259
= 410 272
imp 411 76
all 412
imp 413 76
imp 414 76
all 415
imp 416 76
imp 417 313
imp 313 417
imp 419 76
imp 418 420
imp 421 76
imp 368 422
all 423
* 395 5
+ 114 425
* 395 1
+ 99 427
= 426 428
imp 429 76
all 430
imp 431 76
imp 432 76
all 433
imp 434 76
= 262 5
imp 436 76
all 437
imp 438 76
imp 435 439
imp 439 435
imp 441 76
imp 440 442
imp 443 76
imp 92 444
all 445
all 446
spec 322 5 334
spec 447 17 448
spec 424 99 449
spec 409 1 450
mp 365 451 334
mp 390 334 334
intro 453
intro 454
mp 392 452 455
intro 456
dne 457
= 427 5
imp 459 76
all 460
imp 461 76
v n7
* 463 1
= 464 5
imp 465 76
all 466
imp 467 76
imp 462 230
imp 468 469
= 262 17
imp 471 76
all 472
imp 473 76
all 470
imp 475 76
imp 474 476
= 427 17
imp 478 76
all 479
imp 480 76
imp 477 76
imp 482 76
imp 481 483
mp 482 334 334
intro 485
intro 486
mp 484 334 487
intro 488
dne 489
mp 475 334 334
intro 491
intro 492
mp 477 490 493
intro 494
dne 495
spec 470 1 496
* 463 5
+ 114 498
+ 258 464
= 499 500
imp 501 76
all 502
imp 503 76
imp 504 76
all 505
imp 506 76
imp 507 462
imp 462 507
imp 509 76
imp 508 510
v n8
* 512 5
+ 258 513
* 512 1
+ 395 515
= 514 516
imp 517 76
all 518
imp 519 76
imp 520 76
all 521
imp 522 76
imp 523 468
imp 468 523
imp 525 76
imp 524 526
imp 527 76
imp 393 528
v n9
* 530 5
+ 395 531
* 530 1
+ 99 533
= 532 534
imp 535 76
all 536
imp 537 76
imp 538 76
all 539
imp 540 76
= 515 5
imp 542 76
all 543
imp 544 76
imp 541 545
imp 545 541
imp 547 76
imp 546 548
imp 549 76
imp 368 550
all 551
v n10
* 553 5
+ 114 554
* 553 1
+ 99 556
= 555 557
imp 558 76
all 559
imp 560 76
imp 561 76
all 562
imp 563 76
= 533 5
imp 565 76
all 566
imp 567 76
imp 564 568
imp 568 564
imp 570 76
imp 569 571
imp 572 76
imp 92 573
all 574
all 575
spec 322 258 334
spec 576 17 577
spec 552 99 578
spec 529 1 579
mp 365 580 334
mp 508 334 334
intro 582
intro 583
mp 511 581 584
intro 585
dne 586
+ 258 498
+ 114 464
= 588 589
imp 590 76
all 591
imp 592 76
imp 593 76
all 594
imp 595 76
+ 395 513
+ 17 515
= 597 598
imp 599 76
all 600
imp 601 76
imp 602 76
all 603
imp 604 76
+ 17 513
= 606 516
imp 607 76
all 608
imp 609 76
imp 610 76
all 611
imp 612 76
imp 605 613
+ 99 531
+ 17 533
= 615 616
imp 617 76
all 618
imp 619 76
imp 620 76
all 621
imp 622 76
+ 17 531
= 624 534
imp 625 76
all 626
imp 627 76
imp 628 76
all 629
imp 630 76
imp 623 631
all 632
spec 210 258 334
spec 633 99 634
spec 614 17 635
mp 596 636 334
mp 507 587 637
mp 462 497 638
+ 258 427
= 426 640
imp 641 76
all 642
imp 643 76
imp 644 76
all 645
imp 646 76
imp 647 439
imp 439 647
imp 649 76
imp 648 650
+ 395 464
= 588 652
imp 653 76
all 654
imp 655 76
imp 656 76
all 657
imp 658 76
imp 659 462
imp 462 659
imp 661 76
imp 660 662
imp 663 76
imp 393 664
+ 99 515
= 597 666
imp 667 76
all 668
imp 669 76
imp 670 76
all 671
imp 672 76
imp 673 468
imp 468 673
imp 675 76
imp 674 676
imp 677 76
imp 368 678
all 679
+ 114 531
= 681 534
imp 682 76
all 683
imp 684 76
imp 685 76
all 686
imp 687 76
imp 688 545
imp 545 688
imp 690 76
imp 689 691
imp 692 76
imp 92 693
all 694
all 695
spec 322 114 334
spec 696 17 697
spec 680 99 698
spec 665 1 699
mp 365 700 334
mp 648 334 334
intro 702
intro 703
mp 651 701 704
intro 705
dne 706
+ 258 425
+ 114 427
= 708 709
imp 710 76
all 711
imp 712 76
imp 713 76
all 714
imp 715 76
+ 395 498
+ 17 464
= 717 718
imp 719 76
all 720
imp 721 76
imp 722 76
all 723
imp 724 76
+ 17 498
= 726 652
imp 727 76
all 728
imp 729 76
imp 730 76
all 731
imp 732 76
imp 725 733
+ 99 513
= 735 598
imp 736 76
all 737
imp 738 76
imp 739 76
all 740
imp 741 76
= 606 666
imp 743 76
all 744
imp 745 76
imp 746 76
all 747
imp 748 76
imp 742 749
all 750
spec 210 114 334
spec 751 99 752
spec 734 17 753
mp 716 754 334
mp 647 707 755
mp 439 639 756
mp 253 458 757
mp 388 334 758
intro 759
gen 760
mp 367 380 761
intro 762
dne 763
mp 343 364 764
mp 333 334 765
intro 766
+ 258 122
= 768 353
imp 769 76
all 770
imp 771 76
imp 772 76
all 773
imp 774 76
imp 775 253
imp 253 775
imp 777 76
imp 776 778
+ 395 188
+ 258 190
= 780 781
imp 782 76
all 783
imp 784 76
imp 785 76
all 786
imp 787 76
imp 788 230
imp 230 788
imp 790 76
imp 789 791
imp 792 76
imp 116 793
+ 258 1
= 795 5
+ 463 259
= 797 272
imp 798 76
all 799
imp 800 76
imp 801 76
all 802
imp 803 76
imp 804 313
imp 313 804
imp 806 76
imp 805 807
imp 808 76
imp 796 809
all 810
spec 447 99 448
spec 811 17 812
spec 794 1 813
mp 101 814 334
mp 777 334 334
intro 816
intro 817
mp 779 815 818
intro 819
dne 820
imp 596 462
imp 462 596
imp 823 76
imp 822 824
+ 258 515
= 597 826
imp 827 76
all 828
imp 829 76
imp 830 76
all 831
imp 832 76
imp 833 468
imp 468 833
imp 835 76
imp 834 836
imp 837 76
imp 116 838
+ 463 531
= 840 534
imp 841 76
all 842
imp 843 76
imp 844 76
all 845
imp 846 76
imp 847 545
imp 545 847
imp 849 76
imp 848 850
imp 851 76
imp 796 852
all 853
spec 576 99 577
spec 854 17 855
spec 839 1 856
mp 101 857 334
mp 822 334 334
intro 859
intro 860
mp 825 858 861
intro 862
dne 863
mp 596 864 334
mp 462 497 865
imp 716 439
imp 439 716
imp 868 76
imp 867 869
= 717 500
imp 871 76
all 872
imp 873 76
imp 874 76
all 875
imp 876 76
imp 877 462
imp 462 877
imp 879 76
imp 878 880
imp 881 76
imp 116 882
+ 463 513
= 884 666
imp 885 76
all 886
imp 887 76
imp 888 76
all 889
imp 890 76
imp 891 468
imp 468 891
imp 893 76
imp 892 894
imp 895 76
imp 796 896
all 897
spec 696 99 697
spec 898 17 899
spec 883 1 900
mp 101 901 334
mp 867 334 334
intro 903
intro 904
mp 870 902 905
intro 906
dne 907
mp 716 908 334
mp 439 866 909
mp 253 821 910
mp 775 334 911
intro 912
gen 913
mp 103 334 914
intro 915
dne 916
mp 333 334 917
intro 918
mp 324 767 919
intro 920
dne 921
intro 922
intro 923
intro 924
gen 925
gen 926
gen 927
gen 928
gen 929
intro 930
+ 114 17
+ 932 262
= 271 933
imp 934 76
all 935
imp 936 76
imp 937 76
all 938
imp 939 76
imp 940 313
imp 313 940
imp 942 76
imp 941 943
+ 258 17
+ 945 427
= 708 946
imp 947 76
all 948
imp 949 76
imp 950 76
all 951
imp 952 76
imp 953 439
imp 439 953
imp 955 76
imp 954 956
imp 957 76
+ 99 498
+ 293 464
= 959 960
imp 961 76
all 962
imp 963 76
imp 964 76
all 965
imp 966 76
imp 967 462
imp 462 967
imp 969 76
imp 968 970
imp 971 76
all 972
spec 308 99 334
spec 973 17 974
spec 958 1 975
mp 941 334 334
intro 977
intro 978
mp 944 976 979
intro 980
dne 981
+ 17 427
= 708 983
imp 984 76
all 985
imp 986 76
imp 987 76
all 988
imp 989 76
= 1 133
refl 25
law 992
subst 991 25 5 334 993
subst 990 5 25 994 334
mp 940 982 995
intro 996
mp 314 334 997
mp 942 334 334
intro 999
intro 1000
mp 944 976 1001
intro 1002
dne 1003
mp 313 1004 334
subst 990 25 5 334 1005
intro 1006
mp 315 998 1007
intro 1008
intro 1009
gen 1010
gen 1011
gen 1012
gen 1013
mp 323 931 1014
intro 1015
+ 0 190
= 199 1017
imp 1018 76
all 1019
imp 1020 76
imp 1021 76
all 1022
imp 1023 76
+ 17 259
+ 0 262
= 1025 1026
imp 1027 76
all 1028
imp 1029 76
imp 1030 76
all 1031
imp 1032 76
imp 1033 313
spec 255 17 334
spec 1034 1 1035
+ 293 188
+ 99 0
+ 1038 190
= 1037 1039
imp 1040 76
all 1041
imp 1042 76
imp 1043 76
all 1044
imp 1045 76
+ 261 259
+ 17 0
+ 1048 262
= 1047 1049
imp 1050 76
all 1051
imp 1052 76
imp 1053 76
all 1054
imp 1055 76
+ 99 259
= 1057 1026
imp 1058 76
all 1059
imp 1060 76
imp 1061 76
all 1062
imp 1063 76
imp 1056 1064
+ 257 425
+ 261 427
= 1066 1067
imp 1068 76
all 1069
imp 1070 76
imp 1071 76
all 1072
imp 1073 76
imp 1074 435
all 1075
+ 257 498
+ 261 464
= 1077 1078
imp 1079 76
all 1080
imp 1081 76
imp 1082 76
all 1083
imp 1084 76
+ 99 464
= 499 1086
imp 1087 76
all 1088
imp 1089 76
imp 1090 76
all 1091
imp 1092 76
imp 1085 1093
all 1094
all 1095
spec 283 17 334
spec 1096 1 1097
spec 1076 0 1098
spec 1065 5 1099
+ 114 99
+ 1101 259
+ 17 262
= 1102 1103
imp 1104 76
all 1105
imp 1106 76
imp 1107 76
all 1108
imp 1109 76
+ 5 0
= 1 1048
add0 5
law 1113
refl 1111
law 1115
subst 1112 1111 5 1114 1116
+ 114 262
= 1025 1118
imp 1119 76
all 1120
imp 1121 76
imp 1122 76
all 1123
imp 1124 76
refl 8
law 1126
= 271 1103
imp 1128 76
all 1129
imp 1130 76
imp 1131 76
all 1132
imp 1133 76
imp 1134 1125
+ 99 425
= 1136 983
imp 1137 76
all 1138
imp 1139 76
imp 1140 76
all 1141
imp 1142 76
+ 17 425
= 1144 428
imp 1145 76
all 1146
imp 1147 76
imp 1148 76
all 1149
imp 1150 76
imp 1143 1151
all 1152
spec 210 17 334
spec 1153 5 1154
spec 1135 8 1155
mp 301 1156 334
subst 1125 8 8 1127 1157
subst 1110 5 1111 1117 1158
mp 1046 1100 1159
mp 1024 1036 1160
intro 1161
mp 302 334 1162
= 1037 200
imp 1164 76
all 1165
imp 1166 76
imp 1167 76
all 1168
imp 1169 76
+ 1101 262
= 1025 1171
imp 1172 76
all 1173
imp 1174 76
imp 1175 76
all 1176
imp 1177 76
imp 1110 1178
spec 1153 8 1154
spec 1179 5 1180
+ 114 0
+ 1182 262
= 1025 1183
imp 1184 76
all 1185
imp 1186 76
imp 1187 76
all 1188
imp 1189 76
imp 1064 1056
imp 435 1074
all 1192
imp 1093 1085
all 1194
all 1195
spec 288 17 334
spec 1196 1 1197
spec 1193 0 1198
spec 1191 5 1199
imp 313 1033
spec 291 17 334
spec 1201 1 1202
mp 230 1203 334
mp 1024 1200 1204
subst 1190 8 8 1127 1205
subst 1110 1111 5 1114 1206
mp 1170 1181 1207
intro 1208
mp 303 1163 1209
intro 1210
gen 1211
gen 1212
gen 1213
mp 309 1016 1214
intro 1215
= 189 1017
imp 1217 76
all 1218
imp 1219 76
imp 1220 76
all 1221
imp 1222 76
* 99 0
+ 17 1224
= 1225 242
imp 1226 76
all 1227
imp 1228 76
spec 1221 0 334
* 17 0
+ 5 1231
+ 0 63
= 1232 1233
spec 1227 1 334
= 1225 1
= 17 1
= 122 1
* 1 17
+ 0 122
= 1 1240
= 1240 1
+ 0 1239
spec 3 1239 334
= 1240 2
* 1 99
= 218 1246
spec 59 17 334
spec 1247 1 1248
refl 1233
law 1250
subst 1245 63 1239 1249 1251
subst 1242 1243 1239 1244 1252
subst 1241 1233 1239 1253 1251
subst 1238 1239 1233 1254 1249
= 1 122
refl 63
law 1257
subst 1256 63 5 334 1258
subst 1237 63 1233 1255 1259
= 1225 25
mul0 17
law 1262
refl 1232
law 1264
subst 1261 1231 0 1263 1265
subst 1236 1111 5 1114 1266
subst 1236 5 1233 1260 1267
mp 1234 1235 1268
intro 1269
mp 1229 1230 1270
intro 1271
mp 1223 334 1272
intro 1273
gen 1274
mp 252 334 1275
intro 1276
dne 1277
intro 1278
gen 1279
gen 1280
mp 292 1216 1281
intro 1282
+ 99 258
+ 1284 425
+ 99 114
+ 1286 427
= 1285 1287
imp 1288 76
all 1289
imp 1290 76
imp 1291 76
all 1292
imp 1293 76
+ 114 395
+ 1295 498
+ 114 258
+ 1297 464
= 1296 1298
imp 1299 76
all 1300
imp 1301 76
imp 1302 76
all 1303
imp 1304 76
* 395 17
+ 1284 1306
= 1307 1287
imp 1308 76
all 1309
imp 1310 76
spec 1303 5 334
spec 1309 1 334
= 1307 1
+ 17 271
+ 258 1306
+ 99 1316
= 1317 1
+ 17 272
+ 99 426
= 1320 1
* 1 258
+ 1322 261
+ 1286 425
= 1 1324
= 1324 1
+ 261 1322
* 5 395
+ 1286 1328
= 1329 1
+ 1322 99
+ 17 1331
+ 1328 1
+ 99 1333
+ 1328 100
= 1334 1335
+ 114 8
+ 5 115
= 1337 1338
all 1339
spec 34 17 334
spec 1340 1322 1341
spec 1336 99 1342
+ 99 1322
+ 17 1344
+ 114 1328
+ 99 1346
= 1347 100
+ 1 114
= 115 1349
spec 15 99 334
spec 1350 1322 1351
refl 1345
law 1353
subst 1348 1344 1331 1352 1354
+ 1286 1
+ 99 115
= 1356 1357
+ 114 5
+ 1359 1
= 1360 1337
all 1361
spec 23 17 334
spec 1362 99 1363
spec 1358 1322 1364
subst 1330 1345 1332 1355 1365
subst 1330 1332 1323 1343 1366
= 1324 1356
* 1 395
= 427 1369
spec 59 258 334
spec 1370 1 1371
refl 263
law 1373
subst 1368 262 1322 1372 1374
subst 1326 1327 1323 1367 1375
subst 1325 263 1323 1376 1374
= 1320 100
= 426 1
= 426 115
refl 272
law 1381
subst 1380 262 1322 1372 1382
subst 1379 1344 1331 1352 1383
refl 1319
law 1385
subst 1378 272 1331 1384 1386
subst 1321 1332 1323 1343 1387
subst 1321 1323 263 1377 1388
= 1317 100
refl 1315
law 1391
subst 1390 271 272 334 1392
subst 1318 1319 263 1389 1393
* 5 258
+ 1395 257
= 1 1317
+ 1395 114
+ 17 1398
* 17 395
+ 1400 1
+ 99 1401
+ 1400 100
= 1402 1403
spec 1340 1395 1341
spec 1404 114 1405
= 1316 1
+ 114 1395
+ 1 258
= 795 1409
spec 15 114 334
spec 1410 1395 1411
= 1316 795
spec 1370 5 1371
refl 271
law 1415
subst 1413 259 1395 1414 1416
subst 1407 1408 1398 1412 1417
subst 1390 271 1398 1418 1392
subst 1318 1399 1396 1406 1419
subst 1397 1315 1396 1420 1392
+ 257 1395
+ 1284 1400
= 1423 1
+ 17 1408
+ 258 1400
+ 99 1426
= 1427 100
refl 1425
law 1429
subst 1428 1408 1398 1412 1430
+ 1284 1
+ 99 795
= 1432 1433
spec 1362 114 1363
spec 1434 1395 1435
subst 1424 1425 1399 1431 1436
subst 1424 1399 1396 1406 1437
= 1307 1432
refl 260
law 1440
subst 1439 259 1395 1414 1441
subst 1314 1422 1396 1438 1442
subst 1314 1396 1315 1421 1443
subst 1314 1315 263 1394 1444
mp 264 1313 1445
intro 1446
mp 1311 1312 1447
intro 1448
mp 1305 334 1449
intro 1450
gen 1451
mp 275 334 1452
intro 1453
dne 1454
mp 1294 334 1455
intro 1456
gen 1457
mp 278 334 1458
intro 1459
dne 1460
intro 1461
gen 1462
gen 1463
gen 1464
gen 1465
mp 289 1283 1466
intro 1467
= 1316 709
imp 1469 76
all 1470
imp 1471 76
spec 875 5 334
spec 1470 1 334
= 1315 1319
+ 1 1316
+ 1 426
= 1476 1477
= 1316 426
imp 1478 1479
* 463 99
+ 395 1481
+ 1 1482
= 1483 13
= 1482 5
imp 1484 1485
all 1486
spec 46 271 334
spec 1487 272 1488
spec 1480 17 1489
= 1 1320
subst 1491 1319 1323 1388 1386
subst 1326 1323 1319 1492 1376
subst 1314 263 1319 1493 334
= 1 1307
subst 1495 260 1396 1443 1441
subst 1318 1396 260 1496 1420
subst 1318 260 1319 1494 1497
mp 1475 1490 1498
mp 273 1474 1499
intro 1500
mp 1472 1473 1501
intro 1502
mp 877 334 1503
intro 1504
gen 1505
mp 266 334 1506
intro 1507
dne 1508
mp 716 334 1509
intro 1510
gen 1511
mp 269 334 1512
intro 1513
dne 1514
intro 1515
gen 1516
gen 1517
gen 1518
gen 1519
mp 284 1468 1520
intro 1521
= 190 99
imp 1523 76
all 1524
imp 1525 76
+ 99 120
= 190 1527
imp 1528 76
all 1529
imp 1530 76
= 190 120
imp 1532 76
all 1533
imp 1534 76
= 262 1359
imp 1536 76
all 1537
imp 1538 76
= 262 114
imp 1540 76
all 1541
imp 1542 76
imp 1539 1543
imp 439 1544
= 427 18
imp 1546 76
all 1547
imp 1548 76
imp 1549 481
imp 462 1550
all 1551
spec 239 99 334
spec 1552 17 1553
spec 1545 122 1554
= 122 122
spec 1533 5 334
refl 122
law 1558
mp 1556 1557 1559
intro 1560
mp 1535 1555 1561
= 218 241
spec 1529 1 334
= 188 1
= 1 1527
refl 241
law 1567
subst 1566 241 242 334 1568
+ 0 188
= 1 1570
= 1570 1
+ 0 1246
spec 3 1246 334
= 1570 2
* 1 114
= 190 1576
spec 59 99 334
spec 1577 1 1578
refl 242
law 1580
subst 1575 218 1246 1579 1581
subst 1572 1573 1246 1574 1582
subst 1571 242 1246 1583 1581
subst 1565 1246 242 1584 1579
subst 1565 242 241 1569 1585
mp 1563 1564 1586
intro 1587
mp 1531 1562 1588
mp 1526 334 1589
intro 1590
gen 1591
mp 245 334 1592
intro 1593
dne 1594
mp 222 334 1595
intro 1596
gen 1597
mp 248 334 1598
intro 1599
dne 1600
intro 1601
gen 1602
gen 1603
mp 256 1522 1604
intro 1605
+ 5 17
= 218 1607
imp 1608 76
all 1609
imp 1610 76
= 190 17
imp 1612 76
all 1613
imp 1614 76
= 190 18
imp 1616 76
all 1617
imp 1618 76
imp 1619 313
imp 1615 1620
= 262 18
imp 1622 76
all 1623
imp 1624 76
imp 1625 439
imp 474 1626
all 1627
spec 234 17 334
spec 1628 1 1629
spec 1621 5 1630
mp 230 1631 334
= 25 42
spec 15 5 334
spec 1633 1 1634
subst 313 8 13 1635 334
mp 1611 1632 1636
intro 1637
intro 1638
gen 1639
gen 1640
gen 1641
mp 240 1606 1642
intro 1643
= 190 293
imp 1645 76
all 1646
= 262 99
imp 1648 76
all 1649
imp 1650 76
+ 1101 1
= 1652 114
imp 1653 76
all 1654
imp 1655 76
= 17 0
= 1 99
refl 17
law 1659
subst 1658 17 0 334 1660
spec 79 114 334
subst 462 0 17 1661 1662
intro 1663
= 100 0
imp 1665 76
all 1666
imp 1667 76
spec 216 17 334
+ 0 114
= 1356 1670
imp 1671 76
all 1672
imp 1673 76
+ 0 5
= 1360 1675
imp 1676 76
all 1677
imp 1678 76
= 115 0
imp 1680 76
all 1681
imp 1682 76
imp 1679 1683
+ 258 5
+ 1685 1
= 1686 18
imp 1687 76
all 1688
imp 1689 76
= 795 17
imp 1691 76
all 1692
imp 1693 76
imp 1690 1694
all 1695
spec 141 17 334
spec 1696 0 1697
spec 1684 99 1698
= 1652 1670
imp 1700 76
all 1701
imp 1702 76
= 1356 1101
imp 1704 76
all 1705
imp 1706 76
+ 1297 1
+ 258 114
= 1708 1709
imp 1710 76
all 1711
imp 1712 76
+ 1709 1
= 1714 5
imp 1715 76
all 1716
imp 1717 76
= 1708 5
imp 1719 76
all 1720
imp 1721 76
imp 1718 1722
imp 1713 1723
+ 0 99
+ 258 395
+ 1726 1
= 1727 17
imp 1728 76
all 1729
imp 1730 76
= 1727 5
imp 1732 76
all 1733
imp 1734 76
imp 95 1735
imp 1731 1736
all 1737
spec 112 261 334
spec 1738 293 1739
spec 1724 1725 1740
= 261 293
= 1286 1
imp 1743 1722
spec 97 261 334
spec 1744 293 1745
= 1 1101
spec 1350 17 1351
refl 293
law 1749
subst 1747 293 261 1748 1750
mp 1742 1746 1751
mp 1707 1741 1752
= 115 1670
imp 1754 76
all 1755
imp 1756 76
= 1714 258
imp 1758 76
all 1759
imp 1760 76
imp 796 76
all 1762
imp 1763 76
imp 1764 1718
imp 1761 1765
+ 395 258
+ 1767 1
= 1768 17
imp 1769 76
all 1770
imp 1771 76
= 1768 5
imp 1773 76
all 1774
imp 1775 76
imp 95 1776
imp 1772 1777
all 1778
spec 112 293 334
spec 1779 99 1780
spec 1766 1725 1781
mp 1656 1782 334
= 99 1725
= 114 1
imp 1785 1764
spec 97 99 334
spec 1786 1725 1787
= 1 1670
spec 3 99 334
refl 1725
law 1791
subst 1789 1725 99 1790 1792
mp 1784 1788 1793
mp 1757 1783 1794
mp 1703 1753 1795
mp 1674 1699 1796
mp 1668 1669 1797
mp 1657 1664 1798
intro 1799
+ 259 1
= 1801 114
imp 1802 76
all 1803
imp 1804 76
= 1652 259
imp 1806 76
all 1807
imp 1808 76
= 1714 1306
imp 1810 76
all 1811
imp 1812 76
+ 1306 1
= 1814 5
imp 1815 76
all 1816
imp 1817 76
imp 1818 1718
imp 1813 1819
spec 1779 190 1780
spec 1820 99 1821
= 293 190
= 1101 1
imp 1824 1718
spec 97 293 334
spec 1825 190 1826
= 1 259
refl 190
law 1829
subst 1828 190 293 334 1830
mp 1823 1827 1831
mp 1809 1822 1832
* 258 17
+ 1834 1
= 1835 114
imp 1836 76
all 1837
imp 1838 76
= 1801 1834
imp 1840 76
all 1841
imp 1842 76
* 395 99
= 1814 1844
imp 1845 76
all 1846
imp 1847 76
+ 1844 1
= 1849 5
imp 1850 76
all 1851
imp 1852 76
imp 1853 1818
imp 1848 1854
+ 1481 1
= 1856 17
imp 1857 76
all 1858
imp 1859 76
= 1856 5
imp 1861 76
all 1862
imp 1863 76
imp 95 1864
imp 1860 1865
all 1866
spec 112 190 334
spec 1867 188 1868
spec 1855 99 1869
= 795 258
imp 1871 76
all 1872
imp 1873 76
+ 395 1
= 1875 395
imp 1876 76
all 1877
imp 1878 76
= 1814 425
imp 1880 76
all 1881
imp 1882 76
imp 95 1883
imp 1879 1884
+ 463 1
= 1886 463
imp 1887 76
all 1888
imp 1889 76
* 463 17
+ 1891 1
= 1892 498
imp 1893 76
all 1894
imp 1895 76
imp 95 1896
imp 1890 1897
all 1898
+ 512 1
= 1900 99
imp 1901 76
all 1902
imp 1903 76
* 512 17
+ 1905 1
= 1906 122
imp 1907 76
all 1908
imp 1909 76
imp 95 1910
imp 1904 1911
all 1912
all 1913
spec 131 114 334
spec 1914 114 1915
spec 1899 1 1916
spec 1885 5 1917
spec 84 114 334
mp 1874 1918 1919
imp 108 76
= 8 99
imp 1922 76
all 1923
imp 1924 76
imp 1921 1925
spec 173 5 334
spec 1926 1 1927
mp 167 1928 334
mp 171 1920 1929
mp 1843 1870 1930
= 188 99
= 1834 1
imp 1933 1853
spec 97 188 334
spec 1934 99 1935
mp 1932 1936 334
mp 1839 1931 1937
mp 1805 1833 1938
mp 1656 1800 1939
mp 1651 334 1940
intro 1941
= 427 114
imp 1943 76
all 1944
imp 1945 76
spec 1944 1 334
= 1118 1101
+ 1 425
= 1949 1349
= 425 114
imp 1950 1951
+ 1 1891
= 1953 13
= 1891 5
imp 1954 1955
all 1956
spec 46 262 334
spec 1957 99 1958
spec 1952 114 1959
= 708 1
+ 1834 262
+ 1844 425
= 1963 1
* 258 25
* 395 133
= 1966 1
= 1966 427
refl 1965
law 1969
subst 1968 25 5 334 1970
subst 1967 259 1101 334 1971
= 1 1966
* 395 100
+ 1844 427
= 1974 1975
* 463 8
+ 498 464
= 1977 1978
all 1979
spec 67 258 334
spec 1980 17 1981
spec 1976 1 1982
subst 1973 1965 1962 1983 1970
subst 1964 1965 1101 1972 1984
= 708 1949
= 1 1844
refl 1834
law 1988
subst 1987 1834 114 334 1989
refl 1118
law 1991
subst 1986 114 1834 1990 1992
subst 1961 1962 1101 1985 1993
mp 1948 1960 1994
mp 1648 1947 1995
intro 1996
mp 1946 334 1997
intro 1998
gen 1999
mp 94 334 2000
intro 2001
dne 2002
mp 1651 334 2003
intro 2004
mp 167 1942 2005
intro 2006
dne 2007
mp 1651 334 2008
intro 2009
gen 2010
mp 1647 334 2011
intro 2012
dne 2013
mp 1615 334 2014
intro 2015
gen 2016
mp 221 334 2017
intro 2018
dne 2019
intro 2020
intro 2021
gen 2022
gen 2023
gen 2024
mp 235 1644 2025
intro 2026
spec 186 1 334
spec 185 0 2028
mp 215 2029 334
spec 89 1 334
mp 89 2030 2031
intro 2032
gen 2033
mp 217 2027 2034
intro 2035
= 1057 1118
imp 2037 76
all 2038
imp 2039 76
imp 2040 76
all 2041
imp 2042 76
spec 645 1 334
= 191 189
spec 2038 5 334
+ 114 1834
= 1 2047
refl 189
law 2049
subst 2048 189 191 334 2050
mp 2045 2046 2051
intro 2052
mp 2040 2044 2053
intro 2054
mp 647 334 2055
intro 2056
gen 2057
mp 194 334 2058
intro 2059
dne 2060
mp 2043 334 2061
intro 2062
gen 2063
mp 197 334 2064
intro 2065
dne 2066
intro 2067
gen 2068
gen 2069
gen 2070
mp 211 2036 2071
intro 2072
= 144 17
imp 2074 76
all 2075
imp 2076 76
spec 156 5 334
s 99
+ 2079 1
= 2080 17
imp 2081 76
all 2082
imp 2083 76
= 2080 5
imp 2085 76
all 2086
imp 2087 76
imp 95 2088
imp 2084 2089
s 114
+ 2091 1
= 2092 17
imp 2093 76
all 2094
imp 2095 76
= 2092 5
imp 2097 76
all 2098
imp 2099 76
imp 95 2100
imp 2096 2101
all 2102
spec 112 6 334
spec 2103 1 2104
spec 2090 5 2105
imp 1237 76
imp 2107 2088
imp 108 2108
spec 182 5 334
spec 2109 1 2110
mp 95 2111 334
mp 175 2112 334
mp 179 2106 2113
mp 171 2114 334
mp 2077 2078 2115
intro 2116
dne 2117
intro 2118
intro 2119
gen 2120
gen 2121
mp 187 2073 2122
intro 2123
spec 165 1 334
mp 159 2125 334
= 2092 99
imp 2127 76
all 2128
imp 2129 76
spec 2128 1 334
+ 2091 5
= 2132 1
= 1 932
refl 133
law 2135
subst 2134 133 17 334 2136
subst 1658 17 133 2137 1660
= 2132 115
= 1 17
refl 5
law 2141
subst 2140 5 160 334 2142
s 0
+ 1 99
+ 2144 2145
+ 99 160
+ 114 6
= 1 2148
= 2148 1
+ 2144 1
+ 99 2151
+ 2144 5
+ 114 2153
= 2154 1
+ 2144 100
+ 2144 1359
= 2157 2151
spec 1350 1 1351
refl 2156
law 2160
subst 2158 100 2145 2159 2161
+ 114 2151
+ 2144 115
= 2163 2164
+ 258 8
+ 5 795
= 2166 2167
all 2168
spec 34 99 334
spec 2169 2144 2170
spec 2165 1 2171
subst 2155 2156 2146 2162 2172
= 2148 115
= 6 1
+ 1 2144
spec 15 1 334
spec 14 2144 2177
+ 5 2144
= 1 2179
= 2179 1
+ 1 0
s 2182
s 1111
= 2184 160
add0 1
law 2186
refl 2183
law 2188
subst 2185 2182 1 2187 2189
addS 1 0
law 2191
subst 2181 2183 160 2190 2192
refl 2176
law 2194
subst 2180 2176 160 2193 2195
subst 2175 2176 2151 2178 2196
refl 2147
law 2198
subst 2174 160 2151 2197 2199
subst 2150 2152 2146 2173 2200
subst 2149 2147 2146 2201 2199
+ 2144 99
+ 2203 1
+ 2144 114
+ 2205 5
= 2206 1
+ 2205 1
= 2208 2164
+ 2153 1
+ 2144 8
= 2210 2211
all 2212
spec 23 2144 334
spec 2213 99 2214
spec 2209 1 2215
subst 2207 2156 2146 2162 2216
= 2132 13
= 2091 1
+ 99 2144
spec 1350 2144 1351
+ 114 2144
= 1 2222
= 2222 1
s 1038
s 1182
= 2226 160
add0 99
law 2228
refl 2225
law 2230
subst 2227 1038 99 2229 2231
addS 99 0
law 2233
subst 2224 2225 2079 2232 2234
refl 2220
law 2236
subst 2223 2220 2079 2235 2237
subst 2219 2220 2203 2221 2238
refl 2080
law 2240
subst 2218 2079 2203 2239 2241
subst 2133 2204 2146 2217 2242
subst 2133 2146 2147 2202 2243
subst 2139 160 5 2143 2244
subst 2133 133 17 2138 2245
mp 2081 2131 2246
intro 2247
mp 2130 334 2248
intro 2249
gen 2250
mp 163 2126 2251
intro 2252
dne 2253
mp 2084 334 2254
intro 2255
= 99 1
= 99 100
= 1 5
refl 1
law 2260
subst 2259 1 0 334 2261
= 1 1038
add0 17
law 2264
refl 1048
law 2266
subst 2263 1048 17 2265 2267
subst 2258 0 1 2262 2268
subst 2257 25 5 334 2269
mp 37 334 2270
intro 2271
dne 2272
mp 2084 334 2273
intro 2274
mp 159 2256 2275
intro 2276
dne 2277
mp 2084 334 2278
intro 2279
gen 2280
mp 94 334 2281
intro 2282
dne 2283
intro 2284
intro 2285
gen 2286
gen 2287
mp 183 2124 2288
intro 2289
imp 179 76
= 8 143
imp 2292 76
all 2293
imp 2294 76
imp 2291 2295
all 2296
imp 173 2297
all 2298
imp 89 76
imp 2300 215
all 2301
ind 173
mp 89 334 2031
intro 2304
dne 2305
intro 2306
gen 2307
mp 2302 2303 2308
= 25 2079
imp 2310 76
all 2311
imp 2312 76
= 8 2091
imp 2314 76
all 2315
imp 2316 76
spec 150 1 334
spec 149 17 2318
spec 377 1 334
= 2092 6
imp 2321 76
all 2322
imp 2323 76
imp 371 2324
spec 150 17 334
spec 2325 1 2326
mp 108 2327 334
subst 2100 160 5 2143 2328
mp 2084 334 2329
intro 2330
mp 1921 2320 2331
mp 1925 2319 2332
subst 2317 160 5 2143 2333
mp 2313 334 2334
intro 2335
gen 2336
mp 163 2126 2337
intro 2338
dne 2339
mp 2295 334 2340
intro 2341
= 8 2079
imp 2343 76
all 2344
imp 2345 76
spec 89 6 334
subst 2346 0 1 2262 2347
mp 2295 334 2348
intro 2349
mp 159 2342 2350
intro 2351
dne 2352
intro 2353
gen 2354
intro 2355
gen 2356
mp 2299 2309 2357
mp 174 2290 2358
intro 2359
= 160 0
imp 2361 76
= 6 160
imp 2363 76
all 2364
imp 2365 76
imp 2362 2366
imp 165 2367
all 2368
= 0 0
imp 2370 76
= 0 160
imp 2372 76
all 2373
imp 2374 76
imp 2371 2375
ind 165
refl 0
law 2378
mp 2370 334 2379
intro 2380
dne 2381
intro 2382
mp 2376 2377 2383
= 160 160
spec 2364 1 334
refl 160
law 2387
mp 2385 2386 2388
intro 2389
intro 2390
intro 2391
gen 2392
mp 2369 2384 2393
mp 166 2360 2394
intro 2395
nz 1
law 2397
+ 5 160
= 2399 1111
+ 1 6
= 2401 2182
= 6 0
imp 2402 2403
+ 1 143
= 2405 13
= 143 5
imp 2406 2407
all 2408
spec 46 160 334
spec 2409 0 2410
spec 2404 5 2411
+ 17 6
= 2413 1
+ 143 5
= 2415 1
subst 2416 5 1111 1117 334
+ 2144 13
= 1 2415
+ 2144 17
+ 2420 5
= 2421 1
+ 2144 18
= 2423 2151
refl 2211
law 2425
subst 2424 8 13 1635 2426
+ 2420 1
+ 2144 25
= 2428 2429
spec 2213 5 2214
spec 2430 1 2431
subst 2422 2211 2418 2427 2432
= 2415 13
= 143 1
spec 1633 2144 1634
+ 17 2144
= 1 2437
= 2437 1
s 1048
= 2440 160
refl 2184
law 2442
subst 2441 1111 5 1114 2443
addS 5 0
law 2445
subst 2439 2184 6 2444 2446
refl 2179
law 2448
subst 2438 2179 6 2447 2449
subst 2435 2179 2153 2436 2450
refl 7
law 2452
subst 2434 6 2153 2451 2453
subst 2416 2210 2418 2433 2454
subst 2419 7 2418 2455 2453
+ 5 2151
+ 17 2153
= 2458 1
+ 17 2151
= 2460 2429
+ 99 8
+ 5 100
= 2462 2463
all 2464
spec 34 5 334
spec 2465 2144 2466
spec 2461 1 2467
subst 2459 2211 2418 2427 2468
= 2413 25
refl 2399
law 2471
subst 2470 160 2151 2197 2472
subst 2414 2457 2418 2469 2473
subst 2414 2418 7 2456 2474
subst 2414 7 1111 2417 2475
mp 2400 2412 2476
mp 2361 2398 2477
mp 76 334 2478
intro 2479
gen 2480
mp 154 334 2481
intro 2482
dne 2483
intro 2484
gen 2485
mp 157 2396 2486
intro 2487
= 2080 143
imp 2489 76
all 2490
imp 2491 76
spec 2490 1 334
+ 2079 5
= 2494 160
subst 2140 5 25 994 2142
= 2494 1
+ 2144 42
s 25
s 133
= 1 2500
= 2500 1
+ 42 2144
+ 5 99
+ 2504 2144
= 2505 1
+ 1 2420
= 2457 2211
spec 34 1 334
spec 33 2144 2509
spec 2508 17 2510
+ 1 2437
+ 5 2220
= 2513 8
= 100 2145
spec 15 17 334
spec 2515 2144 2516
refl 2512
law 2518
subst 2514 2437 2420 2517 2519
+ 2504 1
= 2521 2463
spec 23 1 334
spec 22 17 2523
spec 2522 2144 2524
subst 2506 2512 2507 2520 2525
subst 2506 2507 2498 2511 2526
s 42
= 1 2505
+ 42 0
s 2530
+ 2504 0
s 2532
= 2533 160
add0 42
law 2535
refl 2531
law 2537
subst 2534 2530 42 2536 2538
addS 42 0
law 2540
subst 2506 2531 2528 2539 2541
refl 2503
law 2543
subst 2529 2503 2528 2542 2544
= 2500 160
spec 2515 1 2516
refl 2499
law 2548
subst 2546 25 42 2547 2549
subst 2502 2528 2503 2545 2550
subst 2502 2503 2498 2527 2551
subst 2501 2499 2498 2552 2549
+ 2203 5
= 2554 1
+ 2144 133
= 2556 2151
refl 2429
law 2558
subst 2557 25 42 2547 2559
= 2204 2156
spec 2213 17 2214
spec 2561 1 2562
subst 2555 2429 2498 2560 2563
= 2494 13
= 2079 1
= 1 2220
= 2220 1
= 2225 160
refl 2440
law 2570
subst 2569 1048 17 2265 2571
addS 17 0
law 2573
subst 2568 2440 143 2572 2574
refl 2437
law 2576
subst 2567 2437 143 2575 2577
subst 2566 2437 2420 2517 2578
refl 144
law 2580
subst 2565 143 2420 2579 2581
subst 2497 2428 2498 2564 2582
subst 2497 2498 2499 2553 2583
subst 2495 25 5 2496 2584
mp 145 2493 2585
intro 2586
mp 2492 334 2587
intro 2588
gen 2589
mp 94 334 2590
intro 2591
dne 2592
intro 2593
gen 2594
gen 2595
mp 151 2488 2596
intro 2597
spec 117 1 334
+ 100 5
= 2600 18
= 1360 100
= 1359 99
imp 2602 2603
+ 945 1
= 2605 8
= 945 5
imp 2606 2607
all 2608
spec 40 100 334
spec 2609 17 2610
spec 2604 5 2611
+ 1359 17
= 2613 1
+ 1 2504
+ 932 5
= 1 2616
= 2616 1
+ 257 5
= 2619 1
+ 5 2145
spec 2465 1 2466
spec 32 99 2622
+ 17 1359
= 2624 25
refl 2463
law 2626
subst 2625 100 2145 2159 2627
+ 257 1
+ 17 115
= 2629 2630
= 134 2462
all 2632
spec 23 5 334
spec 2633 99 2634
spec 2631 1 2635
subst 2620 2463 2621 2628 2636
subst 2620 2621 2615 2623 2637
= 2616 13
spec 1350 5 1351
refl 134
law 2641
subst 2639 133 2504 2640 2642
subst 2618 2521 2615 2638 2643
subst 2617 134 2615 2644 2642
+ 2145 5
+ 5 114
+ 2647 17
= 2648 1
+ 1 133
+ 5 932
= 2651 8
refl 2650
law 2653
subst 2652 133 2504 2640 2654
+ 2647 1
= 2656 1338
spec 22 99 2523
spec 2657 5 2658
subst 2649 2650 2615 2655 2659
= 2613 42
refl 2600
law 2662
subst 2661 100 2145 2159 2663
subst 2614 2646 2615 2660 2664
subst 2614 2615 134 2645 2665
subst 2614 134 18 334 2666
mp 2601 2612 2667
mp 101 2599 2668
intro 2669
mp 119 334 2670
intro 2671
gen 2672
mp 137 334 2673
intro 2674
dne 2675
intro 2676
gen 2677
gen 2678
gen 2679
mp 142 2598 2680
intro 2681
* 258 99
+ 2683 1
= 2684 120
imp 2685 76
all 2686
imp 2687 76
* 395 114
+ 2689 1
= 2690 2683
imp 2691 76
all 2692
imp 2693 76
* 5 99
+ 2695 190
+ 2683 2696
= 2697 120
spec 2692 2696 334
* 17 114
+ 2700 57
+ 2689 2701
= 2702 1246
= 1 258
+ 395 17
= 1 2705
refl 1685
law 2707
subst 2706 1685 114 334 2708
refl 114
law 2710
subst 2704 114 1685 2709 2711
* 2705 5
+ 2700 2713
+ 2689 2714
* 2705 1
= 2715 2716
= 1 1359
refl 100
law 2719
subst 2718 100 17 334 2720
subst 1658 17 100 2721 1660
= 2715 1
* 99 258
+ 2695 2724
+ 1322 2725
+ 57 2726
* 1685 100
* 2705 1359
= 1 2729
= 2729 1
+ 5 258
* 2732 2145
+ 17 395
* 2734 2647
= 2735 1
+ 57 2695
+ 1322 2724
+ 2737 2738
* 5 17
+ 2740 2700
* 114 395
+ 1328 2742
+ 2741 2743
= 2744 1
+ 2695 2738
+ 57 2746
+ 2700 2743
+ 2740 2748
+ 2740 1
= 2749 2750
+ 2700 1333
+ 2700 1
+ 1328 2753
= 2752 2754
+ 2724 8
+ 2724 1
+ 5 2757
= 2756 2758
all 2759
spec 34 2695 334
spec 2760 1322 2761
spec 2755 2724 2762
refl 2747
law 2764
subst 2751 2746 2726 2763 2765
+ 2741 1
+ 2740 2753
= 2767 2768
* 17 99
+ 2770 5
+ 2771 1
+ 2770 8
= 2772 2773
all 2774
spec 23 57 334
spec 2775 2695 2776
spec 2769 2738 2777
subst 2745 2747 2727 2766 2778
* 5 2145
* 258 2145
+ 2780 2781
* 17 2647
* 395 2647
+ 2783 2784
= 2785 1
+ 2737 2781
+ 2741 2784
= 2788 2767
= 2784 1
+ 262 2683
+ 425 2689
= 2792 1
+ 1322 2683
+ 1328 2689
= 2795 1333
spec 1370 99 1371
refl 2794
law 2798
subst 2796 2683 2724 2797 2799
+ 1 2689
= 2792 2801
refl 2791
law 2803
subst 2802 262 1322 1372 2804
subst 2793 2794 2738 2800 2805
* 395 8
+ 425 427
= 2807 2808
spec 1980 1 1981
spec 2809 99 2810
subst 2790 2791 2738 2806 2811
refl 2787
law 2813
subst 2789 2781 2738 2812 2814
+ 1 2784
= 2785 2816
= 2783 1
+ 52 2695
+ 62 2700
+ 1 2700
= 2820 2821
= 63 1239
spec 59 5 334
spec 2823 1 2824
refl 2819
law 2826
subst 2822 52 57 2825 2827
* 99 8
+ 122 218
= 2829 2830
all 2831
spec 67 5 334
spec 2832 1 2833
spec 65 99 2834
subst 2818 2819 2737 2828 2835
refl 2782
law 2837
subst 2817 2780 2737 2836 2838
subst 2786 2787 2739 2815 2839
* 2734 1
+ 63 427
= 2841 2842
* 133 1
+ 218 52
= 2844 2845
all 2846
spec 73 5 334
spec 2847 258 2848
spec 2843 2145 2849
subst 2736 2782 2739 2840 2850
subst 2736 2739 2727 2779 2851
* 2732 100
* 2734 1359
= 2854 2841
refl 2853
law 2856
subst 2855 100 2145 2159 2857
* 1 1359
= 2729 2859
+ 1 395
= 1875 2861
spec 15 258 334
spec 2862 5 2863
refl 2728
law 2865
subst 2860 1685 2732 2864 2866
subst 2731 2853 2733 2858 2867
subst 2731 2733 2727 2852 2868
subst 2730 2728 2727 2869 2866
+ 1322 2695
+ 57 2871
+ 2724 2872
+ 1328 2700
+ 2740 2874
+ 2742 2875
= 2876 1
+ 2724 2871
+ 57 2878
+ 2742 2874
+ 2740 2880
= 2881 2750
= 2880 1
+ 2724 2695
+ 1322 2884
+ 2742 2700
+ 1328 2886
= 2887 1333
+ 2742 1
+ 1 2742
= 2889 2890
spec 15 2724 334
spec 2891 2695 2892
refl 2885
law 2894
subst 2888 2884 2725 2893 2895
+ 2742 1333
+ 1328 2889
= 2897 2898
* 258 463
+ 2900 8
+ 2900 1
+ 5 2902
= 2901 2903
all 2904
spec 34 2724 334
spec 2905 1322 2906
spec 2899 2695 2907
subst 2883 2885 2726 2896 2908
refl 2879
law 2910
subst 2882 2878 2726 2909 2911
+ 2742 2750
+ 2740 2889
= 2913 2914
spec 2905 57 2906
spec 2915 2871 2916
subst 2877 2879 2727 2912 2917
* 1685 1
+ 2695 2919
+ 2724 2920
+ 2742 2714
= 2922 2889
= 2714 1
+ 57 1322
+ 2695 2925
+ 2740 1328
+ 2700 2927
= 2928 1
+ 2695 1322
+ 57 2930
+ 2700 1328
+ 2740 2932
= 2933 2750
= 2753 2821
spec 15 2695 334
spec 2935 1322 2936
refl 2931
law 2938
subst 2934 2930 2871 2937 2939
+ 2700 2750
= 2941 2768
spec 2760 57 2761
spec 2942 1322 2943
subst 2929 2931 2872 2940 2944
= 2714 2753
= 2713 1
* 2732 1
* 2734 5
= 2949 1
+ 52 262
+ 62 425
= 2952 1
+ 57 262
+ 2740 425
= 2955 2750
refl 2954
law 2957
subst 2956 262 1322 1372 2958
= 2952 1949
refl 2951
law 2961
subst 2960 52 57 2825 2962
subst 2953 2954 2925 2959 2963
spec 2843 1 2849
subst 2950 2951 2925 2964 2965
= 2713 57
refl 2919
law 2968
subst 2967 1685 2732 2864 2969
subst 2947 2948 2925 2966 2970
refl 2920
law 2972
subst 2946 2919 2925 2971 2973
subst 2924 2926 2872 2945 2974
refl 2921
law 2976
subst 2923 2920 2872 2975 2977
+ 1 2714
= 2715 2979
+ 2683 2920
refl 2981
law 2982
subst 2980 2683 2724 2797 2983
subst 2723 2921 2873 2978 2984
subst 2723 2873 2727 2918 2985
subst 2723 2727 2728 2870 2986
subst 2717 100 17 2722 2987
subst 2703 1685 114 2712 2988
mp 2698 2699 2989
intro 2990
mp 2694 334 2991
intro 2992
gen 2993
mp 103 334 2994
intro 2995
dne 2996
mp 2688 334 2997
intro 2998
gen 2999
mp 118 334 3000
intro 3001
dne 3002
intro 3003
intro 3004
gen 3005
gen 3006
gen 3007
gen 3008
mp 132 2682 3009
intro 3010
= 115 17
imp 3012 76
all 3013
imp 3014 76
= 795 99
imp 3016 76
all 3017
imp 3018 76
= 1337 17
spec 3017 8 334
+ 258 18
= 3022 1
= 3022 13
= 1 114
= 1 945
refl 1359
law 3027
subst 3026 1359 99 334 3028
refl 99
law 3030
subst 3025 99 1359 3029 3031
+ 1 2647
+ 945 5
= 1 3034
= 3034 1
+ 17 258
+ 3037 5
= 3038 1
+ 5 1349
spec 32 114 2622
+ 17 1685
= 3042 25
spec 1410 1 1411
refl 1338
law 3045
subst 3043 115 1349 3044 3046
+ 3037 1
+ 17 795
= 3048 3049
spec 2633 114 2634
spec 3050 1 3051
subst 3039 1338 3040 3047 3052
subst 3039 3040 3033 3041 3053
= 3034 13
spec 1410 5 1411
refl 1360
law 3057
subst 3055 1359 2647 3056 3058
subst 3036 2656 3033 3054 3059
subst 3035 1360 3033 3060 3058
+ 114 13
+ 258 1607
= 3063 1
+ 1 1359
+ 5 945
= 3066 8
refl 3065
law 3068
subst 3067 1359 2647 3056 3069
+ 395 8
+ 5 1875
= 3071 3072
all 3073
spec 34 114 334
spec 3074 1 3075
spec 2168 5 3076
subst 3064 3065 3033 3070 3077
= 3022 795
refl 1337
law 3080
subst 3079 8 13 1635 3081
subst 3023 3062 3033 3078 3082
subst 3023 3033 1360 3061 3083
subst 3024 1359 99 3032 3084
subst 3023 100 17 2722 3085
mp 3020 3021 3086
intro 3087
mp 3019 334 3088
intro 3089
gen 3090
mp 103 334 3091
intro 3092
dne 3093
mp 3015 334 3094
intro 3095
gen 3096
mp 103 334 3097
intro 3098
dne 3099
intro 3100
intro 3101
gen 3102
gen 3103
gen 3104
mp 113 3011 3105
intro 3106
= 1111 1
spec 93 0 334
= 1048 1
subst 3110 5 1 334 1114
mp 3108 3109 3111
intro 3112
intro 3113
gen 3114
gen 3115
mp 98 3107 3116
intro 3117
spec 87 1 334
spec 3 1 334
mp 3 3119 3120
intro 3121
gen 3122
mp 90 3118 3123
intro 3124
= 2182 1
spec 82 0 334
mp 3126 3127 2187
intro 3128
gen 3129
mp 85 3125 3130
intro 3131
* 1 0
= 3133 0
spec 77 0 334
mul0 1
law 3136
mp 3134 3135 3137
intro 3138
gen 3139
mp 80 3132 3140
intro 3141
* 293 5
= 3143 1
* 1 18
* 5 293
= 3146 1
+ 1239 57
+ 2695 2740
= 3149 1
+ 63 57
+ 122 2740
+ 122 1
= 3152 3153
spec 59 1 334
spec 58 5 3155
refl 3151
law 3157
subst 3154 57 52 3156 3158
+ 1 2740
= 3149 3160
spec 58 17 3155
refl 3148
law 3163
subst 3161 1239 63 3162 3164
subst 3150 3151 70 3159 3165
* 5 100
+ 2695 52
= 3167 3168
spec 67 1 334
spec 66 17 3170
spec 3169 5 3171
subst 3147 3148 70 3166 3172
* 293 1
* 1 293
= 3174 3175
spec 59 18 334
spec 3176 1 3177
subst 3144 3145 70 3173 3178
gen 3179
gen 3180
gen 3181
mp 74 3142 3182
intro 3183
* 17 2399
* 17 160
+ 62 3186
= 3185 3187
imp 65 3188
all 3189
* 5 2182
* 5 0
+ 52 3192
= 3191 3193
ind 65
* 17 1111
= 3196 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 3200 3201
= 1 1231
mul0 5
law 3204
refl 3192
law 3206
subst 3203 3192 0 3205 3207
refl 3199
law 3209
subst 3202 0 3192 3208 3210
= 1 3200
add0 52
law 3213
subst 3212 3199 52 3214 3210
subst 3198 3199 3193 3211 3215
= 3196 63
refl 3191
law 3218
subst 3217 2182 1 2187 3219
subst 3197 52 3193 3216 3220
mp 3194 3195 3221
* 99 2413
= 3223 1
* 17 9
s 18
* 99 3226
= 3227 1
+ 61 17
* 99 18
+ 3230 99
= 3231 1
+ 64 17
* 99 17
+ 3234 122
+ 3235 99
= 3236 1
+ 63 17
+ 62 3238
+ 122 99
+ 3234 3240
+ 3234 1
= 3241 3242
* 99 6
= 1 3244
mulS 17 1
law 3246
refl 3186
law 3248
subst 3245 3186 3238 3247 3249
refl 3239
law 3251
subst 3243 3238 3186 3250 3252
+ 3235 1
+ 3234 3153
= 3254 3255
* 114 99
+ 3257 5
+ 3258 1
+ 3257 8
= 3259 3260
all 3261
spec 23 62 334
spec 3262 63 3263
spec 3256 17 3264
subst 3237 3239 3187 3253 3265
= 3231 2145
refl 3229
law 3268
subst 3267 61 64 334 3269
subst 3232 3233 3187 3266 3270
mulS 17 8
law 3272
subst 3228 3229 3187 3271 3273
= 3223 218
addS 5 1
law 3276
refl 3185
law 3278
subst 3275 2399 9 3277 3279
subst 3224 3225 3187 3274 3280
intro 3281
gen 3282
mp 3190 3222 3283
gen 3284
gen 3285
mp 68 3184 3286
intro 3287
* 5 160
* 160 5
= 3289 3290
imp 58 3291
all 3292
= 3133 48
ind 58
= 3192 1
* 0 5
= 1 3297
spec 49 1 334
refl 48
law 3300
subst 3298 48 0 3299 3301
subst 3296 0 48 3302 3137
mp 3294 3295 3303
* 17 6
= 3305 1
+ 52 5
+ 62 17
= 3308 1
+ 57 5
* 6 17
= 1 3311
spec 55 1 334
spec 54 5 3313
refl 3290
law 3315
subst 3312 3290 3310 3314 3316
= 3308 42
refl 3307
law 3319
subst 3318 52 57 334 3320
subst 3309 3310 3290 3317 3321
mulS 5 1
law 3323
subst 3306 3307 3290 3322 3324
intro 3325
gen 3326
mp 3293 3304 3327
gen 3328
mp 60 3288 3329
intro 3330
* 6 160
+ 3289 160
= 3332 3333
imp 54 3334
all 3335
* 160 0
+ 3133 0
= 3337 3338
ind 54
* 6 0
= 3341 1
= 0 1
+ 3192 0
= 1 3344
add0 3133
law 3346
refl 3338
law 3348
subst 3345 3338 3133 3347 3349
= 1 3192
refl 3133
law 3352
subst 3351 3133 0 3137 3353
subst 3343 3133 3338 3350 3354
mul0 160
law 3356
subst 3342 0 3338 3355 3357
mp 3339 3340 3358
* 143 6
= 3360 1
+ 51 6
* 143 5
+ 3363 143
= 3364 1
+ 53 6
+ 62 5
+ 3367 143
= 3368 1
+ 53 5
s 3370
+ 3367 17
s 3372
= 3373 1
+ 3307 1
s 3375
+ 3308 5
s 3377
= 3378 1
+ 3307 160
+ 3308 6
= 3381 2401
= 1 3305
refl 3289
law 3384
subst 3383 3289 3307 3324 3385
refl 3380
law 3387
subst 3382 3307 3289 3386 3388
= 1 3381
addS 3307 1
law 3391
subst 3390 3380 3376 3392 3388
subst 3379 3380 3333 3389 3393
= 3373 160
+ 3367 1
+ 3201 5
= 3396 3397
+ 3234 5
+ 3399 1
+ 3242 5
= 3400 3401
all 3402
spec 29 52 334
spec 3403 1 3404
spec 3398 5 3405
refl 3371
law 3407
subst 3395 3370 3375 3406 3408
subst 3374 3376 3333 3394 3409
addS 53 5
law 3411
subst 3369 3371 3333 3410 3412
= 3364 2405
refl 3362
law 3415
subst 3414 51 53 334 3416
subst 3365 3366 3333 3413 3417
mulS 6 1
law 3419
subst 3361 3362 3333 3418 3420
intro 3421
gen 3422
mp 3336 3359 3423
gen 3424
mp 56 3331 3425
intro 3426
* 0 160
= 3428 0
imp 49 3429
all 3430
* 0 0
= 3432 0
ind 49
mul0 0
law 3435
mp 3433 3434 3436
* 0 6
= 3438 1
+ 48 0
+ 3297 0
= 3441 1
add0 48
law 3443
subst 3442 48 0 334 3444
mulS 0 1
law 3446
subst 3439 3440 0 3445 3447
intro 3448
gen 3449
mp 3431 3437 3450
mp 50 3427 3451
intro 3452
= 100 25
= 99 17
imp 3454 3455
= 115 8
= 114 5
imp 3457 3458
all 3459
spec 40 17 334
spec 3460 5 3461
spec 3456 1 3462
= 133 1
= 2504 1
spec 14 5 2177
subst 3465 13 8 3466 334
subst 3464 42 8 3467 2547
mp 36 3463 3468
intro 3469
gen 3470
gen 3471
gen 3472
mp 47 3453 3473
intro 3474
+ 17 160
= 3476 2399
imp 3477 37
imp 38 3478
all 3479
= 1111 2182
imp 3481 91
ind 38
subst 3110 2182 1 2187 334
subst 1237 1111 1 3484 1117
intro 3485
mp 3482 3483 3486
= 2499 9
inj 25 8
law 3489
+ 99 6
= 3491 1
subst 3492 2399 9 3277 334
= 1 3491
addS 17 1
law 3495
refl 3476
law 3497
subst 3494 3476 2499 3496 3498
subst 2502 3476 9 3493 3499
mp 3488 3490 3500
mp 36 334 3501
intro 3502
intro 3503
gen 3504
mp 3480 3487 3505
gen 3506
gen 3507
mp 41 3475 3508
intro 3509
+ 99 18
= 3511 1
+ 293 5
= 3513 1
+ 1607 1
+ 261 1
+ 17 100
= 3516 3517
spec 2633 17 2634
spec 3518 1 3519
= 3513 13
spec 2515 5 2516
refl 19
law 3523
subst 3521 18 1607 3522 3524
subst 3514 3515 31 3520 3525
= 1 3513
+ 293 1
+ 99 25
= 3528 3529
spec 1362 5 1363
spec 3530 1 3531
subst 3527 19 20 3532 3524
subst 3512 19 31 3526 3533
gen 3534
gen 3535
gen 3536
mp 35 3510 3537
intro 3538
+ 17 13
+ 133 17
= 1 3541
spec 1362 1 1363
spec 2632 5 3543
refl 26
law 3545
subst 3542 26 3540 3544 3546
= 3511 100
refl 20
law 3549
subst 3548 8 13 1635 3550
subst 3512 3540 26 3547 3551
subst 3514 20 26 3552 3532
gen 3553
gen 3554
gen 3555
mp 30 3539 3556
intro 3557
+ 18 160
+ 17 2399
= 3559 3560
imp 21 3561
all 3562
+ 8 0
+ 5 2182
= 3564 3565
ind 21
+ 18 0
= 3568 1
= 18 25
= 1 1111
refl 2182
law 3572
subst 3571 2182 1 2187 3573
subst 3570 1 2182 3574 1127
add0 8
law 3576
subst 3569 8 3565 3575 3577
mp 3566 3567 3578
+ 293 6
= 3580 1
s 19
s 3513
= 3583 1
s 20
s 3511
= 3586 1
+ 17 9
+ 99 3226
= 3589 100
= 1 2413
subst 3591 2399 9 3277 2472
refl 3588
law 3593
subst 3590 9 2399 3592 3594
= 1 3589
addS 17 8
law 3597
subst 3596 3588 3585 3598 3594
subst 3587 3588 3560 3595 3599
= 3583 160
refl 3582
law 3602
subst 3601 19 20 334 3603
subst 3584 3585 3560 3600 3604
addS 18 1
law 3606
subst 3581 3582 3560 3605 3607
intro 3608
gen 3609
mp 3563 3579 3610
gen 3611
gen 3612
mp 24 3558 3613
intro 3614
+ 160 5
= 2399 3616
imp 14 3617
all 3618
= 2182 2
ind 14
= 1 1675
refl 2
law 3623
subst 3622 2 1 3120 3624
subst 3108 1 2 3625 2187
mp 3620 3621 3626
= 3226 1
s 13
+ 6 17
= 1 3630
spec 11 1 334
spec 10 5 3632
refl 3616
law 3634
subst 3631 3616 3629 3633 3635
= 3226 160
refl 9
law 3638
subst 3637 8 13 334 3639
subst 3628 3629 3616 3636 3640
subst 2414 9 3616 3641 3277
intro 3642
gen 3643
mp 3619 3627 3644
gen 3645
mp 16 3615 3646
intro 3647
+ 6 160
s 2399
= 3649 3650
imp 10 3651
all 3652
+ 160 0
= 3654 2183
ind 10
+ 6 0
= 3657 1
subst 2363 1 2182 3574 2388
add0 160
law 3660
subst 3658 160 2183 3659 3661
mp 3655 3656 3662
+ 143 6
= 3664 1
s 7
s 2415
= 3667 1
s 9
s 3226
= 3670 160
refl 3669
law 3672
subst 3671 9 2399 3592 3673
= 3667 160
refl 3666
law 3676
subst 3675 7 9 334 3677
subst 3668 3669 3650 3674 3678
addS 6 1
law 3680
subst 3665 3666 3650 3679 3681
intro 3682
gen 3683
mp 3653 3663 3684
gen 3685
mp 12 3648 3686
intro 3687
+ 0 160
= 3689 160
imp 3 3690
all 3691
+ 0 0
= 3693 0
ind 3
add0 0
law 3696
mp 3694 3695 3697
+ 0 6
= 3699 1
s 2
s 1675
= 3702 160
refl 3701
law 3704
subst 3703 2 1 334 3705
addS 0 1
law 3707
subst 3700 3701 160 3706 3708
intro 3709
gen 3710
mp 3692 3698 3711
mp 4 3688 3712"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 1
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 1 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((n2 + (n0 * n5)) = (n3 + (n0 * n6))) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((n2 + (n1 * n5)) = (n3 + (n1 * n6))) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → (((((∀ n5 : Nat, (((n1 * n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n0 * n6) = n5) → False)) → False) → (((∀ n6 : Nat, (((n1 * n6) = n5) → False)) → False) → ((∀ n6 : Nat, (((n4 * n6) = n5) → False)) → False)))) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n2 + (n4 * n5)) = (n3 + (n4 * n6))) → False)) → False) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, ((n2 + (n0 * n5)) = (n3 + (n0 * n6))))) → ((∃ n5 : Nat, (∃ n6 : Nat, ((n2 + (n1 * n5)) = (n3 + (n1 * n6))))) → (((∃ n5 : Nat, ((n0 * n5) = n4)) ∧ ((∃ n5 : Nat, ((n1 * n5) = n4)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n0 * n6) = n5)) → ((∃ n6 : Nat, ((n1 * n6) = n5)) → (∃ n6 : Nat, ((n4 * n6) = n5))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((n2 + (n4 * n5)) = (n3 + (n4 * n6))))))))))))) :=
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
