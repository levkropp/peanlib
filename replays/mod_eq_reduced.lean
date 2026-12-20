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
v n5
* 0 1
v n6
v n1
* 3 4
+ 2 5
v n4
* 0 7
v n0
* 3 9
+ 8 10
= 6 11
bot
imp 12 13
all 14
imp 15 13
imp 16 13
all 17
imp 18 13
* 0 4
= 10 20
imp 21 13
all 22
imp 23 13
v n2
* 25 9
= 26 4
imp 27 13
all 28
imp 29 13
imp 24 30
all 31
* 25 4
+ 1 33
+ 7 26
= 34 35
imp 36 13
all 37
imp 38 13
imp 39 13
all 40
imp 41 13
imp 32 42
imp 19 43
all 44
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
imp 119 76
+ 258 62
+ 114 63
= 325 326
imp 327 76
all 328
imp 329 76
imp 330 76
all 331
imp 332 76
hyp
+ 114 62
+ 258 63
= 335 336
imp 337 76
all 338
imp 339 76
imp 340 76
all 341
imp 342 76
+ 258 122
+ 17 218
= 344 345
imp 346 76
all 347
imp 348 76
imp 349 76
all 350
imp 351 76
+ 258 218
= 241 353
imp 354 76
all 355
imp 356 76
imp 357 76
all 358
imp 359 76
imp 352 360
spec 210 1 334
spec 209 17 362
spec 361 99 363
= 100 114
imp 365 76
all 366
+ 258 1
= 368 5
imp 369 76
all 370
imp 371 76
imp 372 76
= 8 258
imp 374 76
all 375
imp 376 76
imp 373 377
spec 173 99 334
spec 378 17 379
mp 324 380 334
v n6
+ 382 218
= 344 383
imp 384 76
all 385
imp 386 76
imp 387 76
all 388
imp 389 76
imp 390 253
imp 253 390
imp 392 76
imp 391 393
= 115 258
+ 382 188
v n7
+ 397 190
= 396 398
imp 399 76
all 400
imp 401 76
imp 402 76
all 403
imp 404 76
imp 405 230
imp 230 405
imp 407 76
imp 406 408
imp 409 76
imp 395 410
+ 397 259
= 412 272
imp 413 76
all 414
imp 415 76
imp 416 76
all 417
imp 418 76
imp 419 313
imp 313 419
imp 421 76
imp 420 422
imp 423 76
imp 369 424
all 425
* 382 5
+ 114 427
* 382 1
+ 99 429
= 428 430
imp 431 76
all 432
imp 433 76
imp 434 76
all 435
imp 436 76
= 262 5
imp 438 76
all 439
imp 440 76
imp 437 441
imp 441 437
imp 443 76
imp 442 444
imp 445 76
imp 92 446
all 447
all 448
spec 322 5 334
spec 449 99 450
spec 426 114 451
spec 411 1 452
mp 365 453 334
mp 392 334 334
intro 455
intro 456
mp 394 454 457
intro 458
dne 459
= 429 122
imp 461 76
all 462
imp 463 76
* 397 1
= 465 188
imp 466 76
all 467
imp 468 76
imp 469 230
spec 470 1 334
* 114 258
* 397 5
+ 472 473
* 114 382
+ 475 465
= 474 476
imp 477 76
all 478
imp 479 76
imp 480 76
all 481
imp 482 76
imp 483 464
imp 464 483
imp 485 76
imp 484 486
* 17 99
+ 488 63
* 17 114
= 489 490
* 99 114
+ 492 1
* 99 258
= 493 494
* 258 382
v n8
* 497 5
+ 496 498
* 258 397
* 497 1
+ 500 501
= 499 502
imp 503 76
all 504
imp 505 76
imp 506 76
all 507
imp 508 76
= 465 5
imp 510 76
all 511
imp 512 76
imp 509 513
imp 513 509
imp 515 76
imp 514 516
imp 517 76
imp 495 518
+ 472 1
= 520 5
* 382 397
v n9
* 523 5
+ 522 524
* 523 1
+ 99 526
= 525 527
imp 528 76
all 529
imp 530 76
imp 531 76
all 532
imp 533 76
= 501 5
imp 535 76
all 536
imp 537 76
imp 534 538
imp 538 534
imp 540 76
imp 539 541
imp 542 76
imp 521 543
all 544
v n10
* 546 5
+ 114 547
* 546 1
+ 99 549
= 548 550
imp 551 76
all 552
imp 553 76
imp 554 76
all 555
imp 556 76
= 526 5
imp 558 76
all 559
imp 560 76
imp 557 561
imp 561 557
imp 563 76
imp 562 564
imp 565 76
imp 92 566
all 567
all 568
spec 322 258 334
spec 569 488 570
spec 545 490 571
spec 519 63 572
+ 492 122
= 574 1
* 17 100
+ 114 5
* 99 577
= 578 218
refl 576
law 580
subst 579 100 114 334 581
* 1 17
+ 583 488
= 1 578
= 578 1
+ 1 99
* 17 587
+ 5 114
* 99 589
= 590 1
+ 63 488
+ 122 492
+ 1 492
= 593 594
* 1 99
= 218 596
spec 59 17 334
spec 597 1 598
refl 592
law 600
subst 595 63 583 599 601
* 99 8
+ 122 218
= 603 604
* 114 8
+ 188 190
= 606 607
all 608
spec 67 17 334
spec 609 1 610
spec 605 99 611
subst 591 592 584 602 612
+ 1 114
= 115 614
spec 15 99 334
spec 615 1 616
subst 579 100 587 617 581
subst 586 588 584 613 618
subst 585 576 584 619 581
+ 488 583
= 493 594
spec 15 488 334
spec 622 583 623
= 574 493
refl 489
law 626
subst 625 63 583 599 627
subst 575 621 584 624 628
subst 575 584 576 620 629
subst 575 576 490 582 630
mp 491 573 631
mp 484 334 334
intro 633
intro 634
mp 487 632 635
intro 636
dne 637
+ 475 473
+ 472 465
= 639 640
imp 641 76
all 642
imp 643 76
imp 644 76
all 645
imp 646 76
+ 500 498
+ 17 501
= 648 649
imp 650 76
all 651
imp 652 76
imp 653 76
all 654
imp 655 76
+ 17 498
= 657 502
imp 658 76
all 659
imp 660 76
imp 661 76
all 662
imp 663 76
imp 656 664
+ 99 524
+ 17 526
= 666 667
imp 668 76
all 669
imp 670 76
imp 671 76
all 672
imp 673 76
+ 17 524
= 675 527
imp 676 76
all 677
imp 678 76
imp 679 76
all 680
imp 681 76
imp 674 682
all 683
spec 210 258 334
spec 684 490 685
spec 665 488 686
mp 647 687 334
mp 483 638 688
mp 464 471 689
mp 253 460 690
mp 390 334 691
intro 692
gen 693
mp 367 381 694
intro 695
dne 696
mp 343 364 697
mp 333 334 698
intro 699
+ 382 122
= 701 353
imp 702 76
all 703
imp 704 76
imp 705 76
all 706
imp 707 76
imp 708 253
imp 253 708
imp 710 76
imp 709 711
= 368 114
+ 397 188
+ 382 190
= 714 715
imp 716 76
all 717
imp 718 76
imp 719 76
all 720
imp 721 76
imp 722 230
imp 230 722
imp 724 76
imp 723 725
imp 726 76
imp 713 727
+ 382 1
= 729 5
+ 497 259
= 731 272
imp 732 76
all 733
imp 734 76
imp 735 76
all 736
imp 737 76
imp 738 313
imp 313 738
imp 740 76
imp 739 741
imp 742 76
imp 730 743
all 744
spec 449 114 450
spec 745 99 746
spec 728 1 747
mp 116 748 334
mp 710 334 334
intro 750
intro 751
mp 712 749 752
intro 753
dne 754
imp 647 464
imp 464 647
imp 757 76
imp 756 758
+ 490 63
= 760 488
+ 494 1
= 762 492
+ 496 501
= 648 764
imp 765 76
all 766
imp 767 76
imp 768 76
all 769
imp 770 76
imp 771 513
imp 513 771
imp 773 76
imp 772 774
imp 775 76
imp 763 776
+ 475 1
= 778 5
* 382 497
+ 780 524
= 781 527
imp 782 76
all 783
imp 784 76
imp 785 76
all 786
imp 787 76
imp 788 538
imp 538 788
imp 790 76
imp 789 791
imp 792 76
imp 779 793
all 794
spec 569 490 570
spec 795 488 796
spec 777 63 797
+ 494 122
= 799 1
* 17 115
+ 258 5
* 99 802
= 803 218
refl 801
law 805
subst 804 115 99 334 806
+ 583 490
= 1 803
= 803 1
* 17 614
+ 5 258
* 99 812
= 813 1
+ 63 490
+ 122 494
+ 1 494
= 816 817
refl 815
law 819
subst 818 63 583 599 820
spec 605 114 611
subst 814 815 808 821 822
+ 1 258
= 368 824
spec 15 114 334
spec 825 1 826
subst 804 115 614 827 806
subst 810 811 808 823 828
subst 809 801 808 829 806
+ 490 583
= 762 817
spec 15 490 334
spec 832 583 833
= 799 762
refl 760
law 836
subst 835 63 583 599 837
subst 800 831 808 834 838
subst 800 808 801 830 839
subst 800 801 488 807 840
mp 761 798 841
mp 756 334 334
intro 843
intro 844
mp 759 842 845
intro 846
dne 847
mp 647 848 334
mp 464 471 849
mp 253 755 850
mp 708 334 851
intro 852
gen 853
mp 118 334 854
intro 855
dne 856
mp 333 334 857
intro 858
mp 324 700 859
intro 860
dne 861
intro 862
intro 863
gen 864
gen 865
gen 866
gen 867
gen 868
intro 869
+ 114 17
+ 871 262
= 271 872
imp 873 76
all 874
imp 875 76
imp 876 76
all 877
imp 878 76
imp 879 313
imp 313 879
imp 881 76
imp 880 882
+ 258 427
+ 258 17
+ 885 429
= 884 886
imp 887 76
all 888
imp 889 76
imp 890 76
all 891
imp 892 76
imp 893 441
imp 441 893
imp 895 76
imp 894 896
imp 897 76
+ 99 473
+ 293 465
= 899 900
imp 901 76
all 902
imp 903 76
imp 904 76
all 905
imp 906 76
= 429 5
imp 908 76
all 909
imp 910 76
imp 907 911
imp 911 907
imp 913 76
imp 912 914
imp 915 76
all 916
spec 308 99 334
spec 917 17 918
spec 898 1 919
mp 880 334 334
intro 921
intro 922
mp 883 920 923
intro 924
dne 925
+ 17 429
= 884 927
imp 928 76
all 929
imp 930 76
imp 931 76
all 932
imp 933 76
= 1 133
refl 25
law 936
subst 935 25 5 334 937
subst 934 5 25 938 334
mp 879 926 939
intro 940
mp 314 334 941
mp 881 334 334
intro 943
intro 944
mp 883 920 945
intro 946
dne 947
mp 313 948 334
subst 934 25 5 334 949
intro 950
mp 315 942 951
intro 952
intro 953
gen 954
gen 955
gen 956
gen 957
mp 323 870 958
intro 959
+ 0 190
= 199 961
imp 962 76
all 963
imp 964 76
imp 965 76
all 966
imp 967 76
+ 17 259
+ 0 262
= 969 970
imp 971 76
all 972
imp 973 76
imp 974 76
all 975
imp 976 76
imp 977 313
spec 255 17 334
spec 978 1 979
+ 293 188
+ 99 0
+ 982 190
= 981 983
imp 984 76
all 985
imp 986 76
imp 987 76
all 988
imp 989 76
+ 261 259
+ 17 0
+ 992 262
= 991 993
imp 994 76
all 995
imp 996 76
imp 997 76
all 998
imp 999 76
+ 99 259
= 1001 970
imp 1002 76
all 1003
imp 1004 76
imp 1005 76
all 1006
imp 1007 76
imp 1000 1008
+ 257 427
+ 261 429
= 1010 1011
imp 1012 76
all 1013
imp 1014 76
imp 1015 76
all 1016
imp 1017 76
imp 1018 437
all 1019
+ 257 473
+ 261 465
= 1021 1022
imp 1023 76
all 1024
imp 1025 76
imp 1026 76
all 1027
imp 1028 76
+ 114 473
+ 99 465
= 1030 1031
imp 1032 76
all 1033
imp 1034 76
imp 1035 76
all 1036
imp 1037 76
imp 1029 1038
all 1039
all 1040
spec 283 17 334
spec 1041 1 1042
spec 1020 0 1043
spec 1009 5 1044
+ 114 99
+ 1046 259
+ 17 262
= 1047 1048
imp 1049 76
all 1050
imp 1051 76
imp 1052 76
all 1053
imp 1054 76
+ 5 0
= 1 992
add0 5
law 1058
refl 1056
law 1060
subst 1057 1056 5 1059 1061
+ 114 262
= 969 1063
imp 1064 76
all 1065
imp 1066 76
imp 1067 76
all 1068
imp 1069 76
refl 8
law 1071
= 271 1048
imp 1073 76
all 1074
imp 1075 76
imp 1076 76
all 1077
imp 1078 76
imp 1079 1070
+ 99 427
= 1081 927
imp 1082 76
all 1083
imp 1084 76
imp 1085 76
all 1086
imp 1087 76
+ 17 427
= 1089 430
imp 1090 76
all 1091
imp 1092 76
imp 1093 76
all 1094
imp 1095 76
imp 1088 1096
all 1097
spec 210 17 334
spec 1098 5 1099
spec 1080 8 1100
mp 301 1101 334
subst 1070 8 8 1072 1102
subst 1055 5 1056 1062 1103
mp 990 1045 1104
mp 968 980 1105
intro 1106
mp 302 334 1107
= 981 200
imp 1109 76
all 1110
imp 1111 76
imp 1112 76
all 1113
imp 1114 76
+ 1046 262
= 969 1116
imp 1117 76
all 1118
imp 1119 76
imp 1120 76
all 1121
imp 1122 76
imp 1055 1123
spec 1098 8 1099
spec 1124 5 1125
+ 114 0
+ 1127 262
= 969 1128
imp 1129 76
all 1130
imp 1131 76
imp 1132 76
all 1133
imp 1134 76
imp 1008 1000
imp 437 1018
all 1137
imp 1038 1029
all 1139
all 1140
spec 288 17 334
spec 1141 1 1142
spec 1138 0 1143
spec 1136 5 1144
imp 313 977
spec 291 17 334
spec 1146 1 1147
mp 230 1148 334
mp 968 1145 1149
subst 1135 8 8 1072 1150
subst 1055 1056 5 1059 1151
mp 1115 1126 1152
intro 1153
mp 303 1108 1154
intro 1155
gen 1156
gen 1157
gen 1158
mp 309 960 1159
intro 1160
= 189 961
imp 1162 76
all 1163
imp 1164 76
imp 1165 76
all 1166
imp 1167 76
* 99 0
+ 17 1169
= 1170 242
imp 1171 76
all 1172
imp 1173 76
spec 1166 0 334
* 17 0
+ 5 1176
+ 0 63
= 1177 1178
spec 1172 1 334
= 1170 1
= 17 1
= 122 1
+ 0 122
= 1 1184
= 1184 1
+ 0 583
spec 3 583 334
= 1184 2
refl 1178
law 1190
subst 1189 63 583 599 1191
subst 1186 1187 583 1188 1192
subst 1185 1178 583 1193 1191
subst 1183 583 1178 1194 599
= 1 122
refl 63
law 1197
subst 1196 63 5 334 1198
subst 1182 63 1178 1195 1199
= 1170 25
mul0 17
law 1202
refl 1177
law 1204
subst 1201 1176 0 1203 1205
subst 1181 1056 5 1059 1206
subst 1181 5 1178 1200 1207
mp 1179 1180 1208
intro 1209
mp 1174 1175 1210
intro 1211
mp 1168 334 1212
intro 1213
gen 1214
mp 252 334 1215
intro 1216
dne 1217
intro 1218
gen 1219
gen 1220
mp 292 1161 1221
intro 1222
+ 99 258
+ 1224 427
+ 99 114
+ 1226 429
= 1225 1227
imp 1228 76
all 1229
imp 1230 76
imp 1231 76
all 1232
imp 1233 76
+ 114 382
+ 1235 473
+ 114 258
+ 1237 465
= 1236 1238
imp 1239 76
all 1240
imp 1241 76
imp 1242 76
all 1243
imp 1244 76
* 382 17
+ 1224 1246
= 1247 1227
imp 1248 76
all 1249
imp 1250 76
spec 1243 5 334
spec 1249 1 334
= 1247 1
+ 17 271
+ 258 1246
+ 99 1256
= 1257 1
+ 17 272
+ 99 428
= 1260 1
* 1 258
+ 1262 261
+ 1226 427
= 1 1264
= 1264 1
+ 261 1262
* 5 382
+ 1226 1268
= 1269 1
+ 1262 99
+ 17 1271
+ 1268 1
+ 99 1273
+ 1268 100
= 1274 1275
+ 114 8
+ 5 115
= 1277 1278
all 1279
spec 34 17 334
spec 1280 1262 1281
spec 1276 99 1282
+ 99 1262
+ 17 1284
+ 114 1268
+ 99 1286
= 1287 100
spec 615 1262 616
refl 1285
law 1290
subst 1288 1284 1271 1289 1291
+ 1226 1
+ 99 115
= 1293 1294
+ 577 1
= 1296 1277
all 1297
spec 23 17 334
spec 1298 99 1299
spec 1295 1262 1300
subst 1270 1285 1272 1292 1301
subst 1270 1272 1263 1283 1302
= 1264 1293
* 1 382
= 429 1305
spec 59 258 334
spec 1306 1 1307
refl 263
law 1309
subst 1304 262 1262 1308 1310
subst 1266 1267 1263 1303 1311
subst 1265 263 1263 1312 1310
= 1260 100
= 428 1
= 428 115
refl 272
law 1317
subst 1316 262 1262 1308 1318
subst 1315 1284 1271 1289 1319
refl 1259
law 1321
subst 1314 272 1271 1320 1322
subst 1261 1272 1263 1283 1323
subst 1261 1263 263 1313 1324
= 1257 100
refl 1255
law 1327
subst 1326 271 272 334 1328
subst 1258 1259 263 1325 1329
* 5 258
+ 1331 257
= 1 1257
+ 1331 114
+ 17 1334
* 17 382
+ 1336 1
+ 99 1337
+ 1336 100
= 1338 1339
spec 1280 1331 1281
spec 1340 114 1341
= 1256 1
+ 114 1331
spec 825 1331 826
= 1256 368
spec 1306 5 1307
refl 271
law 1348
subst 1346 259 1331 1347 1349
subst 1343 1344 1334 1345 1350
subst 1326 271 1334 1351 1328
subst 1258 1335 1332 1342 1352
subst 1333 1255 1332 1353 1328
+ 257 1331
+ 1224 1336
= 1356 1
+ 17 1344
+ 258 1336
+ 99 1359
= 1360 100
refl 1358
law 1362
subst 1361 1344 1334 1345 1363
+ 1224 1
+ 99 368
= 1365 1366
spec 1298 114 1299
spec 1367 1331 1368
subst 1357 1358 1335 1364 1369
subst 1357 1335 1332 1342 1370
= 1247 1365
refl 260
law 1373
subst 1372 259 1331 1347 1374
subst 1254 1355 1332 1371 1375
subst 1254 1332 1255 1354 1376
subst 1254 1255 263 1330 1377
mp 264 1253 1378
intro 1379
mp 1251 1252 1380
intro 1381
mp 1245 334 1382
intro 1383
gen 1384
mp 275 334 1385
intro 1386
dne 1387
mp 1234 334 1388
intro 1389
gen 1390
mp 278 334 1391
intro 1392
dne 1393
intro 1394
gen 1395
gen 1396
gen 1397
gen 1398
mp 289 1223 1399
intro 1400
+ 114 429
= 884 1402
imp 1403 76
all 1404
imp 1405 76
imp 1406 76
all 1407
imp 1408 76
+ 382 473
+ 258 465
= 1410 1411
imp 1412 76
all 1413
imp 1414 76
imp 1415 76
all 1416
imp 1417 76
= 1256 1402
imp 1419 76
all 1420
imp 1421 76
spec 1416 5 334
spec 1420 1 334
= 1255 1259
+ 1 1256
+ 1 428
= 1426 1427
= 1256 428
imp 1428 1429
* 397 99
+ 382 1431
+ 1 1432
= 1433 13
= 1432 5
imp 1434 1435
all 1436
spec 46 271 334
spec 1437 272 1438
spec 1430 17 1439
= 1 1260
subst 1441 1259 1263 1324 1322
subst 1266 1263 1259 1442 1312
subst 1254 263 1259 1443 334
= 1 1247
subst 1445 260 1332 1376 1374
subst 1258 1332 260 1446 1353
subst 1258 260 1259 1444 1447
mp 1425 1440 1448
mp 273 1424 1449
intro 1450
mp 1422 1423 1451
intro 1452
mp 1418 334 1453
intro 1454
gen 1455
mp 266 334 1456
intro 1457
dne 1458
mp 1409 334 1459
intro 1460
gen 1461
mp 269 334 1462
intro 1463
dne 1464
intro 1465
gen 1466
gen 1467
gen 1468
gen 1469
mp 284 1401 1470
intro 1471
= 190 99
imp 1473 76
all 1474
imp 1475 76
+ 99 120
= 190 1477
imp 1478 76
all 1479
imp 1480 76
= 190 120
imp 1482 76
all 1483
imp 1484 76
= 262 577
imp 1486 76
all 1487
imp 1488 76
= 262 114
imp 1490 76
all 1491
imp 1492 76
imp 1489 1493
imp 441 1494
= 429 18
imp 1496 76
all 1497
imp 1498 76
= 429 17
imp 1500 76
all 1501
imp 1502 76
imp 1499 1503
imp 911 1504
all 1505
spec 239 99 334
spec 1506 17 1507
spec 1495 122 1508
= 122 122
spec 1483 5 334
refl 122
law 1512
mp 1510 1511 1513
intro 1514
mp 1485 1509 1515
= 218 241
spec 1479 1 334
= 188 1
= 1 1477
refl 241
law 1521
subst 1520 241 242 334 1522
+ 0 188
= 1 1524
= 1524 1
+ 0 596
spec 3 596 334
= 1524 2
* 1 114
= 190 1530
spec 59 99 334
spec 1531 1 1532
refl 242
law 1534
subst 1529 218 596 1533 1535
subst 1526 1527 596 1528 1536
subst 1525 242 596 1537 1535
subst 1519 596 242 1538 1533
subst 1519 242 241 1523 1539
mp 1517 1518 1540
intro 1541
mp 1481 1516 1542
mp 1476 334 1543
intro 1544
gen 1545
mp 245 334 1546
intro 1547
dne 1548
mp 222 334 1549
intro 1550
gen 1551
mp 248 334 1552
intro 1553
dne 1554
intro 1555
gen 1556
gen 1557
mp 256 1472 1558
intro 1559
+ 5 17
= 218 1561
imp 1562 76
all 1563
imp 1564 76
= 190 17
imp 1566 76
all 1567
imp 1568 76
= 190 18
imp 1570 76
all 1571
imp 1572 76
imp 1573 313
imp 1569 1574
= 262 17
imp 1576 76
all 1577
imp 1578 76
= 262 18
imp 1580 76
all 1581
imp 1582 76
imp 1583 441
imp 1579 1584
all 1585
spec 234 17 334
spec 1586 1 1587
spec 1575 5 1588
mp 230 1589 334
= 25 42
spec 15 5 334
spec 1591 1 1592
subst 313 8 13 1593 334
mp 1565 1590 1594
intro 1595
intro 1596
gen 1597
gen 1598
gen 1599
mp 240 1560 1600
intro 1601
= 190 293
imp 1603 76
all 1604
= 262 99
imp 1606 76
all 1607
imp 1608 76
+ 1046 1
= 1610 114
imp 1611 76
all 1612
imp 1613 76
= 17 0
= 1 99
refl 17
law 1617
subst 1616 17 0 334 1618
spec 79 114 334
subst 911 0 17 1619 1620
intro 1621
= 100 0
imp 1623 76
all 1624
imp 1625 76
spec 216 17 334
+ 0 114
= 1293 1628
imp 1629 76
all 1630
imp 1631 76
+ 0 5
= 1296 1633
imp 1634 76
all 1635
imp 1636 76
= 115 0
imp 1638 76
all 1639
imp 1640 76
imp 1637 1641
+ 802 1
= 1643 18
imp 1644 76
all 1645
imp 1646 76
= 368 17
imp 1648 76
all 1649
imp 1650 76
imp 1647 1651
all 1652
spec 141 17 334
spec 1653 0 1654
spec 1642 99 1655
= 1610 1628
imp 1657 76
all 1658
imp 1659 76
= 1293 1046
imp 1661 76
all 1662
imp 1663 76
+ 1237 1
+ 258 114
= 1665 1666
imp 1667 76
all 1668
imp 1669 76
+ 1666 1
= 1671 5
imp 1672 76
all 1673
imp 1674 76
= 1665 5
imp 1676 76
all 1677
imp 1678 76
imp 1675 1679
imp 1670 1680
+ 0 99
+ 258 382
+ 1683 1
= 1684 17
imp 1685 76
all 1686
imp 1687 76
= 1684 5
imp 1689 76
all 1690
imp 1691 76
imp 95 1692
imp 1688 1693
all 1694
spec 112 261 334
spec 1695 293 1696
spec 1681 1682 1697
= 261 293
= 1226 1
imp 1700 1679
spec 97 261 334
spec 1701 293 1702
= 1 1046
spec 615 17 616
refl 293
law 1706
subst 1704 293 261 1705 1707
mp 1699 1703 1708
mp 1664 1698 1709
= 115 1628
imp 1711 76
all 1712
imp 1713 76
= 1671 258
imp 1715 76
all 1716
imp 1717 76
imp 372 1675
imp 1718 1719
+ 382 258
+ 1721 1
= 1722 17
imp 1723 76
all 1724
imp 1725 76
= 1722 5
imp 1727 76
all 1728
imp 1729 76
imp 95 1730
imp 1726 1731
all 1732
spec 112 293 334
spec 1733 99 1734
spec 1720 1682 1735
mp 1614 1736 334
= 99 1682
= 114 1
imp 1739 372
spec 97 99 334
spec 1740 1682 1741
= 1 1628
spec 3 99 334
refl 1682
law 1745
subst 1743 1682 99 1744 1746
mp 1738 1742 1747
mp 1714 1737 1748
mp 1660 1710 1749
mp 1632 1656 1750
mp 1626 1627 1751
mp 1615 1622 1752
intro 1753
+ 259 1
= 1755 114
imp 1756 76
all 1757
imp 1758 76
= 1610 259
imp 1760 76
all 1761
imp 1762 76
= 1671 1246
imp 1764 76
all 1765
imp 1766 76
+ 1246 1
= 1768 5
imp 1769 76
all 1770
imp 1771 76
imp 1772 1675
imp 1767 1773
spec 1733 190 1734
spec 1774 99 1775
= 293 190
= 1046 1
imp 1778 1675
spec 97 293 334
spec 1779 190 1780
= 1 259
refl 190
law 1783
subst 1782 190 293 334 1784
mp 1777 1781 1785
mp 1763 1776 1786
* 258 17
+ 1788 1
= 1789 114
imp 1790 76
all 1791
imp 1792 76
= 1755 1788
imp 1794 76
all 1795
imp 1796 76
* 382 99
= 1768 1798
imp 1799 76
all 1800
imp 1801 76
+ 1798 1
= 1803 5
imp 1804 76
all 1805
imp 1806 76
imp 1807 1772
imp 1802 1808
+ 1431 1
= 1810 17
imp 1811 76
all 1812
imp 1813 76
= 1810 5
imp 1815 76
all 1816
imp 1817 76
imp 95 1818
imp 1814 1819
all 1820
spec 112 190 334
spec 1821 188 1822
spec 1809 99 1823
= 368 258
imp 1825 76
all 1826
imp 1827 76
= 729 382
imp 1829 76
all 1830
imp 1831 76
= 1768 427
imp 1833 76
all 1834
imp 1835 76
imp 95 1836
imp 1832 1837
+ 397 1
= 1839 397
imp 1840 76
all 1841
imp 1842 76
* 397 17
+ 1844 1
= 1845 473
imp 1846 76
all 1847
imp 1848 76
imp 95 1849
imp 1843 1850
all 1851
+ 497 1
= 1853 99
imp 1854 76
all 1855
imp 1856 76
* 497 17
+ 1858 1
= 1859 122
imp 1860 76
all 1861
imp 1862 76
imp 95 1863
imp 1857 1864
all 1865
all 1866
spec 131 114 334
spec 1867 114 1868
spec 1852 1 1869
spec 1838 5 1870
spec 84 114 334
mp 1828 1871 1872
imp 108 76
= 8 99
imp 1875 76
all 1876
imp 1877 76
imp 1874 1878
spec 173 5 334
spec 1879 1 1880
mp 167 1881 334
mp 171 1873 1882
mp 1797 1824 1883
= 188 99
= 1788 1
imp 1886 1807
spec 97 188 334
spec 1887 99 1888
mp 1885 1889 334
mp 1793 1884 1890
mp 1759 1787 1891
mp 1614 1754 1892
mp 1609 334 1893
intro 1894
= 429 114
imp 1896 76
all 1897
imp 1898 76
spec 1897 1 334
= 1063 1046
+ 1 427
= 1902 614
= 427 114
imp 1903 1904
+ 1 1844
= 1906 13
= 1844 5
imp 1907 1908
all 1909
spec 46 262 334
spec 1910 99 1911
spec 1905 114 1912
= 884 1
+ 1788 262
+ 1798 427
= 1916 1
* 258 25
* 382 133
= 1919 1
= 1919 429
refl 1918
law 1922
subst 1921 25 5 334 1923
subst 1920 259 1046 334 1924
= 1 1919
* 382 100
+ 1798 429
= 1927 1928
* 397 8
+ 473 465
= 1930 1931
all 1932
spec 67 258 334
spec 1933 17 1934
spec 1929 1 1935
subst 1926 1918 1915 1936 1923
subst 1917 1918 1046 1925 1937
= 884 1902
= 1 1798
refl 1788
law 1941
subst 1940 1788 114 334 1942
refl 1063
law 1944
subst 1939 114 1788 1943 1945
subst 1914 1915 1046 1938 1946
mp 1901 1913 1947
mp 1606 1900 1948
intro 1949
mp 1899 334 1950
intro 1951
gen 1952
mp 94 334 1953
intro 1954
dne 1955
mp 1609 334 1956
intro 1957
mp 167 1895 1958
intro 1959
dne 1960
mp 1609 334 1961
intro 1962
gen 1963
mp 1605 334 1964
intro 1965
dne 1966
mp 1569 334 1967
intro 1968
gen 1969
mp 221 334 1970
intro 1971
dne 1972
intro 1973
intro 1974
gen 1975
gen 1976
gen 1977
mp 235 1602 1978
intro 1979
spec 186 1 334
spec 185 0 1981
mp 215 1982 334
spec 89 1 334
mp 89 1983 1984
intro 1985
gen 1986
mp 217 1980 1987
intro 1988
= 1001 1063
imp 1990 76
all 1991
imp 1992 76
imp 1993 76
all 1994
imp 1995 76
+ 258 429
= 428 1997
imp 1998 76
all 1999
imp 2000 76
imp 2001 76
all 2002
imp 2003 76
spec 2002 1 334
= 191 189
spec 1991 5 334
+ 114 1788
= 1 2008
refl 189
law 2010
subst 2009 189 191 334 2011
mp 2006 2007 2012
intro 2013
mp 1993 2005 2014
intro 2015
mp 2004 334 2016
intro 2017
gen 2018
mp 194 334 2019
intro 2020
dne 2021
mp 1996 334 2022
intro 2023
gen 2024
mp 197 334 2025
intro 2026
dne 2027
intro 2028
gen 2029
gen 2030
gen 2031
mp 211 1989 2032
intro 2033
= 144 17
imp 2035 76
all 2036
imp 2037 76
spec 156 5 334
s 99
+ 2040 1
= 2041 17
imp 2042 76
all 2043
imp 2044 76
= 2041 5
imp 2046 76
all 2047
imp 2048 76
imp 95 2049
imp 2045 2050
s 114
+ 2052 1
= 2053 17
imp 2054 76
all 2055
imp 2056 76
= 2053 5
imp 2058 76
all 2059
imp 2060 76
imp 95 2061
imp 2057 2062
all 2063
spec 112 6 334
spec 2064 1 2065
spec 2051 5 2066
imp 1182 76
imp 2068 2049
imp 108 2069
spec 182 5 334
spec 2070 1 2071
mp 95 2072 334
mp 175 2073 334
mp 179 2067 2074
mp 171 2075 334
mp 2038 2039 2076
intro 2077
dne 2078
intro 2079
intro 2080
gen 2081
gen 2082
mp 187 2034 2083
intro 2084
spec 165 1 334
mp 159 2086 334
= 2053 99
imp 2088 76
all 2089
imp 2090 76
spec 2089 1 334
+ 2052 5
= 2093 1
= 1 871
refl 133
law 2096
subst 2095 133 17 334 2097
subst 1616 17 133 2098 1618
= 2093 115
= 1 17
refl 5
law 2102
subst 2101 5 160 334 2103
s 0
+ 2105 587
+ 99 160
+ 114 6
= 1 2108
= 2108 1
+ 2105 1
+ 99 2111
+ 2105 5
+ 114 2113
= 2114 1
+ 2105 100
+ 2105 577
= 2117 2111
refl 2116
law 2119
subst 2118 100 587 617 2120
+ 114 2111
+ 2105 115
= 2122 2123
+ 258 8
+ 5 368
= 2125 2126
all 2127
spec 34 99 334
spec 2128 2105 2129
spec 2124 1 2130
subst 2115 2116 2106 2121 2131
= 2108 115
= 6 1
+ 1 2105
spec 15 1 334
spec 14 2105 2136
+ 5 2105
= 1 2138
= 2138 1
+ 1 0
s 2141
s 1056
= 2143 160
add0 1
law 2145
refl 2142
law 2147
subst 2144 2141 1 2146 2148
addS 1 0
law 2150
subst 2140 2142 160 2149 2151
refl 2135
law 2153
subst 2139 2135 160 2152 2154
subst 2134 2135 2111 2137 2155
refl 2107
law 2157
subst 2133 160 2111 2156 2158
subst 2110 2112 2106 2132 2159
subst 2109 2107 2106 2160 2158
+ 2105 99
+ 2162 1
+ 2105 114
+ 2164 5
= 2165 1
+ 2164 1
= 2167 2123
+ 2113 1
+ 2105 8
= 2169 2170
all 2171
spec 23 2105 334
spec 2172 99 2173
spec 2168 1 2174
subst 2166 2116 2106 2121 2175
= 2093 13
= 2052 1
+ 99 2105
spec 615 2105 616
+ 114 2105
= 1 2181
= 2181 1
s 982
s 1127
= 2185 160
add0 99
law 2187
refl 2184
law 2189
subst 2186 982 99 2188 2190
addS 99 0
law 2192
subst 2183 2184 2040 2191 2193
refl 2179
law 2195
subst 2182 2179 2040 2194 2196
subst 2178 2179 2162 2180 2197
refl 2041
law 2199
subst 2177 2040 2162 2198 2200
subst 2094 2163 2106 2176 2201
subst 2094 2106 2107 2161 2202
subst 2100 160 5 2104 2203
subst 2094 133 17 2099 2204
mp 2042 2092 2205
intro 2206
mp 2091 334 2207
intro 2208
gen 2209
mp 163 2087 2210
intro 2211
dne 2212
mp 2045 334 2213
intro 2214
= 99 1
= 99 100
= 1 5
refl 1
law 2219
subst 2218 1 0 334 2220
= 1 982
add0 17
law 2223
refl 992
law 2225
subst 2222 992 17 2224 2226
subst 2217 0 1 2221 2227
subst 2216 25 5 334 2228
mp 37 334 2229
intro 2230
dne 2231
mp 2045 334 2232
intro 2233
mp 159 2215 2234
intro 2235
dne 2236
mp 2045 334 2237
intro 2238
gen 2239
mp 94 334 2240
intro 2241
dne 2242
intro 2243
intro 2244
gen 2245
gen 2246
mp 183 2085 2247
intro 2248
imp 179 76
= 8 143
imp 2251 76
all 2252
imp 2253 76
imp 2250 2254
all 2255
imp 173 2256
all 2257
imp 89 76
imp 2259 215
all 2260
ind 173
mp 89 334 1984
intro 2263
dne 2264
intro 2265
gen 2266
mp 2261 2262 2267
= 25 2040
imp 2269 76
all 2270
imp 2271 76
= 8 2052
imp 2273 76
all 2274
imp 2275 76
spec 150 1 334
spec 149 17 2277
= 115 5
imp 2279 76
all 2280
imp 2281 76
imp 2282 76
= 8 114
imp 2284 76
all 2285
imp 2286 76
imp 2283 2287
spec 2288 1 334
= 2053 6
imp 2290 76
all 2291
imp 2292 76
imp 2282 2293
spec 150 17 334
spec 2294 1 2295
mp 108 2296 334
subst 2061 160 5 2104 2297
mp 2045 334 2298
intro 2299
mp 1874 2289 2300
mp 1878 2278 2301
subst 2276 160 5 2104 2302
mp 2272 334 2303
intro 2304
gen 2305
mp 163 2087 2306
intro 2307
dne 2308
mp 2254 334 2309
intro 2310
= 8 2040
imp 2312 76
all 2313
imp 2314 76
spec 89 6 334
subst 2315 0 1 2221 2316
mp 2254 334 2317
intro 2318
mp 159 2311 2319
intro 2320
dne 2321
intro 2322
gen 2323
intro 2324
gen 2325
mp 2258 2268 2326
mp 174 2249 2327
intro 2328
= 160 0
imp 2330 76
= 6 160
imp 2332 76
all 2333
imp 2334 76
imp 2331 2335
imp 165 2336
all 2337
= 0 0
imp 2339 76
= 0 160
imp 2341 76
all 2342
imp 2343 76
imp 2340 2344
ind 165
refl 0
law 2347
mp 2339 334 2348
intro 2349
dne 2350
intro 2351
mp 2345 2346 2352
= 160 160
spec 2333 1 334
refl 160
law 2356
mp 2354 2355 2357
intro 2358
intro 2359
intro 2360
gen 2361
mp 2338 2353 2362
mp 166 2329 2363
intro 2364
nz 1
law 2366
+ 5 160
= 2368 1056
+ 1 6
= 2370 2141
= 6 0
imp 2371 2372
+ 1 143
= 2374 13
= 143 5
imp 2375 2376
all 2377
spec 46 160 334
spec 2378 0 2379
spec 2373 5 2380
+ 17 6
= 2382 1
+ 143 5
= 2384 1
subst 2385 5 1056 1062 334
+ 2105 13
= 1 2384
+ 2105 17
+ 2389 5
= 2390 1
+ 2105 18
= 2392 2111
refl 2170
law 2394
subst 2393 8 13 1593 2395
+ 2389 1
+ 2105 25
= 2397 2398
spec 2172 5 2173
spec 2399 1 2400
subst 2391 2170 2387 2396 2401
= 2384 13
= 143 1
spec 1591 2105 1592
+ 17 2105
= 1 2406
= 2406 1
s 992
= 2409 160
refl 2143
law 2411
subst 2410 1056 5 1059 2412
addS 5 0
law 2414
subst 2408 2143 6 2413 2415
refl 2138
law 2417
subst 2407 2138 6 2416 2418
subst 2404 2138 2113 2405 2419
refl 7
law 2421
subst 2403 6 2113 2420 2422
subst 2385 2169 2387 2402 2423
subst 2388 7 2387 2424 2422
+ 5 2111
+ 17 2113
= 2427 1
+ 17 2111
= 2429 2398
+ 99 8
+ 5 100
= 2431 2432
all 2433
spec 34 5 334
spec 2434 2105 2435
spec 2430 1 2436
subst 2428 2170 2387 2396 2437
= 2382 25
refl 2368
law 2440
subst 2439 160 2111 2156 2441
subst 2383 2426 2387 2438 2442
subst 2383 2387 7 2425 2443
subst 2383 7 1056 2386 2444
mp 2369 2381 2445
mp 2330 2367 2446
mp 76 334 2447
intro 2448
gen 2449
mp 154 334 2450
intro 2451
dne 2452
intro 2453
gen 2454
mp 157 2365 2455
intro 2456
= 2041 143
imp 2458 76
all 2459
imp 2460 76
spec 2459 1 334
+ 2040 5
= 2463 160
subst 2101 5 25 938 2103
= 2463 1
+ 2105 42
s 25
s 133
= 1 2469
= 2469 1
+ 42 2105
+ 5 99
+ 2473 2105
= 2474 1
+ 1 2389
= 2426 2170
spec 34 1 334
spec 33 2105 2478
spec 2477 17 2479
+ 1 2406
+ 5 2179
= 2482 8
= 100 587
spec 15 17 334
spec 2484 2105 2485
refl 2481
law 2487
subst 2483 2406 2389 2486 2488
+ 2473 1
= 2490 2432
spec 23 1 334
spec 22 17 2492
spec 2491 2105 2493
subst 2475 2481 2476 2489 2494
subst 2475 2476 2467 2480 2495
s 42
= 1 2474
+ 42 0
s 2499
+ 2473 0
s 2501
= 2502 160
add0 42
law 2504
refl 2500
law 2506
subst 2503 2499 42 2505 2507
addS 42 0
law 2509
subst 2475 2500 2497 2508 2510
refl 2472
law 2512
subst 2498 2472 2497 2511 2513
= 2469 160
spec 2484 1 2485
refl 2468
law 2517
subst 2515 25 42 2516 2518
subst 2471 2497 2472 2514 2519
subst 2471 2472 2467 2496 2520
subst 2470 2468 2467 2521 2518
+ 2162 5
= 2523 1
+ 2105 133
= 2525 2111
refl 2398
law 2527
subst 2526 25 42 2516 2528
= 2163 2116
spec 2172 17 2173
spec 2530 1 2531
subst 2524 2398 2467 2529 2532
= 2463 13
= 2040 1
= 1 2179
= 2179 1
= 2184 160
refl 2409
law 2539
subst 2538 992 17 2224 2540
addS 17 0
law 2542
subst 2537 2409 143 2541 2543
refl 2406
law 2545
subst 2536 2406 143 2544 2546
subst 2535 2406 2389 2486 2547
refl 144
law 2549
subst 2534 143 2389 2548 2550
subst 2466 2397 2467 2533 2551
subst 2466 2467 2468 2522 2552
subst 2464 25 5 2465 2553
mp 145 2462 2554
intro 2555
mp 2461 334 2556
intro 2557
gen 2558
mp 94 334 2559
intro 2560
dne 2561
intro 2562
gen 2563
gen 2564
mp 151 2457 2565
intro 2566
spec 117 1 334
+ 100 5
= 2569 18
= 1296 100
= 577 99
imp 2571 2572
+ 885 1
= 2574 8
= 885 5
imp 2575 2576
all 2577
spec 40 100 334
spec 2578 17 2579
spec 2573 5 2580
+ 577 17
= 2582 1
+ 1 2473
+ 871 5
= 1 2585
= 2585 1
+ 257 5
= 2588 1
+ 5 587
spec 2434 1 2435
spec 32 99 2591
+ 17 577
= 2593 25
refl 2432
law 2595
subst 2594 100 587 617 2596
+ 257 1
+ 17 115
= 2598 2599
= 134 2431
all 2601
spec 23 5 334
spec 2602 99 2603
spec 2600 1 2604
subst 2589 2432 2590 2597 2605
subst 2589 2590 2584 2592 2606
= 2585 13
spec 615 5 616
refl 134
law 2610
subst 2608 133 2473 2609 2611
subst 2587 2490 2584 2607 2612
subst 2586 134 2584 2613 2611
+ 587 5
+ 589 17
= 2616 1
+ 1 133
+ 5 871
= 2619 8
refl 2618
law 2621
subst 2620 133 2473 2609 2622
+ 589 1
= 2624 1278
spec 22 99 2492
spec 2625 5 2626
subst 2617 2618 2584 2623 2627
= 2582 42
refl 2569
law 2630
subst 2629 100 587 617 2631
subst 2583 2615 2584 2628 2632
subst 2583 2584 134 2614 2633
subst 2583 134 18 334 2634
mp 2570 2581 2635
mp 101 2568 2636
intro 2637
mp 119 334 2638
intro 2639
gen 2640
mp 137 334 2641
intro 2642
dne 2643
intro 2644
gen 2645
gen 2646
gen 2647
mp 142 2567 2648
intro 2649
* 258 99
+ 2651 1
= 2652 120
imp 2653 76
all 2654
imp 2655 76
* 382 114
+ 2657 1
= 2658 2651
imp 2659 76
all 2660
imp 2661 76
* 5 99
+ 2663 190
+ 2651 2664
= 2665 120
spec 2660 2664 334
+ 490 57
+ 2657 2668
= 2669 596
= 1 258
+ 382 17
= 1 2672
refl 802
law 2674
subst 2673 802 114 334 2675
refl 114
law 2677
subst 2671 114 802 2676 2678
* 2672 5
+ 490 2680
+ 2657 2681
* 2672 1
= 2682 2683
= 1 577
refl 100
law 2686
subst 2685 100 17 334 2687
subst 1616 17 100 2688 1618
= 2682 1
+ 2663 494
+ 1262 2691
+ 57 2692
* 802 100
* 2672 577
= 1 2695
= 2695 1
* 812 587
+ 17 382
* 2699 589
= 2700 1
+ 57 2663
+ 1262 494
+ 2702 2703
* 5 17
+ 2705 490
+ 1268 475
+ 2706 2707
= 2708 1
+ 2663 2703
+ 57 2710
+ 490 2707
+ 2705 2712
+ 2705 1
= 2713 2714
+ 490 1273
+ 490 1
+ 1268 2717
= 2716 2718
+ 494 8
+ 5 762
= 2720 2721
all 2722
spec 34 2663 334
spec 2723 1262 2724
spec 2719 494 2725
refl 2711
law 2727
subst 2715 2710 2692 2726 2728
+ 2706 1
+ 2705 2717
= 2730 2731
+ 488 5
+ 2733 1
+ 488 8
= 2734 2735
all 2736
spec 23 57 334
spec 2737 2663 2738
spec 2732 2703 2739
subst 2709 2711 2693 2729 2740
* 5 587
* 258 587
+ 2742 2743
* 17 589
* 382 589
+ 2745 2746
= 2747 1
+ 2702 2743
+ 2706 2746
= 2750 2730
= 2746 1
+ 262 2651
+ 427 2657
= 2754 1
+ 1262 2651
+ 1268 2657
= 2757 1273
spec 1306 99 1307
refl 2756
law 2760
subst 2758 2651 494 2759 2761
+ 1 2657
= 2754 2763
refl 2753
law 2765
subst 2764 262 1262 1308 2766
subst 2755 2756 2703 2762 2767
* 382 8
+ 427 429
= 2769 2770
spec 1933 1 1934
spec 2771 99 2772
subst 2752 2753 2703 2768 2773
refl 2749
law 2775
subst 2751 2743 2703 2774 2776
+ 1 2746
= 2747 2778
= 2745 1
+ 52 2663
+ 62 490
+ 1 490
= 2782 2783
= 63 583
spec 59 5 334
spec 2785 1 2786
refl 2781
law 2788
subst 2784 52 57 2787 2789
all 605
spec 67 5 334
spec 2791 1 2792
spec 65 99 2793
subst 2780 2781 2702 2790 2794
refl 2744
law 2796
subst 2779 2742 2702 2795 2797
subst 2748 2749 2704 2777 2798
* 2699 1
+ 63 429
= 2800 2801
* 133 1
+ 218 52
= 2803 2804
all 2805
spec 73 5 334
spec 2806 258 2807
spec 2802 587 2808
subst 2701 2744 2704 2799 2809
subst 2701 2704 2693 2741 2810
* 812 100
* 2699 577
= 2813 2800
refl 2812
law 2815
subst 2814 100 587 617 2816
* 1 577
= 2695 2818
+ 1 382
= 729 2820
spec 15 258 334
spec 2821 5 2822
refl 2694
law 2824
subst 2819 802 812 2823 2825
subst 2697 2812 2698 2817 2826
subst 2697 2698 2693 2811 2827
subst 2696 2694 2693 2828 2825
+ 1262 2663
+ 57 2830
+ 494 2831
+ 1268 490
+ 2705 2833
+ 475 2834
= 2835 1
+ 494 2830
+ 57 2837
+ 475 2833
+ 2705 2839
= 2840 2714
= 2839 1
+ 494 2663
+ 1262 2843
+ 475 490
+ 1268 2845
= 2846 1273
+ 1 475
= 778 2848
spec 15 494 334
spec 2849 2663 2850
refl 2844
law 2852
subst 2847 2843 2691 2851 2853
+ 475 1273
+ 1268 778
= 2855 2856
+ 500 8
+ 500 1
+ 5 2859
= 2858 2860
all 2861
spec 34 494 334
spec 2862 1262 2863
spec 2857 2663 2864
subst 2842 2844 2692 2854 2865
refl 2838
law 2867
subst 2841 2837 2692 2866 2868
+ 475 2714
+ 2705 778
= 2870 2871
spec 2862 57 2863
spec 2872 2830 2873
subst 2836 2838 2693 2869 2874
* 802 1
+ 2663 2876
+ 494 2877
+ 475 2681
= 2879 778
= 2681 1
+ 57 1262
+ 2663 2882
+ 2705 1268
+ 490 2884
= 2885 1
+ 2663 1262
+ 57 2887
+ 490 1268
+ 2705 2889
= 2890 2714
= 2717 2783
spec 15 2663 334
spec 2892 1262 2893
refl 2888
law 2895
subst 2891 2887 2830 2894 2896
+ 490 2714
= 2898 2731
spec 2723 57 2724
spec 2899 1262 2900
subst 2886 2888 2831 2897 2901
= 2681 2717
= 2680 1
* 812 1
* 2699 5
= 2906 1
+ 52 262
+ 62 427
= 2909 1
+ 57 262
+ 2705 427
= 2912 2714
refl 2911
law 2914
subst 2913 262 1262 1308 2915
= 2909 1902
refl 2908
law 2918
subst 2917 52 57 2787 2919
subst 2910 2911 2882 2916 2920
spec 2802 1 2808
subst 2907 2908 2882 2921 2922
= 2680 57
refl 2876
law 2925
subst 2924 802 812 2823 2926
subst 2904 2905 2882 2923 2927
refl 2877
law 2929
subst 2903 2876 2882 2928 2930
subst 2881 2883 2831 2902 2931
refl 2878
law 2933
subst 2880 2877 2831 2932 2934
+ 1 2681
= 2682 2936
+ 2651 2877
refl 2938
law 2939
subst 2937 2651 494 2759 2940
subst 2690 2878 2832 2935 2941
subst 2690 2832 2693 2875 2942
subst 2690 2693 2694 2829 2943
subst 2684 100 17 2689 2944
subst 2670 802 114 2679 2945
mp 2666 2667 2946
intro 2947
mp 2662 334 2948
intro 2949
gen 2950
mp 103 334 2951
intro 2952
dne 2953
mp 2656 334 2954
intro 2955
gen 2956
mp 118 334 2957
intro 2958
dne 2959
intro 2960
intro 2961
gen 2962
gen 2963
gen 2964
gen 2965
mp 132 2650 2966
intro 2967
= 115 17
imp 2969 76
all 2970
imp 2971 76
= 368 99
imp 2973 76
all 2974
imp 2975 76
= 1277 17
spec 2974 8 334
+ 258 18
= 2979 1
= 2979 13
= 1 114
= 1 885
refl 577
law 2984
subst 2983 577 99 334 2985
refl 99
law 2987
subst 2982 99 577 2986 2988
+ 1 589
+ 885 5
= 1 2991
= 2991 1
+ 17 258
+ 2994 5
= 2995 1
+ 5 614
spec 32 114 2591
+ 17 802
= 2999 25
refl 1278
law 3001
subst 3000 115 614 827 3002
+ 2994 1
+ 17 368
= 3004 3005
spec 2602 114 2603
spec 3006 1 3007
subst 2996 1278 2997 3003 3008
subst 2996 2997 2990 2998 3009
= 2991 13
spec 825 5 826
refl 1296
law 3013
subst 3011 577 589 3012 3014
subst 2993 2624 2990 3010 3015
subst 2992 1296 2990 3016 3014
+ 114 13
+ 258 1561
= 3019 1
+ 1 577
+ 5 885
= 3022 8
refl 3021
law 3024
subst 3023 577 589 3012 3025
+ 382 8
+ 5 729
= 3027 3028
all 3029
spec 34 114 334
spec 3030 1 3031
spec 2127 5 3032
subst 3020 3021 2990 3026 3033
= 2979 368
refl 1277
law 3036
subst 3035 8 13 1593 3037
subst 2980 3018 2990 3034 3038
subst 2980 2990 1296 3017 3039
subst 2981 577 99 2989 3040
subst 2980 100 17 2689 3041
mp 2977 2978 3042
intro 3043
mp 2976 334 3044
intro 3045
gen 3046
mp 103 334 3047
intro 3048
dne 3049
mp 2972 334 3050
intro 3051
gen 3052
mp 103 334 3053
intro 3054
dne 3055
intro 3056
intro 3057
gen 3058
gen 3059
gen 3060
mp 113 2968 3061
intro 3062
= 1056 1
spec 93 0 334
= 992 1
subst 3066 5 1 334 1059
mp 3064 3065 3067
intro 3068
intro 3069
gen 3070
gen 3071
mp 98 3063 3072
intro 3073
spec 87 1 334
spec 3 1 334
mp 3 3075 3076
intro 3077
gen 3078
mp 90 3074 3079
intro 3080
= 2141 1
spec 82 0 334
mp 3082 3083 2146
intro 3084
gen 3085
mp 85 3081 3086
intro 3087
* 1 0
= 3089 0
spec 77 0 334
mul0 1
law 3092
mp 3090 3091 3093
intro 3094
gen 3095
mp 80 3088 3096
intro 3097
* 293 5
= 3099 1
* 1 18
* 5 293
= 3102 1
+ 583 57
+ 2663 2705
= 3105 1
+ 63 57
+ 122 2705
+ 122 1
= 3108 3109
spec 59 1 334
spec 58 5 3111
refl 3107
law 3113
subst 3110 57 52 3112 3114
+ 1 2705
= 3105 3116
spec 58 17 3111
refl 3104
law 3119
subst 3117 583 63 3118 3120
subst 3106 3107 70 3115 3121
* 5 100
+ 2663 52
= 3123 3124
spec 67 1 334
spec 66 17 3126
spec 3125 5 3127
subst 3103 3104 70 3122 3128
* 293 1
* 1 293
= 3130 3131
spec 59 18 334
spec 3132 1 3133
subst 3100 3101 70 3129 3134
gen 3135
gen 3136
gen 3137
mp 74 3098 3138
intro 3139
* 17 2368
* 17 160
+ 62 3142
= 3141 3143
imp 65 3144
all 3145
* 5 2141
* 5 0
+ 52 3148
= 3147 3149
ind 65
* 17 1056
= 3152 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 3156 3157
= 1 1176
mul0 5
law 3160
refl 3148
law 3162
subst 3159 3148 0 3161 3163
refl 3155
law 3165
subst 3158 0 3148 3164 3166
= 1 3156
add0 52
law 3169
subst 3168 3155 52 3170 3166
subst 3154 3155 3149 3167 3171
= 3152 63
refl 3147
law 3174
subst 3173 2141 1 2146 3175
subst 3153 52 3149 3172 3176
mp 3150 3151 3177
* 99 2382
= 3179 1
* 17 9
s 18
* 99 3182
= 3183 1
+ 61 17
* 99 18
+ 3186 99
= 3187 1
+ 64 17
* 99 17
+ 3190 122
+ 3191 99
= 3192 1
+ 63 17
+ 62 3194
+ 122 99
+ 3190 3196
+ 3190 1
= 3197 3198
* 99 6
= 1 3200
mulS 17 1
law 3202
refl 3142
law 3204
subst 3201 3142 3194 3203 3205
refl 3195
law 3207
subst 3199 3194 3142 3206 3208
+ 3191 1
+ 3190 3109
= 3210 3211
* 114 99
+ 3213 5
+ 3214 1
+ 3213 8
= 3215 3216
all 3217
spec 23 62 334
spec 3218 63 3219
spec 3212 17 3220
subst 3193 3195 3143 3209 3221
= 3187 587
refl 3185
law 3224
subst 3223 61 64 334 3225
subst 3188 3189 3143 3222 3226
mulS 17 8
law 3228
subst 3184 3185 3143 3227 3229
= 3179 218
addS 5 1
law 3232
refl 3141
law 3234
subst 3231 2368 9 3233 3235
subst 3180 3181 3143 3230 3236
intro 3237
gen 3238
mp 3146 3178 3239
gen 3240
gen 3241
mp 68 3140 3242
intro 3243
* 5 160
* 160 5
= 3245 3246
imp 58 3247
all 3248
= 3089 48
ind 58
= 3148 1
* 0 5
= 1 3253
spec 49 1 334
refl 48
law 3256
subst 3254 48 0 3255 3257
subst 3252 0 48 3258 3093
mp 3250 3251 3259
* 17 6
= 3261 1
+ 52 5
+ 62 17
= 3264 1
+ 57 5
* 6 17
= 1 3267
spec 55 1 334
spec 54 5 3269
refl 3246
law 3271
subst 3268 3246 3266 3270 3272
= 3264 42
refl 3263
law 3275
subst 3274 52 57 334 3276
subst 3265 3266 3246 3273 3277
mulS 5 1
law 3279
subst 3262 3263 3246 3278 3280
intro 3281
gen 3282
mp 3249 3260 3283
gen 3284
mp 60 3244 3285
intro 3286
* 6 160
+ 3245 160
= 3288 3289
imp 54 3290
all 3291
* 160 0
+ 3089 0
= 3293 3294
ind 54
* 6 0
= 3297 1
= 0 1
+ 3148 0
= 1 3300
add0 3089
law 3302
refl 3294
law 3304
subst 3301 3294 3089 3303 3305
= 1 3148
refl 3089
law 3308
subst 3307 3089 0 3093 3309
subst 3299 3089 3294 3306 3310
mul0 160
law 3312
subst 3298 0 3294 3311 3313
mp 3295 3296 3314
* 143 6
= 3316 1
+ 51 6
* 143 5
+ 3319 143
= 3320 1
+ 53 6
+ 62 5
+ 3323 143
= 3324 1
+ 53 5
s 3326
+ 3323 17
s 3328
= 3329 1
+ 3263 1
s 3331
+ 3264 5
s 3333
= 3334 1
+ 3263 160
+ 3264 6
= 3337 2370
= 1 3261
refl 3245
law 3340
subst 3339 3245 3263 3280 3341
refl 3336
law 3343
subst 3338 3263 3245 3342 3344
= 1 3337
addS 3263 1
law 3347
subst 3346 3336 3332 3348 3344
subst 3335 3336 3289 3345 3349
= 3329 160
+ 3323 1
+ 3157 5
= 3352 3353
+ 3190 5
+ 3355 1
+ 3198 5
= 3356 3357
all 3358
spec 29 52 334
spec 3359 1 3360
spec 3354 5 3361
refl 3327
law 3363
subst 3351 3326 3331 3362 3364
subst 3330 3332 3289 3350 3365
addS 53 5
law 3367
subst 3325 3327 3289 3366 3368
= 3320 2374
refl 3318
law 3371
subst 3370 51 53 334 3372
subst 3321 3322 3289 3369 3373
mulS 6 1
law 3375
subst 3317 3318 3289 3374 3376
intro 3377
gen 3378
mp 3292 3315 3379
gen 3380
mp 56 3287 3381
intro 3382
* 0 160
= 3384 0
imp 49 3385
all 3386
* 0 0
= 3388 0
ind 49
mul0 0
law 3391
mp 3389 3390 3392
* 0 6
= 3394 1
+ 48 0
+ 3253 0
= 3397 1
add0 48
law 3399
subst 3398 48 0 334 3400
mulS 0 1
law 3402
subst 3395 3396 0 3401 3403
intro 3404
gen 3405
mp 3387 3393 3406
mp 50 3383 3407
intro 3408
= 100 25
= 99 17
imp 3410 3411
= 115 8
= 114 5
imp 3413 3414
all 3415
spec 40 17 334
spec 3416 5 3417
spec 3412 1 3418
= 133 1
= 2473 1
spec 14 5 2136
subst 3421 13 8 3422 334
subst 3420 42 8 3423 2516
mp 36 3419 3424
intro 3425
gen 3426
gen 3427
gen 3428
mp 47 3409 3429
intro 3430
+ 17 160
= 3432 2368
imp 3433 37
imp 38 3434
all 3435
= 1056 2141
imp 3437 91
ind 38
subst 3066 2141 1 2146 334
subst 1182 1056 1 3440 1062
intro 3441
mp 3438 3439 3442
= 2468 9
inj 25 8
law 3445
+ 99 6
= 3447 1
subst 3448 2368 9 3233 334
= 1 3447
addS 17 1
law 3451
refl 3432
law 3453
subst 3450 3432 2468 3452 3454
subst 2471 3432 9 3449 3455
mp 3444 3446 3456
mp 36 334 3457
intro 3458
intro 3459
gen 3460
mp 3436 3443 3461
gen 3462
gen 3463
mp 41 3431 3464
intro 3465
+ 99 18
= 3467 1
+ 293 5
= 3469 1
+ 1561 1
+ 261 1
+ 17 100
= 3472 3473
spec 2602 17 2603
spec 3474 1 3475
= 3469 13
spec 2484 5 2485
refl 19
law 3479
subst 3477 18 1561 3478 3480
subst 3470 3471 31 3476 3481
= 1 3469
+ 293 1
+ 99 25
= 3484 3485
spec 1298 5 1299
spec 3486 1 3487
subst 3483 19 20 3488 3480
subst 3468 19 31 3482 3489
gen 3490
gen 3491
gen 3492
mp 35 3466 3493
intro 3494
+ 17 13
+ 133 17
= 1 3497
spec 1298 1 1299
spec 2601 5 3499
refl 26
law 3501
subst 3498 26 3496 3500 3502
= 3467 100
refl 20
law 3505
subst 3504 8 13 1593 3506
subst 3468 3496 26 3503 3507
subst 3470 20 26 3508 3488
gen 3509
gen 3510
gen 3511
mp 30 3495 3512
intro 3513
+ 18 160
+ 17 2368
= 3515 3516
imp 21 3517
all 3518
+ 8 0
+ 5 2141
= 3520 3521
ind 21
+ 18 0
= 3524 1
= 18 25
= 1 1056
refl 2141
law 3528
subst 3527 2141 1 2146 3529
subst 3526 1 2141 3530 1072
add0 8
law 3532
subst 3525 8 3521 3531 3533
mp 3522 3523 3534
+ 293 6
= 3536 1
s 19
s 3469
= 3539 1
s 20
s 3467
= 3542 1
+ 17 9
+ 99 3182
= 3545 100
= 1 2382
subst 3547 2368 9 3233 2441
refl 3544
law 3549
subst 3546 9 2368 3548 3550
= 1 3545
addS 17 8
law 3553
subst 3552 3544 3541 3554 3550
subst 3543 3544 3516 3551 3555
= 3539 160
refl 3538
law 3558
subst 3557 19 20 334 3559
subst 3540 3541 3516 3556 3560
addS 18 1
law 3562
subst 3537 3538 3516 3561 3563
intro 3564
gen 3565
mp 3519 3535 3566
gen 3567
gen 3568
mp 24 3514 3569
intro 3570
+ 160 5
= 2368 3572
imp 14 3573
all 3574
= 2141 2
ind 14
= 1 1633
refl 2
law 3579
subst 3578 2 1 3076 3580
subst 3064 1 2 3581 2146
mp 3576 3577 3582
= 3182 1
s 13
+ 6 17
= 1 3586
spec 11 1 334
spec 10 5 3588
refl 3572
law 3590
subst 3587 3572 3585 3589 3591
= 3182 160
refl 9
law 3594
subst 3593 8 13 334 3595
subst 3584 3585 3572 3592 3596
subst 2383 9 3572 3597 3233
intro 3598
gen 3599
mp 3575 3583 3600
gen 3601
mp 16 3571 3602
intro 3603
+ 6 160
s 2368
= 3605 3606
imp 10 3607
all 3608
+ 160 0
= 3610 2142
ind 10
+ 6 0
= 3613 1
subst 2332 1 2141 3530 2357
add0 160
law 3616
subst 3614 160 2142 3615 3617
mp 3611 3612 3618
+ 143 6
= 3620 1
s 7
s 2384
= 3623 1
s 9
s 3182
= 3626 160
refl 3625
law 3628
subst 3627 9 2368 3548 3629
= 3623 160
refl 3622
law 3632
subst 3631 7 9 334 3633
subst 3624 3625 3606 3630 3634
addS 6 1
law 3636
subst 3621 3622 3606 3635 3637
intro 3638
gen 3639
mp 3609 3619 3640
gen 3641
mp 12 3604 3642
intro 3643
+ 0 160
= 3645 160
imp 3 3646
all 3647
+ 0 0
= 3649 0
ind 3
add0 0
law 3652
mp 3650 3651 3653
+ 0 6
= 3655 1
s 2
s 1633
= 3658 160
refl 3657
law 3660
subst 3659 2 1 334 3661
addS 0 1
law 3663
subst 3656 3657 160 3662 3664
intro 3665
gen 3666
mp 3648 3654 3667
mp 4 3644 3668"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n3 * n1) + (n0 * n5)) = ((n3 * n2) + (n0 * n6))) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n0 * n6) = (n3 * n5)) → False)) → False) → ((∀ n6 : Nat, (((n4 * n6) = n5) → False)) → False))) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n1 + (n4 * n5)) = (n2 + (n4 * n6))) → False)) → False) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((n3 * n1) + (n0 * n5)) = ((n3 * n2) + (n0 * n6))))) → ((∀ n5 : Nat, ((∃ n6 : Nat, ((n0 * n6) = (n3 * n5))) → (∃ n6 : Nat, ((n4 * n6) = n5)))) → (∃ n5 : Nat, (∃ n6 : Nat, ((n1 + (n4 * n5)) = (n2 + (n4 * n6)))))))))))) :=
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
