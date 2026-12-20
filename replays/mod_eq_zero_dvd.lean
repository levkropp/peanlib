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
v n3
v n1
* 1 2
+ 0 3
z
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
* 0 6
= 17 2
imp 18 10
all 19
imp 20 10
imp 16 21
all 22
all 23"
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
hyp
* 114 1
= 226 99
imp 227 76
all 228
imp 229 76
+ 99 120
= 226 231
imp 232 76
all 233
imp 234 76
= 226 120
imp 236 76
all 237
imp 238 76
v n5
* 240 1
= 241 5
imp 242 76
all 243
imp 244 76
+ 114 5
= 241 246
imp 247 76
all 248
imp 249 76
= 241 114
imp 251 76
all 252
imp 253 76
imp 250 254
imp 245 255
v n6
* 257 1
= 258 5
imp 259 76
all 260
imp 261 76
= 258 18
imp 263 76
all 264
imp 265 76
= 258 17
imp 267 76
all 268
imp 269 76
imp 266 270
imp 262 271
all 272
spec 215 99 225
spec 273 17 274
spec 256 122 275
= 122 122
spec 237 5 225
refl 122
law 279
mp 277 278 280
intro 281
mp 239 276 282
= 194 217
spec 233 1 225
* 114 5
= 286 1
= 1 231
refl 217
law 289
subst 288 217 218 225 290
* 1 99
+ 0 286
= 1 293
= 293 1
+ 0 292
spec 3 292 225
= 293 2
* 1 114
= 226 299
spec 59 99 225
spec 300 1 301
refl 218
law 303
subst 298 194 292 302 304
subst 295 296 292 297 305
subst 294 218 292 306 304
subst 287 292 218 307 302
subst 287 218 217 291 308
mp 284 285 309
intro 310
mp 235 283 311
mp 230 225 312
intro 313
gen 314
mp 221 225 315
intro 316
dne 317
mp 198 225 318
intro 319
gen 320
mp 224 225 321
intro 322
dne 323
intro 324
gen 325
gen 326
intro 327
+ 5 17
= 194 329
imp 330 76
all 331
imp 332 76
= 226 17
imp 334 76
all 335
imp 336 76
= 226 18
imp 338 76
all 339
imp 340 76
= 226 5
imp 342 76
all 343
imp 344 76
imp 341 345
imp 337 346
= 241 17
imp 348 76
all 349
imp 350 76
= 241 18
imp 352 76
all 353
imp 354 76
imp 355 245
imp 351 356
all 357
spec 210 17 225
spec 358 1 359
spec 347 5 360
mp 206 361 225
= 25 42
spec 15 5 225
spec 363 1 364
subst 345 8 13 365 225
mp 333 362 366
intro 367
intro 368
gen 369
gen 370
gen 371
mp 216 328 372
intro 373
+ 99 17
= 226 375
imp 376 76
all 377
= 241 99
imp 379 76
all 380
imp 381 76
+ 114 99
+ 383 1
= 384 114
imp 385 76
all 386
imp 387 76
= 17 0
= 1 99
refl 17
law 391
subst 390 17 0 225 392
spec 79 114 225
subst 262 0 17 393 394
intro 395
= 100 0
imp 397 76
all 398
imp 399 76
spec 192 17 225
+ 99 114
+ 402 1
+ 0 114
= 403 404
imp 405 76
all 406
imp 407 76
+ 246 1
+ 0 5
= 409 410
imp 411 76
all 412
imp 413 76
= 115 0
imp 415 76
all 416
imp 417 76
imp 414 418
+ 240 5
+ 420 1
= 421 18
imp 422 76
all 423
imp 424 76
+ 240 1
= 426 17
imp 427 76
all 428
imp 429 76
imp 425 430
all 431
spec 141 17 225
spec 432 0 433
spec 419 99 434
= 384 404
imp 436 76
all 437
imp 438 76
= 403 383
imp 440 76
all 441
imp 442 76
+ 114 240
+ 444 1
+ 240 114
= 445 446
imp 447 76
all 448
imp 449 76
+ 446 1
= 451 5
imp 452 76
all 453
imp 454 76
= 445 5
imp 456 76
all 457
imp 458 76
imp 455 459
imp 450 460
+ 0 99
+ 240 257
+ 463 1
= 464 17
imp 465 76
all 466
imp 467 76
= 464 5
imp 469 76
all 470
imp 471 76
imp 95 472
imp 468 473
all 474
+ 17 99
spec 112 476 225
spec 475 375 477
spec 461 462 478
= 476 375
= 402 1
imp 481 459
spec 97 476 225
spec 482 375 483
= 1 383
+ 1 114
= 115 486
spec 15 99 225
spec 487 17 488
refl 375
law 490
subst 485 375 476 489 491
mp 480 484 492
mp 443 479 493
= 115 404
imp 495 76
all 496
imp 497 76
= 451 240
imp 499 76
all 500
imp 501 76
= 426 5
imp 503 76
all 504
imp 505 76
imp 506 455
imp 502 507
+ 257 240
+ 509 1
= 510 17
imp 511 76
all 512
imp 513 76
= 510 5
imp 515 76
all 516
imp 517 76
imp 95 518
imp 514 519
all 520
spec 112 375 225
spec 521 99 522
spec 508 462 523
mp 388 524 225
= 99 462
= 114 1
imp 527 506
spec 97 99 225
spec 528 462 529
= 1 404
spec 3 99 225
refl 462
law 533
subst 531 462 99 532 534
mp 526 530 535
mp 498 525 536
mp 439 494 537
mp 408 435 538
mp 400 401 539
mp 389 396 540
intro 541
* 240 5
+ 543 1
= 544 114
imp 545 76
all 546
imp 547 76
= 384 543
imp 549 76
all 550
imp 551 76
* 257 17
= 451 553
imp 554 76
all 555
imp 556 76
+ 553 1
= 558 5
imp 559 76
all 560
imp 561 76
imp 562 455
imp 557 563
spec 521 226 522
spec 564 99 565
= 375 226
= 383 1
imp 568 455
spec 97 375 225
spec 569 226 570
= 1 543
refl 226
law 573
subst 572 226 375 225 574
mp 567 571 575
mp 552 566 576
* 240 17
+ 578 1
= 579 114
imp 580 76
all 581
imp 582 76
= 544 578
imp 584 76
all 585
imp 586 76
* 257 99
= 558 588
imp 589 76
all 590
imp 591 76
+ 588 1
= 593 5
imp 594 76
all 595
imp 596 76
imp 597 562
imp 592 598
v n7
* 600 99
+ 601 1
= 602 17
imp 603 76
all 604
imp 605 76
= 602 5
imp 607 76
all 608
imp 609 76
imp 95 610
imp 606 611
all 612
spec 112 226 225
spec 613 286 614
spec 599 99 615
= 426 240
imp 617 76
all 618
imp 619 76
+ 257 1
= 621 257
imp 622 76
all 623
imp 624 76
* 257 5
= 558 626
imp 627 76
all 628
imp 629 76
imp 95 630
imp 625 631
+ 600 1
= 633 600
imp 634 76
all 635
imp 636 76
* 600 17
+ 638 1
* 600 5
= 639 640
imp 641 76
all 642
imp 643 76
imp 95 644
imp 637 645
all 646
v n8
+ 648 1
= 649 99
imp 650 76
all 651
imp 652 76
* 648 17
+ 654 1
= 655 122
imp 656 76
all 657
imp 658 76
imp 95 659
imp 653 660
all 661
all 662
spec 131 114 225
spec 663 114 664
spec 647 1 665
spec 632 5 666
spec 84 114 225
mp 620 667 668
imp 108 76
= 8 99
imp 671 76
all 672
imp 673 76
imp 670 674
spec 173 5 225
spec 675 1 676
mp 167 677 225
mp 171 669 678
mp 587 616 679
= 286 99
= 578 1
imp 682 597
spec 97 286 225
spec 683 99 684
mp 681 685 225
mp 583 680 686
mp 548 577 687
mp 388 542 688
mp 382 225 689
intro 690
= 258 114
imp 692 76
all 693
imp 694 76
spec 693 1 225
+ 114 241
= 697 383
+ 1 626
= 699 486
= 626 114
imp 700 701
+ 1 638
= 703 13
= 638 5
imp 704 705
all 706
spec 46 241 225
spec 707 99 708
spec 702 114 709
+ 240 626
= 711 1
+ 578 241
+ 588 626
= 714 1
* 240 25
* 257 133
= 717 1
= 717 258
refl 716
law 720
subst 719 25 5 225 721
subst 718 543 383 225 722
= 1 717
* 257 100
+ 588 258
= 725 726
* 600 8
* 600 1
+ 640 729
= 728 730
all 731
spec 67 240 225
spec 732 17 733
spec 727 1 734
subst 724 716 713 735 721
subst 715 716 383 723 736
= 711 699
= 1 588
refl 578
law 740
subst 739 578 114 225 741
refl 697
law 743
subst 738 114 578 742 744
subst 712 713 383 737 745
mp 698 710 746
mp 379 696 747
intro 748
mp 695 225 749
intro 750
gen 751
mp 94 225 752
intro 753
dne 754
mp 382 225 755
intro 756
mp 167 691 757
intro 758
dne 759
mp 382 225 760
intro 761
gen 762
mp 378 225 763
intro 764
dne 765
mp 337 225 766
intro 767
gen 768
mp 197 225 769
intro 770
dne 771
intro 772
intro 773
gen 774
gen 775
gen 776
mp 211 374 777
intro 778
spec 186 1 225
spec 185 0 780
mp 191 781 225
spec 89 1 225
mp 89 782 783
intro 784
gen 785
mp 193 779 786
intro 787
= 144 17
imp 789 76
all 790
imp 791 76
spec 156 5 225
s 99
+ 794 1
= 795 17
imp 796 76
all 797
imp 798 76
= 795 5
imp 800 76
all 801
imp 802 76
imp 95 803
imp 799 804
s 114
+ 806 1
= 807 17
imp 808 76
all 809
imp 810 76
= 807 5
imp 812 76
all 813
imp 814 76
imp 95 815
imp 811 816
all 817
spec 112 6 225
spec 818 1 819
spec 805 5 820
= 17 1
imp 822 76
imp 823 803
imp 108 824
spec 182 5 225
spec 825 1 826
mp 95 827 225
mp 175 828 225
mp 179 821 829
mp 171 830 225
mp 792 793 831
intro 832
dne 833
intro 834
intro 835
gen 836
gen 837
mp 187 788 838
intro 839
spec 165 1 225
mp 159 841 225
= 807 99
imp 843 76
all 844
imp 845 76
spec 844 1 225
+ 806 5
= 848 1
+ 114 17
= 1 850
refl 133
law 852
subst 851 133 17 225 853
subst 390 17 133 854 392
= 848 115
= 1 17
refl 5
law 858
subst 857 5 160 225 859
s 0
+ 1 99
+ 861 862
+ 99 160
+ 114 6
= 1 865
= 865 1
+ 861 1
+ 99 868
+ 861 5
+ 114 870
= 871 1
+ 861 100
+ 861 246
= 874 868
spec 487 1 488
refl 873
law 877
subst 875 100 862 876 878
+ 114 868
+ 861 115
= 880 881
+ 240 8
+ 5 426
= 883 884
all 885
spec 34 99 225
spec 886 861 887
spec 882 1 888
subst 872 873 863 879 889
= 865 115
= 6 1
+ 1 861
spec 15 1 225
spec 14 861 894
+ 5 861
= 1 896
= 896 1
+ 1 0
s 899
+ 5 0
s 901
= 902 160
add0 1
law 904
refl 900
law 906
subst 903 899 1 905 907
addS 1 0
law 909
subst 898 900 160 908 910
refl 893
law 912
subst 897 893 160 911 913
subst 892 893 868 895 914
refl 864
law 916
subst 891 160 868 915 917
subst 867 869 863 890 918
subst 866 864 863 919 917
+ 861 99
+ 921 1
+ 861 114
+ 923 5
= 924 1
+ 923 1
= 926 881
+ 870 1
+ 861 8
= 928 929
all 930
spec 23 861 225
spec 931 99 932
spec 927 1 933
subst 925 873 863 879 934
= 848 13
= 806 1
+ 99 861
spec 487 861 488
+ 114 861
= 1 940
= 940 1
+ 99 0
s 943
+ 114 0
s 945
= 946 160
add0 99
law 948
refl 944
law 950
subst 947 943 99 949 951
addS 99 0
law 953
subst 942 944 794 952 954
refl 938
law 956
subst 941 938 794 955 957
subst 937 938 921 939 958
refl 795
law 960
subst 936 794 921 959 961
subst 849 922 863 935 962
subst 849 863 864 920 963
subst 856 160 5 860 964
subst 849 133 17 855 965
mp 796 847 966
intro 967
mp 846 225 968
intro 969
gen 970
mp 163 842 971
intro 972
dne 973
mp 799 225 974
intro 975
= 99 1
= 99 100
= 1 5
refl 1
law 980
subst 979 1 0 225 981
= 1 943
+ 17 0
add0 17
law 985
refl 984
law 987
subst 983 984 17 986 988
subst 978 0 1 982 989
subst 977 25 5 225 990
mp 37 225 991
intro 992
dne 993
mp 799 225 994
intro 995
mp 159 976 996
intro 997
dne 998
mp 799 225 999
intro 1000
gen 1001
mp 94 225 1002
intro 1003
dne 1004
intro 1005
intro 1006
gen 1007
gen 1008
mp 183 840 1009
intro 1010
imp 179 76
= 8 143
imp 1013 76
all 1014
imp 1015 76
imp 1012 1016
all 1017
imp 173 1018
all 1019
imp 89 76
imp 1021 191
all 1022
ind 173
mp 89 225 783
intro 1025
dne 1026
intro 1027
gen 1028
mp 1023 1024 1029
= 25 794
imp 1031 76
all 1032
imp 1033 76
= 8 806
imp 1035 76
all 1036
imp 1037 76
spec 150 1 225
spec 149 17 1039
= 115 5
imp 1041 76
all 1042
imp 1043 76
imp 1044 76
= 8 114
imp 1046 76
all 1047
imp 1048 76
imp 1045 1049
spec 1050 1 225
= 807 6
imp 1052 76
all 1053
imp 1054 76
imp 1044 1055
spec 150 17 225
spec 1056 1 1057
mp 108 1058 225
subst 815 160 5 860 1059
mp 799 225 1060
intro 1061
mp 670 1051 1062
mp 674 1040 1063
subst 1038 160 5 860 1064
mp 1034 225 1065
intro 1066
gen 1067
mp 163 842 1068
intro 1069
dne 1070
mp 1016 225 1071
intro 1072
= 8 794
imp 1074 76
all 1075
imp 1076 76
spec 89 6 225
subst 1077 0 1 982 1078
mp 1016 225 1079
intro 1080
mp 159 1073 1081
intro 1082
dne 1083
intro 1084
gen 1085
intro 1086
gen 1087
mp 1020 1030 1088
mp 174 1011 1089
intro 1090
= 160 0
imp 1092 76
= 6 160
imp 1094 76
all 1095
imp 1096 76
imp 1093 1097
imp 165 1098
all 1099
= 0 0
imp 1101 76
= 0 160
imp 1103 76
all 1104
imp 1105 76
imp 1102 1106
ind 165
refl 0
law 1109
mp 1101 225 1110
intro 1111
dne 1112
intro 1113
mp 1107 1108 1114
= 160 160
spec 1095 1 225
refl 160
law 1118
mp 1116 1117 1119
intro 1120
intro 1121
intro 1122
gen 1123
mp 1100 1115 1124
mp 166 1091 1125
intro 1126
nz 1
law 1128
+ 5 160
= 1130 901
+ 1 6
= 1132 899
= 6 0
imp 1133 1134
+ 1 143
= 1136 13
= 143 5
imp 1137 1138
all 1139
spec 46 160 225
spec 1140 0 1141
spec 1135 5 1142
+ 17 6
= 1144 1
+ 143 5
= 1146 1
= 1 984
add0 5
law 1149
refl 901
law 1151
subst 1148 901 5 1150 1152
subst 1147 5 901 1153 225
+ 861 13
= 1 1146
+ 861 17
+ 1157 5
= 1158 1
+ 861 18
= 1160 868
refl 929
law 1162
subst 1161 8 13 365 1163
+ 1157 1
+ 861 25
= 1165 1166
spec 931 5 932
spec 1167 1 1168
subst 1159 929 1155 1164 1169
= 1146 13
= 143 1
spec 363 861 364
+ 17 861
= 1 1174
= 1174 1
s 984
= 1177 160
refl 902
law 1179
subst 1178 901 5 1150 1180
addS 5 0
law 1182
subst 1176 902 6 1181 1183
refl 896
law 1185
subst 1175 896 6 1184 1186
subst 1172 896 870 1173 1187
refl 7
law 1189
subst 1171 6 870 1188 1190
subst 1147 928 1155 1170 1191
subst 1156 7 1155 1192 1190
+ 5 868
+ 17 870
= 1195 1
+ 17 868
= 1197 1166
+ 99 8
+ 5 100
= 1199 1200
all 1201
spec 34 5 225
spec 1202 861 1203
spec 1198 1 1204
subst 1196 929 1155 1164 1205
= 1144 25
refl 1130
law 1208
subst 1207 160 868 915 1209
subst 1145 1194 1155 1206 1210
subst 1145 1155 7 1193 1211
subst 1145 7 901 1154 1212
mp 1131 1143 1213
mp 1092 1129 1214
mp 76 225 1215
intro 1216
gen 1217
mp 154 225 1218
intro 1219
dne 1220
intro 1221
gen 1222
mp 157 1127 1223
intro 1224
= 795 143
imp 1226 76
all 1227
imp 1228 76
spec 1227 1 225
+ 794 5
= 1231 160
= 1 133
refl 25
law 1234
subst 1233 25 5 225 1235
subst 857 5 25 1236 859
= 1231 1
+ 861 42
s 25
s 133
= 1 1241
= 1241 1
+ 42 861
+ 5 99
+ 1245 861
= 1246 1
+ 1 1157
= 1194 929
spec 34 1 225
spec 33 861 1250
spec 1249 17 1251
+ 1 1174
+ 5 938
= 1254 8
= 100 862
spec 15 17 225
spec 1256 861 1257
refl 1253
law 1259
subst 1255 1174 1157 1258 1260
+ 1245 1
= 1262 1200
spec 23 1 225
spec 22 17 1264
spec 1263 861 1265
subst 1247 1253 1248 1261 1266
subst 1247 1248 1239 1252 1267
s 42
= 1 1246
+ 42 0
s 1271
+ 1245 0
s 1273
= 1274 160
add0 42
law 1276
refl 1272
law 1278
subst 1275 1271 42 1277 1279
addS 42 0
law 1281
subst 1247 1272 1269 1280 1282
refl 1244
law 1284
subst 1270 1244 1269 1283 1285
= 1241 160
spec 1256 1 1257
refl 1240
law 1289
subst 1287 25 42 1288 1290
subst 1243 1269 1244 1286 1291
subst 1243 1244 1239 1268 1292
subst 1242 1240 1239 1293 1290
+ 921 5
= 1295 1
+ 861 133
= 1297 868
refl 1166
law 1299
subst 1298 25 42 1288 1300
= 922 873
spec 931 17 932
spec 1302 1 1303
subst 1296 1166 1239 1301 1304
= 1231 13
= 794 1
= 1 938
= 938 1
= 944 160
refl 1177
law 1311
subst 1310 984 17 986 1312
addS 17 0
law 1314
subst 1309 1177 143 1313 1315
refl 1174
law 1317
subst 1308 1174 143 1316 1318
subst 1307 1174 1157 1258 1319
refl 144
law 1321
subst 1306 143 1157 1320 1322
subst 1238 1165 1239 1305 1323
subst 1238 1239 1240 1294 1324
subst 1232 25 5 1237 1325
mp 145 1230 1326
intro 1327
mp 1229 225 1328
intro 1329
gen 1330
mp 94 225 1331
intro 1332
dne 1333
intro 1334
gen 1335
gen 1336
mp 151 1225 1337
intro 1338
spec 117 1 225
+ 100 5
= 1341 18
= 409 100
= 246 99
imp 1343 1344
+ 240 17
+ 1346 1
= 1347 8
= 1346 5
imp 1348 1349
all 1350
spec 40 100 225
spec 1351 17 1352
spec 1345 5 1353
+ 246 17
= 1355 1
+ 1 1245
+ 850 5
= 1 1358
= 1358 1
+ 17 114
+ 1361 5
= 1362 1
+ 5 862
spec 1202 1 1203
spec 32 99 1365
+ 17 246
= 1367 25
refl 1200
law 1369
subst 1368 100 862 876 1370
+ 1361 1
+ 17 115
= 1372 1373
= 134 1199
all 1375
spec 23 5 225
spec 1376 99 1377
spec 1374 1 1378
subst 1363 1200 1364 1371 1379
subst 1363 1364 1357 1366 1380
= 1358 13
spec 487 5 488
refl 134
law 1384
subst 1382 133 1245 1383 1385
subst 1360 1262 1357 1381 1386
subst 1359 134 1357 1387 1385
+ 862 5
+ 5 114
+ 1390 17
= 1391 1
+ 1 133
+ 5 850
= 1394 8
refl 1393
law 1396
subst 1395 133 1245 1383 1397
+ 1390 1
+ 5 115
= 1399 1400
spec 22 99 1264
spec 1401 5 1402
subst 1392 1393 1357 1398 1403
= 1355 42
refl 1341
law 1406
subst 1405 100 862 876 1407
subst 1356 1389 1357 1404 1408
subst 1356 1357 134 1388 1409
subst 1356 134 18 225 1410
mp 1342 1354 1411
mp 101 1340 1412
intro 1413
mp 119 225 1414
intro 1415
gen 1416
mp 137 225 1417
intro 1418
dne 1419
intro 1420
gen 1421
gen 1422
gen 1423
mp 142 1339 1424
intro 1425
* 240 99
+ 1427 1
= 1428 120
imp 1429 76
all 1430
imp 1431 76
* 257 114
+ 1433 1
= 1434 1427
imp 1435 76
all 1436
imp 1437 76
* 5 99
+ 1439 226
+ 1427 1440
= 1441 120
spec 1436 1440 225
* 17 114
+ 1444 57
+ 1433 1445
= 1446 292
= 1 240
+ 257 17
= 1 1449
refl 420
law 1451
subst 1450 420 114 225 1452
refl 114
law 1454
subst 1448 114 420 1453 1455
* 1449 5
+ 1444 1457
+ 1433 1458
* 1449 1
= 1459 1460
= 1 246
refl 100
law 1463
subst 1462 100 17 225 1464
subst 390 17 100 1465 392
= 1459 1
* 1 240
* 99 240
+ 1439 1469
+ 1468 1470
+ 57 1471
* 420 100
* 1449 246
= 1 1474
= 1474 1
+ 5 240
* 1477 862
+ 17 257
* 1479 1390
= 1480 1
+ 57 1439
+ 1468 1469
+ 1482 1483
* 5 17
+ 1485 1444
* 5 257
* 114 257
+ 1487 1488
+ 1486 1489
= 1490 1
+ 1439 1483
+ 57 1492
+ 1444 1489
+ 1485 1494
+ 1485 1
= 1495 1496
+ 1487 1
+ 1444 1498
+ 1444 1
+ 1487 1500
= 1499 1501
+ 1469 8
+ 1469 1
+ 5 1504
= 1503 1505
all 1506
spec 34 1439 225
spec 1507 1468 1508
spec 1502 1469 1509
refl 1493
law 1511
subst 1497 1492 1471 1510 1512
+ 1486 1
+ 1485 1500
= 1514 1515
* 17 99
+ 1517 5
+ 1518 1
+ 1517 8
= 1519 1520
all 1521
spec 23 57 225
spec 1522 1439 1523
spec 1516 1483 1524
subst 1491 1493 1472 1513 1525
* 5 862
* 240 862
+ 1527 1528
* 17 1390
* 257 1390
+ 1530 1531
= 1532 1
+ 1482 1528
+ 1486 1531
= 1535 1514
= 1531 1
+ 241 1427
+ 626 1433
= 1539 1
+ 1468 1427
+ 1487 1433
= 1542 1498
* 1 257
= 258 1544
spec 59 240 225
spec 1545 99 1546
refl 1541
law 1548
subst 1543 1427 1469 1547 1549
+ 1 1433
= 1539 1551
spec 1545 1 1546
refl 1538
law 1554
subst 1552 241 1468 1553 1555
subst 1540 1541 1483 1550 1556
* 257 8
+ 626 258
= 1558 1559
spec 732 1 733
spec 1560 99 1561
subst 1537 1538 1483 1557 1562
refl 1534
law 1564
subst 1536 1528 1483 1563 1565
+ 1 1531
= 1532 1567
= 1530 1
+ 52 1439
+ 62 1444
+ 1 1444
= 1571 1572
* 1 17
= 63 1574
spec 59 5 225
spec 1575 1 1576
refl 1570
law 1578
subst 1573 52 57 1577 1579
* 99 8
+ 122 194
= 1581 1582
all 1583
spec 67 5 225
spec 1584 1 1585
spec 65 99 1586
subst 1569 1570 1482 1580 1587
refl 1529
law 1589
subst 1568 1527 1482 1588 1590
subst 1533 1534 1484 1566 1591
* 1479 1
+ 63 258
= 1593 1594
* 133 1
+ 194 52
= 1596 1597
all 1598
spec 73 5 225
spec 1599 240 1600
spec 1595 862 1601
subst 1481 1529 1484 1592 1602
subst 1481 1484 1472 1526 1603
* 1477 100
* 1479 246
= 1606 1593
refl 1605
law 1608
subst 1607 100 862 876 1609
* 1 246
= 1474 1611
+ 1 257
= 621 1613
spec 15 240 225
spec 1614 5 1615
refl 1473
law 1617
subst 1612 420 1477 1616 1618
subst 1476 1605 1478 1610 1619
subst 1476 1478 1472 1604 1620
subst 1475 1473 1472 1621 1618
+ 1468 1439
+ 57 1623
+ 1469 1624
+ 1487 1444
+ 1485 1626
+ 1488 1627
= 1628 1
+ 1469 1623
+ 57 1630
+ 1488 1626
+ 1485 1632
= 1633 1496
= 1632 1
+ 1469 1439
+ 1468 1636
+ 1488 1444
+ 1487 1638
= 1639 1498
+ 1488 1
+ 1 1488
= 1641 1642
spec 15 1469 225
spec 1643 1439 1644
refl 1637
law 1646
subst 1640 1636 1470 1645 1647
+ 1488 1498
+ 1487 1641
= 1649 1650
* 240 600
+ 1652 8
+ 1652 1
+ 5 1654
= 1653 1655
all 1656
spec 34 1469 225
spec 1657 1468 1658
spec 1651 1439 1659
subst 1635 1637 1471 1648 1660
refl 1631
law 1662
subst 1634 1630 1471 1661 1663
+ 1488 1496
+ 1485 1641
= 1665 1666
spec 1657 57 1658
spec 1667 1623 1668
subst 1629 1631 1472 1664 1669
* 420 1
+ 1439 1671
+ 1469 1672
+ 1488 1458
= 1674 1641
= 1458 1
+ 57 1468
+ 1439 1677
+ 1485 1487
+ 1444 1679
= 1680 1
+ 1439 1468
+ 57 1682
+ 1444 1487
+ 1485 1684
= 1685 1496
= 1500 1572
spec 15 1439 225
spec 1687 1468 1688
refl 1683
law 1690
subst 1686 1682 1623 1689 1691
+ 1444 1496
= 1693 1515
spec 1507 57 1508
spec 1694 1468 1695
subst 1681 1683 1624 1692 1696
= 1458 1500
= 1457 1
* 1477 1
* 1479 5
= 1701 1
+ 52 241
+ 62 626
= 1704 1
+ 57 241
+ 1485 626
= 1707 1496
refl 1706
law 1709
subst 1708 241 1468 1553 1710
= 1704 699
refl 1703
law 1713
subst 1712 52 57 1577 1714
subst 1705 1706 1677 1711 1715
spec 1595 1 1601
subst 1702 1703 1677 1716 1717
= 1457 57
refl 1671
law 1720
subst 1719 420 1477 1616 1721
subst 1699 1700 1677 1718 1722
refl 1672
law 1724
subst 1698 1671 1677 1723 1725
subst 1676 1678 1624 1697 1726
refl 1673
law 1728
subst 1675 1672 1624 1727 1729
+ 1 1458
= 1459 1731
+ 1427 1672
refl 1733
law 1734
subst 1732 1427 1469 1547 1735
subst 1467 1673 1625 1730 1736
subst 1467 1625 1472 1670 1737
subst 1467 1472 1473 1622 1738
subst 1461 100 17 1466 1739
subst 1447 420 114 1456 1740
mp 1442 1443 1741
intro 1742
mp 1438 225 1743
intro 1744
gen 1745
mp 103 225 1746
intro 1747
dne 1748
mp 1432 225 1749
intro 1750
gen 1751
mp 118 225 1752
intro 1753
dne 1754
intro 1755
intro 1756
gen 1757
gen 1758
gen 1759
gen 1760
mp 132 1426 1761
intro 1762
= 115 17
imp 1764 76
all 1765
imp 1766 76
= 426 99
imp 1768 76
all 1769
imp 1770 76
+ 114 8
= 1772 17
spec 1769 8 225
+ 240 18
= 1775 1
= 1775 13
= 1 114
= 1 1346
refl 246
law 1780
subst 1779 246 99 225 1781
refl 99
law 1783
subst 1778 99 246 1782 1784
+ 1 1390
+ 1346 5
= 1 1787
= 1787 1
+ 17 240
+ 1790 5
= 1791 1
+ 5 486
spec 32 114 1365
+ 17 420
= 1795 25
+ 1 240
= 426 1797
spec 15 114 225
spec 1798 1 1799
refl 1400
law 1801
subst 1796 115 486 1800 1802
+ 1790 1
+ 17 426
= 1804 1805
spec 1376 114 1377
spec 1806 1 1807
subst 1792 1400 1793 1803 1808
subst 1792 1793 1786 1794 1809
= 1787 13
spec 1798 5 1799
refl 409
law 1813
subst 1811 246 1390 1812 1814
subst 1789 1399 1786 1810 1815
subst 1788 409 1786 1816 1814
+ 114 13
+ 240 329
= 1819 1
+ 1 246
+ 5 1346
= 1822 8
refl 1821
law 1824
subst 1823 246 1390 1812 1825
+ 257 8
+ 5 621
= 1827 1828
all 1829
spec 34 114 225
spec 1830 1 1831
spec 885 5 1832
subst 1820 1821 1786 1826 1833
= 1775 426
refl 1772
law 1836
subst 1835 8 13 365 1837
subst 1776 1818 1786 1834 1838
subst 1776 1786 409 1817 1839
subst 1777 246 99 1785 1840
subst 1776 100 17 1466 1841
mp 1773 1774 1842
intro 1843
mp 1771 225 1844
intro 1845
gen 1846
mp 103 225 1847
intro 1848
dne 1849
mp 1767 225 1850
intro 1851
gen 1852
mp 103 225 1853
intro 1854
dne 1855
intro 1856
intro 1857
gen 1858
gen 1859
gen 1860
mp 113 1763 1861
intro 1862
= 901 1
spec 93 0 225
= 984 1
subst 1866 5 1 225 1150
mp 1864 1865 1867
intro 1868
intro 1869
gen 1870
gen 1871
mp 98 1863 1872
intro 1873
spec 87 1 225
spec 3 1 225
mp 3 1875 1876
intro 1877
gen 1878
mp 90 1874 1879
intro 1880
= 899 1
spec 82 0 225
mp 1882 1883 905
intro 1884
gen 1885
mp 85 1881 1886
intro 1887
* 1 0
= 1889 0
spec 77 0 225
mul0 1
law 1892
mp 1890 1891 1893
intro 1894
gen 1895
mp 80 1888 1896
intro 1897
* 375 5
= 1899 1
* 1 18
* 5 375
= 1902 1
+ 1574 57
+ 1439 1485
= 1905 1
+ 63 57
+ 122 1485
+ 122 1
= 1908 1909
spec 59 1 225
spec 58 5 1911
refl 1907
law 1913
subst 1910 57 52 1912 1914
+ 1 1485
= 1905 1916
spec 58 17 1911
refl 1904
law 1919
subst 1917 1574 63 1918 1920
subst 1906 1907 70 1915 1921
* 5 100
+ 1439 52
= 1923 1924
spec 67 1 225
spec 66 17 1926
spec 1925 5 1927
subst 1903 1904 70 1922 1928
* 375 1
* 1 375
= 1930 1931
spec 59 18 225
spec 1932 1 1933
subst 1900 1901 70 1929 1934
gen 1935
gen 1936
gen 1937
mp 74 1898 1938
intro 1939
* 17 1130
* 17 160
+ 62 1942
= 1941 1943
imp 65 1944
all 1945
* 5 899
* 5 0
+ 52 1948
= 1947 1949
ind 65
* 17 901
= 1952 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 1956 1957
* 17 0
= 1 1959
mul0 5
law 1961
refl 1948
law 1963
subst 1960 1948 0 1962 1964
refl 1955
law 1966
subst 1958 0 1948 1965 1967
= 1 1956
add0 52
law 1970
subst 1969 1955 52 1971 1967
subst 1954 1955 1949 1968 1972
= 1952 63
refl 1947
law 1975
subst 1974 899 1 905 1976
subst 1953 52 1949 1973 1977
mp 1950 1951 1978
* 99 1144
= 1980 1
* 17 9
s 18
* 99 1983
= 1984 1
+ 61 17
* 99 18
+ 1987 99
= 1988 1
+ 64 17
* 99 17
+ 1991 122
+ 1992 99
= 1993 1
+ 63 17
+ 62 1995
+ 122 99
+ 1991 1997
+ 1991 1
= 1998 1999
* 99 6
= 1 2001
mulS 17 1
law 2003
refl 1942
law 2005
subst 2002 1942 1995 2004 2006
refl 1996
law 2008
subst 2000 1995 1942 2007 2009
+ 1992 1
+ 1991 1909
= 2011 2012
* 114 99
+ 2014 5
+ 2015 1
+ 2014 8
= 2016 2017
all 2018
spec 23 62 225
spec 2019 63 2020
spec 2013 17 2021
subst 1994 1996 1943 2010 2022
= 1988 862
refl 1986
law 2025
subst 2024 61 64 225 2026
subst 1989 1990 1943 2023 2027
mulS 17 8
law 2029
subst 1985 1986 1943 2028 2030
= 1980 194
addS 5 1
law 2033
refl 1941
law 2035
subst 2032 1130 9 2034 2036
subst 1981 1982 1943 2031 2037
intro 2038
gen 2039
mp 1946 1979 2040
gen 2041
gen 2042
mp 68 1940 2043
intro 2044
* 5 160
* 160 5
= 2046 2047
imp 58 2048
all 2049
= 1889 48
ind 58
= 1948 1
* 0 5
= 1 2054
spec 49 1 225
refl 48
law 2057
subst 2055 48 0 2056 2058
subst 2053 0 48 2059 1893
mp 2051 2052 2060
* 17 6
= 2062 1
+ 52 5
+ 62 17
= 2065 1
+ 57 5
* 6 17
= 1 2068
spec 55 1 225
spec 54 5 2070
refl 2047
law 2072
subst 2069 2047 2067 2071 2073
= 2065 42
refl 2064
law 2076
subst 2075 52 57 225 2077
subst 2066 2067 2047 2074 2078
mulS 5 1
law 2080
subst 2063 2064 2047 2079 2081
intro 2082
gen 2083
mp 2050 2061 2084
gen 2085
mp 60 2045 2086
intro 2087
* 6 160
+ 2046 160
= 2089 2090
imp 54 2091
all 2092
* 160 0
+ 1889 0
= 2094 2095
ind 54
* 6 0
= 2098 1
= 0 1
+ 1948 0
= 1 2101
add0 1889
law 2103
refl 2095
law 2105
subst 2102 2095 1889 2104 2106
= 1 1948
refl 1889
law 2109
subst 2108 1889 0 1893 2110
subst 2100 1889 2095 2107 2111
mul0 160
law 2113
subst 2099 0 2095 2112 2114
mp 2096 2097 2115
* 143 6
= 2117 1
+ 51 6
* 143 5
+ 2120 143
= 2121 1
+ 53 6
+ 62 5
+ 2124 143
= 2125 1
+ 53 5
s 2127
+ 2124 17
s 2129
= 2130 1
+ 2064 1
s 2132
+ 2065 5
s 2134
= 2135 1
+ 2064 160
+ 2065 6
= 2138 1132
= 1 2062
refl 2046
law 2141
subst 2140 2046 2064 2081 2142
refl 2137
law 2144
subst 2139 2064 2046 2143 2145
= 1 2138
addS 2064 1
law 2148
subst 2147 2137 2133 2149 2145
subst 2136 2137 2090 2146 2150
= 2130 160
+ 2124 1
+ 1957 5
= 2153 2154
+ 1991 5
+ 2156 1
+ 1999 5
= 2157 2158
all 2159
spec 29 52 225
spec 2160 1 2161
spec 2155 5 2162
refl 2128
law 2164
subst 2152 2127 2132 2163 2165
subst 2131 2133 2090 2151 2166
addS 53 5
law 2168
subst 2126 2128 2090 2167 2169
= 2121 1136
refl 2119
law 2172
subst 2171 51 53 225 2173
subst 2122 2123 2090 2170 2174
mulS 6 1
law 2176
subst 2118 2119 2090 2175 2177
intro 2178
gen 2179
mp 2093 2116 2180
gen 2181
mp 56 2088 2182
intro 2183
* 0 160
= 2185 0
imp 49 2186
all 2187
* 0 0
= 2189 0
ind 49
mul0 0
law 2192
mp 2190 2191 2193
* 0 6
= 2195 1
+ 48 0
+ 2054 0
= 2198 1
add0 48
law 2200
subst 2199 48 0 225 2201
mulS 0 1
law 2203
subst 2196 2197 0 2202 2204
intro 2205
gen 2206
mp 2188 2194 2207
mp 50 2184 2208
intro 2209
= 100 25
= 99 17
imp 2211 2212
= 115 8
= 114 5
imp 2214 2215
all 2216
spec 40 17 225
spec 2217 5 2218
spec 2213 1 2219
= 133 1
= 1245 1
spec 14 5 894
subst 2222 13 8 2223 225
subst 2221 42 8 2224 1288
mp 36 2220 2225
intro 2226
gen 2227
gen 2228
gen 2229
mp 47 2210 2230
intro 2231
+ 17 160
= 2233 1130
imp 2234 37
imp 38 2235
all 2236
= 901 899
imp 2238 91
ind 38
subst 1866 899 1 905 225
subst 822 901 1 2241 1153
intro 2242
mp 2239 2240 2243
= 1240 9
inj 25 8
law 2246
+ 99 6
= 2248 1
subst 2249 1130 9 2034 225
= 1 2248
addS 17 1
law 2252
refl 2233
law 2254
subst 2251 2233 1240 2253 2255
subst 1243 2233 9 2250 2256
mp 2245 2247 2257
mp 36 225 2258
intro 2259
intro 2260
gen 2261
mp 2237 2244 2262
gen 2263
gen 2264
mp 41 2232 2265
intro 2266
+ 99 18
= 2268 1
+ 375 5
= 2270 1
+ 329 1
+ 476 1
+ 17 100
= 2273 2274
spec 1376 17 1377
spec 2275 1 2276
= 2270 13
spec 1256 5 1257
refl 19
law 2280
subst 2278 18 329 2279 2281
subst 2271 2272 31 2277 2282
= 1 2270
+ 375 1
+ 99 25
= 2285 2286
= 409 1772
all 2288
spec 23 17 225
spec 2289 5 2290
spec 2287 1 2291
subst 2284 19 20 2292 2281
subst 2269 19 31 2283 2293
gen 2294
gen 2295
gen 2296
mp 35 2267 2297
intro 2298
+ 17 13
+ 133 17
= 1 2301
spec 2289 1 2290
spec 1375 5 2303
refl 26
law 2305
subst 2302 26 2300 2304 2306
= 2268 100
refl 20
law 2309
subst 2308 8 13 365 2310
subst 2269 2300 26 2307 2311
subst 2271 20 26 2312 2292
gen 2313
gen 2314
gen 2315
mp 30 2299 2316
intro 2317
+ 18 160
+ 17 1130
= 2319 2320
imp 21 2321
all 2322
+ 8 0
+ 5 899
= 2324 2325
ind 21
+ 18 0
= 2328 1
= 18 25
= 1 901
refl 899
law 2332
subst 2331 899 1 905 2333
refl 8
law 2335
subst 2330 1 899 2334 2336
add0 8
law 2338
subst 2329 8 2325 2337 2339
mp 2326 2327 2340
+ 375 6
= 2342 1
s 19
s 2270
= 2345 1
s 20
s 2268
= 2348 1
+ 17 9
+ 99 1983
= 2351 100
= 1 1144
subst 2353 1130 9 2034 1209
refl 2350
law 2355
subst 2352 9 1130 2354 2356
= 1 2351
addS 17 8
law 2359
subst 2358 2350 2347 2360 2356
subst 2349 2350 2320 2357 2361
= 2345 160
refl 2344
law 2364
subst 2363 19 20 225 2365
subst 2346 2347 2320 2362 2366
addS 18 1
law 2368
subst 2343 2344 2320 2367 2369
intro 2370
gen 2371
mp 2323 2341 2372
gen 2373
gen 2374
mp 24 2318 2375
intro 2376
+ 160 5
= 1130 2378
imp 14 2379
all 2380
= 899 2
ind 14
= 1 410
refl 2
law 2385
subst 2384 2 1 1876 2386
subst 1864 1 2 2387 905
mp 2382 2383 2388
= 1983 1
s 13
+ 6 17
= 1 2392
spec 11 1 225
spec 10 5 2394
refl 2378
law 2396
subst 2393 2378 2391 2395 2397
= 1983 160
refl 9
law 2400
subst 2399 8 13 225 2401
subst 2390 2391 2378 2398 2402
subst 1145 9 2378 2403 2034
intro 2404
gen 2405
mp 2381 2389 2406
gen 2407
mp 16 2377 2408
intro 2409
+ 6 160
s 1130
= 2411 2412
imp 10 2413
all 2414
+ 160 0
= 2416 900
ind 10
+ 6 0
= 2419 1
subst 1094 1 899 2334 1119
add0 160
law 2422
subst 2420 160 900 2421 2423
mp 2417 2418 2424
+ 143 6
= 2426 1
s 7
s 1146
= 2429 1
s 9
s 1983
= 2432 160
refl 2431
law 2434
subst 2433 9 1130 2354 2435
= 2429 160
refl 2428
law 2438
subst 2437 7 9 225 2439
subst 2430 2431 2412 2436 2440
addS 6 1
law 2442
subst 2427 2428 2412 2441 2443
intro 2444
gen 2445
mp 2415 2425 2446
gen 2447
mp 12 2410 2448
intro 2449
+ 0 160
= 2451 160
imp 3 2452
all 2453
+ 0 0
= 2455 0
ind 3
add0 0
law 2458
mp 2456 2457 2459
+ 0 6
= 2461 1
s 2
s 410
= 2464 160
refl 2463
law 2466
subst 2465 2 1 225 2467
addS 0 1
law 2469
subst 2462 2463 160 2468 2470
intro 2471
gen 2472
mp 2454 2460 2473
mp 4 2450 2474"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 7
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 7 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + (n0 * n2)) = (0 + (n0 * n3))) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, ((n1 + (n0 * n2)) = (0 + (n0 * n3))))) → (∃ n2 : Nat, ((n0 * n2) = n1))))) :=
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
