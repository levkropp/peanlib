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
  peanis_table% "v n2
z
= 0 1
bot
imp 2 3
v n3
* 5 0
v n0
* 6 7
v n1
* 5 9
= 8 10
imp 11 3
all 12
imp 13 3
* 0 7
= 15 9
imp 16 3
all 17
imp 18 3
imp 14 19
imp 4 20
all 21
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
= 2 5
bot
imp 85 86
all 87
imp 88 86
all 89
= 25 5
imp 91 86
all 92
imp 93 86
s 17
+ 95 1
= 96 6
imp 97 86
all 98
imp 99 86
imp 94 100
all 101
all 102
= 1 0
imp 104 86
s 1
= 5 106
imp 107 86
all 108
imp 109 86
imp 105 110
all 111
imp 94 86
= 8 17
imp 114 86
all 115
imp 116 86
imp 113 117
all 118
all 119
= 8 0
imp 121 104
all 122
all 123
v n3
+ 125 1
= 126 17
imp 127 86
all 128
imp 129 86
* 17 106
* 5 106
= 131 132
imp 133 37
imp 130 134
all 135
all 136
all 137
all 134
all 139
all 140
* 125 17
* 142 1
* 125 5
= 143 144
imp 145 86
all 146
hyp
* 125 1
= 149 17
imp 150 86
all 151
imp 152 86
= 67 5
spec 151 1 148
v n4
= 156 106
imp 157 86
all 158
= 125 0
imp 160 86
spec 111 125 148
mp 161 162 148
= 144 17
* 144 106
= 165 131
* 156 17
* 167 106
* 125 106
= 168 169
= 167 125
imp 170 171
v n5
* 173 125
* 174 106
= 175 132
= 174 5
imp 176 177
all 178
spec 140 144 148
spec 179 17 180
spec 172 1 181
* 167 1
= 183 149
* 167 173
= 185 1
* 156 125
* 187 5
* 17 156
* 173 156
* 190 17
= 191 1
* 173 1
* 1 173
= 193 194
spec 63 156 148
spec 195 17 196
subst 192 167 189 197 148
* 125 156
* 5 199
= 1 191
* 199 5
* 156 173
* 203 17
= 204 1
* 5 156
* 125 206
* 17 173
* 156 208
= 209 1
* 5 125
* 211 156
* 189 1
* 156 1
* 17 214
= 213 215
* 144 1
* 125 56
= 217 218
all 219
spec 83 5 148
spec 220 125 221
spec 216 156 222
* 144 156
= 185 194
* 1 156
= 214 226
spec 63 125 148
spec 227 5 228
refl 224
law 230
subst 225 144 211 229 231
= 1 185
* 156 67
= 183 234
* 173 5
* 236 1
* 173 56
= 237 238
all 239
spec 83 125 148
spec 240 5 241
spec 235 156 242
subst 233 224 207 243 231
subst 210 224 212 232 244
subst 210 212 200 223 245
* 156 5
* 125 247
* 173 17
* 156 249
= 250 214
spec 195 5 196
refl 248
law 253
subst 251 247 206 252 254
* 203 1
* 156 193
= 256 257
spec 240 156 241
spec 258 5 259
subst 205 248 207 255 260
subst 205 207 200 246 261
* 1 17
= 191 263
spec 195 125 196
refl 188
law 266
subst 264 187 199 265 267
subst 192 202 200 262 268
subst 201 188 200 269 267
subst 186 212 200 223 232
subst 186 200 188 270 271
subst 186 188 189 198 272
subst 184 156 106 148 273
mp 166 182 274
mp 164 148 275
intro 276
gen 277
mp 159 163 278
intro 279
dne 280
mp 154 155 281
intro 282
mp 153 148 283
intro 284
gen 285
mp 147 148 286
intro 287
dne 288
intro 289
intro 290
gen 291
gen 292
gen 293
intro 294
imp 130 86
= 1 17
= 132 131
= 25 125
imp 299 86
all 300
imp 301 86
= 126 156
imp 303 86
all 304
imp 305 86
= 131 169
= 17 125
imp 307 308
imp 306 309
+ 156 1
= 311 17
imp 312 86
all 313
imp 314 86
= 169 132
= 125 5
imp 316 317
imp 315 318
all 319
spec 137 5 148
spec 320 17 321
spec 310 1 322
= 311 5
imp 324 86
all 325
imp 326 86
imp 327 86
= 8 156
imp 329 86
all 330
imp 331 86
imp 328 332
spec 119 17 148
spec 333 5 334
mp 296 335 148
mp 302 323 336
* 125 6
= 1 338
refl 131
law 340
subst 339 131 132 148 341
mp 298 337 342
refl 5
law 344
subst 297 5 17 343 345
mp 37 148 346
intro 347
= 311 125
imp 349 86
all 350
imp 351 86
= 169 131
= 125 17
imp 353 354
imp 352 355
+ 173 1
= 357 17
imp 358 86
all 359
imp 360 86
* 156 106
= 362 132
= 156 5
imp 363 364
imp 361 365
all 366
spec 137 17 148
spec 367 5 368
spec 356 1 369
mp 130 370 148
mp 133 371 148
mp 37 148 372
intro 373
mp 296 348 374
intro 375
dne 376
intro 377
gen 378
gen 379
gen 380
mp 141 295 381
intro 382
* 1 6
= 384 0
= 156 1
= 156 311
= 1 5
refl 1
law 389
subst 388 1 0 148 390
+ 156 0
= 1 392
+ 125 0
add0 125
law 395
refl 394
law 397
subst 393 394 125 396 398
subst 387 0 1 391 399
subst 386 126 17 148 400
intro 401
+ 61 1
= 403 0
* 5 17
+ 405 1
= 406 0
imp 407 104
spec 123 61 148
spec 408 1 409
+ 405 5
= 411 1
* 5 95
= 1 413
mulS 1 5
law 415
refl 384
law 417
subst 414 384 403 416 418
subst 412 384 0 148 419
mp 404 410 420
mp 104 402 421
intro 422
+ 338 384
+ 338 0
= 424 425
+ 1 413
+ 1 0
= 427 428
= 413 0
imp 429 430
s 125
* 17 432
+ 1 433
= 434 13
= 433 5
imp 435 436
all 437
spec 46 384 148
spec 438 0 439
spec 431 338 440
* 156 95
+ 442 413
= 443 1
* 126 6
+ 156 5
* 446 95
= 447 1
* 17 6
* 125 95
= 450 1
+ 442 0
= 1 452
add0 338
law 454
refl 425
law 456
subst 453 425 338 455 457
= 1 442
refl 338
law 460
subst 459 338 449 148 461
subst 451 338 425 458 462
* 1 95
= 447 464
refl 445
law 466
subst 465 126 17 148 467
subst 448 449 425 463 468
+ 211 125
+ 61 470
+ 1 471
= 1 447
+ 1 125
+ 51 5
* 474 475
+ 5 156
+ 51 17
* 477 478
= 479 1
+ 1 61
+ 481 470
+ 5 405
+ 483 1
+ 5 406
= 484 485
spec 23 1 148
spec 22 61 487
spec 486 470 488
* 1 475
* 125 475
+ 490 491
* 5 478
* 156 478
+ 493 494
= 495 1
+ 481 491
+ 483 494
= 498 484
= 494 1
+ 125 211
+ 1 156
= 311 502
spec 15 125 148
spec 503 211 504
* 125 51
+ 506 144
* 156 51
+ 508 167
= 509 1
+ 125 144
+ 156 167
= 512 311
refl 511
law 514
subst 513 144 211 229 515
+ 1 167
= 509 517
spec 53 125 148
refl 507
law 520
subst 518 506 125 519 521
subst 510 511 501 516 522
+ 51 1
* 156 524
+ 508 214
= 525 526
* 173 8
+ 236 193
= 528 529
all 530
spec 71 125 148
spec 531 51 532
spec 527 5 533
subst 500 507 501 523 534
subst 500 501 470 505 535
refl 497
law 537
subst 499 491 470 536 538
+ 1 494
= 495 540
= 493 1
+ 52 61
* 5 51
+ 544 405
+ 1 405
= 545 546
spec 53 1 148
refl 543
law 549
subst 547 52 1 548 550
* 5 524
+ 544 56
= 552 553
spec 71 1 148
spec 70 51 555
spec 554 5 556
subst 542 543 481 551 557
refl 492
law 559
subst 541 490 481 558 560
subst 496 497 482 539 561
* 477 1
+ 56 214
= 563 564
spec 77 1 148
spec 76 125 566
spec 565 475 567
subst 480 492 482 562 568
subst 480 482 472 489 569
* 474 6
* 477 95
= 572 563
= 95 1
+ 5 51
= 25 42
spec 15 5 148
spec 576 51 577
+ 17 51
= 1 579
= 579 1
+ 5 0
s 582
+ 17 0
s 584
= 585 106
add0 5
law 587
refl 583
law 589
subst 586 582 5 588 590
addS 5 0
law 592
subst 581 583 6 591 593
refl 575
law 595
subst 580 575 6 594 596
subst 574 575 475 578 597
refl 571
law 599
subst 573 6 475 598 600
spec 503 1 504
subst 465 126 474 602 467
subst 448 571 476 601 603
subst 448 476 472 570 604
subst 473 445 472 605 467
+ 470 481
+ 189 156
+ 608 483
= 609 1
+ 61 125
+ 1 611
+ 211 612
+ 405 156
+ 5 614
+ 189 615
= 616 1
+ 211 611
+ 1 618
+ 189 614
+ 5 620
= 621 8
+ 189 406
+ 189 1
+ 405 624
= 623 625
* 125 173
+ 627 8
+ 627 1
+ 5 629
= 628 630
all 631
spec 34 211 148
spec 632 61 633
spec 626 125 634
refl 619
law 636
subst 622 618 471 635 637
+ 189 8
+ 5 624
= 639 640
spec 632 1 633
spec 641 611 642
subst 617 619 472 638 643
+ 125 481
+ 211 645
+ 156 483
+ 189 647
= 648 624
= 647 1
+ 125 61
+ 1 651
+ 156 405
+ 5 653
= 654 8
spec 503 61 504
refl 652
law 657
subst 655 651 611 656 658
+ 156 8
+ 5 311
= 660 661
+ 173 8
+ 5 357
= 663 664
all 665
spec 34 125 148
spec 666 1 667
spec 662 61 668
subst 650 652 612 659 669
refl 646
law 671
subst 649 645 612 670 672
+ 608 1
+ 189 311
= 674 675
+ 627 5
+ 677 1
= 678 628
all 679
spec 23 211 148
spec 680 125 681
spec 676 481 682
subst 610 646 613 673 683
subst 610 613 472 644 684
+ 470 384
+ 608 413
= 687 674
= 413 1
= 413 56
subst 690 6 475 598 418
subst 689 490 481 558 691
refl 686
law 693
subst 688 384 481 692 694
= 443 427
= 442 1
= 442 214
subst 698 6 475 598 461
subst 697 491 470 536 699
refl 424
law 701
subst 696 338 470 700 702
subst 444 686 607 695 703
subst 444 607 472 685 704
subst 444 472 445 606 705
subst 444 445 425 469 706
mp 426 441 707
mp 385 423 708
mp 354 148 709
intro 710
gen 711
mp 129 148 712
intro 713
dne 714
intro 715
intro 716
gen 717
gen 718
gen 719
mp 138 383 720
intro 721
+ 5 106
= 723 0
= 106 0
imp 724 725
imp 122 726
all 727
= 428 0
= 0 0
imp 729 730
ind 122
refl 0
law 733
intro 734
mp 731 732 735
= 9 0
nz 8
law 738
s 18
= 740 1
+ 17 6
= 1 742
addS 5 1
law 744
refl 723
law 746
subst 743 723 9 745 747
subst 741 723 0 148 748
mp 737 739 749
intro 750
dne 751
intro 752
intro 753
gen 754
mp 728 736 755
gen 756
mp 124 722 757
intro 758
= 96 5
imp 760 86
all 761
imp 762 86
imp 763 86
= 8 95
imp 765 86
all 766
imp 767 86
imp 764 768
all 769
imp 119 770
all 771
imp 89 86
imp 121 86
all 774
imp 775 86
imp 773 776
all 777
ind 119
spec 89 1 148
mp 89 148 780
intro 781
dne 782
intro 783
gen 784
mp 778 779 785
spec 111 1 148
mp 105 787 148
= 25 432
imp 789 86
all 790
imp 791 86
s 156
= 8 793
imp 794 86
all 795
imp 796 86
subst 297 5 106 148 345
= 8 125
imp 799 86
all 800
imp 801 86
spec 102 1 148
spec 101 17 803
= 126 5
imp 805 86
all 806
imp 807 86
imp 808 86
spec 333 1 148
+ 432 1
= 811 17
imp 812 86
all 813
imp 814 86
+ 793 1
= 816 5
imp 817 86
all 818
imp 819 86
= 816 6
imp 821 86
all 822
imp 823 86
imp 327 824
spec 102 17 148
spec 825 1 826
mp 808 827 148
subst 820 106 5 798 828
mp 815 148 829
intro 830
mp 809 810 831
mp 802 804 832
subst 797 106 5 798 833
mp 792 148 834
intro 835
gen 836
mp 109 788 837
intro 838
dne 839
mp 768 148 840
intro 841
= 8 432
imp 843 86
all 844
imp 845 86
spec 89 6 148
subst 846 0 1 391 847
mp 768 148 848
intro 849
mp 105 842 850
intro 851
dne 852
intro 853
gen 854
intro 855
gen 856
mp 772 786 857
mp 120 759 858
intro 859
imp 725 86
= 6 106
imp 862 86
all 863
imp 864 86
imp 861 865
imp 111 866
all 867
imp 730 86
= 0 106
imp 870 86
all 871
imp 872 86
imp 869 873
ind 111
mp 730 148 734
intro 876
dne 877
intro 878
mp 874 875 879
= 106 106
spec 863 1 148
refl 106
law 883
mp 881 882 884
intro 885
intro 886
intro 887
gen 888
mp 868 880 889
mp 112 860 890
intro 891
= 811 95
imp 893 86
all 894
imp 895 86
spec 894 1 148
+ 432 5
= 898 106
+ 125 5
= 1 900
refl 25
law 902
subst 901 25 5 148 903
subst 297 5 25 904 345
= 898 1
+ 51 42
s 25
s 900
= 1 909
= 909 1
+ 42 51
+ 5 125
+ 913 51
= 914 1
+ 1 478
+ 5 524
+ 51 8
= 917 918
spec 34 1 148
spec 33 51 920
spec 919 17 921
+ 1 579
+ 125 51
+ 5 924
= 925 8
= 126 474
spec 15 17 148
spec 927 51 928
refl 923
law 930
subst 926 579 478 929 931
+ 913 1
+ 5 126
= 933 934
spec 22 17 487
spec 935 51 936
subst 915 923 916 932 937
subst 915 916 907 922 938
s 42
= 1 914
+ 42 0
s 942
+ 913 0
s 944
= 945 106
add0 42
law 947
refl 943
law 949
subst 946 942 42 948 950
addS 42 0
law 952
subst 915 943 940 951 953
refl 912
law 955
subst 941 912 940 954 956
= 909 106
spec 927 1 928
refl 908
law 960
subst 958 25 42 959 961
subst 911 940 912 957 962
subst 911 912 907 939 963
subst 910 908 907 964 961
+ 478 1
+ 51 125
+ 967 5
= 968 1
+ 51 25
+ 51 900
= 971 524
refl 970
law 973
subst 972 25 42 959 974
+ 967 1
+ 51 126
= 976 977
+ 475 1
= 979 918
all 980
spec 23 51 148
spec 981 17 982
spec 978 1 983
subst 969 970 907 975 984
= 898 13
= 432 1
= 1 924
= 924 1
s 394
= 990 106
add0 17
law 992
refl 585
law 994
subst 991 584 17 993 995
addS 17 0
law 997
subst 989 585 95 996 998
refl 579
law 1000
subst 988 579 95 999 1001
subst 987 579 478 929 1002
refl 96
law 1004
subst 986 95 478 1003 1005
subst 906 966 907 985 1006
subst 906 907 908 965 1007
subst 899 25 5 905 1008
mp 97 897 1009
intro 1010
mp 896 148 1011
intro 1012
gen 1013
mp 93 148 1014
intro 1015
dne 1016
intro 1017
gen 1018
gen 1019
mp 103 892 1020
intro 1021
spec 87 1 148
spec 3 1 148
mp 3 1023 1024
intro 1025
gen 1026
mp 90 1022 1027
intro 1028
* 66 106
* 17 132
= 1030 1031
imp 81 1032
all 1033
* 56 0
* 1 0
* 5 1036
= 1035 1037
ind 81
* 66 0
= 1040 1
= 0 1
* 5 0
* 17 0
= 1044 67
= 1 1043
mul0 1
law 1047
refl 1036
law 1049
subst 1046 1036 0 1048 1050
refl 1043
law 1052
subst 1045 0 1036 1051 1053
= 1 1044
mul0 5
law 1056
subst 1055 1043 0 1057 1053
subst 1042 1043 1037 1054 1058
mul0 56
law 1060
subst 1041 0 1037 1059 1061
mp 1038 1039 1062
* 142 6
= 1064 1
+ 79 66
* 142 5
+ 1067 142
= 1068 1
+ 80 66
* 125 66
+ 1071 142
= 1072 1
+ 56 5
* 17 1074
+ 66 17
* 125 1076
= 1077 149
= 1 449
mulS 5 1
law 1080
refl 132
law 1082
subst 1079 132 1074 1081 1083
refl 1075
law 1085
subst 1078 1074 132 1084 1086
= 1 1077
+ 66 1
* 125 1089
+ 1071 149
= 1090 1091
* 156 8
+ 247 214
= 1093 1094
all 1095
spec 71 17 148
spec 1096 56 1097
spec 1092 5 1098
subst 1088 1075 1070 1099 1086
subst 1073 1075 1031 1087 1100
+ 1 142
= 1068 1102
refl 1066
law 1104
subst 1103 79 80 148 1105
subst 1069 1070 1031 1101 1106
mulS 66 1
law 1108
subst 1065 1066 1031 1107 1109
intro 1110
gen 1111
mp 1034 1063 1112
gen 1113
gen 1114
mp 84 1029 1115
intro 1116
+ 125 17
* 1118 5
= 1119 1
* 1 18
* 5 1118
= 1122 1
+ 263 61
+ 211 405
= 1125 1
+ 67 61
+ 144 405
+ 144 1
= 1128 1129
spec 63 1 148
spec 62 5 1131
refl 1127
law 1133
subst 1130 61 56 1132 1134
= 1125 546
spec 62 17 1131
refl 1124
law 1138
subst 1136 263 67 1137 1139
subst 1126 1127 74 1135 1140
* 5 126
+ 211 56
= 1142 1143
spec 70 17 555
spec 1144 5 1145
subst 1123 1124 74 1141 1146
* 1118 1
* 1 1118
= 1148 1149
spec 63 18 148
spec 1150 1 1151
subst 1120 1121 74 1147 1152
gen 1153
gen 1154
gen 1155
mp 78 1117 1156
intro 1157
* 17 723
+ 66 131
= 1159 1160
imp 69 1161
all 1162
* 5 428
+ 56 1043
= 1164 1165
ind 69
* 17 582
= 1168 1
= 66 1
+ 56 0
+ 66 0
= 1172 1089
refl 1171
law 1174
subst 1173 0 1043 1058 1175
= 1 1172
add0 56
law 1178
subst 1177 1171 56 1179 1175
subst 1170 1171 1165 1176 1180
= 1168 67
add0 1
law 1183
refl 1164
law 1185
subst 1182 428 1 1184 1186
subst 1169 56 1165 1181 1187
mp 1166 1167 1188
* 125 742
= 1190 1
* 17 9
* 125 740
= 1193 1
+ 65 17
* 125 18
+ 1196 125
= 1197 1
+ 68 17
+ 142 144
+ 1200 125
= 1201 1
+ 67 17
+ 66 1203
+ 144 125
+ 142 1205
+ 142 1
= 1206 1207
mulS 17 1
law 1209
subst 339 131 1203 1210 341
refl 1204
law 1212
subst 1208 1203 131 1211 1213
+ 1200 1
+ 142 1129
= 1215 1216
+ 187 5
+ 1218 1
+ 187 8
= 1219 1220
all 1221
spec 23 66 148
spec 1222 67 1223
spec 1217 17 1224
subst 1202 1204 1160 1214 1225
= 1197 474
refl 1195
law 1228
subst 1227 65 68 148 1229
subst 1198 1199 1160 1226 1230
mulS 17 8
law 1232
subst 1194 1195 1160 1231 1233
= 1190 149
refl 1159
law 1236
subst 1235 723 9 745 1237
subst 1191 1192 1160 1234 1238
intro 1239
gen 1240
mp 1163 1189 1241
gen 1242
gen 1243
mp 72 1158 1244
intro 1245
* 106 5
= 132 1247
imp 62 1248
all 1249
= 1036 48
ind 62
= 1043 1
* 0 5
= 1 1254
spec 49 1 148
refl 48
law 1257
subst 1255 48 0 1256 1258
subst 1253 0 48 1259 1048
mp 1251 1252 1260
= 449 1
= 1076 1
+ 61 5
* 6 17
= 1 1265
spec 59 1 148
spec 58 5 1267
refl 1247
law 1269
subst 1266 1247 1264 1268 1270
= 1076 42
refl 1074
law 1273
subst 1272 56 61 148 1274
subst 1263 1264 1247 1271 1275
subst 1262 1074 1247 1276 1081
intro 1277
gen 1278
mp 1250 1261 1279
gen 1280
mp 64 1246 1281
intro 1282
* 6 106
+ 132 106
= 1284 1285
imp 58 1286
all 1287
* 106 0
+ 1036 0
= 1289 1290
ind 58
* 6 0
= 1293 1
+ 1043 0
= 1 1295
add0 1036
law 1297
refl 1290
law 1299
subst 1296 1290 1036 1298 1300
subst 1042 1036 1290 1301 1051
mul0 106
law 1303
subst 1294 0 1290 1302 1304
mp 1291 1292 1305
* 95 6
= 1307 1
+ 55 6
* 95 5
+ 1310 95
= 1311 1
+ 57 6
+ 66 5
+ 1314 95
= 1315 1
+ 57 5
s 1317
+ 1314 17
s 1319
= 1320 1
+ 1074 1
s 1322
+ 1076 5
s 1324
= 1325 1
+ 1074 106
+ 1076 6
+ 1 6
= 1328 1329
refl 1327
law 1331
subst 1330 1074 132 1084 1332
= 1 1328
addS 1074 1
law 1335
subst 1334 1327 1323 1336 1332
subst 1326 1327 1285 1333 1337
= 1320 106
+ 1314 1
+ 1089 5
= 1340 1341
+ 142 5
+ 1343 1
+ 1207 5
= 1344 1345
all 1346
spec 29 56 148
spec 1347 1 1348
spec 1342 5 1349
refl 1318
law 1351
subst 1339 1317 1322 1350 1352
subst 1321 1323 1285 1338 1353
addS 57 5
law 1355
subst 1316 1318 1285 1354 1356
+ 1 95
= 1311 1358
refl 1309
law 1360
subst 1359 55 57 148 1361
subst 1312 1313 1285 1357 1362
mulS 6 1
law 1364
subst 1308 1309 1285 1363 1365
intro 1366
gen 1367
mp 1288 1306 1368
gen 1369
mp 60 1283 1370
intro 1371
= 544 1
+ 1036 1
+ 1043 5
= 1375 1
= 1375 13
refl 1374
law 1378
subst 1377 1036 0 1048 1379
subst 1376 2 1 1024 1380
mulS 1 0
law 1382
subst 1373 1374 1 1381 1383
gen 1384
mp 54 1372 1385
intro 1386
* 0 106
= 1388 0
imp 49 1389
all 1390
* 0 0
= 1392 0
ind 49
mul0 0
law 1395
mp 1393 1394 1396
* 0 6
= 1398 1
+ 48 0
+ 1254 0
= 1401 1
add0 48
law 1403
subst 1402 48 0 148 1404
mulS 0 1
law 1406
subst 1399 1400 0 1405 1407
intro 1408
gen 1409
mp 1391 1397 1410
mp 50 1387 1411
intro 1412
= 126 25
imp 1414 354
= 311 8
imp 1416 364
all 1417
spec 40 17 148
spec 1418 5 1419
spec 1415 1 1420
= 900 1
= 913 1
spec 15 1 148
spec 14 5 1424
subst 1423 13 8 1425 148
subst 1422 42 8 1426 959
mp 36 1421 1427
intro 1428
gen 1429
gen 1430
gen 1431
mp 47 1413 1432
intro 1433
+ 17 106
= 1435 723
imp 1436 37
imp 38 1437
all 1438
= 582 428
= 5 1
imp 1440 1441
ind 38
= 17 1
= 584 1
subst 1445 428 1 1184 148
= 1 584
refl 582
law 1448
subst 1447 582 5 588 1449
subst 1444 582 1 1446 1450
intro 1451
mp 1442 1443 1452
= 908 9
inj 25 8
law 1455
+ 125 6
= 1457 1
subst 1458 723 9 745 148
= 1 1457
addS 17 1
law 1461
refl 1435
law 1463
subst 1460 1435 908 1462 1464
subst 911 1435 9 1459 1465
mp 1454 1456 1466
mp 36 148 1467
intro 1468
intro 1469
gen 1470
mp 1439 1453 1471
gen 1472
gen 1473
mp 41 1434 1474
intro 1475
+ 125 18
= 1477 1
+ 1118 5
= 1479 1
+ 5 17
+ 1481 1
+ 17 125
+ 1483 1
+ 17 126
= 1484 1485
+ 900 1
+ 125 8
= 1487 1488
all 1489
spec 23 5 148
spec 1490 17 1491
spec 1486 1 1492
= 1479 13
spec 927 5 928
refl 19
law 1496
subst 1494 18 1481 1495 1497
subst 1480 1482 31 1493 1498
= 1 1479
+ 1118 1
+ 125 25
= 1501 1502
+ 446 1
= 1504 660
all 1505
spec 23 17 148
spec 1506 5 1507
spec 1503 1 1508
subst 1500 19 20 1509 1497
subst 1478 19 31 1499 1510
gen 1511
gen 1512
gen 1513
mp 35 1476 1514
intro 1515
+ 17 13
+ 900 17
= 1 1518
spec 1506 1 1507
spec 1489 5 1520
refl 26
law 1522
subst 1519 26 1517 1521 1523
= 1477 126
spec 576 1 577
refl 20
law 1527
subst 1525 8 13 1526 1528
subst 1478 1517 26 1524 1529
subst 1480 20 26 1530 1509
gen 1531
gen 1532
gen 1533
mp 30 1516 1534
intro 1535
+ 18 106
+ 17 723
= 1537 1538
imp 21 1539
all 1540
+ 8 0
+ 5 428
= 1542 1543
ind 21
+ 18 0
= 1546 1
= 18 25
= 1 582
refl 428
law 1550
subst 1549 428 1 1184 1551
refl 8
law 1553
subst 1548 1 428 1552 1554
add0 8
law 1556
subst 1547 8 1543 1555 1557
mp 1544 1545 1558
+ 1118 6
= 1560 1
s 19
s 1479
= 1563 1
s 20
s 1477
= 1566 1
+ 17 9
+ 125 740
= 1569 126
refl 1568
law 1571
subst 1570 9 723 748 1572
= 1 1569
addS 17 8
law 1575
subst 1574 1568 1565 1576 1572
subst 1567 1568 1538 1573 1577
= 1563 106
refl 1562
law 1580
subst 1579 19 20 148 1581
subst 1564 1565 1538 1578 1582
addS 18 1
law 1584
subst 1561 1562 1538 1583 1585
intro 1586
gen 1587
mp 1541 1559 1588
gen 1589
gen 1590
mp 24 1536 1591
intro 1592
+ 106 5
= 723 1594
imp 14 1595
all 1596
= 428 2
ind 14
= 582 1
+ 0 5
= 1 1601
refl 2
law 1603
subst 1602 2 1 1024 1604
subst 1600 1 2 1605 1184
mp 1598 1599 1606
= 742 1
s 13
+ 6 17
= 1 1610
spec 11 1 148
spec 10 5 1612
refl 1594
law 1614
subst 1611 1594 1609 1613 1615
= 740 106
refl 9
law 1618
subst 1617 8 13 148 1619
subst 741 1609 1594 1616 1620
subst 1608 9 1594 1621 745
intro 1622
gen 1623
mp 1597 1607 1624
gen 1625
mp 16 1593 1626
intro 1627
+ 6 106
s 723
= 1629 1630
imp 10 1631
all 1632
+ 106 0
s 428
= 1634 1635
ind 10
+ 6 0
= 1638 1
subst 862 1 428 1552 884
add0 106
law 1641
subst 1639 106 1635 1640 1642
mp 1636 1637 1643
+ 95 6
= 1645 1
s 7
+ 95 5
s 1648
= 1649 1
s 9
s 740
= 1652 106
refl 1651
law 1654
subst 1653 9 723 748 1655
= 1649 106
refl 1647
law 1658
subst 1657 7 9 148 1659
subst 1650 1651 1630 1656 1660
addS 6 1
law 1662
subst 1646 1647 1630 1661 1663
intro 1664
gen 1665
mp 1633 1644 1666
gen 1667
mp 12 1628 1668
intro 1669
+ 0 106
= 1671 106
imp 3 1672
all 1673
+ 0 0
= 1675 0
ind 3
add0 0
law 1678
mp 1676 1677 1679
+ 0 6
= 1681 1
s 2
s 1601
= 1684 106
refl 1683
law 1686
subst 1685 2 1 148 1687
addS 0 1
law 1689
subst 1682 1683 106 1688 1690
intro 1691
gen 1692
mp 1674 1680 1693
mp 4 1670 1694"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = 0) → False) → (((∀ n3 : Nat, ((((n0 * n1) * n3) = (n0 * n2)) → False)) → False) → ((∀ n3 : Nat, (((n1 * n3) = n2) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = 0) → False) → ((∃ n3 : Nat, (((n0 * n1) * n3) = (n0 * n2))) → (∃ n3 : Nat, ((n1 * n3) = n2))))))) :=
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
