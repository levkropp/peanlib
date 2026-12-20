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
v n0
* 0 1
v n2
= 2 3
bot
imp 4 5
all 6
imp 7 5
z
= 3 9
= 1 9
imp 10 11
s 9
+ 13 1
= 14 0
imp 15 5
all 16
imp 17 5
v n1
s 19
+ 20 1
v n4
= 21 22
imp 23 5
all 24
imp 25 5
* 0 19
+ 27 1
= 28 3
imp 29 5
imp 26 30
imp 31 5
imp 32 5
all 33
imp 34 5
imp 18 35
imp 36 5
imp 12 37
imp 38 5
* 3 1
= 40 19
imp 39 41
imp 8 42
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
= 8 5
bot
imp 75 76
all 77
imp 78 76
all 79
= 2 5
imp 81 76
all 82
imp 83 76
all 84
= 5 1
= 25 5
imp 87 76
all 88
imp 89 76
imp 86 90
all 91
all 92
v n3
+ 94 1
= 95 17
imp 96 76
all 97
imp 98 76
= 95 5
imp 100 76
all 101
imp 102 76
imp 90 103
imp 99 104
all 105
all 106
all 107
v n4
+ 109 1
= 110 94
imp 111 76
all 112
imp 113 76
+ 109 17
+ 115 1
+ 94 5
= 116 117
imp 118 76
all 119
imp 120 76
imp 90 121
imp 114 122
all 123
all 124
all 125
all 126
* 109 17
+ 128 1
* 94 5
= 129 130
imp 131 76
all 132
imp 133 76
imp 90 134
imp 114 135
all 136
all 137
all 138
all 139
s 17
+ 141 1
= 142 6
imp 143 76
all 144
imp 145 76
imp 90 146
all 147
all 148
= 7 5
imp 150 76
all 151
imp 152 76
imp 153 76
all 154
= 142 5
imp 156 76
all 157
imp 158 76
imp 86 76
imp 159 160
all 161
all 162
= 1 0
imp 164 76
s 1
= 5 166
imp 167 76
all 168
imp 169 76
imp 165 170
all 171
imp 90 76
= 8 17
imp 174 76
all 175
imp 176 76
imp 173 177
all 178
all 179
imp 160 159
imp 90 181
all 182
all 183
imp 177 86
imp 90 185
all 186
all 187
s 0
+ 189 1
= 190 5
imp 191 76
all 192
imp 193 76
imp 194 170
all 195
= 7 17
imp 197 76
all 198
imp 199 76
imp 173 200
all 201
all 202
s 109
+ 204 1
v n5
s 206
= 205 207
imp 208 76
all 209
imp 210 76
* 204 5
+ 212 94
= 213 206
* 204 1
+ 215 17
= 216 206
imp 217 177
imp 214 218
imp 211 219
all 220
all 221
all 222
all 223
all 224
all 225
s 94
+ 227 1
= 228 206
imp 229 76
all 230
imp 231 76
* 109 94
+ 233 17
= 234 206
imp 235 76
imp 232 236
imp 237 76
= 7 206
imp 239 76
all 240
imp 241 76
* 109 5
+ 243 1
= 244 206
imp 245 76
imp 242 246
imp 247 76
= 94 5
= 17 1
imp 250 76
imp 249 251
imp 252 76
imp 248 253
imp 238 254
all 255
all 256
all 257
all 258
all 259
all 260
= 17 0
= 5 0
imp 262 263
= 190 94
imp 265 76
all 266
imp 267 76
= 7 109
imp 269 76
all 270
imp 271 76
* 94 17
+ 273 1
= 274 109
imp 275 76
imp 272 276
imp 277 76
imp 278 76
all 279
imp 280 76
imp 268 281
imp 282 76
imp 264 283
imp 284 76
imp 262 164
+ 130 1
= 287 109
imp 288 76
imp 272 289
imp 290 76
imp 291 76
all 292
imp 293 76
imp 268 294
imp 295 76
imp 286 296
imp 297 76
imp 298 86
imp 285 299
all 300
all 301
all 302
all 303
= 7 94
imp 305 76
all 306
imp 307 76
+ 62 1
= 309 94
imp 310 76
imp 308 311
imp 312 76
imp 313 285
all 314
all 315
all 316
all 317
* 94 1
= 319 17
imp 320 76
all 321
hyp
= 130 17
= 94 0
imp 325 76
= 128 1
* 109 1
= 128 328
imp 325 164
= 190 109
imp 331 76
all 332
imp 333 76
= 244 94
imp 335 76
imp 242 336
imp 337 76
imp 338 76
all 339
imp 340 76
imp 334 341
imp 342 76
imp 330 343
imp 344 76
imp 325 263
= 129 94
imp 347 76
imp 242 348
imp 349 76
imp 350 76
all 351
imp 352 76
imp 334 353
imp 354 76
imp 346 355
imp 356 76
= 109 0
imp 358 262
= 190 206
imp 360 76
all 361
imp 362 76
v n6
= 7 364
imp 365 76
all 366
imp 367 76
* 206 94
+ 369 1
= 370 109
imp 371 76
imp 368 372
imp 373 76
imp 374 76
all 375
imp 376 76
imp 363 377
imp 378 76
imp 359 379
imp 380 76
imp 358 164
* 206 5
+ 383 1
= 384 109
imp 385 76
imp 368 386
imp 387 76
imp 388 76
all 389
imp 390 76
imp 363 391
imp 392 76
imp 382 393
imp 394 76
imp 395 250
imp 381 396
= 206 0
imp 398 263
= 190 364
imp 400 76
all 401
imp 402 76
v n7
= 7 404
imp 405 76
all 406
imp 407 76
* 364 17
+ 409 1
= 410 206
imp 411 76
imp 408 412
imp 413 76
imp 414 76
all 415
imp 416 76
imp 403 417
imp 418 76
imp 399 419
imp 420 76
imp 398 164
* 364 5
+ 423 1
= 424 206
imp 425 76
imp 408 426
imp 427 76
imp 428 76
all 429
imp 430 76
imp 403 431
imp 432 76
imp 422 433
imp 434 76
imp 435 86
imp 421 436
all 437
= 274 364
imp 439 76
imp 272 440
imp 441 76
imp 442 76
all 443
imp 444 76
imp 268 445
imp 446 76
imp 264 447
imp 448 76
= 287 364
imp 450 76
imp 272 451
imp 452 76
imp 453 76
all 454
imp 455 76
imp 268 456
imp 457 76
imp 286 458
imp 459 76
imp 460 86
imp 449 461
all 462
all 463
spec 303 17 323
spec 464 94 465
spec 438 5 466
spec 397 1 467
mp 357 468 323
+ 319 0
= 470 17
imp 471 76
imp 334 472
imp 473 76
imp 358 263
* 206 17
+ 476 1
= 477 109
imp 478 76
imp 368 479
imp 480 76
imp 481 76
all 482
imp 483 76
imp 363 484
imp 485 76
imp 475 486
imp 487 76
imp 338 488
imp 388 421
all 490
= 309 206
imp 492 76
imp 308 493
imp 494 76
imp 495 449
all 496
all 497
spec 317 17 323
spec 498 94 499
spec 491 1 500
spec 489 0 501
= 0 94
imp 503 76
= 2 109
imp 505 76
all 506
imp 507 76
= 0 1
imp 509 76
imp 510 194
imp 84 511
spec 183 0 323
spec 512 94 513
spec 84 94 323
mp 508 514 515
refl 0
law 517
subst 164 0 94 323 518
mp 325 323 519
intro 520
mp 504 516 521
mp 334 323 522
+ 243 0
= 524 1
* 1 94
= 1 243
* 1 109
= 328 528
spec 59 94 323
spec 529 1 530
refl 319
law 532
subst 527 319 526 531 533
+ 526 0
add0 526
law 536
+ 1 0
= 524 538
refl 470
law 540
subst 539 319 526 531 541
subst 525 535 526 537 542
subst 525 526 319 534 543
subst 525 319 17 323 544
mp 471 523 545
intro 546
mp 474 502 547
mp 345 469 548
refl 130
law 550
subst 329 5 1 549 551
subst 327 319 17 323 552
mp 324 323 553
intro 554
* 0 5
* 0 17
= 557 1
= 556 1
= 556 57
= 1 109
refl 94
law 562
subst 561 94 0 323 563
refl 48
law 565
subst 560 0 94 564 566
subst 559 319 17 323 567
= 1 556
spec 49 1 323
subst 569 48 0 570 566
spec 49 5 323
subst 558 0 48 571 572
subst 558 48 17 568 573
* 1 17
= 128 575
subst 576 94 0 323 551
subst 327 556 17 574 577
mp 324 323 578
intro 579
mp 326 555 580
intro 581
dne 582
mp 324 323 583
intro 584
gen 585
mp 322 323 586
intro 587
dne 588
intro 589
intro 590
gen 591
gen 592
gen 593
intro 594
= 0 17
imp 194 510
spec 162 0 323
spec 597 17 598
= 190 6
imp 600 76
all 601
imp 602 76
= 190 141
imp 604 76
all 605
imp 606 76
imp 159 194
imp 607 608
= 190 17
imp 610 76
all 611
imp 612 76
imp 90 194
imp 613 614
all 615
spec 107 189 323
spec 616 166 617
spec 609 17 618
imp 84 603
spec 148 0 323
spec 620 1 621
spec 84 1 323
mp 84 622 623
mp 603 619 624
mp 308 323 323
intro 626
intro 627
mp 312 323 628
intro 629
dne 630
mp 308 625 631
mp 268 599 632
= 1 94
refl 17
law 635
subst 634 17 0 323 636
mp 596 633 637
intro 638
dne 639
intro 640
mp 264 323 641
spec 279 1 323
mp 313 643 323
intro 644
intro 645
mp 282 642 646
intro 647
intro 648
gen 649
gen 650
gen 651
gen 652
mp 318 595 653
intro 654
imp 262 76
mp 282 323 323
intro 657
intro 658
mp 284 323 659
intro 660
dne 661
imp 596 76
= 2 94
imp 664 76
all 665
imp 666 76
spec 512 17 513
spec 84 17 323
mp 667 668 669
subst 164 0 17 323 518
mp 262 323 671
intro 672
mp 663 670 673
mp 268 662 674
= 129 206
imp 676 76
imp 242 677
imp 678 76
imp 679 76
all 680
imp 681 76
imp 334 682
imp 683 76
imp 346 684
mp 683 323 323
intro 686
intro 687
mp 685 323 688
intro 689
dne 690
mp 334 691 522
= 94 17
imp 693 160
= 142 206
imp 695 76
all 696
imp 697 76
+ 233 5
= 699 206
imp 700 76
imp 698 701
imp 702 76
= 228 364
imp 704 76
all 705
imp 706 76
* 206 109
+ 708 17
= 709 364
imp 710 76
imp 707 711
imp 712 76
= 370 364
imp 714 76
imp 368 715
imp 716 76
= 109 94
imp 718 251
imp 719 76
imp 717 720
imp 713 721
= 205 404
imp 723 76
all 724
imp 725 76
* 364 206
+ 727 94
= 728 404
imp 729 76
imp 726 730
imp 731 76
= 424 404
imp 733 76
imp 408 734
imp 735 76
= 206 5
= 94 1
imp 738 76
imp 737 739
imp 740 76
imp 736 741
imp 732 742
all 743
v n8
= 228 745
imp 746 76
all 747
imp 748 76
* 404 364
+ 750 17
= 751 745
imp 752 76
imp 749 753
imp 754 76
= 7 745
imp 756 76
all 757
imp 758 76
* 404 5
+ 760 1
= 761 745
imp 762 76
imp 759 763
imp 764 76
= 364 5
imp 766 251
imp 767 76
imp 765 768
imp 755 769
all 770
all 771
v n9
= 228 773
imp 774 76
all 775
imp 776 76
* 745 94
+ 778 17
= 779 773
imp 780 76
imp 777 781
imp 782 76
= 7 773
imp 784 76
all 785
imp 786 76
* 745 5
+ 788 1
= 789 773
imp 790 76
imp 787 791
imp 792 76
imp 793 253
imp 783 794
all 795
all 796
all 797
v n10
= 234 799
imp 800 76
imp 232 801
imp 802 76
= 244 799
imp 804 76
imp 242 805
imp 806 76
imp 807 253
imp 803 808
all 809
all 810
all 811
all 812
spec 260 206 323
spec 813 109 814
spec 798 94 815
spec 772 5 816
spec 744 17 817
spec 722 1 818
mp 703 819 323
mp 679 820 323
mp 693 323 323
intro 822
intro 823
mp 694 821 824
intro 825
dne 826
intro 827
mp 676 323 323
intro 829
intro 830
mp 678 323 831
intro 832
dne 833
mp 676 828 834
intro 835
mp 242 323 323
intro 837
intro 838
mp 678 323 839
intro 840
dne 841
mp 242 836 842
intro 843
mp 679 844 323
mp 693 323 845
intro 846
gen 847
mp 681 692 848
intro 849
dne 850
intro 851
mp 275 323 323
intro 853
intro 854
mp 277 323 855
intro 856
dne 857
mp 275 852 858
intro 859
mp 272 323 323
intro 861
intro 862
mp 277 323 863
intro 864
dne 865
mp 272 860 866
intro 867
mp 278 868 323
mp 37 323 869
intro 870
gen 871
mp 280 675 872
intro 873
dne 874
mp 86 323 875
intro 876
= 1 5
mp 286 323 323
intro 879
intro 880
mp 297 323 881
intro 882
dne 883
mp 262 884 323
refl 1
law 886
subst 878 1 0 885 887
mp 264 323 323
intro 889
intro 890
mp 284 323 891
intro 892
dne 893
mp 262 894 323
subst 250 0 1 888 895
mp 86 323 896
intro 897
mp 656 877 898
intro 899
dne 900
intro 901
intro 902
gen 903
gen 904
gen 905
gen 906
mp 304 655 907
intro 908
= 206 166
imp 910 76
all 911
spec 195 109 323
= 190 227
imp 914 76
all 915
imp 916 76
= 190 204
imp 918 76
all 919
imp 920 76
= 205 5
imp 922 76
all 923
imp 924 76
imp 925 194
imp 921 926
spec 616 141 617
spec 927 109 928
spec 620 17 621
mp 667 930 669
mp 917 929 931
mp 232 323 323
intro 933
intro 934
mp 237 323 935
intro 936
dne 937
mp 232 932 938
mp 363 913 939
= 109 17
imp 249 76
imp 941 942
imp 943 76
= 205 6
imp 945 76
all 946
imp 947 76
* 166 109
+ 949 94
= 950 364
imp 951 76
imp 948 952
imp 953 76
* 166 17
+ 955 5
= 956 364
imp 957 76
imp 146 958
imp 959 76
= 95 206
imp 961 76
all 962
imp 963 76
+ 206 1
= 965 94
imp 966 76
all 967
imp 968 76
+ 364 1
= 970 5
imp 971 76
all 972
imp 973 76
= 8 364
imp 975 76
all 976
imp 977 76
= 206 1
imp 978 979
imp 974 980
spec 187 109 323
spec 981 17 982
= 228 141
imp 984 76
all 985
imp 986 76
* 6 94
+ 988 17
= 989 404
+ 51 109
= 991 404
= 8 109
imp 993 76
all 994
imp 995 76
imp 992 996
imp 990 997
imp 987 998
= 205 227
imp 1000 76
all 1001
imp 1002 76
* 141 5
+ 1004 94
= 1005 745
* 141 1
+ 1007 206
= 1008 745
imp 1009 177
imp 1006 1010
imp 1003 1011
all 1012
+ 207 1
= 1014 204
imp 1015 76
all 1016
imp 1017 76
* 227 5
+ 1019 109
= 1020 773
* 227 1
+ 1022 17
= 1023 773
imp 1024 177
imp 1021 1025
imp 1018 1026
all 1027
all 1028
= 213 799
= 216 799
imp 1031 177
imp 1030 1032
imp 211 1033
all 1034
all 1035
all 1036
v n11
= 213 1038
= 216 1038
imp 1040 177
imp 1039 1041
imp 211 1042
all 1043
all 1044
all 1045
all 1046
spec 225 364 323
spec 1047 1 1048
spec 1037 5 1049
spec 1029 94 1050
spec 1013 17 1051
spec 999 109 1052
mp 146 1053 323
mp 957 1054 323
mp 951 1055 323
mp 969 983 1056
= 1014 141
imp 1058 76
all 1059
imp 1060 76
* 6 206
+ 1062 109
= 1063 404
+ 51 17
= 1065 404
imp 1066 978
imp 1064 1067
imp 1061 1068
s 364
+ 1070 1
= 1071 227
imp 1072 76
all 1073
imp 1074 76
+ 1004 206
= 1076 745
+ 1007 94
= 1078 745
imp 1079 177
imp 1077 1080
imp 1075 1081
all 1082
s 404
+ 1084 1
= 1085 204
imp 1086 76
all 1087
imp 1088 76
+ 1019 364
= 1090 773
imp 1091 1025
imp 1089 1092
all 1093
all 1094
spec 1037 94 1049
spec 1095 5 1096
spec 1083 109 1097
spec 1069 17 1098
mp 948 1099 323
mp 951 1100 323
mp 957 1101 323
mp 964 1057 1102
mp 941 323 1103
+ 949 5
= 950 1105
+ 1 109
= 1107 42
imp 1108 941
+ 1 206
= 1110 13
imp 1111 737
all 1112
spec 46 94 323
spec 1113 5 1114
spec 1109 949 1115
= 1063 1
= 404 1
= 989 1065
= 1 206
refl 109
law 1121
subst 1120 109 17 1103 1122
refl 956
law 1124
subst 1119 17 109 1123 1125
= 1 989
subst 1127 956 364 323 1125
subst 1118 956 1105 1126 1128
subst 1117 364 1105 1129 323
mp 1106 1116 1130
mp 249 1104 1131
intro 1132
intro 1133
mp 957 323 323
intro 1135
intro 1136
mp 959 323 1137
intro 1138
dne 1139
mp 957 1134 1140
intro 1141
mp 146 323 323
intro 1143
intro 1144
mp 959 323 1145
intro 1146
dne 1147
mp 146 1142 1148
intro 1149
= 228 5
imp 1151 76
all 1152
imp 1153 76
+ 526 17
= 1155 404
imp 1156 76
imp 1154 1157
imp 1158 76
subst 1159 206 166 323 323
mp 960 1150 1160
intro 1161
mp 951 323 323
intro 1163
intro 1164
mp 953 323 1165
intro 1166
dne 1167
mp 951 1162 1168
intro 1169
mp 948 323 323
intro 1171
intro 1172
mp 953 323 1173
intro 1174
dne 1175
mp 948 1170 1176
intro 1177
= 1014 5
imp 1179 76
all 1180
imp 1181 76
* 1 206
+ 1183 109
= 1184 404
imp 1185 76
imp 1182 1186
imp 1187 76
subst 1188 206 166 323 323
mp 954 1178 1189
mp 944 323 1190
intro 1191
gen 1192
mp 912 940 1193
intro 1194
dne 1195
intro 1196
intro 1197
gen 1198
gen 1199
gen 1200
gen 1201
gen 1202
gen 1203
mp 261 909 1204
intro 1205
* 207 17
+ 1207 109
s 1208
+ 1209 1
= 1210 1208
imp 1211 76
all 1212
imp 1213 76
spec 154 213 323
* 207 5
+ 1216 94
+ 1217 1
= 1218 1208
imp 1219 76
all 1220
imp 1221 76
= 1210 1217
imp 1223 76
all 1224
imp 1225 76
* 1070 94
+ 1227 206
s 1228
+ 1229 1
* 1070 17
+ 1231 109
= 1230 1232
imp 1233 76
all 1234
imp 1235 76
+ 1232 1
= 1237 5
imp 1238 76
all 1239
imp 1240 76
= 1230 5
imp 1242 76
all 1243
imp 1244 76
imp 1241 1245
imp 1236 1246
* 1084 109
+ 1248 364
s 1249
+ 1250 1
= 1251 17
imp 1252 76
all 1253
imp 1254 76
= 1251 5
imp 1256 76
all 1257
imp 1258 76
imp 90 1259
imp 1255 1260
all 1261
s 213
spec 107 1263 323
spec 1262 216 1264
spec 1247 213 1265
+ 1207 207
+ 1267 1
= 1268 1217
imp 1269 76
all 1270
imp 1271 76
= 1210 1267
imp 1273 76
all 1274
imp 1275 76
+ 1227 1070
= 1230 1277
imp 1278 76
all 1279
imp 1280 76
+ 1277 1
= 1282 5
imp 1283 76
all 1284
imp 1285 76
imp 1286 1245
imp 1281 1287
+ 212 204
spec 1262 1289 1264
spec 1288 216 1290
+ 1207 204
+ 1292 1
= 1293 1267
imp 1294 76
all 1295
imp 1296 76
= 1210 1292
imp 1298 76
all 1299
imp 1300 76
+ 1227 207
= 1230 1302
imp 1303 76
all 1304
imp 1305 76
+ 1302 1
= 1307 5
imp 1308 76
all 1309
imp 1310 76
imp 1311 1245
imp 1306 1312
+ 212 227
spec 1262 1314 1264
spec 1313 1289 1315
= 1263 1314
= 1209 1
imp 1318 1245
spec 92 1263 323
spec 1319 1314 1320
= 1 1292
addS 212 94
law 1323
refl 1314
law 1325
subst 1322 1314 1263 1324 1326
mp 1317 1321 1327
mp 1301 1316 1328
+ 1207 1
= 1330 1207
imp 1331 76
all 1332
imp 1333 76
+ 1227 1
= 1335 1227
imp 1336 76
all 1337
imp 1338 76
+ 1227 5
= 1307 1340
imp 1341 76
all 1342
imp 1343 76
imp 1182 1344
imp 1339 1345
+ 1248 1
= 1347 1248
imp 1348 76
all 1349
imp 1350 76
+ 1248 17
+ 1352 1
+ 1248 5
= 1353 1354
imp 1355 76
all 1356
imp 1357 76
imp 90 1358
imp 1351 1359
all 1360
s 745
* 1362 206
+ 1363 1
= 1364 94
imp 1365 76
all 1366
imp 1367 76
+ 1363 17
+ 1369 1
= 1370 117
imp 1371 76
all 1372
imp 1373 76
imp 90 1374
imp 1368 1375
all 1376
all 1377
spec 126 212 323
spec 1378 212 1379
spec 1361 227 1380
spec 1346 204 1381
spec 79 212 323
mp 1334 1382 1383
mp 211 1384 323
mp 1297 1329 1385
mp 1276 1291 1386
+ 1216 1
= 1388 1217
imp 1389 76
all 1390
imp 1391 76
= 1268 1216
imp 1393 76
all 1394
imp 1395 76
= 1282 1231
imp 1397 76
all 1398
imp 1399 76
+ 1231 1
= 1401 5
imp 1402 76
all 1403
imp 1404 76
imp 1405 1286
imp 1400 1406
+ 1248 1084
+ 1408 1
= 1409 17
imp 1410 76
all 1411
imp 1412 76
= 1409 5
imp 1414 76
all 1415
imp 1416 76
imp 90 1417
imp 1413 1418
all 1419
spec 107 1289 323
spec 1420 215 1421
spec 1407 216 1422
* 207 141
+ 1424 1
= 1425 1216
imp 1426 76
all 1427
imp 1428 76
= 1268 1424
imp 1430 76
all 1431
imp 1432 76
* 1070 227
= 1282 1434
imp 1435 76
all 1436
imp 1437 76
+ 1434 1
= 1439 5
imp 1440 76
all 1441
imp 1442 76
imp 1443 1286
imp 1438 1444
* 204 6
spec 1420 1446 1421
spec 1445 215 1447
= 1289 1446
= 1267 1
imp 1450 1286
spec 92 1289 323
spec 1451 1446 1452
= 1 1424
mulS 204 5
law 1455
refl 1446
law 1457
subst 1454 1446 1289 1456 1458
mp 1449 1453 1459
mp 1433 1448 1460
= 1014 207
imp 1462 76
all 1463
imp 1464 76
= 1071 1070
imp 1466 76
all 1467
imp 1468 76
* 1070 5
= 1439 1470
imp 1471 76
all 1472
imp 1473 76
imp 1154 1474
imp 1469 1475
= 1085 1084
imp 1477 76
all 1478
imp 1479 76
* 1084 17
+ 1481 1
* 1084 5
= 1482 1483
imp 1484 76
all 1485
imp 1486 76
imp 90 1487
imp 1480 1488
all 1489
+ 1362 1
= 1491 94
imp 1492 76
all 1493
imp 1494 76
* 1362 17
+ 1496 1
= 1497 130
imp 1498 76
all 1499
imp 1500 76
imp 90 1501
imp 1495 1502
all 1503
all 1504
spec 139 204 323
spec 1505 204 1506
spec 1490 6 1507
spec 1476 1 1508
spec 79 204 323
mp 1465 1509 1510
mp 159 1511 323
mp 1429 1461 1512
mp 1396 1423 1513
= 216 216
spec 1390 17 323
refl 216
law 1517
mp 1515 1516 1518
intro 1519
mp 1392 1514 1520
mp 1272 1387 1521
mp 1226 1266 1522
= 216 213
= 1217 1
imp 1525 1241
spec 92 216 323
spec 1526 213 1527
= 1 1208
refl 213
law 1530
subst 1529 213 206 323 1531
subst 1525 206 213 1532 323
mp 1524 1528 1533
mp 1222 1523 1534
mp 1214 1215 1535
intro 1536
imp 177 76
spec 202 1 323
spec 201 5 1539
mp 1538 1540 323
mp 159 1537 1541
intro 1542
dne 1543
intro 1544
intro 1545
intro 1546
gen 1547
gen 1548
gen 1549
gen 1550
gen 1551
gen 1552
mp 226 1206 1553
intro 1554
imp 878 76
spec 183 1 323
spec 182 5 1557
imp 103 76
= 8 94
imp 1560 76
all 1561
imp 1562 76
imp 1559 1563
spec 179 5 323
spec 1564 1 1565
mp 173 1566 323
mp 177 1558 1567
imp 250 103
spec 92 5 323
spec 1569 1 1570
subst 878 1 5 323 887
mp 86 1571 1572
mp 90 323 1573
intro 1574
mp 1556 1568 1575
intro 1576
gen 1577
gen 1578
mp 203 1555 1579
intro 1580
spec 171 1 323
spec 597 1 598
mp 194 1583 323
subst 878 1 0 323 887
mp 509 1584 1585
intro 1586
mp 165 1582 1587
intro 1588
gen 1589
mp 196 1581 1590
intro 1591
= 142 17
imp 1593 76
all 1594
imp 1595 76
spec 154 5 323
= 228 17
imp 1598 76
all 1599
imp 1600 76
imp 90 1154
imp 1601 1602
= 205 17
imp 1604 76
all 1605
imp 1606 76
imp 90 925
imp 1607 1608
all 1609
spec 107 6 323
spec 1610 1 1611
spec 1603 5 1612
imp 251 1154
imp 103 1614
spec 183 5 323
spec 1615 1 1616
mp 90 1617 323
mp 160 1618 323
mp 159 1613 1619
mp 177 1620 323
mp 1596 1597 1621
intro 1622
dne 1623
intro 1624
intro 1625
gen 1626
gen 1627
mp 188 1592 1628
intro 1629
mp 165 1582 323
= 205 94
imp 1632 76
all 1633
imp 1634 76
spec 1633 1 323
+ 204 5
= 1637 1
= 1 115
refl 117
law 1640
subst 1639 117 17 323 1641
subst 634 17 117 1642 636
= 1637 110
= 1 17
refl 5
law 1646
subst 1645 5 166 323 1647
+ 1 94
+ 189 1649
+ 94 166
+ 109 6
= 1 1652
= 1652 1
+ 94 190
+ 189 5
+ 109 1656
= 1657 1
+ 189 95
+ 109 5
+ 189 1660
= 1661 190
= 110 1107
spec 15 94 323
spec 1663 1 1664
refl 1659
law 1666
subst 1662 95 1649 1665 1667
+ 109 190
+ 189 110
= 1669 1670
+ 206 8
+ 5 965
= 1672 1673
all 1674
spec 34 94 323
spec 1675 189 1676
spec 1671 1 1677
subst 1658 1659 1650 1668 1678
= 1652 110
= 6 1
+ 1 189
spec 15 1 323
spec 14 189 1683
+ 5 189
= 1 1685
= 1685 1
s 538
+ 5 0
s 1689
= 1690 166
add0 1
law 1692
refl 1688
law 1694
subst 1691 538 1 1693 1695
addS 1 0
law 1697
subst 1687 1688 166 1696 1698
refl 1682
law 1700
subst 1686 1682 166 1699 1701
subst 1681 1682 190 1684 1702
refl 1651
law 1704
subst 1680 166 190 1703 1705
subst 1654 1655 1650 1679 1706
subst 1653 1651 1650 1707 1705
+ 189 94
+ 1709 1
+ 189 109
+ 1711 5
= 1712 1
+ 1711 1
= 1714 1670
+ 1656 1
+ 189 8
= 1716 1717
all 1718
spec 23 189 323
spec 1719 94 1720
spec 1715 1 1721
subst 1713 1659 1650 1668 1722
= 1637 13
= 204 1
+ 94 189
spec 1663 189 1664
+ 109 189
= 1 1728
= 1728 1
+ 94 0
s 1731
+ 109 0
s 1733
= 1734 166
add0 94
law 1736
refl 1732
law 1738
subst 1735 1731 94 1737 1739
addS 94 0
law 1741
subst 1730 1732 227 1740 1742
refl 1726
law 1744
subst 1729 1726 227 1743 1745
subst 1725 1726 1709 1727 1746
refl 228
law 1748
subst 1724 227 1709 1747 1749
subst 1638 1710 1650 1723 1750
subst 1638 1650 1651 1708 1751
subst 1644 166 5 1648 1752
subst 1638 117 17 1643 1753
mp 1598 1636 1754
intro 1755
mp 1635 323 1756
intro 1757
gen 1758
mp 169 1631 1759
intro 1760
dne 1761
mp 1601 323 1762
intro 1763
= 94 95
= 1 1731
+ 17 0
add0 17
law 1768
refl 1767
law 1770
subst 1766 1767 17 1769 1771
subst 1765 0 1 1585 1772
subst 738 25 5 323 1773
mp 37 323 1774
intro 1775
dne 1776
mp 1601 323 1777
intro 1778
mp 165 1764 1779
intro 1780
dne 1781
mp 1601 323 1782
intro 1783
gen 1784
mp 89 323 1785
intro 1786
dne 1787
intro 1788
intro 1789
gen 1790
gen 1791
mp 184 1630 1792
intro 1793
imp 159 76
= 8 141
imp 1796 76
all 1797
imp 1798 76
imp 1795 1799
all 1800
imp 179 1801
all 1802
imp 84 76
= 8 0
imp 1805 76
all 1806
imp 1807 76
imp 1804 1808
all 1809
ind 179
mp 84 323 623
intro 1812
dne 1813
intro 1814
gen 1815
mp 1810 1811 1816
= 25 227
imp 1818 76
all 1819
imp 1820 76
= 8 204
imp 1822 76
all 1823
imp 1824 76
spec 148 1 323
spec 147 17 1826
= 110 5
imp 1828 76
all 1829
imp 1830 76
imp 1831 76
imp 1832 996
spec 1833 1 323
imp 1831 948
spec 148 17 323
spec 1835 1 1836
mp 103 1837 323
subst 925 166 5 1648 1838
mp 1601 323 1839
intro 1840
mp 1559 1834 1841
mp 1563 1827 1842
subst 1825 166 5 1648 1843
mp 1821 323 1844
intro 1845
gen 1846
mp 169 1631 1847
intro 1848
dne 1849
mp 1799 323 1850
intro 1851
= 8 227
imp 1853 76
all 1854
imp 1855 76
spec 84 6 323
subst 1856 0 1 1585 1857
mp 1799 323 1858
intro 1859
mp 165 1852 1860
intro 1861
dne 1862
intro 1863
gen 1864
intro 1865
gen 1866
mp 1803 1817 1867
mp 180 1794 1868
intro 1869
= 166 0
imp 1871 76
= 6 166
imp 1873 76
all 1874
imp 1875 76
imp 1872 1876
imp 171 1877
all 1878
= 0 0
imp 1880 76
= 0 166
imp 1882 76
all 1883
imp 1884 76
imp 1881 1885
ind 171
mp 1880 323 518
intro 1888
dne 1889
intro 1890
mp 1886 1887 1891
= 166 166
spec 1874 1 323
refl 166
law 1895
mp 1893 1894 1896
intro 1897
intro 1898
intro 1899
gen 1900
mp 1879 1892 1901
mp 172 1870 1902
intro 1903
mp 159 1613 323
spec 92 1 323
spec 91 5 1906
subst 1645 5 1 323 1647
mp 878 1907 1908
mp 177 1905 1909
mp 1596 1597 1910
intro 1911
intro 1912
gen 1913
gen 1914
mp 163 1904 1915
intro 1916
nz 1
law 1918
+ 5 166
= 1920 1689
+ 1 6
= 1922 538
= 6 0
imp 1923 1924
+ 1 141
= 1926 13
= 141 5
imp 1927 1928
all 1929
spec 46 166 323
spec 1930 0 1931
spec 1925 5 1932
+ 17 6
= 1934 1
+ 141 5
= 1936 1
= 1 1767
add0 5
law 1939
refl 1689
law 1941
subst 1938 1689 5 1940 1942
subst 1937 5 1689 1943 323
+ 189 13
= 1 1936
+ 189 17
+ 1947 5
= 1948 1
+ 189 18
= 1950 190
= 25 42
spec 15 5 323
spec 1952 1 1953
refl 1717
law 1955
subst 1951 8 13 1954 1956
+ 1947 1
+ 189 25
= 1958 1959
spec 1719 5 1720
spec 1960 1 1961
subst 1949 1717 1945 1957 1962
= 1936 13
= 141 1
spec 1952 189 1953
+ 17 189
= 1 1967
= 1967 1
s 1767
= 1970 166
refl 1690
law 1972
subst 1971 1689 5 1940 1973
addS 5 0
law 1975
subst 1969 1690 6 1974 1976
refl 1685
law 1978
subst 1968 1685 6 1977 1979
subst 1965 1685 1656 1966 1980
refl 7
law 1982
subst 1964 6 1656 1981 1983
subst 1937 1716 1945 1963 1984
subst 1946 7 1945 1985 1983
+ 5 190
+ 17 1656
= 1988 1
+ 17 190
= 1990 1959
+ 94 8
+ 5 95
= 1992 1993
all 1994
spec 34 5 323
spec 1995 189 1996
spec 1991 1 1997
subst 1989 1717 1945 1957 1998
= 1934 25
refl 1920
law 2001
subst 2000 166 190 1703 2002
subst 1935 1987 1945 1999 2003
subst 1935 1945 7 1986 2004
subst 1935 7 1689 1944 2005
mp 1921 1933 2006
mp 1871 1919 2007
mp 76 323 2008
intro 2009
gen 2010
mp 152 323 2011
intro 2012
dne 2013
intro 2014
gen 2015
mp 155 1917 2016
intro 2017
spec 985 1 323
+ 227 5
= 2020 166
= 1 117
refl 25
law 2023
subst 2022 25 5 323 2024
subst 1645 5 25 2025 1647
= 2020 1
+ 189 42
s 25
s 117
= 1 2030
= 2030 1
+ 42 189
+ 5 94
+ 2034 189
= 2035 1
+ 1 1947
= 1987 1717
spec 34 1 323
spec 33 189 2039
spec 2038 17 2040
+ 1 1967
+ 5 1726
= 2043 8
= 95 1649
spec 15 17 323
spec 2045 189 2046
refl 2042
law 2048
subst 2044 1967 1947 2047 2049
+ 2034 1
= 2051 1993
spec 23 1 323
spec 22 17 2053
spec 2052 189 2054
subst 2036 2042 2037 2050 2055
subst 2036 2037 2028 2041 2056
s 42
= 1 2035
+ 42 0
s 2060
+ 2034 0
s 2062
= 2063 166
add0 42
law 2065
refl 2061
law 2067
subst 2064 2060 42 2066 2068
addS 42 0
law 2070
subst 2036 2061 2058 2069 2071
refl 2033
law 2073
subst 2059 2033 2058 2072 2074
= 2030 166
spec 2045 1 2046
refl 2029
law 2078
subst 2076 25 42 2077 2079
subst 2032 2058 2033 2075 2080
subst 2032 2033 2028 2057 2081
subst 2031 2029 2028 2082 2079
+ 1709 5
= 2084 1
+ 189 117
= 2086 190
refl 1959
law 2088
subst 2087 25 42 2077 2089
= 1710 1659
spec 1719 17 1720
spec 2091 1 2092
subst 2085 1959 2028 2090 2093
= 2020 13
= 227 1
= 1 1726
= 1726 1
= 1732 166
refl 1970
law 2100
subst 2099 1767 17 1769 2101
addS 17 0
law 2103
subst 2098 1970 141 2102 2104
refl 1967
law 2106
subst 2097 1967 141 2105 2107
subst 2096 1967 1947 2047 2108
refl 142
law 2110
subst 2095 141 1947 2109 2111
subst 2027 1958 2028 2094 2112
subst 2027 2028 2029 2083 2113
subst 2021 25 5 2026 2114
mp 143 2019 2115
intro 2116
mp 987 323 2117
intro 2118
gen 2119
mp 89 323 2120
intro 2121
dne 2122
intro 2123
gen 2124
gen 2125
mp 149 2018 2126
intro 2127
= 370 128
imp 2129 76
all 2130
imp 2131 76
* 364 109
+ 2133 1
= 2134 369
imp 2135 76
all 2136
imp 2137 76
* 5 94
+ 2139 328
+ 369 2140
= 2141 128
spec 2136 2140 323
* 17 109
+ 2144 57
+ 2133 2145
= 2146 526
+ 206 5
+ 364 17
= 1 2149
refl 2148
law 2151
subst 2150 2148 109 323 2152
subst 1120 109 2148 2153 1122
* 2149 5
+ 2144 2155
+ 2133 2156
* 2149 1
= 2157 2158
= 1 1660
refl 95
law 2161
subst 2160 95 17 323 2162
subst 634 17 95 2163 636
= 2157 1
* 94 206
+ 2139 2166
+ 1183 2167
+ 57 2168
* 2148 95
* 2149 1660
= 1 2171
= 2171 1
+ 5 206
* 2174 1649
+ 17 364
+ 5 109
* 2176 2177
= 2178 1
+ 57 2139
+ 1183 2166
+ 2180 2181
* 5 17
+ 2183 2144
* 5 364
* 109 364
+ 2185 2186
+ 2184 2187
= 2188 1
+ 2139 2181
+ 57 2190
+ 2144 2187
+ 2183 2192
+ 2183 1
= 2193 2194
+ 2185 1
+ 2144 2196
+ 2144 1
+ 2185 2198
= 2197 2199
+ 2166 8
+ 2166 1
+ 5 2202
= 2201 2203
all 2204
spec 34 2139 323
spec 2205 1183 2206
spec 2200 2166 2207
refl 2191
law 2209
subst 2195 2190 2168 2208 2210
+ 2184 1
+ 2183 2198
= 2212 2213
* 17 94
+ 2215 5
+ 2216 1
+ 2215 8
= 2217 2218
all 2219
spec 23 57 323
spec 2220 2139 2221
spec 2214 2181 2222
subst 2189 2191 2169 2211 2223
* 5 1649
* 206 1649
+ 2225 2226
* 17 2177
* 364 2177
+ 2228 2229
= 2230 1
+ 2180 2226
+ 2184 2229
= 2233 2212
= 2229 1
* 206 1
+ 2236 369
+ 423 2133
= 2238 1
+ 1183 369
+ 2185 2133
= 2241 2196
* 364 1
* 1 364
= 2243 2244
spec 59 206 323
spec 2245 94 2246
refl 2240
law 2248
subst 2242 369 2166 2247 2249
+ 1 2133
= 2238 2251
spec 2245 1 2246
refl 2237
law 2254
subst 2252 2236 1183 2253 2255
subst 2239 2240 2181 2250 2256
* 364 8
+ 423 2243
= 2258 2259
* 404 8
* 404 1
+ 760 2262
= 2261 2263
all 2264
spec 67 206 323
spec 2265 1 2266
spec 2260 94 2267
subst 2235 2237 2181 2257 2268
refl 2232
law 2270
subst 2234 2226 2181 2269 2271
+ 1 2229
= 2230 2273
= 2228 1
+ 52 2139
+ 62 2144
+ 1 2144
= 2277 2278
= 63 575
spec 59 5 323
spec 2280 1 2281
refl 2276
law 2283
subst 2279 52 57 2282 2284
* 94 8
+ 130 319
= 2286 2287
all 2288
spec 67 5 323
spec 2289 1 2290
spec 65 94 2291
subst 2275 2276 2180 2285 2292
refl 2227
law 2294
subst 2274 2225 2180 2293 2295
subst 2231 2232 2182 2272 2296
* 2176 1
+ 63 2243
= 2298 2299
* 117 1
+ 319 52
= 2301 2302
all 2303
spec 73 5 323
spec 2304 206 2305
spec 2300 1649 2306
subst 2179 2227 2182 2297 2307
subst 2179 2182 2169 2224 2308
* 2174 95
* 2176 1660
= 2311 2298
refl 2310
law 2313
subst 2312 95 1649 1665 2314
* 1 1660
= 2171 2316
+ 1 364
= 970 2318
spec 15 206 323
spec 2319 5 2320
refl 2170
law 2322
subst 2317 2148 2174 2321 2323
subst 2173 2310 2175 2315 2324
subst 2173 2175 2169 2309 2325
subst 2172 2170 2169 2326 2323
+ 1183 2139
+ 57 2328
+ 2166 2329
+ 2185 2144
+ 2183 2331
+ 2186 2332
= 2333 1
+ 2166 2328
+ 57 2335
+ 2186 2331
+ 2183 2337
= 2338 2194
= 2337 1
+ 2166 2139
+ 1183 2341
+ 2186 2144
+ 2185 2343
= 2344 2196
+ 2186 1
+ 1 2186
= 2346 2347
spec 15 2166 323
spec 2348 2139 2349
refl 2342
law 2351
subst 2345 2341 2167 2350 2352
+ 2186 2196
+ 2185 2346
= 2354 2355
* 206 404
+ 2357 8
+ 2357 1
+ 5 2359
= 2358 2360
all 2361
spec 34 2166 323
spec 2362 1183 2363
spec 2356 2139 2364
subst 2340 2342 2168 2353 2365
refl 2336
law 2367
subst 2339 2335 2168 2366 2368
+ 2186 2194
+ 2183 2346
= 2370 2371
spec 2362 57 2363
spec 2372 2328 2373
subst 2334 2336 2169 2369 2374
* 2148 1
+ 2139 2376
+ 2166 2377
+ 2186 2156
= 2379 2346
= 2156 1
+ 57 1183
+ 2139 2382
+ 2183 2185
+ 2144 2384
= 2385 1
+ 2139 1183
+ 57 2387
+ 2144 2185
+ 2183 2389
= 2390 2194
= 2198 2278
spec 15 2139 323
spec 2392 1183 2393
refl 2388
law 2395
subst 2391 2387 2328 2394 2396
+ 2144 2194
= 2398 2213
spec 2205 57 2206
spec 2399 1183 2400
subst 2386 2388 2329 2397 2401
= 2156 2198
= 2155 1
* 2174 1
* 2176 5
= 2406 1
+ 52 2236
+ 62 423
= 2409 1
+ 57 2236
+ 2183 423
= 2412 2194
refl 2411
law 2414
subst 2413 2236 1183 2253 2415
+ 1 423
= 2409 2417
refl 2408
law 2419
subst 2418 52 57 2282 2420
subst 2410 2411 2382 2416 2421
spec 2300 1 2306
subst 2407 2408 2382 2422 2423
= 2155 57
refl 2376
law 2426
subst 2425 2148 2174 2321 2427
subst 2404 2405 2382 2424 2428
refl 2377
law 2430
subst 2403 2376 2382 2429 2431
subst 2381 2383 2329 2402 2432
refl 2378
law 2434
subst 2380 2377 2329 2433 2435
+ 1 2156
= 2157 2437
+ 369 2377
refl 2439
law 2440
subst 2438 369 2166 2247 2441
subst 2165 2378 2330 2436 2442
subst 2165 2330 2169 2375 2443
subst 2165 2169 2170 2327 2444
subst 2159 95 17 2164 2445
subst 2147 2148 109 2154 2446
mp 2142 2143 2447
intro 2448
mp 2138 323 2449
intro 2450
gen 2451
mp 98 323 2452
intro 2453
dne 2454
mp 2132 323 2455
intro 2456
gen 2457
mp 113 323 2458
intro 2459
dne 2460
intro 2461
intro 2462
gen 2463
gen 2464
gen 2465
gen 2466
mp 140 2128 2467
intro 2468
+ 206 94
+ 2470 1
= 2471 115
imp 2472 76
all 2473
imp 2474 76
+ 364 109
+ 2476 1
= 2477 2470
imp 2478 76
all 2479
imp 2480 76
+ 2470 8
= 2482 115
spec 2479 8 323
+ 2476 18
= 2485 1649
+ 2149 1
= 2485 2487
= 2485 1
+ 94 206
+ 5 2490
+ 1 2491
+ 2148 95
+ 2149 1660
= 1 2494
= 2494 1
+ 2174 1649
+ 2176 2177
= 2498 1
+ 1 2490
+ 5 2500
spec 1995 1 1996
spec 32 2490 2502
+ 206 1649
+ 5 2504
+ 364 2177
+ 17 2506
= 2507 25
= 2506 1
+ 1 2470
+ 5 2476
= 2511 8
spec 2319 94 2320
refl 2510
law 2514
subst 2512 2470 2490 2513 2515
+ 364 8
+ 5 970
= 2517 2518
+ 404 8
+ 404 1
+ 5 2521
= 2520 2522
all 2523
spec 34 206 323
spec 2524 1 2525
spec 2519 94 2526
subst 2509 2510 2500 2516 2527
refl 2505
law 2529
subst 2508 2504 2500 2528 2530
+ 2176 1
+ 17 970
= 2532 2533
+ 117 1
= 2535 1992
all 2536
spec 23 5 323
spec 2537 206 2538
spec 2534 1649 2539
subst 2499 2505 2501 2531 2540
subst 2499 2501 2492 2503 2541
+ 2174 95
+ 2176 1660
= 2544 2532
refl 2543
law 2546
subst 2545 95 1649 1665 2547
+ 1 1660
= 2494 2549
refl 2493
law 2551
subst 2550 2148 2174 2321 2552
subst 2496 2543 2497 2548 2553
subst 2496 2497 2492 2542 2554
subst 2495 2493 2492 2555 2552
+ 2490 13
+ 109 364
+ 5 17
+ 2558 2559
= 2560 1
+ 1 2174
+ 94 2562
+ 5 2176
+ 109 2564
= 2565 1
+ 94 2174
+ 1 2567
+ 109 2176
+ 5 2569
= 2570 8
+ 109 25
+ 17 110
= 2572 2573
spec 1675 5 1676
spec 2574 206 2575
refl 2568
law 2577
subst 2571 2567 2491 2576 2578
+ 109 8
+ 5 110
= 2580 2581
spec 1675 1 1676
spec 2582 2174 2583
subst 2566 2568 2492 2579 2584
+ 206 13
+ 94 2586
+ 364 2559
+ 109 2588
= 2589 110
= 2588 1
+ 1 2148
+ 5 2149
= 2593 8
refl 2592
law 2595
subst 2594 2148 2174 2321 2596
spec 2519 5 2526
subst 2591 2592 2562 2597 2598
refl 2587
law 2600
subst 2590 2586 2562 2599 2601
+ 2558 1
+ 109 970
= 2603 2604
+ 2148 1
= 2606 1672
all 2607
spec 23 94 323
spec 2608 206 2609
spec 2605 13 2610
subst 2561 2587 2563 2602 2611
subst 2561 2563 2492 2585 2612
+ 2490 8
+ 2558 18
= 2615 2603
refl 2614
law 2617
subst 2616 8 13 1954 2618
+ 1 18
= 2485 2620
refl 2482
law 2622
subst 2621 2470 2490 2513 2623
subst 2489 2614 2557 2619 2624
subst 2489 2557 2492 2613 2625
subst 2489 2492 2493 2556 2626
subst 2488 95 17 2164 2627
subst 2486 2148 109 2154 2628
mp 2483 2484 2629
intro 2630
mp 2481 323 2631
intro 2632
gen 2633
mp 98 323 2634
intro 2635
dne 2636
mp 2475 323 2637
intro 2638
gen 2639
mp 113 323 2640
intro 2641
dne 2642
intro 2643
intro 2644
gen 2645
gen 2646
gen 2647
gen 2648
mp 127 2469 2649
intro 2650
= 110 17
imp 2652 76
all 2653
imp 2654 76
= 2580 17
spec 967 8 323
+ 206 18
= 2658 1
= 2658 13
+ 206 17
= 1 2661
refl 1660
law 2663
subst 2662 1660 94 323 2664
subst 561 94 1660 2665 563
+ 1 2177
+ 1660 1
+ 2661 5
= 1 2669
= 2669 1
+ 2177 1
+ 17 206
+ 2673 5
= 2674 1
+ 5 1107
spec 32 109 2502
+ 17 2148
= 2678 25
= 965 1110
spec 15 109 323
spec 2680 1 2681
refl 2581
law 2683
subst 2679 110 1107 2682 2684
+ 2673 1
+ 17 965
= 2686 2687
spec 2537 109 2538
spec 2688 1 2689
subst 2675 2581 2676 2685 2690
subst 2675 2676 2667 2677 2691
= 2669 13
spec 2680 5 2681
refl 2668
law 2695
subst 2693 1660 2177 2694 2696
subst 2671 2672 2667 2692 2697
subst 2670 2668 2667 2698 2696
+ 109 13
+ 206 2559
= 2701 1
+ 5 2661
= 2703 8
refl 2549
law 2705
subst 2704 1660 2177 2694 2706
all 2519
spec 34 109 323
spec 2708 1 2709
spec 1674 5 2710
subst 2702 2549 2667 2707 2711
= 2658 965
refl 2580
law 2714
subst 2713 8 13 1954 2715
subst 2659 2700 2667 2712 2716
subst 2659 2667 2668 2699 2717
subst 2660 1660 94 2666 2718
subst 2659 95 17 2164 2719
mp 2656 2657 2720
intro 2721
mp 969 323 2722
intro 2723
gen 2724
mp 98 323 2725
intro 2726
dne 2727
mp 2655 323 2728
intro 2729
gen 2730
mp 98 323 2731
intro 2732
dne 2733
intro 2734
intro 2735
gen 2736
gen 2737
gen 2738
mp 108 2651 2739
intro 2740
= 1689 1
spec 88 0 323
= 1767 1
subst 2744 5 1 323 1940
mp 2742 2743 2745
intro 2746
intro 2747
gen 2748
gen 2749
mp 93 2741 2750
intro 2751
spec 82 1 323
spec 3 1 323
mp 3 2753 2754
intro 2755
gen 2756
mp 85 2752 2757
intro 2758
= 538 1
spec 77 0 323
mp 2760 2761 1693
intro 2762
gen 2763
mp 80 2759 2764
intro 2765
+ 94 17
* 2767 5
= 2768 1
* 1 18
* 5 2767
= 2771 1
+ 575 57
+ 2139 2183
= 2774 1
+ 63 57
+ 130 2183
= 2777 287
spec 59 1 323
spec 58 5 2779
refl 2776
law 2781
subst 2778 57 52 2780 2782
+ 1 2183
= 2774 2784
spec 58 17 2779
refl 2773
law 2787
subst 2785 575 63 2786 2788
subst 2775 2776 70 2783 2789
* 5 95
+ 2139 52
= 2791 2792
spec 67 1 323
spec 66 17 2794
spec 2793 5 2795
subst 2772 2773 70 2790 2796
* 2767 1
* 1 2767
= 2798 2799
spec 59 18 323
spec 2800 1 2801
subst 2769 2770 70 2797 2802
gen 2803
gen 2804
gen 2805
mp 74 2766 2806
intro 2807
* 17 1920
* 17 166
+ 62 2810
= 2809 2811
imp 65 2812
all 2813
* 5 538
* 5 0
+ 52 2816
= 2815 2817
ind 65
* 17 1689
= 2820 1
= 62 1
+ 52 0
+ 62 0
= 2824 309
* 17 0
= 1 2826
mul0 5
law 2828
refl 2816
law 2830
subst 2827 2816 0 2829 2831
refl 2823
law 2833
subst 2825 0 2816 2832 2834
= 1 2824
add0 52
law 2837
subst 2836 2823 52 2838 2834
subst 2822 2823 2817 2835 2839
= 2820 63
refl 2815
law 2842
subst 2841 538 1 1693 2843
subst 2821 52 2817 2840 2844
mp 2818 2819 2845
* 94 1934
= 2847 1
* 17 9
s 18
* 94 2850
= 2851 1
+ 61 17
* 94 18
+ 2854 94
= 2855 1
+ 64 17
+ 273 130
+ 2858 94
= 2859 1
+ 63 17
+ 62 2861
+ 130 94
+ 273 2863
= 2864 274
* 94 6
= 1 2866
mulS 17 1
law 2868
refl 2810
law 2870
subst 2867 2810 2861 2869 2871
refl 2862
law 2873
subst 2865 2861 2810 2872 2874
+ 2858 1
+ 273 287
= 2876 2877
+ 699 1
+ 233 8
= 2879 2880
all 2881
spec 23 62 323
spec 2882 63 2883
spec 2878 17 2884
subst 2860 2862 2811 2875 2885
= 2855 1649
refl 2853
law 2888
subst 2887 61 64 323 2889
subst 2856 2857 2811 2886 2890
mulS 17 8
law 2892
subst 2852 2853 2811 2891 2893
= 2847 319
addS 5 1
law 2896
refl 2809
law 2898
subst 2895 1920 9 2897 2899
subst 2848 2849 2811 2894 2900
intro 2901
gen 2902
mp 2814 2846 2903
gen 2904
gen 2905
mp 68 2808 2906
intro 2907
* 5 166
* 166 5
= 2909 2910
imp 58 2911
all 2912
* 1 0
= 2914 48
ind 58
= 2816 1
mul0 1
law 2918
subst 2917 0 48 571 2919
mp 2915 2916 2920
* 17 6
= 2922 1
+ 52 5
+ 62 17
= 2925 1
+ 57 5
* 6 17
= 1 2928
spec 55 1 323
spec 54 5 2930
refl 2910
law 2932
subst 2929 2910 2927 2931 2933
= 2925 42
refl 2924
law 2936
subst 2935 52 57 323 2937
subst 2926 2927 2910 2934 2938
mulS 5 1
law 2940
subst 2923 2924 2910 2939 2941
intro 2942
gen 2943
mp 2913 2921 2944
gen 2945
mp 60 2908 2946
intro 2947
* 6 166
+ 2909 166
= 2949 2950
imp 54 2951
all 2952
* 166 0
+ 2914 0
= 2954 2955
ind 54
* 6 0
= 2958 1
+ 2816 0
= 1 2960
add0 2914
law 2962
refl 2955
law 2964
subst 2961 2955 2914 2963 2965
= 1 2816
refl 2914
law 2968
subst 2967 2914 0 2919 2969
subst 509 2914 2955 2966 2970
mul0 166
law 2972
subst 2959 0 2955 2971 2973
mp 2956 2957 2974
* 141 6
= 2976 1
+ 51 6
+ 1004 141
= 2979 1
+ 53 6
+ 62 5
+ 2982 141
= 2983 1
+ 53 5
s 2985
+ 2982 17
s 2987
= 2988 1
+ 2924 1
s 2990
+ 2925 5
s 2992
= 2993 1
+ 2924 166
+ 2925 6
= 2996 1922
= 1 2922
refl 2909
law 2999
subst 2998 2909 2924 2941 3000
refl 2995
law 3002
subst 2997 2924 2909 3001 3003
= 1 2996
addS 2924 1
law 3006
subst 3005 2995 2991 3007 3003
subst 2994 2995 2950 3004 3008
= 2988 166
+ 2982 1
+ 309 5
= 3011 3012
+ 273 5
+ 3014 1
+ 274 5
= 3015 3016
all 3017
spec 29 52 323
spec 3018 1 3019
spec 3013 5 3020
refl 2986
law 3022
subst 3010 2985 2990 3021 3023
subst 2989 2991 2950 3009 3024
addS 53 5
law 3026
subst 2984 2986 2950 3025 3027
= 2979 1926
refl 2978
law 3030
subst 3029 51 53 323 3031
subst 2980 2981 2950 3028 3032
mulS 6 1
law 3034
subst 2977 2978 2950 3033 3035
intro 3036
gen 3037
mp 2953 2975 3038
gen 3039
mp 56 2948 3040
intro 3041
* 0 166
= 3043 0
imp 49 3044
all 3045
* 0 0
= 3047 0
ind 49
mul0 0
law 3050
mp 3048 3049 3051
* 0 6
= 3053 1
+ 48 0
+ 556 0
= 3056 1
add0 48
law 3058
subst 3057 48 0 323 3059
mulS 0 1
law 3061
subst 3054 3055 0 3060 3062
intro 3063
gen 3064
mp 3046 3052 3065
mp 50 3042 3066
intro 3067
= 95 25
imp 3069 693
= 110 8
= 109 5
imp 3071 3072
all 3073
spec 40 17 323
spec 3074 5 3075
spec 3070 1 3076
= 117 1
= 2034 1
spec 14 5 1683
subst 3079 13 8 3080 323
subst 3078 42 8 3081 2077
mp 36 3077 3082
intro 3083
gen 3084
gen 3085
gen 3086
mp 47 3068 3087
intro 3088
+ 17 166
= 3090 1920
imp 3091 37
imp 38 3092
all 3093
= 1689 538
imp 3095 86
ind 38
subst 2744 538 1 1693 323
subst 250 1689 1 3098 1943
intro 3099
mp 3096 3097 3100
= 2029 9
inj 25 8
law 3103
+ 94 6
= 3105 1
subst 3106 1920 9 2897 323
= 1 3105
addS 17 1
law 3109
refl 3090
law 3111
subst 3108 3090 2029 3110 3112
subst 2032 3090 9 3107 3113
mp 3102 3104 3114
mp 36 323 3115
intro 3116
intro 3117
gen 3118
mp 3094 3101 3119
gen 3120
gen 3121
mp 41 3089 3122
intro 3123
+ 94 18
= 3125 1
+ 2767 5
= 3127 1
+ 2559 1
+ 17 94
+ 3130 1
+ 17 95
= 3131 3132
spec 2537 17 2538
spec 3133 1 3134
= 3127 13
spec 2045 5 2046
refl 19
law 3138
subst 3136 18 2559 3137 3139
subst 3128 3129 31 3135 3140
= 1 3127
+ 2767 1
+ 94 25
= 3143 3144
= 2668 2580
all 3146
spec 23 17 323
spec 3147 5 3148
spec 3145 1 3149
subst 3142 19 20 3150 3139
subst 3126 19 31 3141 3151
gen 3152
gen 3153
gen 3154
mp 35 3124 3155
intro 3156
+ 17 13
+ 117 17
= 1 3159
spec 3147 1 3148
spec 2536 5 3161
refl 26
law 3163
subst 3160 26 3158 3162 3164
= 3125 95
refl 20
law 3167
subst 3166 8 13 1954 3168
subst 3126 3158 26 3165 3169
subst 3128 20 26 3170 3150
gen 3171
gen 3172
gen 3173
mp 30 3157 3174
intro 3175
+ 18 166
+ 17 1920
= 3177 3178
imp 21 3179
all 3180
+ 8 0
+ 5 538
= 3182 3183
ind 21
+ 18 0
= 3186 1
= 18 25
= 1 1689
refl 538
law 3190
subst 3189 538 1 1693 3191
refl 8
law 3193
subst 3188 1 538 3192 3194
add0 8
law 3196
subst 3187 8 3183 3195 3197
mp 3184 3185 3198
+ 2767 6
= 3200 1
s 19
s 3127
= 3203 1
s 20
s 3125
= 3206 1
+ 17 9
+ 94 2850
= 3209 95
= 1 1934
subst 3211 1920 9 2897 2002
refl 3208
law 3213
subst 3210 9 1920 3212 3214
= 1 3209
addS 17 8
law 3217
subst 3216 3208 3205 3218 3214
subst 3207 3208 3178 3215 3219
= 3203 166
refl 3202
law 3222
subst 3221 19 20 323 3223
subst 3204 3205 3178 3220 3224
addS 18 1
law 3226
subst 3201 3202 3178 3225 3227
intro 3228
gen 3229
mp 3181 3199 3230
gen 3231
gen 3232
mp 24 3176 3233
intro 3234
+ 166 5
= 1920 3236
imp 14 3237
all 3238
= 538 2
ind 14
+ 0 5
= 1 3242
refl 2
law 3244
subst 3243 2 1 2754 3245
subst 2742 1 2 3246 1693
mp 3240 3241 3247
= 2850 1
s 13
+ 6 17
= 1 3251
spec 11 1 323
spec 10 5 3253
refl 3236
law 3255
subst 3252 3236 3250 3254 3256
= 2850 166
refl 9
law 3259
subst 3258 8 13 323 3260
subst 3249 3250 3236 3257 3261
subst 1935 9 3236 3262 2897
intro 3263
gen 3264
mp 3239 3248 3265
gen 3266
mp 16 3235 3267
intro 3268
+ 6 166
s 1920
= 3270 3271
imp 10 3272
all 3273
+ 166 0
= 3275 1688
ind 10
+ 6 0
= 3278 1
subst 1873 1 538 3192 1896
add0 166
law 3281
subst 3279 166 1688 3280 3282
mp 3276 3277 3283
+ 141 6
= 3285 1
s 7
s 1936
= 3288 1
s 9
s 2850
= 3291 166
refl 3290
law 3293
subst 3292 9 1920 3212 3294
= 3288 166
refl 3287
law 3297
subst 3296 7 9 323 3298
subst 3289 3290 3271 3295 3299
addS 6 1
law 3301
subst 3286 3287 3271 3300 3302
intro 3303
gen 3304
mp 3274 3284 3305
gen 3306
mp 12 3269 3307
intro 3308
+ 0 166
= 3310 166
imp 3 3311
all 3312
+ 0 0
= 3314 0
ind 3
add0 0
law 3317
mp 3315 3316 3318
+ 0 6
= 3320 1
s 2
s 3242
= 3323 166
refl 3322
law 3325
subst 3324 2 1 323 3326
addS 0 1
law 3328
subst 3321 3322 166 3327 3329
intro 3330
gen 3331
mp 3313 3319 3332
mp 4 3309 3333"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 20
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 1
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 20 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 1 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → (((((n0 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → ((((n0 * n2) + n3) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((n0 * n2) = n1)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n0 * n3) = n1)) → ((((n0 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) ∧ (((n0 * n2) + n3) = n1))))) → ((n0 * n2) = n1)))))) :=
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
