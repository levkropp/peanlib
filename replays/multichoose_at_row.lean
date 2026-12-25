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
  peanis_table% "z
s 0
v n0
+ 1 2
v n5
v n4
+ 4 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n3
+ 5 12
= 3 13
imp 11 14
+ 6 2
= 16 1
imp 17 8
all 18
imp 19 8
= 2 0
imp 20 21
imp 22 8
imp 15 23
imp 24 8
v n1
s 26
+ 27 2
= 28 5
imp 29 8
all 30
imp 31 8
v n2
= 33 0
imp 32 34
+ 5 2
= 36 26
imp 37 8
all 38
imp 39 8
v n7
+ 41 12
= 42 5
s 1
+ 44 2
* 1 26
s 46
= 45 47
imp 48 8
all 49
imp 50 8
* 2 47
+ 52 1
= 33 53
imp 54 8
all 55
imp 56 8
imp 57 8
imp 51 58
imp 59 8
s 33
+ 61 2
v n9
= 62 63
imp 64 8
all 65
imp 66 8
* 61 12
s 68
= 28 69
imp 70 8
all 71
imp 72 8
* 2 69
+ 74 26
= 5 75
imp 76 8
all 77
imp 78 8
imp 79 8
imp 73 80
imp 81 8
* 61 26
s 83
+ 84 2
s 61
* 86 12
s 87
= 85 88
imp 89 8
all 90
imp 91 8
* 2 88
+ 93 83
= 5 94
imp 95 8
all 96
imp 97 8
imp 98 8
imp 92 99
imp 100 8
imp 82 101
imp 67 102
all 103
all 104
s 4
+ 106 2
s 41
* 108 26
s 109
= 107 110
imp 111 8
all 112
imp 113 8
* 2 110
+ 115 4
= 33 116
imp 117 8
all 118
imp 119 8
imp 120 8
imp 114 121
imp 122 8
imp 123 8
imp 105 124
imp 125 8
imp 126 8
imp 60 127
imp 128 8
imp 129 8
all 130
imp 131 8
imp 132 8
all 133
imp 134 8
v n12
= 62 136
imp 137 8
all 138
imp 139 8
imp 140 102
all 141
all 142
s 5
+ 144 2
v n10
s 146
* 147 26
s 148
= 145 149
imp 150 8
all 151
imp 152 8
* 2 149
+ 154 5
= 33 155
imp 156 8
all 157
imp 158 8
imp 159 8
imp 153 160
imp 161 8
imp 162 8
imp 143 163
imp 164 8
imp 165 8
imp 60 166
imp 167 8
imp 168 8
all 169
imp 170 8
imp 171 8
all 172
imp 173 8
v n8
= 62 175
imp 176 8
all 177
imp 178 8
imp 179 102
all 180
all 181
s 12
+ 183 2
v n6
s 185
* 186 26
s 187
= 184 188
imp 189 8
all 190
imp 191 8
* 2 188
+ 193 12
= 33 194
imp 195 8
all 196
imp 197 8
imp 198 8
imp 192 199
imp 200 8
imp 201 8
imp 182 202
imp 203 8
imp 204 8
imp 60 205
imp 206 8
imp 207 8
all 208
imp 209 8
imp 210 8
all 211
imp 212 8
* 26 2
* 214 185
= 215 33
imp 216 8
imp 213 217
imp 218 8
imp 219 8
imp 174 220
imp 221 8
imp 222 8
imp 135 223
imp 224 8
imp 225 8
imp 43 226
imp 227 8
imp 228 8
all 229
imp 230 8
imp 231 8
all 232
imp 233 8
imp 234 8
all 235
imp 236 8
imp 237 8
all 238
imp 239 8
imp 40 240
imp 241 8
imp 35 242
imp 243 8
imp 244 8
imp 25 245
imp 246 8
imp 247 8
all 248
imp 249 8
imp 14 8
all 251
imp 252 8
+ 12 33
= 3 254
imp 253 255
+ 13 2
= 257 1
imp 258 8
all 259
imp 260 8
imp 261 21
imp 262 8
imp 256 263
imp 264 8
= 28 12
imp 266 8
all 267
imp 268 8
= 26 0
imp 269 270
+ 12 2
= 272 26
imp 273 8
all 274
imp 275 8
+ 185 12
= 277 5
v n11
= 62 279
imp 280 8
all 281
imp 282 8
imp 283 102
all 284
all 285
s 63
* 287 26
s 288
= 145 289
imp 290 8
all 291
imp 292 8
* 2 289
+ 294 5
= 33 295
imp 296 8
all 297
imp 298 8
imp 299 8
imp 293 300
imp 301 8
imp 302 8
imp 286 303
imp 304 8
imp 305 8
imp 60 306
imp 307 8
imp 308 8
all 309
imp 310 8
imp 311 8
all 312
imp 313 8
* 214 4
= 315 33
imp 316 8
imp 213 317
imp 318 8
imp 319 8
imp 314 320
imp 321 8
imp 322 8
imp 135 323
imp 324 8
imp 325 8
imp 278 326
imp 327 8
imp 328 8
all 329
imp 330 8
imp 331 8
all 332
imp 333 8
imp 334 8
all 335
imp 336 8
imp 337 8
all 338
imp 339 8
imp 276 340
imp 341 8
imp 271 342
imp 343 8
imp 265 344
imp 250 345
all 346
all 347
all 348
all 349"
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
* 51 1
= 55 1
all 56
* 6 1
* 5 1
+ 59 1
= 58 60
all 61
all 62
* 1 5
= 59 64
all 65
all 66
* 17 8
* 17 5
* 17 1
+ 69 70
= 68 71
all 72
all 73
all 74
* 18 1
+ 70 59
= 76 77
all 78
all 79
all 80
* 69 1
* 17 59
= 82 83
all 84
all 85
all 86
= 2 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 25 5
imp 94 89
all 95
imp 96 89
s 17
+ 98 1
= 99 6
imp 100 89
all 101
imp 102 89
imp 97 103
all 104
all 105
= 1 0
imp 107 89
s 1
= 5 109
imp 110 89
all 111
imp 112 89
imp 108 113
all 114
imp 97 89
= 8 17
imp 117 89
all 118
imp 119 89
imp 116 120
all 121
all 122
v n3
+ 124 1
v n4
= 125 126
imp 127 89
all 128
imp 129 89
= 18 124
imp 130 131
+ 126 1
= 133 124
imp 134 89
all 135
imp 136 89
= 5 0
imp 137 138
imp 139 89
imp 132 140
imp 141 89
= 25 124
imp 130 143
imp 137 107
imp 145 89
imp 144 146
imp 147 89
= 5 1
imp 148 149
imp 142 150
all 151
all 152
all 153
all 154
+ 51 1
v n5
+ 157 126
= 156 158
imp 159 89
all 160
imp 161 89
+ 126 124
= 156 163
imp 162 164
+ 158 1
= 166 51
imp 167 89
all 168
imp 169 89
imp 170 107
imp 171 89
imp 165 172
imp 173 89
= 7 126
imp 175 89
all 176
imp 177 89
= 17 0
imp 178 179
= 133 5
imp 181 89
all 182
imp 183 89
v n7
+ 185 124
= 186 126
s 51
+ 188 1
* 51 5
s 190
= 189 191
imp 192 89
all 193
imp 194 89
* 1 191
+ 196 51
= 17 197
imp 198 89
all 199
imp 200 89
imp 201 89
imp 195 202
imp 203 89
v n9
= 99 205
imp 206 89
all 207
imp 208 89
* 98 124
s 210
= 7 211
imp 212 89
all 213
imp 214 89
* 1 211
+ 216 5
= 126 217
imp 218 89
all 219
imp 220 89
imp 221 89
imp 215 222
imp 223 89
* 98 5
s 225
+ 226 1
s 98
* 228 124
s 229
= 227 230
imp 231 89
all 232
imp 233 89
* 1 230
+ 235 225
= 126 236
imp 237 89
all 238
imp 239 89
imp 240 89
imp 234 241
imp 242 89
imp 224 243
imp 209 244
all 245
all 246
s 157
+ 248 1
s 185
* 250 5
s 251
= 249 252
imp 253 89
all 254
imp 255 89
* 1 252
+ 257 157
= 17 258
imp 259 89
all 260
imp 261 89
imp 262 89
imp 256 263
imp 264 89
imp 265 89
imp 247 266
imp 267 89
imp 268 89
imp 204 269
imp 270 89
imp 271 89
all 272
imp 273 89
imp 274 89
all 275
imp 276 89
v n12
= 99 278
imp 279 89
all 280
imp 281 89
imp 282 244
all 283
all 284
s 126
+ 286 1
v n10
s 288
* 289 5
s 290
= 287 291
imp 292 89
all 293
imp 294 89
* 1 291
+ 296 126
= 17 297
imp 298 89
all 299
imp 300 89
imp 301 89
imp 295 302
imp 303 89
imp 304 89
imp 285 305
imp 306 89
imp 307 89
imp 204 308
imp 309 89
imp 310 89
all 311
imp 312 89
imp 313 89
all 314
imp 315 89
v n8
= 99 317
imp 318 89
all 319
imp 320 89
imp 321 244
all 322
all 323
s 124
+ 325 1
v n6
s 327
* 328 5
s 329
= 326 330
imp 331 89
all 332
imp 333 89
* 1 330
+ 335 124
= 17 336
imp 337 89
all 338
imp 339 89
imp 340 89
imp 334 341
imp 342 89
imp 343 89
imp 324 344
imp 345 89
imp 346 89
imp 204 347
imp 348 89
imp 349 89
all 350
imp 351 89
imp 352 89
all 353
imp 354 89
* 59 327
= 356 17
imp 357 89
imp 355 358
imp 359 89
imp 360 89
imp 316 361
imp 362 89
imp 363 89
imp 277 364
imp 365 89
imp 366 89
imp 187 367
imp 368 89
imp 369 89
all 370
imp 371 89
imp 372 89
all 373
imp 374 89
imp 375 89
all 376
imp 377 89
imp 378 89
all 379
imp 380 89
imp 184 381
imp 382 89
imp 180 383
imp 384 89
imp 385 89
imp 174 386
imp 387 89
imp 388 89
all 389
hyp
= 99 126
imp 392 89
all 393
imp 394 89
imp 395 179
= 133 17
imp 397 89
all 398
imp 399 89
= 186 157
= 99 288
imp 402 89
all 403
imp 404 89
imp 405 244
all 406
all 407
s 317
* 409 5
s 410
= 249 411
imp 412 89
all 413
imp 414 89
* 1 411
+ 416 157
= 17 417
imp 418 89
all 419
imp 420 89
imp 421 89
imp 415 422
imp 423 89
imp 424 89
imp 408 425
imp 426 89
imp 427 89
imp 204 428
imp 429 89
imp 430 89
all 431
imp 432 89
imp 433 89
all 434
imp 435 89
imp 436 364
imp 437 89
imp 438 89
imp 401 439
imp 440 89
imp 441 89
all 442
imp 443 89
imp 444 89
all 445
imp 446 89
imp 447 89
all 448
imp 449 89
imp 450 89
all 451
imp 452 89
imp 400 453
imp 454 89
imp 396 455
imp 456 89
= 7 157
imp 458 89
all 459
imp 460 89
= 124 0
imp 461 462
+ 157 1
= 464 5
imp 465 89
all 466
imp 467 89
+ 317 124
= 469 126
v n13
= 99 471
imp 472 89
all 473
imp 474 89
imp 475 244
all 476
all 477
v n11
s 479
* 480 5
s 481
= 287 482
imp 483 89
all 484
imp 485 89
* 1 482
+ 487 126
= 17 488
imp 489 89
all 490
imp 491 89
imp 492 89
imp 486 493
imp 494 89
imp 495 89
imp 478 496
imp 497 89
imp 498 89
imp 204 499
imp 500 89
imp 501 89
all 502
imp 503 89
imp 504 89
all 505
imp 506 89
* 59 185
= 508 17
imp 509 89
imp 355 510
imp 511 89
imp 512 89
imp 507 513
imp 514 89
imp 515 89
imp 277 516
imp 517 89
imp 518 89
imp 470 519
imp 520 89
imp 521 89
all 522
imp 523 89
imp 524 89
all 525
imp 526 89
imp 527 89
all 528
imp 529 89
imp 530 89
all 531
imp 532 89
imp 468 533
imp 534 89
imp 463 535
imp 536 89
+ 51 5
= 538 163
imp 162 539
imp 170 138
imp 541 89
imp 540 542
imp 543 89
+ 327 157
= 156 545
imp 546 89
all 547
imp 548 89
= 538 158
imp 549 550
+ 545 1
= 552 51
imp 553 89
all 554
imp 555 89
imp 556 138
imp 557 89
imp 551 558
imp 559 89
imp 549 159
imp 556 107
imp 562 89
imp 561 563
imp 564 89
imp 565 149
imp 560 566
+ 185 327
= 156 568
imp 569 89
all 570
imp 571 89
= 538 545
imp 572 573
+ 568 1
= 575 51
imp 576 89
all 577
imp 578 89
imp 579 138
imp 580 89
imp 574 581
imp 582 89
imp 572 546
imp 579 107
imp 585 89
imp 584 586
imp 587 89
imp 588 149
imp 583 589
all 590
+ 317 185
= 125 592
imp 593 89
all 594
imp 595 89
= 18 568
imp 596 597
+ 592 1
= 599 124
imp 600 89
all 601
imp 602 89
imp 603 138
imp 604 89
imp 598 605
imp 606 89
= 25 568
imp 596 608
imp 603 107
imp 610 89
imp 609 611
imp 612 89
imp 613 149
imp 607 614
all 615
all 616
spec 154 163 391
spec 617 51 618
spec 591 1 619
spec 567 5 620
mp 174 621 391
mp 544 622 391
subst 537 1 5 623 391
intro 624
mp 385 391 391
intro 626
intro 627
mp 387 391 628
intro 629
dne 630
mp 385 625 631
intro 632
mp 174 391 391
intro 634
intro 635
mp 387 391 636
intro 637
dne 638
mp 174 633 639
intro 640
mp 388 641 391
mp 457 391 642
intro 643
gen 644
mp 390 391 645
intro 646
dne 647
intro 648
intro 649
gen 650
gen 651
gen 652
gen 653
intro 654
imp 137 89
= 18 25
+ 1 124
= 658 13
= 124 5
imp 659 660
all 661
spec 46 5 391
spec 662 1 663
spec 44 17 664
+ 124 17
= 666 1
+ 124 5
= 1 668
mp 144 391 391
intro 670
intro 671
mp 147 391 672
intro 673
dne 674
imp 468 89
= 8 157
imp 677 89
all 678
imp 679 89
imp 676 680
spec 122 124 391
spec 681 17 682
mp 656 683 391
mp 130 675 684
refl 25
law 686
subst 669 25 124 685 687
mp 132 391 391
intro 689
intro 690
mp 141 391 691
intro 692
dne 693
mp 130 694 684
subst 667 124 25 688 695
mp 657 665 696
mp 149 391 697
intro 698
= 17 1
= 1 5
mp 145 391 391
intro 702
intro 703
mp 147 391 704
intro 705
dne 706
mp 137 707 391
refl 1
law 709
subst 701 1 0 708 710
mp 139 391 391
intro 712
intro 713
mp 141 391 714
intro 715
dne 716
mp 137 717 391
subst 700 0 1 711 718
mp 149 391 719
intro 720
mp 656 699 721
intro 722
dne 723
intro 724
intro 725
gen 726
gen 727
gen 728
gen 729
mp 155 655 730
intro 731
= 99 5
imp 733 89
all 734
imp 735 89
imp 736 89
= 8 98
imp 738 89
all 739
imp 740 89
imp 737 741
all 742
imp 122 743
all 744
imp 92 89
= 8 0
imp 747 89
all 748
imp 749 89
imp 746 750
all 751
ind 122
spec 92 1 391
mp 92 391 754
intro 755
dne 756
intro 757
gen 758
mp 752 753 759
spec 114 1 391
mp 108 761 391
= 25 325
imp 763 89
all 764
imp 765 89
= 8 286
imp 767 89
all 768
imp 769 89
= 1 17
refl 5
law 772
subst 771 5 109 391 773
= 8 124
imp 775 89
all 776
imp 777 89
spec 105 1 391
spec 104 17 779
= 125 5
imp 781 89
all 782
imp 783 89
imp 784 89
imp 184 89
= 8 126
imp 787 89
all 788
imp 789 89
imp 786 790
spec 791 1 391
= 326 17
imp 793 89
all 794
imp 795 89
= 287 5
imp 797 89
all 798
imp 799 89
= 287 6
imp 801 89
all 802
imp 803 89
imp 184 804
spec 105 17 391
spec 805 1 806
mp 784 807 391
subst 800 109 5 774 808
mp 796 391 809
intro 810
mp 785 792 811
mp 778 780 812
subst 770 109 5 774 813
mp 766 391 814
intro 815
gen 816
mp 112 762 817
intro 818
dne 819
mp 741 391 820
intro 821
= 8 325
imp 823 89
all 824
imp 825 89
subst 701 1 0 391 710
spec 92 6 391
subst 826 0 1 827 828
mp 741 391 829
intro 830
mp 108 822 831
intro 832
dne 833
intro 834
gen 835
intro 836
gen 837
mp 745 760 838
mp 123 732 839
intro 840
= 109 0
imp 842 89
= 6 109
imp 844 89
all 845
imp 846 89
imp 843 847
imp 114 848
all 849
= 0 0
imp 851 89
= 0 109
imp 853 89
all 854
imp 855 89
imp 852 856
ind 114
refl 0
law 859
mp 851 391 860
intro 861
dne 862
intro 863
mp 857 858 864
= 109 109
spec 845 1 391
refl 109
law 868
mp 866 867 869
intro 870
intro 871
intro 872
gen 873
mp 850 865 874
mp 115 841 875
intro 876
= 326 98
imp 878 89
all 879
imp 880 89
spec 879 1 391
+ 325 5
= 883 109
subst 669 25 5 391 687
subst 771 5 25 885 773
= 883 1
+ 51 42
s 25
s 668
= 1 890
= 890 1
+ 42 51
+ 5 124
+ 894 51
= 895 1
+ 51 17
+ 1 897
+ 5 156
+ 51 8
= 899 900
spec 34 1 391
spec 33 51 902
spec 901 17 903
+ 17 51
+ 1 905
+ 124 51
+ 5 907
= 908 8
= 125 658
spec 15 17 391
spec 910 51 911
refl 906
law 913
subst 909 905 897 912 914
+ 894 1
+ 5 125
= 916 917
spec 23 1 391
spec 22 17 919
spec 918 51 920
subst 896 906 898 915 921
subst 896 898 888 904 922
s 42
= 1 895
+ 42 0
s 926
+ 894 0
s 928
= 929 109
add0 42
law 931
refl 927
law 933
subst 930 926 42 932 934
addS 42 0
law 936
subst 896 927 924 935 937
refl 893
law 939
subst 925 893 924 938 940
= 890 109
spec 910 1 911
refl 889
law 944
subst 942 25 42 943 945
subst 892 924 893 941 946
subst 892 893 888 923 947
subst 891 889 888 948 945
+ 897 1
+ 51 124
+ 951 5
= 952 1
+ 51 25
+ 51 668
= 955 156
refl 954
law 957
subst 956 25 42 943 958
+ 951 1
+ 51 125
= 960 961
+ 538 1
= 963 900
all 964
spec 23 51 391
spec 965 17 966
spec 962 1 967
subst 953 954 888 959 968
= 883 13
= 325 1
= 1 907
= 907 1
+ 17 0
s 974
+ 124 0
s 976
= 977 109
add0 17
law 979
refl 975
law 981
subst 978 974 17 980 982
addS 17 0
law 984
subst 973 975 98 983 985
refl 905
law 987
subst 972 905 98 986 988
subst 971 905 897 912 989
refl 99
law 991
subst 970 98 897 990 992
subst 887 950 888 969 993
subst 887 888 889 949 994
subst 884 25 5 886 995
mp 100 882 996
intro 997
mp 881 391 998
intro 999
gen 1000
mp 96 391 1001
intro 1002
dne 1003
intro 1004
gen 1005
gen 1006
mp 106 877 1007
intro 1008
spec 90 1 391
spec 3 1 391
mp 3 1010 1011
intro 1012
gen 1013
mp 93 1009 1014
intro 1015
* 69 109
* 5 109
* 17 1018
= 1017 1019
imp 84 1020
all 1021
* 59 0
* 1 0
* 5 1024
= 1023 1025
ind 84
* 69 0
= 1028 1
= 0 1
* 5 0
* 17 0
= 1032 70
= 1 1031
mul0 1
law 1035
refl 1024
law 1037
subst 1034 1024 0 1036 1038
refl 1031
law 1040
subst 1033 0 1024 1039 1041
= 1 1032
mul0 5
law 1044
subst 1043 1031 0 1045 1041
subst 1030 1031 1025 1042 1046
mul0 59
law 1048
subst 1029 0 1025 1047 1049
mp 1026 1027 1050
* 124 17
* 1052 6
= 1053 1
+ 82 69
* 1052 5
+ 1056 1052
= 1057 1
+ 83 69
* 124 69
+ 1060 1052
= 1061 1
+ 59 5
* 17 1063
+ 69 17
* 124 1065
* 124 1
= 1066 1067
* 17 6
= 1 1069
mulS 5 1
law 1071
refl 1018
law 1073
subst 1070 1018 1063 1072 1074
refl 1064
law 1076
subst 1068 1063 1018 1075 1077
= 1 1066
+ 69 1
* 124 1080
+ 1060 1067
= 1081 1082
* 126 8
* 126 5
* 126 1
+ 1085 1086
= 1084 1087
all 1088
spec 74 17 391
spec 1089 59 1090
spec 1083 5 1091
subst 1079 1064 1059 1092 1077
subst 1062 1064 1019 1078 1093
+ 1 1052
= 1057 1095
refl 1055
law 1097
subst 1096 82 83 391 1098
subst 1058 1059 1019 1094 1099
mulS 69 1
law 1101
subst 1054 1055 1019 1100 1102
intro 1103
gen 1104
mp 1022 1051 1105
gen 1106
gen 1107
mp 87 1016 1108
intro 1109
* 666 5
= 1111 1
* 1 18
* 5 666
= 1114 1
* 1 17
+ 1116 64
* 5 124
* 5 17
+ 1118 1119
= 1120 1
+ 70 64
* 124 5
+ 1123 1119
+ 1123 1
= 1124 1125
spec 66 1 391
spec 65 5 1127
refl 1122
law 1129
subst 1126 64 59 1128 1130
+ 1 1119
= 1120 1132
spec 65 17 1127
refl 1117
law 1135
subst 1133 1116 70 1134 1136
subst 1121 1122 77 1131 1137
* 5 125
+ 1118 59
= 1139 1140
spec 74 1 391
spec 73 17 1142
spec 1141 5 1143
subst 1115 1117 77 1138 1144
* 666 1
* 1 666
= 1146 1147
spec 66 18 391
spec 1148 1 1149
subst 1112 1113 77 1145 1150
gen 1151
gen 1152
gen 1153
mp 81 1110 1154
intro 1155
+ 5 109
* 17 1157
* 17 109
+ 69 1159
= 1158 1160
imp 72 1161
all 1162
+ 1 0
* 5 1164
+ 59 1031
= 1165 1166
ind 72
+ 5 0
* 17 1169
= 1170 1
= 69 1
+ 59 0
+ 69 0
= 1174 1080
refl 1173
law 1176
subst 1175 0 1031 1046 1177
= 1 1174
add0 59
law 1180
subst 1179 1173 59 1181 1177
subst 1172 1173 1166 1178 1182
= 1170 70
add0 1
law 1185
refl 1165
law 1187
subst 1184 1164 1 1186 1188
subst 1171 59 1166 1183 1189
mp 1167 1168 1190
+ 17 6
* 124 1192
= 1193 1
* 17 9
s 18
* 124 1196
= 1197 1
+ 68 17
* 124 18
+ 1200 124
= 1201 1
+ 71 17
+ 1052 1123
+ 1204 124
= 1205 1
+ 70 17
+ 69 1207
+ 1123 124
+ 1052 1209
+ 1052 1
= 1210 1211
* 124 6
= 1 1213
mulS 17 1
law 1215
refl 1159
law 1217
subst 1214 1159 1207 1216 1218
refl 1208
law 1220
subst 1212 1207 1159 1219 1221
+ 1204 1
+ 1052 1125
= 1223 1224
* 126 124
+ 1226 5
+ 1227 1
+ 1226 8
= 1228 1229
all 1230
spec 23 69 391
spec 1231 70 1232
spec 1225 17 1233
subst 1206 1208 1160 1222 1234
= 1201 658
refl 1199
law 1237
subst 1236 68 71 391 1238
subst 1202 1203 1160 1235 1239
mulS 17 8
law 1241
subst 1198 1199 1160 1240 1242
= 1193 1067
addS 5 1
law 1245
refl 1158
law 1247
subst 1244 1157 9 1246 1248
subst 1194 1195 1160 1243 1249
intro 1250
gen 1251
mp 1163 1191 1252
gen 1253
gen 1254
mp 75 1156 1255
intro 1256
* 109 5
= 1018 1258
imp 65 1259
all 1260
= 1024 48
ind 65
= 1031 1
* 0 5
= 1 1265
spec 49 1 391
refl 48
law 1268
subst 1266 48 0 1267 1269
subst 1264 0 48 1270 1036
mp 1262 1263 1271
= 1069 1
= 1065 1
+ 64 5
* 6 17
= 1 1276
spec 62 1 391
spec 61 5 1278
refl 1258
law 1280
subst 1277 1258 1275 1279 1281
= 1065 42
refl 1063
law 1284
subst 1283 59 64 391 1285
subst 1274 1275 1258 1282 1286
subst 1273 1063 1258 1287 1072
intro 1288
gen 1289
mp 1261 1272 1290
gen 1291
mp 67 1257 1292
intro 1293
* 6 109
+ 1018 109
= 1295 1296
imp 61 1297
all 1298
* 109 0
+ 1024 0
= 1300 1301
ind 61
* 6 0
= 1304 1
+ 1031 0
= 1 1306
add0 1024
law 1308
refl 1301
law 1310
subst 1307 1301 1024 1309 1311
subst 1030 1024 1301 1312 1039
mul0 109
law 1314
subst 1305 0 1301 1313 1315
mp 1302 1303 1316
* 98 6
= 1318 1
+ 58 6
+ 225 98
= 1321 1
+ 60 6
+ 69 5
+ 1324 98
= 1325 1
+ 60 5
s 1327
+ 1324 17
s 1329
= 1330 1
+ 1063 1
s 1332
+ 1065 5
s 1334
= 1335 1
+ 1063 109
+ 1065 6
+ 1 6
= 1338 1339
refl 1337
law 1341
subst 1340 1063 1018 1075 1342
= 1 1338
addS 1063 1
law 1345
subst 1344 1337 1333 1346 1342
subst 1336 1337 1296 1343 1347
= 1330 109
+ 1324 1
+ 1080 5
= 1350 1351
+ 1052 5
+ 1353 1
+ 1211 5
= 1354 1355
all 1356
spec 29 59 391
spec 1357 1 1358
spec 1352 5 1359
refl 1328
law 1361
subst 1349 1327 1332 1360 1362
subst 1331 1333 1296 1348 1363
addS 60 5
law 1365
subst 1326 1328 1296 1364 1366
+ 1 98
= 1321 1368
refl 1320
law 1370
subst 1369 58 60 391 1371
subst 1322 1323 1296 1367 1372
mulS 6 1
law 1374
subst 1319 1320 1296 1373 1375
intro 1376
gen 1377
mp 1299 1317 1378
gen 1379
mp 63 1294 1380
intro 1381
* 51 109
= 1383 109
imp 56 1384
all 1385
* 51 0
= 1387 0
ind 56
mul0 51
law 1390
mp 1388 1389 1391
* 51 6
= 1393 1
+ 55 51
+ 190 51
= 1396 1
+ 55 0
s 1398
+ 190 0
s 1400
= 1401 1
s 55
= 191 109
refl 1403
law 1405
subst 1404 55 1 391 1406
= 1401 109
add0 55
law 1409
refl 1399
law 1411
subst 1408 1398 55 1410 1412
subst 1402 1403 109 1407 1413
addS 55 0
law 1415
subst 1397 1399 109 1414 1416
mulS 51 1
law 1418
subst 1394 1395 109 1417 1419
intro 1420
gen 1421
mp 1386 1392 1422
mp 57 1382 1423
intro 1424
* 5 51
= 1426 1
+ 1024 1
+ 1031 5
= 1429 1
= 1429 13
refl 1428
law 1432
subst 1431 1024 0 1036 1433
subst 1430 2 1 1011 1434
mulS 1 0
law 1436
subst 1427 1428 1 1435 1437
gen 1438
mp 54 1425 1439
intro 1440
* 0 109
= 1442 0
imp 49 1443
all 1444
* 0 0
= 1446 0
ind 49
mul0 0
law 1449
mp 1447 1448 1450
* 0 6
= 1452 1
+ 48 0
+ 1265 0
= 1455 1
add0 48
law 1457
subst 1456 48 0 391 1458
mulS 0 1
law 1460
subst 1453 1454 0 1459 1461
intro 1462
gen 1463
mp 1445 1451 1464
mp 50 1441 1465
intro 1466
= 125 25
= 124 17
imp 1468 1469
= 133 8
= 126 5
imp 1471 1472
all 1473
spec 40 17 391
spec 1474 5 1475
spec 1470 1 1476
= 668 1
= 894 1
spec 15 1 391
spec 14 5 1480
subst 1479 13 8 1481 391
subst 1478 42 8 1482 943
mp 36 1477 1483
intro 1484
gen 1485
gen 1486
gen 1487
mp 47 1467 1488
intro 1489
+ 17 109
= 1491 1157
imp 1492 37
imp 38 1493
all 1494
= 1169 1164
imp 1496 149
ind 38
= 974 1
subst 1499 1164 1 1186 391
= 1 974
add0 5
law 1502
refl 1169
law 1504
subst 1501 1169 5 1503 1505
subst 700 1169 1 1500 1506
intro 1507
mp 1497 1498 1508
= 889 9
inj 25 8
law 1511
+ 124 6
= 1513 1
subst 1514 1157 9 1246 391
= 1 1513
addS 17 1
law 1517
refl 1491
law 1519
subst 1516 1491 889 1518 1520
subst 892 1491 9 1515 1521
mp 1510 1512 1522
mp 36 391 1523
intro 1524
intro 1525
gen 1526
mp 1495 1509 1527
gen 1528
gen 1529
mp 41 1490 1530
intro 1531
+ 124 18
= 1533 1
+ 666 5
= 1535 1
+ 5 17
+ 1537 1
+ 17 124
+ 1539 1
+ 17 125
= 1540 1541
+ 668 1
+ 124 8
= 1543 1544
all 1545
spec 23 5 391
spec 1546 17 1547
spec 1542 1 1548
= 1535 13
spec 910 5 911
refl 19
law 1552
subst 1550 18 1537 1551 1553
subst 1536 1538 31 1549 1554
= 1 1535
+ 666 1
+ 124 25
= 1557 1558
+ 126 5
+ 1560 1
+ 126 8
= 1561 1562
all 1563
spec 23 17 391
spec 1564 5 1565
spec 1559 1 1566
subst 1556 19 20 1567 1553
subst 1534 19 31 1555 1568
gen 1569
gen 1570
gen 1571
mp 35 1532 1572
intro 1573
+ 17 13
+ 668 17
= 1 1576
spec 1564 1 1565
spec 1545 5 1578
refl 26
law 1580
subst 1577 26 1575 1579 1581
= 1533 125
= 25 42
spec 15 5 391
spec 1584 1 1585
refl 20
law 1587
subst 1583 8 13 1586 1588
subst 1534 1575 26 1582 1589
subst 1536 20 26 1590 1567
gen 1591
gen 1592
gen 1593
mp 30 1574 1594
intro 1595
+ 18 109
+ 17 1157
= 1597 1598
imp 21 1599
all 1600
+ 8 0
+ 5 1164
= 1602 1603
ind 21
+ 18 0
= 1606 1
= 1 1169
refl 1164
law 1609
subst 1608 1164 1 1186 1610
refl 8
law 1612
subst 657 1 1164 1611 1613
add0 8
law 1615
subst 1607 8 1603 1614 1616
mp 1604 1605 1617
+ 666 6
= 1619 1
s 19
s 1535
= 1622 1
s 20
s 1533
= 1625 1
+ 17 9
+ 124 1196
= 1628 125
= 1 1192
refl 1157
law 1631
subst 1630 1157 9 1246 1632
refl 1627
law 1634
subst 1629 9 1157 1633 1635
= 1 1628
addS 17 8
law 1638
subst 1637 1627 1624 1639 1635
subst 1626 1627 1598 1636 1640
= 1622 109
refl 1621
law 1643
subst 1642 19 20 391 1644
subst 1623 1624 1598 1641 1645
addS 18 1
law 1647
subst 1620 1621 1598 1646 1648
intro 1649
gen 1650
mp 1601 1618 1651
gen 1652
gen 1653
mp 24 1596 1654
intro 1655
+ 109 5
= 1157 1657
imp 14 1658
all 1659
= 1164 2
ind 14
= 1169 1
+ 0 5
= 1 1664
refl 2
law 1666
subst 1665 2 1 1011 1667
subst 1663 1 2 1668 1186
mp 1661 1662 1669
= 1192 1
= 1196 1
s 13
+ 6 17
= 1 1674
spec 11 1 391
spec 10 5 1676
refl 1657
law 1678
subst 1675 1657 1673 1677 1679
= 1196 109
refl 9
law 1682
subst 1681 8 13 391 1683
subst 1672 1673 1657 1680 1684
subst 1671 9 1657 1685 1246
intro 1686
gen 1687
mp 1660 1670 1688
gen 1689
mp 16 1656 1690
intro 1691
+ 6 109
s 1157
= 1693 1694
imp 10 1695
all 1696
+ 109 0
s 1164
= 1698 1699
ind 10
+ 6 0
= 1702 1
subst 844 1 1164 1611 869
add0 109
law 1705
subst 1703 109 1699 1704 1706
mp 1700 1701 1707
+ 98 6
= 1709 1
s 7
+ 98 5
s 1712
= 1713 1
s 9
s 1196
= 1716 109
refl 1715
law 1718
subst 1717 9 1157 1633 1719
= 1713 109
refl 1711
law 1722
subst 1721 7 9 391 1723
subst 1714 1715 1694 1720 1724
addS 6 1
law 1726
subst 1710 1711 1694 1725 1727
intro 1728
gen 1729
mp 1697 1708 1730
gen 1731
mp 12 1692 1732
intro 1733
+ 0 109
= 1735 109
imp 3 1736
all 1737
+ 0 0
= 1739 0
ind 3
add0 0
law 1742
mp 1740 1741 1743
+ 0 6
= 1745 1
s 2
s 1664
= 1748 109
refl 1747
law 1750
subst 1749 2 1 391 1751
addS 0 1
law 1753
subst 1746 1747 109 1752 1754
intro 1755
gen 1756
mp 1738 1744 1757
mp 4 1734 1758"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (n0 + n1)) → False)) → False) → (((Nat.succ 0) + n4) = (n0 + n1))) → ((((∀ n5 : Nat, ((((n0 + n1) + n5) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n5 : Nat, (((n1 + n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n1 + n5) = n4) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n4) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n4) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n4) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n2) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (n0 + n1)) → False)) → False) → (((Nat.succ 0) + n3) = (n0 + n1))) → ((((∀ n4 : Nat, ((((n0 + n1) + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = n3) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n3) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n3) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n2) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, ((((∃ n5 : Nat, (((Nat.succ 0) + n5) = (n0 + n1))) → (((Nat.succ 0) + n4) = (n0 + n1))) ∧ ((∃ n5 : Nat, (((n0 + n1) + n5) = (Nat.succ 0))) → (n4 = 0))) ∧ (((∃ n5 : Nat, (((Nat.succ n4) + n5) = n1)) → (n2 = 0)) ∧ ((∃ n5 : Nat, ((n1 + n5) = n4)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n1 + n5) = n4) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n4)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n4) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n4) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n2) = n6))))))))))))) → ((((∃ n4 : Nat, (((Nat.succ 0) + n4) = (n0 + n1))) → (((Nat.succ 0) + n3) = (n0 + n1))) ∧ ((∃ n4 : Nat, (((n0 + n1) + n4) = (Nat.succ 0))) → (n3 = 0))) → (((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n3)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = n3) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n3)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n3) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n2) = n5))))))))))))))))) :=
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
