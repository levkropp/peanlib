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
  peanis_table% "z
s 0
v n0
+ 1 2
v n4
v n3
+ 4 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n2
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
= 26 0
imp 32 33
+ 5 2
= 35 26
imp 36 8
all 37
imp 38 8
v n6
+ 40 5
= 41 4
s 1
+ 43 2
* 1 26
s 45
= 44 46
imp 47 8
all 48
imp 49 8
* 2 46
+ 51 1
= 12 52
imp 53 8
all 54
imp 55 8
imp 56 8
imp 50 57
imp 58 8
s 12
+ 60 2
v n9
= 61 62
imp 63 8
all 64
imp 65 8
* 60 5
s 67
= 28 68
imp 69 8
all 70
imp 71 8
* 2 68
+ 73 26
= 4 74
imp 75 8
all 76
imp 77 8
imp 78 8
imp 72 79
imp 80 8
* 60 26
s 82
+ 83 2
s 60
* 85 5
s 86
= 84 87
imp 88 8
all 89
imp 90 8
* 2 87
+ 92 82
= 4 93
imp 94 8
all 95
imp 96 8
imp 97 8
imp 91 98
imp 99 8
imp 81 100
imp 66 101
all 102
all 103
v n5
s 105
+ 106 2
v n7
s 108
* 109 26
s 110
= 107 111
imp 112 8
all 113
imp 114 8
* 2 111
+ 116 105
= 12 117
imp 118 8
all 119
imp 120 8
imp 121 8
imp 115 122
imp 123 8
imp 124 8
imp 104 125
imp 126 8
imp 127 8
imp 59 128
imp 129 8
imp 130 8
all 131
imp 132 8
imp 133 8
all 134
imp 135 8
v n11
= 61 137
imp 138 8
all 139
imp 140 8
imp 141 101
all 142
all 143
s 4
+ 145 2
s 62
* 147 26
s 148
= 146 149
imp 150 8
all 151
imp 152 8
* 2 149
+ 154 4
= 12 155
imp 156 8
all 157
imp 158 8
imp 159 8
imp 153 160
imp 161 8
imp 162 8
imp 144 163
imp 164 8
imp 165 8
imp 59 166
imp 167 8
imp 168 8
all 169
imp 170 8
imp 171 8
all 172
imp 173 8
v n8
= 61 175
imp 176 8
all 177
imp 178 8
imp 179 101
all 180
all 181
s 5
+ 183 2
s 40
* 185 26
s 186
= 184 187
imp 188 8
all 189
imp 190 8
* 2 187
+ 192 5
= 12 193
imp 194 8
all 195
imp 196 8
imp 197 8
imp 191 198
imp 199 8
imp 200 8
imp 182 201
imp 202 8
imp 203 8
imp 59 204
imp 205 8
imp 206 8
all 207
imp 208 8
imp 209 8
all 210
imp 211 8
* 26 2
* 213 105
= 214 12
imp 215 8
imp 212 216
imp 217 8
imp 218 8
imp 174 219
imp 220 8
imp 221 8
imp 136 222
imp 223 8
imp 224 8
imp 42 225
imp 226 8
imp 227 8
all 228
imp 229 8
imp 230 8
all 231
imp 232 8
imp 233 8
all 234
imp 235 8
imp 236 8
all 237
imp 238 8
imp 39 239
imp 240 8
imp 34 241
imp 242 8
imp 243 8
imp 25 244
imp 245 8
imp 246 8
all 247
imp 248 8
imp 249 8
all 250
imp 251 8
all 252
all 253"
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
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
= 8 0
imp 216 191
all 217
all 218
* 17 193
* 5 193
= 220 221
imp 222 37
imp 117 223
all 224
all 225
all 226
all 223
all 228
all 229
= 25 112
imp 231 89
all 232
imp 233 89
imp 234 201
imp 117 191
imp 236 89
imp 235 237
imp 238 89
imp 239 89
all 240
imp 241 89
all 242
all 243
= 0 0
imp 186 245
+ 127 112
v n5
= 247 248
s 51
+ 250 1
* 51 5
s 252
= 251 253
imp 254 89
all 255
imp 256 89
* 1 253
+ 258 51
= 17 259
imp 260 89
all 261
imp 262 89
imp 263 89
imp 257 264
imp 265 89
v n10
= 169 267
imp 268 89
all 269
imp 270 89
* 168 112
s 272
= 7 273
imp 274 89
all 275
imp 276 89
* 1 273
+ 278 5
= 127 279
imp 280 89
all 281
imp 282 89
imp 283 89
imp 277 284
imp 285 89
* 168 5
s 287
+ 288 1
s 168
* 290 112
s 291
= 289 292
imp 293 89
all 294
imp 295 89
* 1 292
+ 297 287
= 127 298
imp 299 89
all 300
imp 301 89
imp 302 89
imp 296 303
imp 304 89
imp 286 305
imp 271 306
all 307
all 308
s 248
+ 310 1
v n8
s 312
* 313 5
s 314
= 311 315
imp 316 89
all 317
imp 318 89
* 1 315
+ 320 248
= 17 321
imp 322 89
all 323
imp 324 89
imp 325 89
imp 319 326
imp 327 89
imp 328 89
imp 309 329
imp 330 89
imp 331 89
imp 266 332
imp 333 89
imp 334 89
all 335
imp 336 89
imp 337 89
all 338
imp 339 89
v n9
= 169 341
imp 342 89
all 343
imp 344 89
imp 345 306
all 346
all 347
s 127
+ 349 1
v n7
s 351
* 352 5
s 353
= 350 354
imp 355 89
all 356
imp 357 89
* 1 354
+ 359 127
= 17 360
imp 361 89
all 362
imp 363 89
imp 364 89
imp 358 365
imp 366 89
imp 367 89
imp 348 368
imp 369 89
imp 370 89
imp 266 371
imp 372 89
imp 373 89
all 374
imp 375 89
imp 376 89
all 377
imp 378 89
= 169 312
imp 380 89
all 381
imp 382 89
imp 383 306
all 384
all 385
s 112
+ 387 1
v n6
s 389
* 390 5
s 391
= 388 392
imp 393 89
all 394
imp 395 89
* 1 392
+ 397 112
= 17 398
imp 399 89
all 400
imp 401 89
imp 402 89
imp 396 403
imp 404 89
imp 405 89
imp 386 406
imp 407 89
imp 408 89
imp 266 409
imp 410 89
imp 411 89
all 412
imp 413 89
imp 414 89
all 415
imp 416 89
* 59 0
= 418 17
imp 419 89
imp 417 420
imp 421 89
imp 422 89
imp 379 423
imp 424 89
imp 425 89
imp 340 426
imp 427 89
imp 428 89
imp 249 429
imp 430 89
imp 431 89
all 432
imp 433 89
imp 434 89
all 435
imp 436 89
imp 437 89
all 438
imp 439 89
imp 440 89
all 441
imp 442 89
imp 204 443
imp 444 89
imp 246 445
imp 446 89
imp 186 447
all 448
all 449
= 169 0
imp 451 89
all 452
imp 453 89
imp 454 306
all 455
all 456
imp 266 89
imp 457 458
imp 459 89
imp 460 89
imp 266 461
imp 462 89
imp 463 89
all 464
imp 465 89
imp 466 89
all 467
imp 468 89
+ 51 1
= 470 6
imp 471 89
all 472
imp 473 89
all 474
= 470 17
imp 476 89
all 477
imp 478 89
= 470 5
imp 480 89
all 481
imp 482 89
= 470 69
imp 484 89
all 485
imp 486 89
imp 483 487
imp 479 488
all 489
all 490
* 112 1
= 492 17
imp 493 89
all 494
imp 495 89
= 492 69
imp 497 89
all 498
imp 499 89
imp 496 500
all 501
all 502
all 503
imp 173 108
all 505
all 506
= 25 69
imp 508 89
all 509
imp 510 89
imp 483 511
all 512
all 513
= 8 112
imp 515 89
all 516
imp 517 89
= 59 17
imp 519 89
all 520
imp 521 89
imp 518 522
imp 483 523
all 524
imp 121 89
imp 525 526
imp 527 89
imp 528 89
imp 483 529
imp 530 89
imp 531 89
all 532
imp 533 89
all 534
all 535
= 7 387
imp 537 89
all 538
imp 539 89
* 387 1
+ 541 5
= 542 17
imp 543 89
all 544
imp 545 89
imp 546 89
imp 540 547
imp 548 89
imp 549 89
all 550
imp 551 89
all 552
all 553
* 273 1
+ 555 5
= 556 127
imp 557 89
all 558
imp 559 89
imp 560 89
imp 277 561
imp 562 89
imp 563 286
all 564
all 565
all 566
all 567
imp 286 89
all 569
imp 570 89
all 571
all 572
all 573
imp 483 197
all 575
* 5 5
* 5 577
s 578
= 58 579
imp 580 89
all 581
imp 582 89
imp 483 583
all 584
* 112 17
* 586 59
* 148 70
= 587 588
all 589
all 590
all 591
all 592
= 470 127
imp 594 89
all 595
imp 596 89
= 8 127
imp 598 89
all 599
imp 600 89
= 59 248
imp 602 89
all 603
imp 604 89
imp 601 605
imp 483 606
all 607
= 7 17
imp 609 89
all 610
imp 611 89
* 168 248
s 613
* 614 5
* 387 248
s 616
* 617 1
s 618
= 615 619
imp 620 89
all 621
imp 622 89
imp 623 89
all 624
imp 625 89
imp 612 626
imp 234 627
imp 608 628
imp 597 629
all 630
all 631
all 632
all 633
s 70
* 5 635
+ 636 1
* 17 637
s 638
s 69
* 640 635
= 639 641
all 642
all 643
all 644
= 59 112
imp 646 89
all 647
imp 648 89
imp 204 649
imp 483 650
all 651
= 7 112
imp 653 89
all 654
imp 655 89
* 6 127
s 657
* 658 1
* 387 127
s 660
* 661 17
s 662
= 659 663
imp 664 89
all 665
imp 666 89
imp 656 667
all 668
imp 669 89
all 670
imp 671 89
imp 652 672
imp 479 673
all 674
all 675
s 541
+ 586 5
* 677 678
+ 17 679
* 1 678
+ 681 17
* 682 387
+ 683 5
= 680 684
all 685
all 686
all 687
all 688
= 169 661
imp 690 89
all 691
imp 692 89
* 1 661
+ 694 17
= 248 695
imp 696 89
all 697
imp 698 89
imp 699 89
imp 693 700
imp 701 89
* 661 1
= 703 5
imp 704 89
all 705
imp 706 89
+ 248 5
= 708 695
imp 709 89
all 710
imp 711 89
imp 712 89
imp 693 713
imp 714 89
imp 707 715
imp 702 716
all 717
all 718
all 719
all 720
all 721
= 470 112
imp 723 89
all 724
imp 725 89
= 59 127
imp 727 89
all 728
imp 729 89
imp 518 730
imp 483 731
all 732
= 5 695
imp 734 89
all 735
imp 736 89
imp 737 89
imp 693 738
imp 739 89
= 169 248
imp 741 89
all 742
imp 743 89
* 168 389
s 745
= 7 746
imp 747 89
all 748
imp 749 89
* 1 746
+ 751 5
= 351 752
imp 753 89
all 754
imp 755 89
imp 756 89
imp 750 757
imp 758 89
= 112 752
imp 760 89
all 761
imp 762 89
imp 763 89
imp 750 764
imp 765 89
imp 759 766
imp 744 767
all 768
all 769
imp 770 89
imp 740 771
imp 772 89
imp 773 89
all 774
imp 775 89
imp 518 776
imp 733 777
imp 726 778
all 779
all 780
all 781
all 782
imp 286 601
all 784
all 785
all 786
all 787
imp 200 612
all 789
all 790
= 350 310
imp 792 89
all 793
imp 794 89
* 349 5
+ 796 112
= 797 248
* 349 1
+ 799 17
= 800 248
imp 801 204
imp 798 802
imp 795 803
all 804
all 805
all 806
all 807
all 808
all 809
= 169 387
imp 811 89
all 812
imp 813 89
+ 541 17
= 815 127
imp 816 89
all 817
imp 818 89
imp 819 89
imp 814 820
imp 821 89
= 542 127
imp 823 89
all 824
imp 825 89
imp 826 89
imp 540 827
imp 828 89
imp 829 104
imp 822 830
all 831
all 832
all 833
all 834
imp 286 563
all 836
all 837
all 838
all 839
= 7 661
imp 841 89
all 842
imp 843 89
+ 694 5
= 248 845
imp 846 89
all 847
imp 848 89
imp 849 89
imp 844 850
imp 851 89
imp 852 104
imp 702 853
all 854
all 855
all 856
all 857
all 858
= 128 5
imp 860 89
all 861
imp 862 89
* 168 127
s 864
= 7 865
imp 866 89
all 867
imp 868 89
* 1 865
+ 870 5
= 112 871
imp 872 89
all 873
imp 874 89
imp 875 89
imp 869 876
imp 877 89
imp 759 878
imp 744 879
all 880
all 881
imp 882 89
all 883
imp 884 89
imp 863 885
imp 525 886
imp 483 887
all 888
all 889
all 890
all 891
s 796
= 388 893
imp 894 89
all 895
imp 896 89
* 1 893
+ 898 112
= 17 899
imp 900 89
all 901
imp 902 89
imp 903 89
imp 897 904
imp 905 89
= 169 389
imp 907 89
all 908
imp 909 89
* 168 351
s 911
= 7 912
imp 913 89
all 914
imp 915 89
* 1 912
+ 917 5
= 312 918
imp 919 89
all 920
imp 921 89
imp 922 89
imp 916 923
imp 924 89
imp 925 286
imp 910 926
all 927
all 928
imp 929 89
imp 906 930
imp 931 89
imp 932 89
all 933
imp 934 89
imp 935 89
all 936
imp 937 89
all 938
all 939
all 940
all 941
* 168 312
s 943
= 7 944
imp 945 89
all 946
imp 947 89
* 1 944
+ 949 5
= 341 950
imp 951 89
all 952
imp 953 89
imp 954 89
imp 948 955
imp 956 89
imp 957 759
imp 744 958
all 959
all 960
= 169 112
imp 962 89
all 963
imp 964 89
= 248 871
imp 966 89
all 967
imp 968 89
imp 969 89
imp 869 970
imp 971 89
imp 972 759
imp 965 973
imp 961 974
all 975
all 976
all 977
all 978
all 979
all 980
all 981
imp 910 306
all 983
all 984
imp 906 89
imp 985 986
imp 987 89
imp 988 89
imp 266 989
imp 990 89
imp 991 89
all 992
imp 993 89
imp 994 89
all 995
imp 996 89
= 169 390
imp 998 89
all 999
imp 1000 89
imp 1001 306
all 1002
all 1003
* 349 112
s 1005
+ 1006 1
s 349
* 1008 5
s 1009
= 1007 1010
imp 1011 89
all 1012
imp 1013 89
* 1 1010
+ 1015 1005
= 17 1016
imp 1017 89
all 1018
imp 1019 89
imp 1020 89
imp 1014 1021
imp 1022 89
imp 1023 89
imp 1004 1024
imp 1025 89
imp 1026 89
imp 266 1027
imp 1028 89
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
all 1033
imp 1034 89
imp 997 1035
all 1036
all 1037
imp 997 89
all 1039
imp 1040 89
all 1041
+ 248 112
= 1043 389
v n11
= 169 1045
imp 1046 89
all 1047
imp 1048 89
imp 1049 306
all 1050
all 1051
s 341
* 1053 5
s 1054
= 311 1055
imp 1056 89
all 1057
imp 1058 89
* 1 1055
+ 1060 248
= 17 1061
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
imp 1059 1066
imp 1067 89
imp 1068 89
imp 1052 1069
imp 1070 89
imp 1071 89
imp 266 1072
imp 1073 89
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
= 350 315
imp 1081 89
all 1082
imp 1083 89
+ 320 127
= 17 1085
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
imp 1084 1090
imp 1091 89
imp 1092 89
imp 309 1093
imp 1094 89
imp 1095 89
imp 266 1096
imp 1097 89
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
all 1102
imp 1103 89
* 59 127
= 1105 17
+ 352 1
= 1107 389
imp 1108 89
all 1109
imp 1110 89
= 127 0
imp 1111 1112
+ 389 1
= 1114 351
imp 1115 89
all 1116
imp 1117 89
+ 341 112
= 1119 267
v n15
= 169 1121
imp 1122 89
all 1123
imp 1124 89
imp 1125 306
all 1126
all 1127
v n13
s 1129
* 1130 5
s 1131
= 311 1132
imp 1133 89
all 1134
imp 1135 89
* 1 1132
+ 1137 248
= 17 1138
imp 1139 89
all 1140
imp 1141 89
imp 1142 89
imp 1136 1143
imp 1144 89
imp 1145 89
imp 1128 1146
imp 1147 89
imp 1148 89
imp 266 1149
imp 1150 89
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
all 1155
imp 1156 89
v n14
= 169 1158
imp 1159 89
all 1160
imp 1161 89
imp 1162 306
all 1163
all 1164
v n12
s 1166
* 1167 5
s 1168
= 350 1169
imp 1170 89
all 1171
imp 1172 89
* 1 1169
+ 1174 127
= 17 1175
imp 1176 89
all 1177
imp 1178 89
imp 1179 89
imp 1173 1180
imp 1181 89
imp 1182 89
imp 1165 1183
imp 1184 89
imp 1185 89
imp 266 1186
imp 1187 89
imp 1188 89
all 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
* 59 312
= 1195 17
imp 1196 89
imp 417 1197
imp 1198 89
imp 1199 89
imp 1194 1200
imp 1201 89
imp 1202 89
imp 1157 1203
imp 1204 89
imp 1205 89
imp 1120 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
imp 1214 89
all 1215
imp 1216 89
imp 1217 89
all 1218
imp 1219 89
imp 1118 1220
imp 1221 89
imp 1113 1222
imp 1223 89
imp 1106 1224
imp 417 1225
imp 1104 1226
imp 1080 1227
imp 1044 1228
all 1229
all 1230
all 1231
all 1232
all 1233
all 1234
all 1235
= 7 0
imp 1237 89
all 1238
imp 1239 89
= 51 0
imp 1240 1241
+ 0 112
= 1243 127
= 311 354
imp 1245 89
all 1246
imp 1247 89
+ 359 248
= 17 1249
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
imp 1248 1254
imp 1255 89
imp 1256 89
imp 348 1257
imp 1258 89
imp 1259 89
imp 266 1260
imp 1261 89
imp 1262 89
all 1263
imp 1264 89
imp 1265 89
all 1266
imp 1267 89
= 350 253
imp 1269 89
all 1270
imp 1271 89
+ 258 127
= 17 1273
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
imp 1272 1278
imp 1279 89
imp 1280 89
imp 457 1281
imp 1282 89
imp 1283 89
imp 266 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
* 59 51
= 1293 17
imp 1294 89
imp 417 1295
imp 1296 89
imp 1297 89
imp 1292 1298
imp 1299 89
imp 1300 89
imp 1268 1301
imp 1302 89
imp 1303 89
imp 1244 1304
imp 1305 89
imp 1306 89
all 1307
imp 1308 89
imp 1309 89
all 1310
imp 1311 89
imp 1312 89
all 1313
imp 1314 89
imp 1315 89
all 1316
imp 1317 89
imp 97 1318
imp 1319 89
imp 1242 1320
imp 1321 89
all 1322
imp 186 89
imp 1324 204
all 1325
all 1326
= 388 253
imp 1328 89
all 1329
imp 1330 89
+ 258 112
= 17 1332
imp 1333 89
all 1334
imp 1335 89
imp 1336 89
imp 1331 1337
imp 1338 89
imp 1339 89
imp 457 1340
imp 1341 89
imp 1342 89
imp 266 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
all 1349
imp 1350 89
= 1 51
imp 1351 1352
all 1353
= 388 1010
imp 1355 89
all 1356
imp 1357 89
+ 1015 112
= 17 1359
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
imp 1358 1364
imp 1365 89
imp 1366 89
imp 1004 1367
imp 1368 89
imp 1369 89
imp 266 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
= 169 351
imp 1379 89
all 1380
imp 1381 89
imp 1382 306
all 1383
all 1384
* 310 5
s 1386
= 388 1387
imp 1388 89
all 1389
imp 1390 89
* 1 1387
+ 1392 112
= 17 1393
imp 1394 89
all 1395
imp 1396 89
imp 1397 89
imp 1391 1398
imp 1399 89
imp 1400 89
imp 1385 1401
imp 1402 89
imp 1403 89
imp 266 1404
imp 1405 89
imp 1406 89
all 1407
imp 1408 89
imp 1409 89
all 1410
imp 1411 89
* 168 1
= 5 1413
imp 1414 89
imp 1412 1415
imp 1416 89
imp 1417 89
all 1418
imp 1419 89
imp 1378 1420
all 1421
all 1422
= 350 1387
imp 1424 89
all 1425
imp 1426 89
+ 1392 127
= 17 1428
imp 1429 89
all 1430
imp 1431 89
imp 1432 89
imp 1427 1433
imp 1434 89
imp 1435 89
imp 1385 1436
imp 1437 89
imp 1438 89
imp 266 1439
imp 1440 89
imp 1441 89
all 1442
imp 1443 89
imp 1444 89
all 1445
imp 1446 89
imp 1412 104
imp 1447 1448
all 1449
all 1450
all 1451
imp 417 1106
imp 1104 1453
imp 1080 1454
imp 1044 1455
imp 1224 1456
all 1457
all 1458
all 1459
all 1460
all 1461
all 1462
all 1463
+ 387 17
= 1465 127
= 311 127
imp 1467 89
all 1468
imp 1469 89
= 5 0
imp 1470 1471
= 128 248
imp 1473 89
all 1474
imp 1475 89
+ 351 112
= 1477 312
= 169 1129
imp 1479 89
all 1480
imp 1481 89
imp 1482 306
all 1483
all 1484
s 1045
* 1486 5
s 1487
= 311 1488
imp 1489 89
all 1490
imp 1491 89
* 1 1488
+ 1493 248
= 17 1494
imp 1495 89
all 1496
imp 1497 89
imp 1498 89
imp 1492 1499
imp 1500 89
imp 1501 89
imp 1485 1502
imp 1503 89
imp 1504 89
imp 266 1505
imp 1506 89
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
all 1511
imp 1512 89
= 169 1166
imp 1514 89
all 1515
imp 1516 89
imp 1517 306
all 1518
all 1519
s 267
* 1521 5
s 1522
= 350 1523
imp 1524 89
all 1525
imp 1526 89
* 1 1523
+ 1528 127
= 17 1529
imp 1530 89
all 1531
imp 1532 89
imp 1533 89
imp 1527 1534
imp 1535 89
imp 1536 89
imp 1520 1537
imp 1538 89
imp 1539 89
imp 266 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
* 59 248
= 1549 17
imp 1550 89
imp 417 1551
imp 1552 89
imp 1553 89
imp 1548 1554
imp 1555 89
imp 1556 89
imp 1513 1557
imp 1558 89
imp 1559 89
imp 1478 1560
imp 1561 89
imp 1562 89
all 1563
imp 1564 89
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
all 1569
imp 1570 89
imp 1571 89
all 1572
imp 1573 89
imp 1476 1574
imp 1575 89
imp 1472 1576
imp 1577 89
= 311 349
imp 1579 89
all 1580
imp 1581 89
imp 1582 191
= 350 248
imp 1584 89
all 1585
imp 1586 89
+ 352 112
= 1588 312
= 169 1167
imp 1590 89
all 1591
imp 1592 89
imp 1593 306
all 1594
all 1595
s 1521
* 1597 5
s 1598
= 350 1599
imp 1600 89
all 1601
imp 1602 89
* 1 1599
+ 1604 127
= 17 1605
imp 1606 89
all 1607
imp 1608 89
imp 1609 89
imp 1603 1610
imp 1611 89
imp 1612 89
imp 1596 1613
imp 1614 89
imp 1615 89
imp 266 1616
imp 1617 89
imp 1618 89
all 1619
imp 1620 89
imp 1621 89
all 1622
imp 1623 89
imp 1106 89
imp 417 1625
imp 1626 89
imp 1627 89
imp 1624 1628
imp 1629 89
imp 1630 89
imp 1513 1631
imp 1632 89
imp 1633 89
imp 1589 1634
imp 1635 89
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
all 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
all 1646
imp 1647 89
imp 1587 1648
imp 1649 89
imp 1583 1650
imp 1651 89
s 310
+ 1653 1
= 1654 349
imp 1655 89
all 1656
imp 1657 89
imp 1658 216
= 1588 313
= 169 1130
imp 1661 89
all 1662
imp 1663 89
imp 1664 306
all 1665
all 1666
s 1486
* 1668 5
s 1669
= 311 1670
imp 1671 89
all 1672
imp 1673 89
* 1 1670
+ 1675 248
= 17 1676
imp 1677 89
all 1678
imp 1679 89
imp 1680 89
imp 1674 1681
imp 1682 89
imp 1683 89
imp 1667 1684
imp 1685 89
imp 1686 89
imp 266 1687
imp 1688 89
imp 1689 89
all 1690
imp 1691 89
imp 1692 89
all 1693
imp 1694 89
+ 248 127
* 59 1696
= 1697 17
imp 1698 89
imp 417 1699
imp 1700 89
imp 1701 89
imp 1624 1702
imp 1703 89
imp 1704 89
imp 1695 1705
imp 1706 89
imp 1707 89
imp 1660 1708
imp 1709 89
imp 1710 89
all 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
all 1717
imp 1718 89
imp 1719 89
all 1720
imp 1721 89
imp 795 1722
imp 1723 89
imp 1659 1724
imp 1725 89
imp 1652 1726
imp 1578 1727
imp 1466 1728
all 1729
all 1730
all 1731
all 1732
all 1733
imp 997 483
all 1735
all 1736
= 388 17
imp 1738 89
all 1739
imp 1740 89
imp 1741 191
imp 1104 1628
imp 1743 89
imp 1744 89
imp 1080 1745
imp 1746 89
imp 1747 89
imp 1044 1748
imp 1749 89
imp 1750 89
all 1751
imp 1752 89
imp 1753 89
all 1754
imp 1755 89
imp 1756 89
all 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
imp 234 1762
imp 1763 89
imp 1742 1764
imp 1765 89
imp 1766 191
imp 1741 1767
all 1768
all 1769
all 1770
= 350 112
imp 1772 89
all 1773
imp 1774 89
imp 1775 1471
= 113 127
imp 1777 89
all 1778
imp 1779 89
+ 389 112
= 1781 351
= 311 1523
imp 1783 89
all 1784
imp 1785 89
+ 1528 248
= 17 1787
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
imp 1786 1792
imp 1793 89
imp 1794 89
imp 1520 1795
imp 1796 89
imp 1797 89
imp 266 1798
imp 1799 89
imp 1800 89
all 1801
imp 1802 89
imp 1803 89
all 1804
imp 1805 89
= 350 1055
imp 1807 89
all 1808
imp 1809 89
+ 1060 127
= 17 1811
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
imp 1810 1816
imp 1817 89
imp 1818 89
imp 1052 1819
imp 1820 89
imp 1821 89
imp 266 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
imp 1830 1554
imp 1831 89
imp 1832 89
imp 1806 1833
imp 1834 89
imp 1835 89
imp 1782 1836
imp 1837 89
imp 1838 89
all 1839
imp 1840 89
imp 1841 89
all 1842
imp 1843 89
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
all 1848
imp 1849 89
imp 1780 1850
imp 1851 89
imp 1776 1852
imp 1853 89
imp 1775 191
imp 1830 1628
imp 1856 89
imp 1857 89
imp 1806 1858
imp 1859 89
imp 1860 89
imp 1782 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
imp 1780 1875
imp 1876 89
imp 1855 1877
imp 1878 89
imp 1879 104
imp 1854 1880
all 1881
all 1882
all 1883
all 1884
imp 180 1241
= 247 127
imp 379 1298
imp 1888 89
imp 1889 89
imp 1268 1890
imp 1891 89
imp 1892 89
imp 1887 1893
imp 1894 89
imp 1895 89
all 1896
imp 1897 89
imp 1898 89
all 1899
imp 1900 89
imp 1901 89
all 1902
imp 1903 89
imp 1904 89
all 1905
imp 1906 89
imp 92 1907
imp 1908 89
imp 1886 1909
imp 1910 89
all 1911
= 350 387
imp 1913 89
all 1914
imp 1915 89
imp 1916 191
= 388 127
imp 1918 89
all 1919
imp 1920 89
+ 390 112
= 1922 351
= 169 1486
imp 1924 89
all 1925
imp 1926 89
imp 1927 306
all 1928
all 1929
s 1053
* 1931 5
s 1932
= 350 1933
imp 1934 89
all 1935
imp 1936 89
* 1 1933
+ 1938 127
= 17 1939
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
imp 1937 1944
imp 1945 89
imp 1946 89
imp 1930 1947
imp 1948 89
imp 1949 89
imp 266 1950
imp 1951 89
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
imp 1958 1628
imp 1959 89
imp 1960 89
imp 1806 1961
imp 1962 89
imp 1963 89
imp 1923 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
all 1973
imp 1974 89
imp 1975 89
all 1976
imp 1977 89
imp 1921 1978
imp 1979 89
imp 1917 1980
imp 1981 89
+ 1008 1
= 1983 387
imp 1984 89
all 1985
imp 1986 89
imp 1987 216
= 388 349
imp 1989 89
all 1990
imp 1991 89
= 1922 352
= 311 1599
imp 1994 89
all 1995
imp 1996 89
+ 1604 248
= 17 1998
imp 1999 89
all 2000
imp 2001 89
imp 2002 89
imp 1997 2003
imp 2004 89
imp 2005 89
imp 1596 2006
imp 2007 89
imp 2008 89
imp 266 2009
imp 2010 89
imp 2011 89
all 2012
imp 2013 89
imp 2014 89
all 2015
imp 2016 89
imp 1958 1702
imp 2018 89
imp 2019 89
imp 2017 2020
imp 2021 89
imp 2022 89
imp 1993 2023
imp 2024 89
imp 2025 89
all 2026
imp 2027 89
imp 2028 89
all 2029
imp 2030 89
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
all 2035
imp 2036 89
imp 1992 2037
imp 2038 89
imp 1988 2039
imp 2040 89
imp 1982 2041
imp 1854 2042
all 2043
all 2044
all 2045
all 2046
imp 1766 89
all 2048
imp 2049 89
all 2050
all 2051
+ 112 17
= 470 2053
imp 2054 89
all 2055
imp 2056 89
= 470 18
imp 2057 2058
+ 2053 1
= 2060 51
imp 2061 89
all 2062
imp 2063 89
imp 2064 191
imp 2065 89
imp 2059 2066
imp 2067 89
imp 2068 89
all 2069
= 25 247
imp 2071 89
all 2072
imp 2073 89
= 8 2053
imp 2074 2075
+ 247 1
= 2077 17
imp 2078 89
all 2079
imp 2080 89
imp 2081 191
imp 2082 89
imp 2076 2083
imp 2084 89
imp 2085 89
all 2086
imp 2087 89
hyp
spec 243 8 2089
spec 2088 51 2090
= 470 1696
imp 2092 89
all 2093
imp 2094 89
= 470 247
imp 2095 2096
+ 1696 1
= 2098 51
imp 2099 89
all 2100
imp 2101 89
imp 2102 191
imp 2103 89
imp 2097 2104
imp 2105 89
= 7 127
imp 2107 89
all 2108
imp 2109 89
imp 2110 1471
= 1477 127
imp 1268 1557
imp 2113 89
imp 2114 89
imp 2112 2115
imp 2116 89
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
all 2121
imp 2122 89
imp 2123 89
all 2124
imp 2125 89
imp 2126 89
all 2127
imp 2128 89
imp 863 2129
imp 2130 89
imp 2111 2131
imp 2132 89
imp 2133 89
imp 2106 2134
imp 2135 89
imp 2136 89
all 2137
imp 2138 89
imp 2139 89
all 2140
imp 2141 89
imp 965 191
= 1781 248
imp 340 1858
imp 2145 89
imp 2146 89
imp 2144 2147
imp 2148 89
imp 2149 89
all 2150
imp 2151 89
imp 2152 89
all 2153
imp 2154 89
imp 2155 89
all 2156
imp 2157 89
imp 2158 89
all 2159
imp 2160 89
imp 117 2161
imp 2162 89
imp 2143 2163
imp 2164 89
imp 2165 89
all 2166
spec 2051 1 2089
spec 2050 5 2168
+ 389 248
= 470 2170
imp 2171 89
all 2172
imp 2173 89
imp 2174 2092
+ 2170 1
= 2176 51
imp 2177 89
all 2178
imp 2179 89
imp 2180 191
imp 2181 89
imp 2175 2182
imp 2183 89
= 7 248
imp 2185 89
all 2186
imp 2187 89
imp 2188 1471
+ 248 1
= 2190 5
imp 2191 89
all 2192
imp 2193 89
+ 312 112
= 2195 127
= 350 1488
imp 2197 89
all 2198
imp 2199 89
+ 1493 127
= 17 2201
imp 2202 89
all 2203
imp 2204 89
imp 2205 89
imp 2200 2206
imp 2207 89
imp 2208 89
imp 1485 2209
imp 2210 89
imp 2211 89
imp 266 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
imp 2217 89
all 2218
imp 2219 89
imp 2220 1554
imp 2221 89
imp 2222 89
imp 1268 2223
imp 2224 89
imp 2225 89
imp 2196 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
imp 2237 89
all 2238
imp 2239 89
imp 2194 2240
imp 2241 89
imp 2189 2242
imp 2243 89
imp 2244 89
imp 2184 2245
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
imp 2250 89
all 2251
imp 2252 89
spec 2251 1 2089
imp 2096 89
all 2255
imp 2256 89
+ 51 5
= 2258 2053
imp 2257 2259
= 2077 51
imp 2261 89
all 2262
imp 2263 89
imp 2264 1471
imp 2265 89
imp 2260 2266
imp 2267 89
imp 2268 2166
imp 2269 89
spec 2137 5 2089
mp 2268 2089 2089
mp 2165 2272 2089
intro 2273
mp 2270 2271 2274
intro 2275
mp 2139 2254 2276
intro 2277
mp 2253 2089 2278
intro 2279
gen 2280
mp 2167 2169 2281
intro 2282
dne 2283
mp 2142 2089 2284
intro 2285
gen 2286
mp 2070 2091 2287
intro 2288
dne 2289
gen 2290
gen 2291
intro 2292
s 387
+ 2294 1
= 2295 17
imp 2296 89
all 2297
imp 2298 89
imp 2299 191
= 25 387
imp 2301 89
all 2302
imp 2303 89
= 1043 390
= 311 1933
imp 2306 89
all 2307
imp 2308 89
+ 1938 248
= 17 2310
imp 2311 89
all 2312
imp 2313 89
imp 2314 89
imp 2309 2315
imp 2316 89
imp 2317 89
imp 1930 2318
imp 2319 89
imp 2320 89
imp 266 2321
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
imp 2329 1745
imp 2330 89
imp 2331 89
imp 2305 2332
imp 2333 89
imp 2334 89
all 2335
imp 2336 89
imp 2337 89
all 2338
imp 2339 89
imp 2340 89
all 2341
imp 2342 89
imp 2343 89
all 2344
imp 2345 89
imp 2304 2346
imp 2347 89
imp 2300 2348
imp 2349 89
imp 2350 89
all 2351
imp 2352 89
all 2353
imp 2051 2354
all 2355
imp 479 191
= 25 0
imp 2358 89
all 2359
imp 2360 89
= 1043 0
= 311 253
imp 2363 89
all 2364
imp 2365 89
+ 258 248
= 17 2367
imp 2368 89
all 2369
imp 2370 89
imp 2371 89
imp 2366 2372
imp 2373 89
imp 2374 89
imp 457 2375
imp 2376 89
imp 2377 89
imp 266 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
imp 2386 1745
imp 2387 89
imp 2388 89
imp 2362 2389
imp 2390 89
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
all 2395
imp 2396 89
imp 2397 89
all 2398
imp 2399 89
imp 2400 89
all 2401
imp 2402 89
imp 2361 2403
imp 2404 89
imp 2357 2405
imp 2406 89
imp 2407 89
all 2408
imp 2409 89
all 2410
ind 2051
imp 483 245
imp 216 89
all 2414
imp 2415 89
= 247 0
imp 2386 426
imp 2418 89
imp 2419 89
imp 2417 2420
imp 2421 89
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
all 2429
imp 2430 89
imp 2431 89
all 2432
imp 2433 89
imp 2416 2434
imp 2435 89
imp 2413 2436
imp 2437 89
spec 2408 0 2089
imp 483 2438
spec 449 0 2089
spec 2440 1 2441
= 0 1
imp 2443 89
imp 2444 483
imp 97 2445
spec 210 0 2089
spec 2446 1 2447
spec 97 1 2089
mp 97 2448 2449
refl 0
law 2451
subst 191 0 1 2089 2452
mp 191 2089 2453
intro 2454
mp 2444 2450 2455
mp 483 2442 2456
mp 2438 2439 2457
intro 2458
mp 2410 2089 2459
intro 2460
imp 483 1241
imp 2386 1890
imp 2463 89
imp 2464 89
imp 2417 2465
imp 2466 89
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
imp 2473 89
all 2474
imp 2475 89
imp 2476 89
all 2477
imp 2478 89
imp 2416 2479
imp 2480 89
imp 2462 2481
imp 2482 89
spec 2408 51 2089
= 1 5
refl 1
law 2486
subst 2485 1 0 2089 2487
spec 1322 0 2089
subst 2483 0 1 2488 2489
mp 2483 2484 2490
intro 2491
mp 2410 2089 2492
intro 2493
mp 192 2461 2494
intro 2495
dne 2496
gen 2497
mp 2411 2412 2498
spec 198 1 2089
mp 192 2500 2089
= 1983 112
imp 2502 89
all 2503
imp 2504 89
imp 2505 191
= 113 349
imp 2507 89
all 2508
imp 2509 89
= 1781 352
imp 2017 1858
imp 2512 89
imp 2513 89
imp 2511 2514
imp 2515 89
imp 2516 89
all 2517
imp 2518 89
imp 2519 89
all 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
imp 2510 2528
imp 2529 89
imp 2506 2530
imp 2531 89
imp 2532 89
all 2533
imp 2534 89
= 350 17
imp 2536 89
all 2537
imp 2538 89
imp 2539 191
= 25 127
imp 2541 89
all 2542
imp 2543 89
= 1043 351
imp 1806 1745
imp 2546 89
imp 2547 89
imp 2545 2548
imp 2549 89
imp 2550 89
all 2551
imp 2552 89
imp 2553 89
all 2554
imp 2555 89
imp 2556 89
all 2557
imp 2558 89
imp 2559 89
all 2560
imp 2561 89
imp 2544 2562
imp 2563 89
imp 2540 2564
imp 2565 89
imp 2566 89
all 2567
= 311 17
imp 2569 89
all 2570
imp 2571 89
imp 2572 191
= 25 248
imp 2574 89
all 2575
imp 2576 89
= 1043 312
imp 1513 1745
imp 2579 89
imp 2580 89
imp 2578 2581
imp 2582 89
imp 2583 89
all 2584
imp 2585 89
imp 2586 89
all 2587
imp 2588 89
imp 2589 89
all 2590
imp 2591 89
imp 2592 89
all 2593
imp 2594 89
imp 2577 2595
imp 2596 89
imp 2573 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
spec 2602 1 2089
= 1654 127
imp 2604 89
all 2605
imp 2606 89
imp 2607 191
= 128 310
imp 2609 89
all 2610
imp 2611 89
= 1477 313
imp 1548 1628
imp 2614 89
imp 2615 89
imp 1695 2616
imp 2617 89
imp 2618 89
imp 2613 2619
imp 2620 89
imp 2621 89
all 2622
imp 2623 89
imp 2624 89
all 2625
imp 2626 89
imp 2627 89
all 2628
imp 2629 89
imp 2630 89
all 2631
imp 2632 89
imp 2612 2633
imp 2634 89
imp 2608 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
= 311 387
imp 2641 89
all 2642
imp 2643 89
imp 2644 191
= 388 248
imp 2646 89
all 2647
imp 2648 89
= 1922 312
imp 1513 1961
imp 2651 89
imp 2652 89
imp 2650 2653
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
all 2662
imp 2663 89
imp 2664 89
all 2665
imp 2666 89
imp 2649 2667
imp 2668 89
imp 2645 2669
imp 2670 89
imp 2671 89
all 2672
+ 390 1
= 2674 17
imp 2675 89
all 2676
imp 2677 89
imp 2678 191
= 25 389
imp 2680 89
all 2681
imp 2682 89
= 1043 341
= 311 1169
imp 2685 89
all 2686
imp 2687 89
+ 1174 248
= 17 2689
imp 2690 89
all 2691
imp 2692 89
imp 2693 89
imp 2688 2694
imp 2695 89
imp 2696 89
imp 1165 2697
imp 2698 89
imp 2699 89
imp 266 2700
imp 2701 89
imp 2702 89
all 2703
imp 2704 89
imp 2705 89
all 2706
imp 2707 89
imp 2708 1745
imp 2709 89
imp 2710 89
imp 2684 2711
imp 2712 89
imp 2713 89
all 2714
imp 2715 89
imp 2716 89
all 2717
imp 2718 89
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
imp 2683 2725
imp 2726 89
imp 2679 2727
imp 2728 89
imp 2729 89
all 2730
imp 2731 89
spec 2732 6 2089
s 390
+ 2734 1
= 2735 248
imp 2736 89
all 2737
imp 2738 89
imp 2739 191
= 2190 390
imp 2741 89
all 2742
imp 2743 89
= 2195 1053
s 1158
= 169 2746
imp 2747 89
all 2748
imp 2749 89
imp 2750 306
all 2751
all 2752
s 1167
* 2754 5
s 2755
= 311 2756
imp 2757 89
all 2758
imp 2759 89
* 1 2756
+ 2761 248
= 17 2762
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
imp 2760 2767
imp 2768 89
imp 2769 89
imp 2753 2770
imp 2771 89
imp 2772 89
imp 266 2773
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
all 2779
imp 2780 89
imp 2220 1628
imp 2782 89
imp 2783 89
imp 2781 2784
imp 2785 89
imp 2786 89
imp 2745 2787
imp 2788 89
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
all 2793
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
imp 2798 89
all 2799
imp 2800 89
imp 2744 2801
imp 2802 89
imp 2740 2803
imp 2804 89
imp 2805 89
all 2806
imp 2807 89
imp 2607 216
imp 1548 1702
imp 2810 89
imp 2811 89
imp 1695 2812
imp 2813 89
imp 2814 89
imp 2613 2815
imp 2816 89
imp 2817 89
all 2818
imp 2819 89
imp 2820 89
all 2821
imp 2822 89
imp 2823 89
all 2824
imp 2825 89
imp 2826 89
all 2827
imp 2828 89
imp 2612 2829
imp 2830 89
imp 2809 2831
imp 2832 89
spec 2806 8 2089
= 2735 5
imp 2835 89
all 2836
imp 2837 89
= 18 0
imp 2838 2839
= 8 390
imp 2841 89
all 2842
imp 2843 89
= 247 1053
* 59 2170
= 2846 17
imp 2847 89
imp 417 2848
imp 2849 89
imp 2850 89
imp 379 2851
imp 2852 89
imp 2853 89
imp 2781 2854
imp 2855 89
imp 2856 89
imp 2845 2857
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
imp 2862 89
all 2863
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
imp 2868 89
all 2869
imp 2870 89
imp 2844 2871
imp 2872 89
imp 2840 2873
imp 2874 89
= 1 127
refl 112
law 2877
subst 2876 112 168 2089 2878
= 311 112
imp 2880 89
all 2881
imp 2882 89
imp 2883 1471
= 113 248
imp 2885 89
all 2886
imp 2887 89
= 1781 312
imp 1513 1833
imp 2890 89
imp 2891 89
imp 2889 2892
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
imp 2897 89
all 2898
imp 2899 89
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
imp 2888 2906
imp 2907 89
imp 2884 2908
imp 2909 89
= 2674 127
imp 2911 89
all 2912
imp 2913 89
= 17 0
imp 2914 2915
= 128 389
imp 2917 89
all 2918
imp 2919 89
= 1477 341
* 59 389
= 2922 17
imp 2923 89
imp 417 2924
imp 2925 89
imp 2926 89
imp 1548 2927
imp 2928 89
imp 2929 89
imp 2708 2930
imp 2931 89
imp 2932 89
imp 2921 2933
imp 2934 89
imp 2935 89
all 2936
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
all 2942
imp 2943 89
imp 2944 89
all 2945
imp 2946 89
imp 2920 2947
imp 2948 89
imp 2916 2949
imp 2950 89
= 2674 349
imp 2952 89
all 2953
imp 2954 89
imp 2955 191
= 350 389
imp 2957 89
all 2958
imp 2959 89
= 1588 341
imp 2708 1631
imp 2962 89
imp 2963 89
imp 2961 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
all 2970
imp 2971 89
imp 2972 89
all 2973
imp 2974 89
imp 2975 89
all 2976
imp 2977 89
imp 2960 2978
imp 2979 89
imp 2956 2980
imp 2981 89
= 2735 349
imp 2983 89
all 2984
imp 2985 89
imp 2986 2358
= 350 390
imp 2988 89
all 2989
imp 2990 89
= 1588 1053
+ 389 127
* 59 2993
= 2994 17
imp 2995 89
imp 417 2996
imp 2997 89
imp 2998 89
imp 1624 2999
imp 3000 89
imp 3001 89
imp 2781 3002
imp 3003 89
imp 3004 89
imp 2992 3005
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
imp 3013 89
all 3014
imp 3015 89
imp 3016 89
all 3017
imp 3018 89
imp 2991 3019
imp 3020 89
imp 2987 3021
imp 3022 89
imp 2982 3023
imp 2951 3024
= 1107 248
imp 3026 89
all 3027
imp 3028 89
imp 3029 1471
= 2190 351
imp 3031 89
all 3032
imp 3033 89
= 2195 267
imp 1157 2223
imp 3036 89
imp 3037 89
imp 3035 3038
imp 3039 89
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
all 3047
imp 3048 89
imp 3049 89
all 3050
imp 3051 89
imp 3034 3052
imp 3053 89
imp 3030 3054
imp 3055 89
= 1107 310
imp 3057 89
all 3058
imp 3059 89
imp 3060 191
= 311 351
imp 3062 89
all 3063
imp 3064 89
+ 313 112
= 3066 267
= 350 1670
imp 3068 89
all 3069
imp 3070 89
+ 1675 127
= 17 3072
imp 3073 89
all 3074
imp 3075 89
imp 3076 89
imp 3071 3077
imp 3078 89
imp 3079 89
imp 1667 3080
imp 3081 89
imp 3082 89
imp 266 3083
imp 3084 89
imp 3085 89
all 3086
imp 3087 89
imp 3088 89
all 3089
imp 3090 89
imp 3091 1628
imp 3092 89
imp 3093 89
imp 1157 3094
imp 3095 89
imp 3096 89
imp 3067 3097
imp 3098 89
imp 3099 89
all 3100
imp 3101 89
imp 3102 89
all 3103
imp 3104 89
imp 3105 89
all 3106
imp 3107 89
imp 3108 89
all 3109
imp 3110 89
imp 3065 3111
imp 3112 89
imp 3061 3113
imp 3114 89
s 352
+ 3116 1
= 3117 310
imp 3118 89
all 3119
imp 3120 89
imp 3121 216
= 311 352
imp 3123 89
all 3124
imp 3125 89
= 3066 1521
s 1121
= 169 3128
imp 3129 89
all 3130
imp 3131 89
imp 3132 306
all 3133
all 3134
s 1130
* 3136 5
s 3137
= 311 3138
imp 3139 89
all 3140
imp 3141 89
* 1 3138
+ 3143 248
= 17 3144
imp 3145 89
all 3146
imp 3147 89
imp 3148 89
imp 3142 3149
imp 3150 89
imp 3151 89
imp 3135 3152
imp 3153 89
imp 3154 89
imp 266 3155
imp 3156 89
imp 3157 89
all 3158
imp 3159 89
imp 3160 89
all 3161
imp 3162 89
imp 3091 1702
imp 3164 89
imp 3165 89
imp 3163 3166
imp 3167 89
imp 3168 89
imp 3127 3169
imp 3170 89
imp 3171 89
all 3172
imp 3173 89
imp 3174 89
all 3175
imp 3176 89
imp 3177 89
all 3178
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
imp 3126 3183
imp 3184 89
imp 3122 3185
imp 3186 89
imp 3115 3187
imp 3056 3188
all 3189
+ 313 1
= 3191 112
imp 3192 89
all 3193
imp 3194 89
imp 3195 1471
= 113 312
imp 3197 89
all 3198
imp 3199 89
= 1781 1045
v n16
= 169 3202
imp 3203 89
all 3204
imp 3205 89
imp 3206 306
all 3207
all 3208
* 2746 5
s 3210
= 311 3211
imp 3212 89
all 3213
imp 3214 89
* 1 3211
+ 3216 248
= 17 3217
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
imp 3215 3222
imp 3223 89
imp 3224 89
imp 3209 3225
imp 3226 89
imp 3227 89
imp 266 3228
imp 3229 89
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
all 3234
imp 3235 89
imp 3236 1833
imp 3237 89
imp 3238 89
imp 3201 3239
imp 3240 89
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
all 3245
imp 3246 89
imp 3247 89
all 3248
imp 3249 89
imp 3250 89
all 3251
imp 3252 89
imp 3200 3253
imp 3254 89
imp 3196 3255
imp 3256 89
= 3191 387
imp 3258 89
all 3259
imp 3260 89
imp 3261 191
= 388 312
imp 3263 89
all 3264
imp 3265 89
= 1922 1045
imp 3236 1961
imp 3268 89
imp 3269 89
imp 3267 3270
imp 3271 89
imp 3272 89
all 3273
imp 3274 89
imp 3275 89
all 3276
imp 3277 89
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
all 3282
imp 3283 89
imp 3266 3284
imp 3285 89
imp 3262 3286
imp 3287 89
s 313
+ 3289 1
= 3290 387
imp 3291 89
all 3292
imp 3293 89
imp 3294 216
= 388 313
imp 3296 89
all 3297
imp 3298 89
= 1922 1486
s 3202
= 169 3301
imp 3302 89
all 3303
imp 3304 89
imp 3305 306
all 3306
all 3307
s 2746
* 3309 5
s 3310
= 311 3311
imp 3312 89
all 3313
imp 3314 89
* 1 3311
+ 3316 248
= 17 3317
imp 3318 89
all 3319
imp 3320 89
imp 3321 89
imp 3315 3322
imp 3323 89
imp 3324 89
imp 3308 3325
imp 3326 89
imp 3327 89
imp 266 3328
imp 3329 89
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
imp 3336 2020
imp 3337 89
imp 3338 89
imp 3300 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
all 3345
imp 3346 89
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
all 3351
imp 3352 89
imp 3299 3353
imp 3354 89
imp 3295 3355
imp 3356 89
imp 3288 3357
imp 3257 3358
all 3359
all 3360
spec 2046 127 2089
spec 3361 17 3362
spec 3190 5 3363
spec 3025 1 3364
mp 2910 3365 2089
mp 2671 3366 2089
subst 2875 168 112 2879 3367
mp 2833 2834 3368
intro 3369
mp 2808 2089 3370
intro 3371
gen 3372
mp 2673 2733 3373
intro 3374
dne 3375
mp 2640 2089 3376
intro 3377
gen 3378
mp 2568 2603 3379
intro 3380
dne 3381
mp 2535 2089 3382
intro 3383
gen 3384
mp 196 2501 3385
intro 3386
dne 3387
mp 2353 2089 3388
intro 3389
+ 290 1
= 3391 5
imp 3392 89
all 3393
imp 3394 89
imp 3395 1241
= 8 168
imp 3397 89
all 3398
imp 3399 89
= 247 310
= 169 1521
imp 3402 89
all 3403
imp 3404 89
imp 3405 306
all 3406
all 3407
* 3289 5
s 3409
= 311 3410
imp 3411 89
all 3412
imp 3413 89
* 1 3410
+ 3415 248
= 17 3416
imp 3417 89
all 3418
imp 3419 89
imp 3420 89
imp 3414 3421
imp 3422 89
imp 3423 89
imp 3408 3424
imp 3425 89
imp 3426 89
imp 266 3427
imp 3428 89
imp 3429 89
all 3430
imp 3431 89
imp 3432 89
all 3433
imp 3434 89
imp 3435 1890
imp 3436 89
imp 3437 89
imp 3401 3438
imp 3439 89
imp 3440 89
all 3441
imp 3442 89
imp 3443 89
all 3444
imp 3445 89
imp 3446 89
all 3447
imp 3448 89
imp 3449 89
all 3450
imp 3451 89
imp 3400 3452
imp 3453 89
imp 3396 3454
imp 3455 89
spec 2351 51 2089
= 2295 5
imp 3458 89
all 3459
imp 3460 89
imp 3461 1241
= 8 387
imp 3463 89
all 3464
imp 3465 89
= 247 390
imp 2329 1890
imp 3468 89
imp 3469 89
imp 3467 3470
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
all 3476
imp 3477 89
imp 3478 89
all 3479
imp 3480 89
imp 3481 89
all 3482
imp 3483 89
imp 3466 3484
imp 3485 89
imp 3462 3486
imp 3487 89
spec 1322 6 2089
subst 3488 0 1 2488 3489
mp 3456 3457 3490
intro 3491
mp 2353 2089 3492
intro 3493
mp 192 3390 3494
intro 3495
dne 3496
gen 3497
intro 3498
gen 3499
mp 2356 2499 3500
mp 2052 2293 3501
intro 3502
imp 1775 89
= 112 17
imp 3505 89
= 17 112
imp 3507 89
= 112 1
imp 3509 89
= 350 5
imp 3511 89
all 3512
imp 3513 89
imp 3510 3514
imp 863 3515
spec 210 17 2089
spec 3516 112 3517
= 311 5
imp 3519 89
all 3520
imp 3521 89
imp 3522 89
= 8 248
imp 3524 89
all 3525
imp 3526 89
imp 3523 3527
spec 1326 112 2089
spec 3528 17 3529
mp 3504 3530 2089
mp 1780 3518 3531
= 1 112
refl 17
law 3534
subst 3533 17 112 2089 3535
mp 3505 2089 3536
intro 3537
mp 3508 3532 3538
imp 1658 2839
imp 1624 2851
imp 3541 89
imp 3542 89
imp 1695 3543
imp 3544 89
imp 3545 89
imp 1660 3546
imp 3547 89
imp 3548 89
all 3549
imp 3550 89
imp 3551 89
all 3552
imp 3553 89
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
all 3558
imp 3559 89
imp 795 3560
imp 3561 89
imp 3540 3562
imp 3563 89
imp 1582 1471
imp 1624 1554
imp 3566 89
imp 3567 89
imp 1513 3568
imp 3569 89
imp 3570 89
imp 1589 3571
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
imp 3576 89
all 3577
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
imp 3582 89
all 3583
imp 3584 89
imp 1587 3585
imp 3586 89
imp 3565 3587
imp 3588 89
imp 1470 2915
imp 1513 2930
imp 3591 89
imp 3592 89
imp 1478 3593
imp 3594 89
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
all 3599
imp 3600 89
imp 3601 89
all 3602
imp 3603 89
imp 3604 89
all 3605
imp 3606 89
imp 1476 3607
imp 3608 89
imp 3590 3609
imp 3610 89
+ 349 5
= 3612 248
= 2674 248
imp 3614 89
all 3615
imp 3616 89
= 112 0
imp 3617 3618
= 2190 389
imp 3620 89
all 3621
imp 3622 89
= 2195 341
* 59 351
= 3625 17
imp 3626 89
imp 417 3627
imp 3628 89
imp 3629 89
imp 2220 3630
imp 3631 89
imp 3632 89
imp 2708 3633
imp 3634 89
imp 3635 89
imp 3624 3636
imp 3637 89
imp 3638 89
all 3639
imp 3640 89
imp 3641 89
all 3642
imp 3643 89
imp 3644 89
all 3645
imp 3646 89
imp 3647 89
all 3648
imp 3649 89
imp 3623 3650
imp 3651 89
imp 3619 3652
imp 3653 89
= 2674 310
imp 3655 89
all 3656
imp 3657 89
imp 3658 191
= 311 389
imp 3660 89
all 3661
imp 3662 89
= 3066 341
imp 2708 3094
imp 3665 89
imp 3666 89
imp 3664 3667
imp 3668 89
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
imp 3678 89
all 3679
imp 3680 89
imp 3663 3681
imp 3682 89
imp 3659 3683
imp 3684 89
= 2735 310
imp 3686 89
all 3687
imp 3688 89
= 113 0
imp 3689 3690
= 311 390
imp 3692 89
all 3693
imp 3694 89
= 3066 1053
+ 351 127
* 59 3697
= 3698 17
imp 3699 89
imp 417 3700
imp 3701 89
imp 3702 89
imp 3091 3703
imp 3704 89
imp 3705 89
imp 2781 3706
imp 3707 89
imp 3708 89
imp 3696 3709
imp 3710 89
imp 3711 89
all 3712
imp 3713 89
imp 3714 89
all 3715
imp 3716 89
imp 3717 89
all 3718
imp 3719 89
imp 3720 89
all 3721
imp 3722 89
imp 3695 3723
imp 3724 89
imp 3691 3725
imp 3726 89
imp 3685 3727
imp 3654 3728
imp 3613 3729
+ 310 17
= 3731 389
imp 1111 1471
imp 1194 1554
imp 3734 89
imp 3735 89
imp 1157 3736
imp 3737 89
imp 3738 89
imp 1120 3739
imp 3740 89
imp 3741 89
all 3742
imp 3743 89
imp 3744 89
all 3745
imp 3746 89
imp 3747 89
all 3748
imp 3749 89
imp 3750 89
all 3751
imp 3752 89
imp 1118 3753
imp 3754 89
imp 3733 3755
imp 3756 89
= 1107 390
imp 3758 89
all 3759
imp 3760 89
imp 3761 191
= 2674 351
imp 3763 89
all 3764
imp 3765 89
+ 1053 112
= 3767 267
= 350 2756
imp 3769 89
all 3770
imp 3771 89
+ 2761 127
= 17 3773
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
imp 3772 3778
imp 3779 89
imp 3780 89
imp 2753 3781
imp 3782 89
imp 3783 89
imp 266 3784
imp 3785 89
imp 3786 89
all 3787
imp 3788 89
imp 3789 89
all 3790
imp 3791 89
imp 3792 1628
imp 3793 89
imp 3794 89
imp 1157 3795
imp 3796 89
imp 3797 89
imp 3768 3798
imp 3799 89
imp 3800 89
all 3801
imp 3802 89
imp 3803 89
all 3804
imp 3805 89
imp 3806 89
all 3807
imp 3808 89
imp 3809 89
all 3810
imp 3811 89
imp 3766 3812
imp 3813 89
imp 3762 3814
imp 3815 89
= 3117 390
imp 3817 89
all 3818
imp 3819 89
imp 3820 216
= 2674 352
imp 3822 89
all 3823
imp 3824 89
= 3767 1521
imp 3792 1702
imp 3827 89
imp 3828 89
imp 3163 3829
imp 3830 89
imp 3831 89
imp 3826 3832
imp 3833 89
imp 3834 89
all 3835
imp 3836 89
imp 3837 89
all 3838
imp 3839 89
imp 3840 89
all 3841
imp 3842 89
imp 3843 89
all 3844
imp 3845 89
imp 3825 3846
imp 3847 89
imp 3821 3848
imp 3849 89
imp 3816 3850
imp 3757 3851
imp 3732 3852
all 3853
+ 390 17
= 3855 351
= 3191 351
imp 3857 89
all 3858
imp 3859 89
imp 3860 1471
+ 351 1
= 3862 312
imp 3863 89
all 3864
imp 3865 89
+ 267 112
= 3867 1045
= 350 1132
imp 3869 89
all 3870
imp 3871 89
+ 1137 127
= 17 3873
imp 3874 89
all 3875
imp 3876 89
imp 3877 89
imp 3872 3878
imp 3879 89
imp 3880 89
imp 1128 3881
imp 3882 89
imp 3883 89
imp 266 3884
imp 3885 89
imp 3886 89
all 3887
imp 3888 89
imp 3889 89
all 3890
imp 3891 89
imp 3892 1554
imp 3893 89
imp 3894 89
imp 3236 3895
imp 3896 89
imp 3897 89
imp 3868 3898
imp 3899 89
imp 3900 89
all 3901
imp 3902 89
imp 3903 89
all 3904
imp 3905 89
imp 3906 89
all 3907
imp 3908 89
imp 3909 89
all 3910
imp 3911 89
imp 3866 3912
imp 3913 89
imp 3861 3914
imp 3915 89
= 3191 352
imp 3917 89
all 3918
imp 3919 89
imp 3920 191
= 1107 312
imp 3922 89
all 3923
imp 3924 89
+ 1521 112
= 3926 1045
= 350 3138
imp 3928 89
all 3929
imp 3930 89
+ 3143 127
= 17 3932
imp 3933 89
all 3934
imp 3935 89
imp 3936 89
imp 3931 3937
imp 3938 89
imp 3939 89
imp 3135 3940
imp 3941 89
imp 3942 89
imp 266 3943
imp 3944 89
imp 3945 89
all 3946
imp 3947 89
imp 3948 89
all 3949
imp 3950 89
imp 3951 1628
imp 3952 89
imp 3953 89
imp 3236 3954
imp 3955 89
imp 3956 89
imp 3927 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
imp 3962 89
all 3963
imp 3964 89
imp 3965 89
all 3966
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
imp 3925 3971
imp 3972 89
imp 3921 3973
imp 3974 89
= 3290 352
imp 3976 89
all 3977
imp 3978 89
imp 3979 216
= 1107 313
imp 3981 89
all 3982
imp 3983 89
= 3926 1486
imp 3951 1702
imp 3986 89
imp 3987 89
imp 3336 3988
imp 3989 89
imp 3990 89
imp 3985 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
imp 3996 89
all 3997
imp 3998 89
imp 3999 89
all 4000
imp 4001 89
imp 4002 89
all 4003
imp 4004 89
imp 3984 4005
imp 4006 89
imp 3980 4007
imp 4008 89
imp 3975 4009
imp 3916 4010
imp 3856 4011
all 4012
all 4013
= 1465 312
+ 1053 1
= 4016 127
imp 4017 89
all 4018
imp 4019 89
imp 4020 1471
= 128 341
imp 4022 89
all 4023
imp 4024 89
= 1477 1166
v n17
= 169 4027
imp 4028 89
all 4029
imp 4030 89
imp 4031 306
all 4032
all 4033
* 3128 5
s 4035
= 311 4036
imp 4037 89
all 4038
imp 4039 89
* 1 4036
+ 4041 248
= 17 4042
imp 4043 89
all 4044
imp 4045 89
imp 4046 89
imp 4040 4047
imp 4048 89
imp 4049 89
imp 4034 4050
imp 4051 89
imp 4052 89
imp 266 4053
imp 4054 89
imp 4055 89
all 4056
imp 4057 89
imp 4058 89
all 4059
imp 4060 89
imp 4061 1557
imp 4062 89
imp 4063 89
imp 4026 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
imp 4069 89
all 4070
imp 4071 89
imp 4072 89
all 4073
imp 4074 89
imp 4075 89
all 4076
imp 4077 89
imp 4025 4078
imp 4079 89
imp 4021 4080
imp 4081 89
= 4016 349
imp 4083 89
all 4084
imp 4085 89
imp 4086 191
= 350 341
imp 4088 89
all 4089
imp 4090 89
= 1588 1166
imp 4061 1631
imp 4093 89
imp 4094 89
imp 4092 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
imp 4100 89
all 4101
imp 4102 89
imp 4103 89
all 4104
imp 4105 89
imp 4106 89
all 4107
imp 4108 89
imp 4091 4109
imp 4110 89
imp 4087 4111
imp 4112 89
+ 1931 1
= 4114 349
imp 4115 89
all 4116
imp 4117 89
imp 4118 216
= 350 1053
imp 4120 89
all 4121
imp 4122 89
= 1588 1167
s 4027
= 169 4125
imp 4126 89
all 4127
imp 4128 89
imp 4129 306
all 4130
all 4131
s 3128
* 4133 5
s 4134
= 311 4135
imp 4136 89
all 4137
imp 4138 89
* 1 4135
+ 4140 248
= 17 4141
imp 4142 89
all 4143
imp 4144 89
imp 4145 89
imp 4139 4146
imp 4147 89
imp 4148 89
imp 4132 4149
imp 4150 89
imp 4151 89
imp 266 4152
imp 4153 89
imp 4154 89
all 4155
imp 4156 89
imp 4157 89
all 4158
imp 4159 89
imp 4160 1705
imp 4161 89
imp 4162 89
imp 4124 4163
imp 4164 89
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
all 4169
imp 4170 89
imp 4171 89
all 4172
imp 4173 89
imp 4174 89
all 4175
imp 4176 89
imp 4123 4177
imp 4178 89
imp 4119 4179
imp 4180 89
imp 4113 4181
imp 4082 4182
imp 4015 4183
all 4184
all 4185
all 4186
spec 1733 127 2089
spec 4187 112 4188
spec 4014 1 4189
spec 3854 17 4190
spec 3730 5 4191
mp 1918 4192 2089
mp 3611 4193 2089
mp 3589 4194 2089
mp 3564 2089 4195
intro 4196
gen 4197
mp 1920 3539 4198
intro 4199
dne 4200
mp 2041 2089 4201
intro 4202
imp 1658 191
imp 1695 1631
imp 4205 89
imp 4206 89
imp 1660 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
imp 4218 89
all 4219
imp 4220 89
imp 795 4221
imp 4222 89
imp 4204 4223
imp 4224 89
= 1 18
= 13 51
= 1 17
= 388 112
imp 4229 89
all 4230
imp 4231 89
imp 4232 1241
= 113 112
imp 4234 89
all 4235
imp 4236 89
= 1781 389
imp 1830 1298
imp 4239 89
imp 4240 89
imp 1080 4241
imp 4242 89
imp 4243 89
imp 4238 4244
imp 4245 89
imp 4246 89
all 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
imp 4255 89
all 4256
imp 4257 89
imp 4237 4258
imp 4259 89
imp 4233 4260
imp 4261 89
imp 4232 1471
imp 1080 1833
imp 4264 89
imp 4265 89
imp 4238 4266
imp 4267 89
imp 4268 89
all 4269
imp 4270 89
imp 4271 89
all 4272
imp 4273 89
imp 4274 89
all 4275
imp 4276 89
imp 4277 89
all 4278
imp 4279 89
imp 4237 4280
imp 4281 89
imp 4263 4282
imp 4283 89
= 350 127
imp 4285 89
all 4286
imp 4287 89
imp 4288 2915
= 128 127
imp 4290 89
all 4291
imp 4292 89
= 1477 351
imp 1806 2930
imp 4295 89
imp 4296 89
imp 4294 4297
imp 4298 89
imp 4299 89
all 4300
imp 4301 89
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
imp 4308 89
all 4309
imp 4310 89
imp 4293 4311
imp 4312 89
imp 4289 4313
imp 4314 89
imp 4288 191
imp 1806 2616
imp 4317 89
imp 4318 89
imp 4294 4319
imp 4320 89
imp 4321 89
all 4322
imp 4323 89
imp 4324 89
all 4325
imp 4326 89
imp 4327 89
all 4328
imp 4329 89
imp 4330 89
all 4331
imp 4332 89
imp 4293 4333
imp 4334 89
imp 4316 4335
imp 4336 89
= 17 1
imp 4337 4338
imp 4315 4339
= 311 248
imp 4341 89
all 4342
imp 4343 89
imp 4344 1471
= 2190 248
imp 4346 89
all 4347
imp 4348 89
= 2195 312
imp 1513 2223
imp 4351 89
imp 4352 89
imp 4350 4353
imp 4354 89
imp 4355 89
all 4356
imp 4357 89
imp 4358 89
all 4359
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
all 4365
imp 4366 89
imp 4349 4367
imp 4368 89
imp 4345 4369
imp 4370 89
imp 4344 191
imp 1513 2784
imp 4373 89
imp 4374 89
imp 4350 4375
imp 4376 89
imp 4377 89
all 4378
imp 4379 89
imp 4380 89
all 4381
imp 4382 89
imp 4383 89
all 4384
imp 4385 89
imp 4386 89
all 4387
imp 4388 89
imp 4349 4389
imp 4390 89
imp 4372 4391
imp 4392 89
imp 4393 104
imp 4371 4394
all 4395
= 2674 112
imp 4397 89
all 4398
imp 4399 89
imp 4400 1471
= 113 389
imp 4402 89
all 4403
imp 4404 89
= 1781 341
imp 2708 1833
imp 4407 89
imp 4408 89
imp 4406 4409
imp 4410 89
imp 4411 89
all 4412
imp 4413 89
imp 4414 89
all 4415
imp 4416 89
imp 4417 89
all 4418
imp 4419 89
imp 4420 89
all 4421
imp 4422 89
imp 4405 4423
imp 4424 89
imp 4401 4425
imp 4426 89
imp 4400 191
imp 2708 1858
imp 4429 89
imp 4430 89
imp 4406 4431
imp 4432 89
imp 4433 89
all 4434
imp 4435 89
imp 4436 89
all 4437
imp 4438 89
imp 4439 89
all 4440
imp 4441 89
imp 4442 89
all 4443
imp 4444 89
imp 4405 4445
imp 4446 89
imp 4428 4447
imp 4448 89
imp 4449 104
imp 4427 4450
all 4451
all 4452
spec 1884 17 2089
spec 4453 17 4454
spec 4396 5 4455
spec 4340 51 4456
imp 2110 2915
imp 1268 2930
imp 4459 89
imp 4460 89
imp 2112 4461
imp 4462 89
imp 4463 89
all 4464
imp 4465 89
imp 4466 89
all 4467
imp 4468 89
imp 4469 89
all 4470
imp 4471 89
imp 4472 89
all 4473
imp 4474 89
imp 863 4475
imp 4476 89
imp 4458 4477
imp 4478 89
subst 4479 112 17 2089 2089
mp 4284 4457 4480
spec 1911 17 2089
mp 4262 4481 4482
refl 5
law 4484
subst 4228 5 51 4483 4485
= 470 51
imp 1652 191
imp 1582 4488
imp 2729 191
imp 2678 4490
all 4491
spec 1770 112 2089
spec 4492 168 4493
spec 4489 1 4494
= 7 349
imp 4496 89
all 4497
imp 4498 89
subst 2876 112 17 2089 2878
spec 92 168 2089
subst 4499 17 112 4500 4501
mp 1916 4495 4502
mp 1982 4503 2089
subst 2485 1 0 4504 2487
add0 51
law 4506
subst 4487 0 1 4505 4507
subst 4227 51 5 4486 4508
refl 8
law 4510
subst 4226 8 51 4509 4511
imp 4499 1241
= 1588 127
imp 1624 1298
imp 4515 89
imp 4516 89
imp 1268 4517
imp 4518 89
imp 4519 89
imp 4514 4520
imp 4521 89
imp 4522 89
all 4523
imp 4524 89
imp 4525 89
all 4526
imp 4527 89
imp 4528 89
all 4529
imp 4530 89
imp 4531 89
all 4532
imp 4533 89
imp 3514 4534
imp 4535 89
imp 4513 4536
imp 4537 89
= 387 193
refl 168
law 4540
subst 4539 17 112 4500 4541
spec 1911 168 2089
subst 4538 168 387 4542 4543
subst 4225 51 8 4512 4544
mp 2041 2089 4545
intro 4546
mp 3506 4203 4547
intro 4548
dne 4549
mp 2041 2089 4550
intro 4551
= 13 0
imp 1470 191
imp 1513 2616
imp 4555 89
imp 4556 89
imp 1478 4557
imp 4558 89
imp 4559 89
all 4560
imp 4561 89
imp 4562 89
all 4563
imp 4564 89
imp 4565 89
all 4566
imp 4567 89
imp 4568 89
all 4569
imp 4570 89
imp 1476 4571
imp 4572 89
imp 4554 4573
imp 4574 89
imp 4575 191
imp 1470 4576
spec 4492 17 4493
spec 4577 5 4578
mp 1775 4579 2089
mp 1854 4580 2089
subst 4228 5 0 4581 4485
= 2 0
= 113 387
imp 4584 89
all 4585
imp 4586 89
imp 863 3522
imp 1470 4588
= 2674 5
imp 4590 89
all 4591
imp 4592 89
imp 108 4593
imp 2678 4594
all 4595
spec 125 387 2089
spec 4596 17 4597
spec 4589 168 4598
mp 1775 4599 2089
spec 102 17 2089
mp 4587 4600 4601
mp 1916 4495 4602
mp 1982 4603 2089
subst 2485 1 0 4604 2487
add0 0
law 4606
subst 4583 0 1 4605 4607
subst 4553 0 5 4582 4608
subst 4226 8 0 4609 4511
= 1654 5
imp 4611 89
all 4612
imp 4613 89
imp 4614 245
= 8 310
imp 4616 89
all 4617
imp 4618 89
= 247 313
imp 1695 426
imp 4621 89
imp 4622 89
imp 4620 4623
imp 4624 89
imp 4625 89
all 4626
imp 4627 89
imp 4628 89
all 4629
imp 4630 89
imp 4631 89
all 4632
imp 4633 89
imp 4634 89
all 4635
imp 4636 89
imp 4619 4637
imp 4638 89
imp 4615 4639
imp 4640 89
imp 4614 4641
spec 449 387 2089
spec 4642 168 4643
= 1654 6
imp 4645 89
all 4646
imp 4647 89
imp 3522 4648
spec 175 387 2089
spec 4649 17 4650
mp 1775 4651 2089
mp 1987 4644 4652
subst 4225 0 8 4610 4653
mp 2041 2089 4654
intro 4655
mp 3504 4552 4656
intro 4657
dne 4658
intro 4659
intro 4660
gen 4661
gen 4662
gen 4663
gen 4664
mp 2047 3503 4665
intro 4666
spec 1041 1 2089
= 169 17
imp 4669 89
all 4670
imp 4671 89
imp 4672 1241
= 25 17
imp 4674 89
all 4675
imp 4676 89
= 1043 248
imp 1104 1298
imp 4679 89
imp 4680 89
imp 340 4681
imp 4682 89
imp 4683 89
imp 4678 4684
imp 4685 89
imp 4686 89
all 4687
imp 4688 89
imp 4689 89
all 4690
imp 4691 89
imp 4692 89
all 4693
imp 4694 89
imp 4695 89
all 4696
imp 4697 89
imp 4677 4698
imp 4699 89
imp 4673 4700
imp 4701 89
* 52 51
= 4703 1
+ 5 0
= 4705 5
+ 17 0
= 4707 17
= 1293 5
imp 4709 4262
imp 1351 4710
imp 1447 4711
imp 1447 4712
imp 4708 4713
+ 112 0
= 4715 112
= 311 392
imp 4717 89
all 4718
imp 4719 89
+ 397 248
= 17 4721
imp 4722 89
all 4723
imp 4724 89
imp 4725 89
imp 4720 4726
imp 4727 89
imp 4728 89
imp 386 4729
imp 4730 89
imp 4731 89
imp 266 4732
imp 4733 89
imp 4734 89
all 4735
imp 4736 89
imp 4737 89
all 4738
imp 4739 89
= 350 392
imp 4741 89
all 4742
imp 4743 89
+ 397 127
= 17 4745
imp 4746 89
all 4747
imp 4748 89
imp 4749 89
imp 4744 4750
imp 4751 89
imp 4752 89
imp 386 4753
imp 4754 89
imp 4755 89
imp 266 4756
imp 4757 89
imp 4758 89
all 4759
imp 4760 89
imp 4761 89
all 4762
imp 4763 89
imp 4288 1241
imp 1548 1298
imp 4766 89
imp 4767 89
imp 1806 4768
imp 4769 89
imp 4770 89
imp 4294 4771
imp 4772 89
imp 4773 89
all 4774
imp 4775 89
imp 4776 89
all 4777
imp 4778 89
imp 4779 89
all 4780
imp 4781 89
imp 4782 89
all 4783
imp 4784 89
imp 4293 4785
imp 4786 89
imp 4765 4787
imp 4788 89
imp 1294 4789
imp 1351 4790
imp 4764 4791
imp 4740 4792
imp 4716 4793
all 4794
+ 127 0
= 4796 127
imp 4344 1241
imp 2220 1298
imp 4799 89
imp 4800 89
imp 1513 4801
imp 4802 89
imp 4803 89
imp 4350 4804
imp 4805 89
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
imp 4815 89
all 4816
imp 4817 89
imp 4349 4818
imp 4819 89
imp 4798 4820
imp 4821 89
imp 1294 4822
imp 1351 4823
imp 379 4824
imp 1268 4825
imp 4797 4826
all 4827
all 4828
= 2674 389
imp 4830 89
all 4831
imp 4832 89
imp 4833 1241
= 1114 389
imp 4835 89
all 4836
imp 4837 89
= 1119 341
imp 1194 1298
imp 4840 89
imp 4841 89
imp 2708 4842
imp 4843 89
imp 4844 89
imp 4839 4845
imp 4846 89
imp 4847 89
all 4848
imp 4849 89
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
all 4854
imp 4855 89
imp 4856 89
all 4857
imp 4858 89
imp 4838 4859
imp 4860 89
imp 4834 4861
imp 4862 89
imp 1294 4863
imp 417 4864
imp 1104 4865
imp 340 4866
imp 4678 4867
all 4868
all 4869
all 4870
= 1107 351
imp 4872 89
all 4873
imp 4874 89
imp 4875 1112
= 3862 351
imp 4877 89
all 4878
imp 4879 89
= 3867 267
imp 3892 1200
imp 4882 89
imp 4883 89
imp 1157 4884
imp 4885 89
imp 4886 89
imp 4881 4887
imp 4888 89
imp 4889 89
all 4890
imp 4891 89
imp 4892 89
all 4893
imp 4894 89
imp 4895 89
all 4896
imp 4897 89
imp 4898 89
all 4899
imp 4900 89
imp 4880 4901
imp 4902 89
imp 4876 4903
imp 4904 89
imp 1106 4905
imp 417 4906
imp 1830 4907
imp 1080 4908
imp 4238 4909
all 4910
all 4911
all 4912
all 4913
= 3191 389
imp 4915 89
all 4916
imp 4917 89
imp 4918 1112
= 1114 312
imp 4920 89
all 4921
imp 4922 89
= 1119 1045
imp 3236 1203
imp 4925 89
imp 4926 89
imp 4924 4927
imp 4928 89
imp 4929 89
all 4930
imp 4931 89
imp 4932 89
all 4933
imp 4934 89
imp 4935 89
all 4936
imp 4937 89
imp 4938 89
all 4939
imp 4940 89
imp 4923 4941
imp 4942 89
imp 4919 4943
imp 4944 89
imp 1106 4945
imp 417 4946
imp 1104 4947
imp 1806 4948
imp 2545 4949
all 4950
all 4951
all 4952
all 4953
all 4954
spec 1235 5 2089
spec 4955 5 4956
spec 4914 51 4957
spec 4871 0 4958
spec 4829 1 4959
spec 4795 1 4960
spec 4714 51 4961
add0 5
law 4963
mp 4706 4962 4964
mp 997 4965 2089
mp 997 4966 2089
mp 469 4967 2089
* 5 51
* 4969 51
= 4970 1
spec 53 1 2089
= 4970 52
refl 4703
law 4974
subst 4973 52 1 4972 4975
subst 4971 52 1 4972 4976
mp 4704 4968 4977
mp 4702 2089 4978
intro 4979
gen 4980
mp 1040 4668 4981
intro 4982
dne 4983
gen 4984
mp 1912 4667 4985
intro 4986
= 388 315
imp 4988 89
all 4989
imp 4990 89
+ 320 112
= 17 4992
imp 4993 89
all 4994
imp 4995 89
imp 4996 89
imp 4991 4997
imp 4998 89
imp 4999 89
imp 309 5000
imp 5001 89
imp 5002 89
imp 266 5003
imp 5004 89
imp 5005 89
all 5006
imp 5007 89
imp 5008 89
all 5009
imp 5010 89
imp 5011 89
all 5012
spec 1041 127 2089
= 127 112
imp 417 89
all 5016
spec 1041 17 2089
= 248 127
= 69 193
imp 5020 89
all 5021
= 59 0
imp 5023 89
spec 198 59 2089
= 0 59
imp 483 2444
spec 189 0 2089
spec 5027 59 5028
= 470 148
imp 5030 89
all 5031
imp 5032 89
imp 483 5033
imp 726 5034
spec 490 5 2089
spec 5035 1 5036
= 388 1523
imp 5038 89
all 5039
imp 5040 89
+ 1528 112
= 17 5042
imp 5043 89
all 5044
imp 5045 89
imp 5046 89
imp 5041 5047
imp 5048 89
imp 5049 89
imp 1520 5050
imp 5051 89
imp 5052 89
imp 266 5053
imp 5054 89
imp 5055 89
all 5056
imp 5057 89
imp 5058 89
all 5059
imp 5060 89
imp 5061 483
spec 1736 389 2089
spec 5062 5 5063
mp 1830 5064 2089
mp 479 5037 5065
= 388 354
imp 5067 89
all 5068
imp 5069 89
+ 359 112
= 17 5071
imp 5072 89
all 5073
imp 5074 89
imp 5075 89
imp 5070 5076
imp 5077 89
imp 5078 89
imp 348 5079
imp 5080 89
imp 5081 89
imp 266 5082
imp 5083 89
imp 5084 89
all 5085
imp 5086 89
imp 5087 89
all 5088
imp 5089 89
imp 5090 483
spec 1736 112 2089
spec 5091 1 5092
mp 417 5093 2089
mp 483 5066 5094
mp 487 5029 5095
= 1 69
refl 59
law 5098
subst 5097 59 0 2089 5099
mp 5026 5096 5100
intro 5101
mp 5024 5025 5102
= 389 248
* 389 193
* 248 193
= 5105 5106
* 351 193
= 5108 5105
= 351 389
imp 5109 5110
* 312 193
= 5112 221
= 312 5
imp 5113 5114
all 5115
spec 229 389 2089
spec 5116 248 5117
spec 5111 1 5118
* 351 1
* 389 1
= 5120 5121
* 351 586
= 5123 1
* 69 389
* 248 69
* 586 351
= 5127 1
= 127 1
* 69 248
* 586 389
= 5131 1
* 17 248
* 5 5133
* 389 586
= 1 5135
= 5135 1
* 5 17
* 248 5138
* 17 112
* 389 5140
= 5141 1
* 248 17
* 5 5143
* 389 112
* 17 5145
= 5146 70
* 1 389
= 5121 5148
spec 66 248 2089
spec 5149 17 5150
refl 5144
law 5152
subst 5147 5143 5133 5151 5153
* 5 248
* 5155 17
* 17 389
* 5157 1
* 17 5121
= 5158 5159
* 148 1
* 112 59
= 5161 5162
all 5163
spec 86 5 2089
spec 5164 248 5165
spec 5160 17 5166
* 248 5
* 5168 17
* 389 17
* 5170 112
* 1 112
= 5171 5172
spec 5149 5 5150
refl 5169
law 5175
subst 5173 5168 5155 5174 5176
= 1 5171
* 5170 1
* 389 70
= 5179 5180
* 351 5
* 5182 1
* 351 59
= 5183 5184
all 5185
spec 86 248 2089
spec 5186 5 5187
spec 5181 17 5188
subst 5178 5169 5139 5189 5176
subst 5142 5169 5156 5177 5190
subst 5142 5156 5144 5167 5191
subst 5142 5144 5134 5154 5192
= 5135 5121
= 492 5172
spec 66 17 2089
spec 5195 5 5196
refl 5126
law 5198
subst 5194 69 5138 5197 5199
subst 5137 5139 5134 5193 5200
subst 5136 5126 5134 5201 5199
* 5138 248
* 5140 1
* 17 492
= 5204 5205
spec 5164 17 5165
spec 5206 248 5207
= 5131 5148
refl 5130
law 5210
subst 5209 69 5138 5197 5211
subst 5132 5203 5134 5208 5212
subst 5132 5134 5126 5202 5213
= 1 5131
= 2674 1488
imp 5216 89
all 5217
imp 5218 89
+ 1493 389
= 17 5220
imp 5221 89
all 5222
imp 5223 89
imp 5224 89
imp 5219 5225
imp 5226 89
imp 5227 89
imp 1485 5228
imp 5229 89
imp 5230 89
imp 266 5231
imp 5232 89
imp 5233 89
all 5234
imp 5235 89
imp 5236 89
all 5237
imp 5238 89
= 3697 312
= 4016 312
imp 5241 89
all 5242
imp 5243 89
= 248 0
imp 5244 5245
+ 312 1
= 5247 341
imp 5248 89
all 5249
imp 5250 89
+ 1045 112
= 5252 1166
= 350 3211
imp 5254 89
all 5255
imp 5256 89
+ 3216 127
= 17 5258
imp 5259 89
all 5260
imp 5261 89
imp 5262 89
imp 5257 5263
imp 5264 89
imp 5265 89
imp 3209 5266
imp 5267 89
imp 5268 89
imp 266 5269
imp 5270 89
imp 5271 89
all 5272
imp 5273 89
imp 5274 89
all 5275
imp 5276 89
* 59 341
= 5278 17
imp 5279 89
imp 417 5280
imp 5281 89
imp 5282 89
imp 5277 5283
imp 5284 89
imp 5285 89
imp 4061 5286
imp 5287 89
imp 5288 89
imp 5253 5289
imp 5290 89
imp 5291 89
all 5292
imp 5293 89
imp 5294 89
all 5295
imp 5296 89
imp 5297 89
all 5298
imp 5299 89
imp 5300 89
all 5301
imp 5302 89
imp 5251 5303
imp 5304 89
imp 5246 5305
imp 5306 89
+ 1521 1
= 5308 341
imp 5309 89
all 5310
imp 5311 89
= 389 0
imp 5312 5313
+ 341 1
= 5315 267
imp 5316 89
all 5317
imp 5318 89
+ 1166 112
= 5320 1129
v n18
= 169 5322
imp 5323 89
all 5324
imp 5325 89
imp 5326 306
all 5327
all 5328
* 3301 5
s 5330
= 311 5331
imp 5332 89
all 5333
imp 5334 89
* 1 5331
+ 5336 248
= 17 5337
imp 5338 89
all 5339
imp 5340 89
imp 5341 89
imp 5335 5342
imp 5343 89
imp 5344 89
imp 5329 5345
imp 5346 89
imp 5347 89
imp 266 5348
imp 5349 89
imp 5350 89
all 5351
imp 5352 89
imp 5353 89
all 5354
imp 5355 89
= 350 4036
imp 5357 89
all 5358
imp 5359 89
+ 4041 127
= 17 5361
imp 5362 89
all 5363
imp 5364 89
imp 5365 89
imp 5360 5366
imp 5367 89
imp 5368 89
imp 4034 5369
imp 5370 89
imp 5371 89
imp 266 5372
imp 5373 89
imp 5374 89
all 5375
imp 5376 89
imp 5377 89
all 5378
imp 5379 89
* 59 267
= 5381 17
imp 5382 89
imp 417 5383
imp 5384 89
imp 5385 89
imp 5380 5386
imp 5387 89
imp 5388 89
imp 5356 5389
imp 5390 89
imp 5391 89
imp 5321 5392
imp 5393 89
imp 5394 89
all 5395
imp 5396 89
imp 5397 89
all 5398
imp 5399 89
imp 5400 89
all 5401
imp 5402 89
imp 5403 89
all 5404
imp 5405 89
imp 5319 5406
imp 5407 89
imp 5314 5408
imp 5409 89
+ 312 248
= 5411 341
= 1107 1169
imp 5413 89
all 5414
imp 5415 89
+ 1174 351
= 17 5417
imp 5418 89
all 5419
imp 5420 89
imp 5421 89
imp 5416 5422
imp 5423 89
imp 5424 89
imp 1165 5425
imp 5426 89
imp 5427 89
imp 266 5428
imp 5429 89
imp 5430 89
all 5431
imp 5432 89
imp 5433 89
all 5434
imp 5435 89
* 492 389
= 5437 127
imp 5011 5438
imp 5239 5439
imp 5436 5440
imp 5412 5441
imp 5410 5442
+ 1486 1
= 5444 267
imp 5445 89
all 5446
imp 5447 89
= 351 0
imp 5448 5449
+ 267 1
= 5451 1045
imp 5452 89
all 5453
imp 5454 89
+ 1129 112
= 5456 1158
v n19
= 169 5458
imp 5459 89
all 5460
imp 5461 89
imp 5462 306
all 5463
all 5464
* 4125 5
s 5466
= 311 5467
imp 5468 89
all 5469
imp 5470 89
* 1 5467
+ 5472 248
= 17 5473
imp 5474 89
all 5475
imp 5476 89
imp 5477 89
imp 5471 5478
imp 5479 89
imp 5480 89
imp 5465 5481
imp 5482 89
imp 5483 89
imp 266 5484
imp 5485 89
imp 5486 89
all 5487
imp 5488 89
imp 5489 89
all 5490
imp 5491 89
= 350 5331
imp 5493 89
all 5494
imp 5495 89
+ 5336 127
= 17 5497
imp 5498 89
all 5499
imp 5500 89
imp 5501 89
imp 5496 5502
imp 5503 89
imp 5504 89
imp 5329 5505
imp 5506 89
imp 5507 89
imp 266 5508
imp 5509 89
imp 5510 89
all 5511
imp 5512 89
imp 5513 89
all 5514
imp 5515 89
* 59 1045
= 5517 17
imp 5518 89
imp 417 5519
imp 5520 89
imp 5521 89
imp 5516 5522
imp 5523 89
imp 5524 89
imp 5492 5525
imp 5526 89
imp 5527 89
imp 5457 5528
imp 5529 89
imp 5530 89
all 5531
imp 5532 89
imp 5533 89
all 5534
imp 5535 89
imp 5536 89
all 5537
imp 5538 89
imp 5539 89
all 5540
imp 5541 89
imp 5455 5542
imp 5543 89
imp 5450 5544
imp 5545 89
+ 341 389
= 5547 267
= 3191 1132
imp 5549 89
all 5550
imp 5551 89
+ 1137 312
= 17 5553
imp 5554 89
all 5555
imp 5556 89
imp 5557 89
imp 5552 5558
imp 5559 89
imp 5560 89
imp 1128 5561
imp 5562 89
imp 5563 89
imp 266 5564
imp 5565 89
imp 5566 89
all 5567
imp 5568 89
imp 5569 89
all 5570
imp 5571 89
= 388 1055
imp 5573 89
all 5574
imp 5575 89
+ 1060 112
= 17 5577
imp 5578 89
all 5579
imp 5580 89
imp 5581 89
imp 5576 5582
imp 5583 89
imp 5584 89
imp 1052 5585
imp 5586 89
imp 5587 89
imp 266 5588
imp 5589 89
imp 5590 89
all 5591
imp 5592 89
imp 5593 89
all 5594
imp 5595 89
= 3625 248
imp 5596 5597
imp 1194 5598
imp 5572 5599
imp 5548 5600
imp 5546 5601
all 5602
+ 1167 1
= 5604 1045
imp 5605 89
all 5606
imp 5607 89
= 312 0
imp 5608 5609
+ 1045 1
= 5611 1166
imp 5612 89
all 5613
imp 5614 89
+ 1158 112
= 5616 1121
v n20
= 169 5618
imp 5619 89
all 5620
imp 5621 89
imp 5622 306
all 5623
all 5624
s 5322
* 5626 5
s 5627
= 311 5628
imp 5629 89
all 5630
imp 5631 89
* 1 5628
+ 5633 248
= 17 5634
imp 5635 89
all 5636
imp 5637 89
imp 5638 89
imp 5632 5639
imp 5640 89
imp 5641 89
imp 5625 5642
imp 5643 89
imp 5644 89
imp 266 5645
imp 5646 89
imp 5647 89
all 5648
imp 5649 89
imp 5650 89
all 5651
imp 5652 89
= 350 5467
imp 5654 89
all 5655
imp 5656 89
+ 5472 127
= 17 5658
imp 5659 89
all 5660
imp 5661 89
imp 5662 89
imp 5657 5663
imp 5664 89
imp 5665 89
imp 5465 5666
imp 5667 89
imp 5668 89
imp 266 5669
imp 5670 89
imp 5671 89
all 5672
imp 5673 89
imp 5674 89
all 5675
imp 5676 89
* 59 1166
= 5678 17
imp 5679 89
imp 417 5680
imp 5681 89
imp 5682 89
imp 5677 5683
imp 5684 89
imp 5685 89
imp 5653 5686
imp 5687 89
imp 5688 89
imp 5617 5689
imp 5690 89
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
all 5695
imp 5696 89
imp 5697 89
all 5698
imp 5699 89
imp 5700 89
all 5701
imp 5702 89
imp 5615 5703
imp 5704 89
imp 5610 5705
imp 5706 89
+ 267 351
= 5708 1045
imp 5061 1196
imp 3892 5710
imp 3236 5711
imp 5709 5712
imp 5707 5713
all 5714
all 5715
+ 1130 1
= 5717 1166
imp 5718 89
all 5719
imp 5720 89
= 341 0
imp 5721 5722
+ 1166 1
= 5724 1129
imp 5725 89
all 5726
imp 5727 89
+ 1121 112
= 5729 3202
v n21
= 169 5731
imp 5732 89
all 5733
imp 5734 89
imp 5735 306
all 5736
all 5737
s 5458
* 5739 5
s 5740
= 311 5741
imp 5742 89
all 5743
imp 5744 89
* 1 5741
+ 5746 248
= 17 5747
imp 5748 89
all 5749
imp 5750 89
imp 5751 89
imp 5745 5752
imp 5753 89
imp 5754 89
imp 5738 5755
imp 5756 89
imp 5757 89
imp 266 5758
imp 5759 89
imp 5760 89
all 5761
imp 5762 89
imp 5763 89
all 5764
imp 5765 89
= 350 5628
imp 5767 89
all 5768
imp 5769 89
+ 5633 127
= 17 5771
imp 5772 89
all 5773
imp 5774 89
imp 5775 89
imp 5770 5776
imp 5777 89
imp 5778 89
imp 5625 5779
imp 5780 89
imp 5781 89
imp 266 5782
imp 5783 89
imp 5784 89
all 5785
imp 5786 89
imp 5787 89
all 5788
imp 5789 89
* 59 1129
= 5791 17
imp 5792 89
imp 417 5793
imp 5794 89
imp 5795 89
imp 5790 5796
imp 5797 89
imp 5798 89
imp 5766 5799
imp 5800 89
imp 5801 89
imp 5730 5802
imp 5803 89
imp 5804 89
all 5805
imp 5806 89
imp 5807 89
all 5808
imp 5809 89
imp 5810 89
all 5811
imp 5812 89
imp 5813 89
all 5814
imp 5815 89
imp 5728 5816
imp 5817 89
imp 5723 5818
imp 5819 89
imp 417 5279
imp 5277 5821
imp 4061 5822
imp 5253 5823
imp 5820 5824
all 5825
all 5826
all 5827
+ 2746 1
= 5829 1129
imp 5830 89
all 5831
imp 5832 89
imp 5833 1112
+ 1129 1
= 5835 1158
imp 5836 89
all 5837
imp 5838 89
+ 3202 112
= 5840 4027
v n22
= 169 5842
imp 5843 89
all 5844
imp 5845 89
imp 5846 306
all 5847
all 5848
s 5618
* 5850 5
s 5851
= 311 5852
imp 5853 89
all 5854
imp 5855 89
* 1 5852
+ 5857 248
= 17 5858
imp 5859 89
all 5860
imp 5861 89
imp 5862 89
imp 5856 5863
imp 5864 89
imp 5865 89
imp 5849 5866
imp 5867 89
imp 5868 89
imp 266 5869
imp 5870 89
imp 5871 89
all 5872
imp 5873 89
imp 5874 89
all 5875
imp 5876 89
= 350 5741
imp 5878 89
all 5879
imp 5880 89
+ 5746 127
= 17 5882
imp 5883 89
all 5884
imp 5885 89
imp 5886 89
imp 5881 5887
imp 5888 89
imp 5889 89
imp 5738 5890
imp 5891 89
imp 5892 89
imp 266 5893
imp 5894 89
imp 5895 89
all 5896
imp 5897 89
imp 5898 89
all 5899
imp 5900 89
imp 5901 1200
imp 5902 89
imp 5903 89
imp 5877 5904
imp 5905 89
imp 5906 89
imp 5841 5907
imp 5908 89
imp 5909 89
all 5910
imp 5911 89
imp 5912 89
all 5913
imp 5914 89
imp 5915 89
all 5916
imp 5917 89
imp 5918 89
all 5919
imp 5920 89
imp 5839 5921
imp 5922 89
imp 5834 5923
imp 5924 89
imp 5380 1453
imp 5356 5926
imp 5321 5927
imp 5925 5928
all 5929
all 5930
all 5931
all 5932
+ 3128 1
= 5934 389
imp 5935 89
all 5936
imp 5937 89
imp 5938 1112
= 1114 1121
imp 5940 89
all 5941
imp 5942 89
= 1119 5322
v n23
= 169 5945
imp 5946 89
all 5947
imp 5948 89
imp 5949 306
all 5950
all 5951
s 5731
* 5953 5
s 5954
= 311 5955
imp 5956 89
all 5957
imp 5958 89
* 1 5955
+ 5960 248
= 17 5961
imp 5962 89
all 5963
imp 5964 89
imp 5965 89
imp 5959 5966
imp 5967 89
imp 5968 89
imp 5952 5969
imp 5970 89
imp 5971 89
imp 266 5972
imp 5973 89
imp 5974 89
all 5975
imp 5976 89
imp 5977 89
all 5978
imp 5979 89
imp 5980 1203
imp 5981 89
imp 5982 89
imp 5944 5983
imp 5984 89
imp 5985 89
all 5986
imp 5987 89
imp 5988 89
all 5989
imp 5990 89
imp 5991 89
all 5992
imp 5993 89
imp 5994 89
all 5995
imp 5996 89
imp 5943 5997
imp 5998 89
imp 5939 5999
imp 6000 89
= 1043 1158
imp 5492 1454
imp 6002 6003
imp 6001 6004
all 6005
all 6006
all 6007
all 6008
all 6009
spec 1463 312 2089
spec 6010 351 6011
spec 5933 248 6012
spec 5828 127 6013
spec 5716 112 6014
spec 5603 17 6015
spec 5443 5 6016
mp 5307 6017 2089
mp 5240 6018 2089
mp 5239 6019 2089
mp 1806 6020 2089
mp 379 6021 2089
subst 5215 5130 112 6022 5211
subst 5129 5130 5126 5214 6023
imp 5244 5313
imp 5277 5386
imp 6026 89
imp 6027 89
imp 4061 6028
imp 6029 89
imp 6030 89
imp 5253 6031
imp 6032 89
imp 6033 89
all 6034
imp 6035 89
imp 6036 89
all 6037
imp 6038 89
imp 6039 89
all 6040
imp 6041 89
imp 6042 89
all 6043
imp 6044 89
imp 5251 6045
imp 6046 89
imp 6025 6047
imp 6048 89
imp 5312 5449
imp 5380 5522
imp 6051 89
imp 6052 89
imp 5356 6053
imp 6054 89
imp 6055 89
imp 5321 6056
imp 6057 89
imp 6058 89
all 6059
imp 6060 89
imp 6061 89
all 6062
imp 6063 89
imp 6064 89
all 6065
imp 6066 89
imp 6067 89
all 6068
imp 6069 89
imp 5319 6070
imp 6071 89
imp 6050 6072
imp 6073 89
* 492 351
= 6075 127
imp 5011 6076
imp 5239 6077
imp 5436 6078
imp 5412 6079
imp 6074 6080
imp 5448 5609
imp 5516 5683
imp 6083 89
imp 6084 89
imp 5492 6085
imp 6086 89
imp 6087 89
imp 5457 6088
imp 6089 89
imp 6090 89
all 6091
imp 6092 89
imp 6093 89
all 6094
imp 6095 89
imp 6096 89
all 6097
imp 6098 89
imp 6099 89
all 6100
imp 6101 89
imp 5455 6102
imp 6103 89
imp 6082 6104
imp 6105 89
= 1195 248
imp 5596 6107
imp 1194 6108
imp 5572 6109
imp 5548 6110
imp 6106 6111
all 6112
imp 5608 5722
imp 5677 5796
imp 6115 89
imp 6116 89
imp 5653 6117
imp 6118 89
imp 6119 89
imp 5617 6120
imp 6121 89
imp 6122 89
all 6123
imp 6124 89
imp 6125 89
all 6126
imp 6127 89
imp 6128 89
all 6129
imp 6130 89
imp 6131 89
all 6132
imp 6133 89
imp 5615 6134
imp 6135 89
imp 6114 6136
imp 6137 89
imp 5061 5279
imp 3892 6139
imp 3236 6140
imp 5709 6141
imp 6138 6142
all 6143
all 6144
= 267 0
imp 5721 6146
* 59 1158
= 6148 17
imp 6149 89
imp 417 6150
imp 6151 89
imp 6152 89
imp 5790 6153
imp 6154 89
imp 6155 89
imp 5766 6156
imp 6157 89
imp 6158 89
imp 5730 6159
imp 6160 89
imp 6161 89
all 6162
imp 6163 89
imp 6164 89
all 6165
imp 6166 89
imp 6167 89
all 6168
imp 6169 89
imp 6170 89
all 6171
imp 6172 89
imp 5728 6173
imp 6174 89
imp 6147 6175
imp 6176 89
imp 417 5382
imp 5277 6178
imp 4061 6179
imp 5253 6180
imp 6177 6181
all 6182
all 6183
all 6184
spec 5933 389 6012
spec 6185 127 6186
spec 6145 112 6187
spec 6113 17 6188
spec 6081 5 6189
mp 6049 6190 2089
mp 5240 6191 2089
mp 5239 6192 2089
mp 1806 6193 2089
mp 379 6194 2089
subst 5128 112 5126 6024 6195
* 5 5157
= 1 5127
* 5138 389
spec 5206 389 5207
* 1 351
= 5127 6201
refl 5125
law 6203
subst 6202 69 5138 5197 6204
subst 5128 6199 6197 6200 6205
subst 6198 5125 6197 6206 6204
* 389 5138
* 351 5140
= 6209 1
* 5 5170
* 351 112
* 17 6212
= 6213 70
= 5120 6201
spec 66 389 2089
spec 6215 17 6216
refl 6211
law 6218
subst 6214 5170 5157 6217 6219
* 5 389
* 6221 17
* 17 351
* 6223 1
* 17 5120
= 6224 6225
spec 5164 389 5165
spec 6226 17 6227
* 389 5
* 6229 17
* 351 17
* 6231 112
= 6232 5172
spec 6215 5 6216
refl 6230
law 6235
subst 6233 6229 6221 6234 6236
= 1 6232
* 6231 1
* 351 70
= 6239 6240
* 312 5
* 6242 1
* 312 59
= 6243 6244
all 6245
spec 86 389 2089
spec 6246 5 6247
spec 6241 17 6248
subst 6238 6230 6208 6249 6236
subst 6210 6230 6222 6237 6250
subst 6210 6222 6211 6228 6251
subst 6210 6211 6197 6220 6252
= 5123 5120
* 389 69
refl 6255
law 6256
subst 6254 69 5138 5197 6257
subst 5124 6208 6197 6253 6258
subst 5124 6197 5125 6207 6259
subst 5124 5125 5126 6196 6260
subst 5122 69 193 2089 6261
mp 5107 5119 6262
mp 5104 2089 6263
intro 6264
gen 6265
mp 5022 5103 6266
intro 6267
dne 6268
mp 5019 2089 6269
intro 6270
gen 6271
mp 5017 5018 6272
intro 6273
dne 6274
mp 5015 2089 6275
intro 6276
gen 6277
mp 5013 5014 6278
intro 6279
dne 6280
mp 3505 2089 6281
intro 6282
gen 6283
mp 5013 5014 6284
intro 6285
dne 6286
mp 37 2089 6287
intro 6288
gen 6289
mp 1779 3531 6290
intro 6291
dne 6292
mp 104 2089 6293
intro 6294
spec 4577 1 4578
mp 1775 6296 2089
mp 1879 6297 2089
subst 2485 1 0 6298 2487
subst 4338 0 1 6299 4581
mp 104 2089 6300
intro 6301
mp 3504 6295 6302
intro 6303
dne 6304
intro 6305
intro 6306
gen 6307
gen 6308
gen 6309
gen 6310
mp 1885 4987 6311
intro 6312
mp 1742 2089 2089
intro 6314
intro 6315
mp 1765 2089 6316
intro 6317
dne 6318
mp 1741 6319 2089
intro 6320
intro 6321
gen 6322
gen 6323
gen 6324
mp 1771 6313 6325
intro 6326
imp 1378 483
all 6328
imp 1736 6329
all 6330
imp 1351 483
all 6332
ind 1736
spec 1353 1 2089
mp 1351 6335 2089
subst 2485 1 51 6336 2487
spec 474 0 2089
subst 483 51 1 6337 6338
intro 6339
gen 6340
mp 6333 6334 6341
= 169 352
imp 6343 89
all 6344
imp 6345 89
imp 6346 306
all 6347
all 6348
* 1653 5
s 6350
= 388 6351
imp 6352 89
all 6353
imp 6354 89
* 1 6351
+ 6356 112
= 17 6357
imp 6358 89
all 6359
imp 6360 89
imp 6361 89
imp 6355 6362
imp 6363 89
imp 6364 89
imp 6349 6365
imp 6366 89
imp 6367 89
imp 266 6368
imp 6369 89
imp 6370 89
all 6371
imp 6372 89
imp 6373 89
all 6374
imp 6375 89
= 5 541
imp 6377 89
imp 417 6378
imp 6379 89
imp 6380 89
all 6381
imp 6382 89
imp 6376 6383
spec 1422 5 2089
spec 6384 1 6385
mp 1378 6386 2089
subst 4228 5 1413 2089 4485
= 470 387
imp 6389 89
all 6390
imp 6391 89
= 470 349
imp 6393 89
all 6394
imp 6395 89
= 470 796
imp 6397 89
all 6398
imp 6399 89
imp 483 6400
imp 6396 6401
spec 490 168 2089
spec 6402 1 6403
spec 474 17 2089
mp 6392 6404 6405
imp 417 483
spec 6407 1 2089
mp 1412 6408 2089
mp 483 6406 6409
subst 483 1413 5 6388 6410
intro 6411
mp 1414 2089 2089
intro 6413
intro 6414
mp 1416 2089 6415
intro 6416
dne 6417
mp 1414 6412 6418
intro 6419
mp 1412 2089 2089
intro 6421
intro 6422
mp 1416 2089 6423
intro 6424
dne 6425
mp 1412 6420 6426
intro 6427
mp 1417 6428 2089
mp 479 2089 6429
intro 6430
gen 6431
mp 1419 6387 6432
intro 6433
dne 6434
intro 6435
gen 6436
intro 6437
gen 6438
mp 6331 6342 6439
mp 1737 6327 6440
intro 6441
imp 3689 2839
imp 3091 2851
imp 6444 89
imp 6445 89
imp 2781 6446
imp 6447 89
imp 6448 89
imp 3696 6449
imp 6450 89
imp 6451 89
all 6452
imp 6453 89
imp 6454 89
all 6455
imp 6456 89
imp 6457 89
all 6458
imp 6459 89
imp 6460 89
all 6461
imp 6462 89
imp 3695 6463
imp 6464 89
imp 6443 6465
imp 6466 89
= 2053 0
imp 3820 6468
+ 351 389
* 59 6470
= 6471 17
imp 6472 89
imp 417 6473
imp 6474 89
imp 6475 89
imp 3792 6476
imp 6477 89
imp 6478 89
imp 3163 6479
imp 6480 89
imp 6481 89
imp 3826 6482
imp 6483 89
imp 6484 89
all 6485
imp 6486 89
imp 6487 89
all 6488
imp 6489 89
imp 6490 89
all 6491
imp 6492 89
imp 6493 89
all 6494
imp 6495 89
imp 3825 6496
imp 6497 89
imp 6469 6498
imp 6499 89
imp 3979 2417
+ 312 351
* 59 6502
= 6503 17
imp 6504 89
imp 417 6505
imp 6506 89
imp 6507 89
imp 3951 6508
imp 6509 89
imp 6510 89
imp 3336 6511
imp 6512 89
imp 6513 89
imp 3985 6514
imp 6515 89
imp 6516 89
all 6517
imp 6518 89
imp 6519 89
all 6520
imp 6521 89
imp 6522 89
all 6523
imp 6524 89
imp 6525 89
all 6526
imp 6527 89
imp 3984 6528
imp 6529 89
imp 6501 6530
imp 6531 89
* 310 1
* 391 6533
* 6534 247
* 352 17
= 6535 6536
* 313 112
s 6538
+ 6539 1
= 6540 3410
imp 6541 89
all 6542
imp 6543 89
+ 3415 6538
= 17 6545
imp 6546 89
all 6547
imp 6548 89
imp 6549 89
imp 6544 6550
imp 6551 89
imp 6552 89
imp 3408 6553
imp 6554 89
imp 6555 89
imp 266 6556
imp 6557 89
imp 6558 89
all 6559
imp 6560 89
imp 6561 89
all 6562
imp 6563 89
* 1053 127
s 6565
+ 6566 1
= 6567 1933
imp 6568 89
all 6569
imp 6570 89
+ 1938 6565
= 17 6572
imp 6573 89
all 6574
imp 6575 89
imp 6576 89
imp 6571 6577
imp 6578 89
imp 6579 89
imp 1930 6580
imp 6581 89
imp 6582 89
imp 266 6583
imp 6584 89
imp 6585 89
all 6586
imp 6587 89
imp 6588 89
all 6589
imp 6590 89
* 1521 248
s 6592
+ 6593 1
= 6594 1599
imp 6595 89
all 6596
imp 6597 89
+ 1604 6592
= 17 6599
imp 6600 89
all 6601
imp 6602 89
imp 6603 89
imp 6598 6604
imp 6605 89
imp 6606 89
imp 1596 6607
imp 6608 89
imp 6609 89
imp 266 6610
imp 6611 89
imp 6612 89
all 6613
imp 6614 89
imp 6615 89
all 6616
imp 6617 89
+ 390 310
= 6619 352
+ 352 390
= 6621 313
* 1486 389
s 6623
+ 6624 1
= 6625 1670
imp 6626 89
all 6627
imp 6628 89
+ 1675 6623
= 17 6630
imp 6631 89
all 6632
imp 6633 89
imp 6634 89
imp 6629 6635
imp 6636 89
imp 6637 89
imp 1667 6638
imp 6639 89
imp 6640 89
imp 266 6641
imp 6642 89
imp 6643 89
all 6644
imp 6645 89
imp 6646 89
all 6647
imp 6648 89
= 388 1933
imp 6650 89
all 6651
imp 6652 89
+ 1938 112
= 17 6654
imp 6655 89
all 6656
imp 6657 89
imp 6658 89
imp 6653 6659
imp 6660 89
imp 6661 89
imp 1930 6662
imp 6663 89
imp 6664 89
imp 266 6665
imp 6666 89
imp 6667 89
all 6668
imp 6669 89
imp 6670 89
all 6671
imp 6672 89
* 6536 1
* 6674 1696
= 6675 6538
= 4114 313
imp 6677 89
all 6678
imp 6679 89
= 1696 0
imp 6680 6681
= 3191 1053
imp 6683 89
all 6684
imp 6685 89
+ 1486 112
= 6687 1167
= 350 3311
imp 6689 89
all 6690
imp 6691 89
+ 3316 127
= 17 6693
imp 6694 89
all 6695
imp 6696 89
imp 6697 89
imp 6692 6698
imp 6699 89
imp 6700 89
imp 3308 6701
imp 6702 89
imp 6703 89
imp 266 6704
imp 6705 89
imp 6706 89
all 6707
imp 6708 89
imp 6709 89
all 6710
imp 6711 89
+ 341 312
* 59 6713
= 6714 17
imp 6715 89
imp 417 6716
imp 6717 89
imp 6718 89
imp 6712 6719
imp 6720 89
imp 6721 89
imp 4160 6722
imp 6723 89
imp 6724 89
imp 6688 6725
imp 6726 89
imp 6727 89
all 6728
imp 6729 89
imp 6730 89
all 6731
imp 6732 89
imp 6733 89
all 6734
imp 6735 89
imp 6736 89
all 6737
imp 6738 89
imp 6686 6739
imp 6740 89
imp 6682 6741
imp 6742 89
imp 6676 6743
imp 6673 6744
imp 6618 6745
imp 6649 6746
imp 6622 6747
+ 313 352
= 6749 1053
* 1167 351
s 6751
+ 6752 1
= 6753 2756
imp 6754 89
all 6755
imp 6756 89
+ 2761 6751
= 17 6758
imp 6759 89
all 6760
imp 6761 89
imp 6762 89
imp 6757 6763
imp 6764 89
imp 6765 89
imp 2753 6766
imp 6767 89
imp 6768 89
imp 266 6769
imp 6770 89
imp 6771 89
all 6772
imp 6773 89
imp 6774 89
all 6775
imp 6776 89
= 388 1599
imp 6778 89
all 6779
imp 6780 89
+ 1604 112
= 17 6782
imp 6783 89
all 6784
imp 6785 89
imp 6786 89
imp 6781 6787
imp 6788 89
imp 6789 89
imp 1596 6790
imp 6791 89
imp 6792 89
imp 266 6793
imp 6794 89
imp 6795 89
all 6796
imp 6797 89
imp 6798 89
all 6799
imp 6800 89
= 2846 6565
+ 1597 1
= 6803 1053
imp 6804 89
all 6805
imp 6806 89
= 2170 0
imp 6807 6808
= 4016 1521
imp 6810 89
all 6811
imp 6812 89
+ 1167 112
= 6814 1130
= 169 5626
imp 6816 89
all 6817
imp 6818 89
imp 6819 306
all 6820
all 6821
s 3301
* 6823 5
s 6824
= 311 6825
imp 6826 89
all 6827
imp 6828 89
* 1 6825
+ 6830 248
= 17 6831
imp 6832 89
all 6833
imp 6834 89
imp 6835 89
imp 6829 6836
imp 6837 89
imp 6838 89
imp 6822 6839
imp 6840 89
imp 6841 89
imp 266 6842
imp 6843 89
imp 6844 89
all 6845
imp 6846 89
imp 6847 89
all 6848
imp 6849 89
= 350 4135
imp 6851 89
all 6852
imp 6853 89
+ 4140 127
= 17 6855
imp 6856 89
all 6857
imp 6858 89
imp 6859 89
imp 6854 6860
imp 6861 89
imp 6862 89
imp 4132 6863
imp 6864 89
imp 6865 89
imp 266 6866
imp 6867 89
imp 6868 89
all 6869
imp 6870 89
imp 6871 89
all 6872
imp 6873 89
+ 267 341
* 59 6875
= 6876 17
imp 6877 89
imp 417 6878
imp 6879 89
imp 6880 89
imp 6874 6881
imp 6882 89
imp 6883 89
imp 6850 6884
imp 6885 89
imp 6886 89
imp 6815 6887
imp 6888 89
imp 6889 89
all 6890
imp 6891 89
imp 6892 89
all 6893
imp 6894 89
imp 6895 89
all 6896
imp 6897 89
imp 6898 89
all 6899
imp 6900 89
imp 6813 6901
imp 6902 89
imp 6809 6903
imp 6904 89
imp 6802 6905
imp 6801 6906
imp 3091 6907
imp 6777 6908
imp 6750 6909
all 6910
+ 1053 313
= 6912 1521
= 388 1670
imp 6914 89
all 6915
imp 6916 89
+ 1675 112
= 17 6918
imp 6919 89
all 6920
imp 6921 89
imp 6922 89
imp 6917 6923
imp 6924 89
imp 6925 89
imp 1667 6926
imp 6927 89
imp 6928 89
imp 266 6929
imp 6930 89
imp 6931 89
all 6932
imp 6933 89
imp 6934 89
all 6935
imp 6936 89
+ 1668 1
= 6938 1521
imp 6939 89
all 6940
imp 6941 89
= 6470 0
imp 6942 6943
= 5308 1486
imp 6945 89
all 6946
imp 6947 89
+ 1130 112
= 6949 2746
= 169 5739
imp 6951 89
all 6952
imp 6953 89
imp 6954 306
all 6955
all 6956
s 4125
* 6958 5
s 6959
= 311 6960
imp 6961 89
all 6962
imp 6963 89
* 1 6960
+ 6965 248
= 17 6966
imp 6967 89
all 6968
imp 6969 89
imp 6970 89
imp 6964 6971
imp 6972 89
imp 6973 89
imp 6957 6974
imp 6975 89
imp 6976 89
imp 266 6977
imp 6978 89
imp 6979 89
all 6980
imp 6981 89
imp 6982 89
all 6983
imp 6984 89
= 350 6825
imp 6986 89
all 6987
imp 6988 89
+ 6830 127
= 17 6990
imp 6991 89
all 6992
imp 6993 89
imp 6994 89
imp 6989 6995
imp 6996 89
imp 6997 89
imp 6822 6998
imp 6999 89
imp 7000 89
imp 266 7001
imp 7002 89
imp 7003 89
all 7004
imp 7005 89
imp 7006 89
all 7007
imp 7008 89
+ 1045 267
* 59 7010
= 7011 17
imp 7012 89
imp 417 7013
imp 7014 89
imp 7015 89
imp 7009 7016
imp 7017 89
imp 7018 89
imp 6985 7019
imp 7020 89
imp 7021 89
imp 6950 7022
imp 7023 89
imp 7024 89
all 7025
imp 7026 89
imp 7027 89
all 7028
imp 7029 89
imp 7030 89
all 7031
imp 7032 89
imp 7033 89
all 7034
imp 7035 89
imp 6948 7036
imp 7037 89
imp 6944 7038
imp 7039 89
imp 6472 7040
imp 6937 7041
imp 3792 7042
imp 3163 7043
imp 6913 7044
all 7045
all 7046
+ 2754 1
= 7048 1486
imp 7049 89
all 7050
imp 7051 89
= 6502 0
imp 7052 7053
= 5444 1167
imp 7055 89
all 7056
imp 7057 89
+ 2746 112
= 7059 3128
= 169 5850
imp 7061 89
all 7062
imp 7063 89
imp 7064 306
all 7065
all 7066
s 5626
* 7068 5
s 7069
= 311 7070
imp 7071 89
all 7072
imp 7073 89
* 1 7070
+ 7075 248
= 17 7076
imp 7077 89
all 7078
imp 7079 89
imp 7080 89
imp 7074 7081
imp 7082 89
imp 7083 89
imp 7067 7084
imp 7085 89
imp 7086 89
imp 266 7087
imp 7088 89
imp 7089 89
all 7090
imp 7091 89
imp 7092 89
all 7093
imp 7094 89
= 350 6960
imp 7096 89
all 7097
imp 7098 89
+ 6965 127
= 17 7100
imp 7101 89
all 7102
imp 7103 89
imp 7104 89
imp 7099 7105
imp 7106 89
imp 7107 89
imp 6957 7108
imp 7109 89
imp 7110 89
imp 266 7111
imp 7112 89
imp 7113 89
all 7114
imp 7115 89
imp 7116 89
all 7117
imp 7118 89
+ 1166 1045
* 59 7120
= 7121 17
imp 7122 89
imp 417 7123
imp 7124 89
imp 7125 89
imp 7119 7126
imp 7127 89
imp 7128 89
imp 7095 7129
imp 7130 89
imp 7131 89
imp 7060 7132
imp 7133 89
imp 7134 89
all 7135
imp 7136 89
imp 7137 89
all 7138
imp 7139 89
imp 7140 89
all 7141
imp 7142 89
imp 7143 89
all 7144
imp 7145 89
imp 7058 7146
imp 7147 89
imp 7054 7148
imp 7149 89
imp 6504 7150
imp 417 7151
imp 3951 7152
imp 3336 7153
imp 3985 7154
all 7155
all 7156
all 7157
+ 3136 1
= 7159 1167
imp 7160 89
all 7161
imp 7162 89
imp 7163 1112
= 5604 1130
imp 7165 89
all 7166
imp 7167 89
+ 3128 112
= 7169 3301
= 169 5953
imp 7171 89
all 7172
imp 7173 89
imp 7174 306
all 7175
all 7176
s 5739
* 7178 5
s 7179
= 311 7180
imp 7181 89
all 7182
imp 7183 89
* 1 7180
+ 7185 248
= 17 7186
imp 7187 89
all 7188
imp 7189 89
imp 7190 89
imp 7184 7191
imp 7192 89
imp 7193 89
imp 7177 7194
imp 7195 89
imp 7196 89
imp 266 7197
imp 7198 89
imp 7199 89
all 7200
imp 7201 89
imp 7202 89
all 7203
imp 7204 89
= 350 7070
imp 7206 89
all 7207
imp 7208 89
+ 7075 127
= 17 7210
imp 7211 89
all 7212
imp 7213 89
imp 7214 89
imp 7209 7215
imp 7216 89
imp 7217 89
imp 7067 7218
imp 7219 89
imp 7220 89
imp 266 7221
imp 7222 89
imp 7223 89
all 7224
imp 7225 89
imp 7226 89
all 7227
imp 7228 89
imp 7229 1200
imp 7230 89
imp 7231 89
imp 7205 7232
imp 7233 89
imp 7234 89
imp 7170 7235
imp 7236 89
imp 7237 89
all 7238
imp 7239 89
imp 7240 89
all 7241
imp 7242 89
imp 7243 89
all 7244
imp 7245 89
imp 7246 89
all 7247
imp 7248 89
imp 7168 7249
imp 7250 89
imp 7164 7251
imp 7252 89
imp 1106 7253
imp 417 7254
imp 6712 7255
imp 4160 7256
imp 6688 7257
all 7258
all 7259
all 7260
all 7261
= 1043 1130
+ 3309 1
= 7264 389
imp 7265 89
all 7266
imp 7267 89
imp 7268 1112
= 1114 2746
imp 7270 89
all 7271
imp 7272 89
= 1119 4125
s 5842
= 169 7275
imp 7276 89
all 7277
imp 7278 89
imp 7279 306
all 7280
all 7281
s 5850
* 7283 5
s 7284
= 311 7285
imp 7286 89
all 7287
imp 7288 89
* 1 7285
+ 7290 248
= 17 7291
imp 7292 89
all 7293
imp 7294 89
imp 7295 89
imp 7289 7296
imp 7297 89
imp 7298 89
imp 7282 7299
imp 7300 89
imp 7301 89
imp 266 7302
imp 7303 89
imp 7304 89
all 7305
imp 7306 89
imp 7307 89
all 7308
imp 7309 89
imp 7310 1203
imp 7311 89
imp 7312 89
imp 7274 7313
imp 7314 89
imp 7315 89
all 7316
imp 7317 89
imp 7318 89
all 7319
imp 7320 89
imp 7321 89
all 7322
imp 7323 89
imp 7324 89
all 7325
imp 7326 89
imp 7273 7327
imp 7328 89
imp 7269 7329
imp 7330 89
imp 1106 7331
imp 417 7332
imp 1104 7333
imp 6850 7334
imp 7263 7335
all 7336
all 7337
all 7338
all 7339
all 7340
spec 1235 352 2089
spec 7341 390 7342
spec 7262 247 7343
spec 7158 310 7344
spec 7047 6536 7345
spec 6911 391 7346
spec 6748 6533 7347
= 6621 1
+ 390 248
s 7350
+ 352 389
s 7352
= 7353 193
refl 7351
law 7355
subst 7354 7350 351 2089 7356
+ 248 389
+ 51 7358
+ 51 7359
= 1 7353
= 7353 1
+ 7359 51
+ 389 351
+ 51 7364
+ 7365 51
= 7366 1
+ 7358 51
+ 51 7368
+ 7364 51
+ 51 7370
= 7371 470
= 7370 1
+ 51 389
+ 248 7374
+ 389 470
+ 51 1114
= 7376 7377
+ 351 8
+ 5 3862
= 7379 7380
all 7381
spec 34 248 2089
spec 7382 51 7383
spec 7378 389 7384
+ 389 51
+ 248 7386
+ 351 51
+ 389 7388
= 7389 1114
+ 1 351
= 3862 7391
spec 15 389 2089
spec 7392 51 7393
refl 7387
law 7395
subst 7390 7386 7374 7394 7396
+ 7364 1
+ 389 3862
= 7398 7399
+ 351 5
+ 7401 1
= 7402 7379
all 7403
spec 23 248 2089
spec 7404 389 7405
spec 7400 51 7406
subst 7373 7387 7375 7397 7407
subst 7373 7375 7359 7385 7408
refl 7369
law 7410
subst 7372 7368 7359 7409 7411
+ 7365 1
+ 51 7398
= 7413 7414
+ 2258 1
+ 51 8
= 7416 7417
all 7418
spec 23 51 2089
spec 7419 7358 7420
spec 7415 51 7421
subst 7367 7369 7360 7412 7422
s 7359
= 1 7366
+ 7359 0
s 7426
+ 7365 0
s 7428
= 7429 193
add0 7359
law 7431
refl 7427
law 7433
subst 7430 7426 7359 7432 7434
addS 7359 0
law 7436
subst 7367 7427 7424 7435 7437
refl 7363
law 7439
subst 7425 7363 7424 7438 7440
= 7352 1
+ 7374 248
+ 51 351
+ 7444 389
= 7445 1
+ 51 2170
+ 51 6470
= 7448 470
spec 7392 248 7393
refl 7447
law 7451
subst 7449 2170 7358 7450 7452
+ 7444 1
+ 51 3862
= 7454 7455
spec 7419 389 7420
spec 7456 248 7457
subst 7446 7447 7359 7453 7458
+ 1 389
= 7352 7460
= 352 1
= 1 7388
= 7388 1
+ 389 0
s 7465
+ 351 0
s 7467
= 7468 193
add0 389
law 7470
refl 7466
law 7472
subst 7469 7465 389 7471 7473
addS 389 0
law 7475
subst 7464 7466 390 7474 7476
refl 7386
law 7478
subst 7463 7386 390 7477 7479
subst 7462 7386 7374 7394 7480
refl 7350
law 7482
subst 7461 390 7374 7481 7483
subst 7442 7443 7359 7459 7484
subst 7354 7350 7359 7485 7356
subst 7362 7424 7363 7441 7486
subst 7362 7363 7360 7423 7487
subst 7361 7351 7360 7488 7356
+ 51 248
+ 7374 7490
+ 7444 7374
= 7492 1
+ 389 7490
+ 51 7494
+ 351 7374
+ 51 7496
= 7497 470
= 7496 1
+ 351 470
= 7500 7455
+ 312 8
+ 5 5247
= 7502 7503
all 7504
spec 34 389 2089
spec 7505 51 7506
spec 7501 248 7507
subst 7499 7447 7359 7453 7508
refl 7495
law 7510
subst 7498 7494 7359 7509 7511
spec 7456 7490 7457
subst 7493 7495 7360 7512 7513
+ 7374 310
+ 7444 390
= 7516 7454
= 390 1
+ 248 51
= 1114 7460
spec 15 248 2089
spec 7520 51 7521
= 1 7386
= 7386 1
+ 248 0
s 7525
= 7466 193
add0 248
law 7528
refl 7526
law 7530
subst 7527 7525 248 7529 7531
addS 248 0
law 7533
subst 7524 7526 310 7532 7534
refl 7519
law 7536
subst 7523 7519 310 7535 7537
subst 7518 7519 7490 7522 7538
refl 7515
law 7540
subst 7517 310 7490 7539 7541
+ 1 390
= 6621 7543
refl 6619
law 7545
subst 7544 390 7374 7481 7546
subst 7349 7515 7491 7542 7547
subst 7349 7491 7360 7514 7548
subst 7349 7360 7351 7489 7549
subst 7349 7351 352 7357 7550
mp 6620 7348 7551
= 388 1488
imp 7553 89
all 7554
imp 7555 89
+ 1493 112
= 17 7557
imp 7558 89
all 7559
imp 7560 89
imp 7561 89
imp 7556 7562
imp 7563 89
imp 7564 89
imp 1485 7565
imp 7566 89
imp 7567 89
imp 266 7568
imp 7569 89
imp 7570 89
all 7571
imp 7572 89
imp 7573 89
all 7574
imp 7575 89
* 1486 112
s 7577
+ 7578 1
= 7579 1670
imp 7580 89
all 7581
imp 7582 89
+ 1675 7577
= 17 7584
imp 7585 89
all 7586
imp 7587 89
imp 7588 89
imp 7583 7589
imp 7590 89
imp 7591 89
imp 1667 7592
imp 7593 89
imp 7594 89
imp 266 7595
imp 7596 89
imp 7597 89
all 7598
imp 7599 89
imp 7600 89
all 7601
imp 7602 89
imp 7576 7603
spec 1037 351 2089
spec 7604 17 7605
mp 1806 7606 2089
mp 6618 7552 7607
* 1521 112
s 7609
+ 7610 1
= 7611 1599
imp 7612 89
all 7613
imp 7614 89
+ 1604 7609
= 17 7616
imp 7617 89
all 7618
imp 7619 89
imp 7620 89
imp 7615 7621
imp 7622 89
imp 7623 89
imp 1596 7624
imp 7625 89
imp 7626 89
imp 266 7627
imp 7628 89
imp 7629 89
all 7630
imp 7631 89
imp 7632 89
all 7633
imp 7634 89
imp 5061 7635
spec 1037 389 2089
spec 7636 5 7637
mp 1830 7638 2089
mp 6591 7608 7639
* 1053 112
s 7641
+ 7642 1
= 7643 1933
imp 7644 89
all 7645
imp 7646 89
+ 1938 7641
= 17 7648
imp 7649 89
all 7650
imp 7651 89
imp 7652 89
imp 7647 7653
imp 7654 89
imp 7655 89
imp 1930 7656
imp 7657 89
imp 7658 89
imp 266 7659
imp 7660 89
imp 7661 89
all 7662
imp 7663 89
imp 7664 89
all 7665
imp 7666 89
imp 5596 7667
spec 1037 248 2089
spec 7668 1 7669
mp 5011 7670 2089
mp 6564 7640 7671
* 6536 391
* 7673 1696
= 7674 1
* 5 6533
* 7676 127
* 390 7677
* 391 1
* 7679 112
* 310 7680
+ 7678 7681
* 17 391
* 7683 248
* 352 7684
* 6536 5
* 7686 127
* 390 7687
+ 7685 7688
= 7689 1
* 390 17
* 310 17
+ 7691 7692
* 352 112
* 390 112
+ 7694 7695
* 193 112
= 7696 7697
= 1 312
= 1 7352
subst 7700 7350 351 2089 7483
refl 351
law 7702
subst 7699 351 7350 7701 7703
= 7696 1
+ 5133 5157
+ 17 7706
+ 17 7707
* 7351 17
* 7353 112
= 1 7710
= 7710 1
* 7360 17
+ 51 7365
* 7714 112
= 7715 1
* 51 17
* 7359 17
+ 7717 7718
* 51 112
* 7365 112
+ 7720 7721
= 7722 1
+ 17 7718
+ 112 7721
= 7725 113
= 7721 1
* 7358 17
+ 7717 7728
* 7364 112
+ 7720 7730
= 7731 1
+ 17 7728
+ 112 7730
= 7734 113
= 7730 1
+ 5143 5170
+ 5145 6212
= 7738 1
+ 5133 5170
* 112 389
+ 7741 6212
+ 7741 1
= 7742 7743
refl 7740
law 7745
subst 7744 5170 5157 6217 7746
+ 1 6212
= 7738 7748
refl 7737
law 7750
subst 7749 5143 5133 5151 7751
subst 7739 7740 7706 7747 7752
* 7364 1
+ 5121 5120
= 7754 7755
* 7401 1
+ 5120 59
= 7757 7758
all 7759
spec 80 248 2089
spec 7760 389 7761
spec 7756 17 7762
subst 7736 7737 7706 7753 7763
refl 7733
law 7765
subst 7735 7728 7706 7764 7766
+ 1 7730
= 7731 7768
spec 56 17 2089
refl 7729
law 7771
subst 7769 7717 17 7770 7772
subst 7732 7733 7707 7767 7773
* 7365 1
+ 55 7754
= 7775 7776
* 2258 1
+ 55 59
= 7778 7779
all 7780
spec 80 51 2089
spec 7781 7358 7782
spec 7777 17 7783
subst 7727 7729 7707 7774 7784
refl 7724
law 7786
subst 7726 7718 7707 7785 7787
+ 1 7721
= 7722 7789
refl 7719
law 7791
subst 7790 7717 17 7770 7792
subst 7723 7724 7708 7788 7793
* 7714 1
+ 55 7775
= 7795 7796
spec 7781 7359 7782
spec 7797 17 7798
subst 7716 7719 7708 7794 7799
= 7710 5172
refl 7709
law 7802
subst 7801 7351 7360 7488 7803
subst 7712 7713 7708 7800 7804
subst 7711 7709 7708 7805 7803
+ 17 5157
+ 17 5133
+ 7807 7808
* 112 351
+ 112 7810
+ 112 7741
+ 7811 7812
= 7813 1
+ 5157 7808
+ 17 7815
+ 7810 7812
+ 112 7817
= 7818 113
= 7817 1
+ 5157 5133
+ 17 7821
+ 7810 7741
+ 112 7823
= 7824 113
+ 7810 1
+ 1 7810
= 7826 7827
spec 15 5157 2089
spec 7828 5133 7829
refl 7822
law 7831
subst 7825 7821 7706 7830 7832
+ 7810 113
+ 112 7826
= 7834 7835
* 127 312
+ 7837 8
+ 7837 1
+ 5 7839
= 7838 7840
all 7841
spec 34 5157 2089
spec 7842 17 7843
spec 7836 5133 7844
subst 7820 7822 7707 7833 7845
refl 7816
law 7847
subst 7819 7815 7707 7846 7848
+ 7811 1
= 7850 7835
+ 127 5
+ 7852 1
+ 127 8
= 7853 7854
all 7855
spec 23 17 2089
spec 7856 5157 7857
spec 7851 7808 7858
subst 7814 7816 7708 7849 7859
+ 7807 7692
+ 7811 7695
= 7862 7850
= 7695 1
* 7490 17
* 7374 112
= 7866 1
+ 7717 5143
+ 7720 5145
= 7869 1
+ 17 5143
+ 112 5145
= 7872 113
refl 7871
law 7874
subst 7873 5143 5133 5151 7875
+ 1 5145
= 7869 7877
refl 7868
law 7879
subst 7878 7717 17 7770 7880
subst 7870 7871 7808 7876 7881
* 7374 1
+ 55 5121
= 7883 7884
spec 7781 248 7782
spec 7885 17 7886
subst 7867 7868 7808 7882 7887
= 7695 5172
refl 7692
law 7890
subst 7889 310 7490 7539 7891
subst 7864 7865 7808 7888 7892
refl 7861
law 7894
subst 7863 7692 7808 7893 7895
+ 1 7695
= 7696 7897
= 7694 1
* 7374 17
* 7444 112
= 7901 1
+ 7717 5170
+ 7720 6212
= 7904 1
+ 17 5170
+ 112 6212
= 7907 113
refl 7906
law 7909
subst 7908 5170 5157 6217 7910
= 7904 7748
refl 7903
law 7913
subst 7912 7717 17 7770 7914
subst 7905 7906 7807 7911 7915
* 7444 1
+ 55 5120
= 7917 7918
spec 7781 389 7782
spec 7919 17 7920
subst 7902 7903 7807 7916 7921
= 7694 5172
refl 7691
law 7924
subst 7923 390 7374 7481 7925
subst 7899 7900 7807 7922 7926
refl 7693
law 7928
subst 7898 7691 7807 7927 7929
subst 7705 7861 7809 7896 7930
subst 7705 7809 7708 7860 7931
subst 7705 7708 7709 7806 7932
subst 7698 7350 351 7704 7933
* 352 1
+ 7935 7688
= 7936 7696
= 1 7684
+ 389 310
= 7939 351
imp 3860 1112
imp 3236 4884
imp 7942 89
imp 7943 89
imp 3868 7944
imp 7945 89
imp 7946 89
all 7947
imp 7948 89
imp 7949 89
all 7950
imp 7951 89
imp 7952 89
all 7953
imp 7954 89
imp 7955 89
all 7956
imp 7957 89
imp 3866 7958
imp 7959 89
imp 7941 7960
imp 7961 89
+ 351 390
= 7963 312
* 70 248
= 7965 112
imp 6673 7966
imp 1806 7967
imp 5239 7968
imp 7964 7969
imp 5307 7970
+ 312 352
= 7972 341
= 2922 127
imp 6801 7974
imp 2220 7975
imp 5436 7976
imp 7973 7977
imp 5410 7978
all 7979
+ 341 313
= 7981 267
imp 6937 3626
imp 1194 7983
imp 1157 7984
imp 7982 7985
imp 5546 7986
all 7987
all 7988
imp 417 1196
imp 3892 7990
imp 3236 7991
imp 3868 7992
imp 5707 7993
all 7994
all 7995
all 7996
imp 5721 1112
imp 5790 1200
imp 7999 89
imp 8000 89
imp 5766 8001
imp 8002 89
imp 8003 89
imp 5730 8004
imp 8005 89
imp 8006 89
all 8007
imp 8008 89
imp 8009 89
all 8010
imp 8011 89
imp 8012 89
all 8013
imp 8014 89
imp 8015 89
all 8016
imp 8017 89
imp 5728 8018
imp 8019 89
imp 7998 8020
imp 8021 89
imp 5277 1453
imp 4061 8023
imp 5253 8024
imp 8022 8025
all 8026
all 8027
all 8028
all 8029
= 5829 389
imp 8031 89
all 8032
imp 8033 89
imp 8034 1112
= 1114 1158
imp 8036 89
all 8037
imp 8038 89
= 1119 4027
imp 5877 1203
imp 8041 89
imp 8042 89
imp 8040 8043
imp 8044 89
imp 8045 89
all 8046
imp 8047 89
imp 8048 89
all 8049
imp 8050 89
imp 8051 89
all 8052
imp 8053 89
imp 8054 89
all 8055
imp 8056 89
imp 8039 8057
imp 8058 89
imp 8035 8059
imp 8060 89
= 1043 1129
imp 5356 1454
imp 8062 8063
imp 8061 8064
all 8065
all 8066
all 8067
all 8068
all 8069
spec 1463 351 2089
spec 8070 389 8071
spec 8030 127 8072
spec 7997 310 8073
spec 7989 17 8074
spec 7980 5 8075
spec 7971 6533 8076
mp 7962 8077 2089
= 7963 1
subst 7700 7350 7359 7485 7483
= 7963 3862
refl 7939
law 8082
subst 8081 310 7490 7539 8083
subst 8079 7494 7359 7509 8084
subst 8079 7359 7350 8080 8085
subst 8079 7350 351 2089 8086
mp 7940 8078 8087
mp 1806 8088 2089
mp 1830 8089 2089
mp 6564 8090 7671
refl 7677
law 8092
subst 7938 7677 17 8091 8093
* 390 1
+ 7694 8095
= 8096 7696
= 1 7687
= 7350 351
imp 3920 3618
imp 3951 3630
imp 8101 89
imp 8102 89
imp 3236 8103
imp 8104 89
imp 8105 89
imp 3927 8106
imp 8107 89
imp 8108 89
all 8109
imp 8110 89
imp 8111 89
all 8112
imp 8113 89
imp 8114 89
all 8115
imp 8116 89
imp 8117 89
all 8118
imp 8119 89
imp 3925 8120
imp 8121 89
imp 8100 8122
imp 8123 89
= 4016 313
imp 8125 89
all 8126
imp 8127 89
imp 8128 1112
= 3191 341
imp 8130 89
all 8131
imp 8132 89
= 6687 1166
imp 6712 1200
imp 8135 89
imp 8136 89
imp 4061 8137
imp 8138 89
imp 8139 89
imp 8134 8140
imp 8141 89
imp 8142 89
all 8143
imp 8144 89
imp 8145 89
all 8146
imp 8147 89
imp 8148 89
all 8149
imp 8150 89
imp 8151 89
all 8152
imp 8153 89
imp 8133 8154
imp 8155 89
imp 8129 8156
imp 8157 89
= 7352 312
* 6674 127
= 8160 112
imp 5596 8161
imp 6618 8162
imp 5239 8163
imp 8159 8164
imp 8158 8165
= 5308 1053
imp 8167 89
all 8168
imp 8169 89
imp 8170 5245
= 4016 267
imp 8172 89
all 8173
imp 8174 89
= 6814 1129
imp 6874 5283
imp 8177 89
imp 8178 89
imp 5356 8179
imp 8180 89
imp 8181 89
imp 8176 8182
imp 8183 89
imp 8184 89
all 8185
imp 8186 89
imp 8187 89
all 8188
imp 8189 89
imp 8190 89
all 8191
imp 8192 89
imp 8193 89
all 8194
imp 8195 89
imp 8175 8196
imp 8197 89
imp 8171 8198
imp 8199 89
+ 313 351
= 8201 341
= 1549 127
imp 5061 8203
imp 3091 8204
imp 5436 8205
imp 8202 8206
imp 8200 8207
all 8208
= 5444 1521
imp 8210 89
all 8211
imp 8212 89
imp 8213 5313
= 5308 1045
imp 8215 89
all 8216
imp 8217 89
= 6949 1158
imp 7009 5386
imp 8220 89
imp 8221 89
imp 5492 8222
imp 8223 89
imp 8224 89
imp 8219 8225
imp 8226 89
imp 8227 89
all 8228
imp 8229 89
imp 8230 89
all 8231
imp 8232 89
imp 8233 89
all 8234
imp 8235 89
imp 8236 89
all 8237
imp 8238 89
imp 8218 8239
imp 8240 89
imp 8214 8241
imp 8242 89
+ 1053 312
= 8244 267
imp 7576 2923
imp 3792 8246
imp 1157 8247
imp 8245 8248
imp 8243 8249
all 8250
all 8251
= 5604 1486
imp 8253 89
all 8254
imp 8255 89
imp 8256 5449
= 5444 1166
imp 8258 89
all 8259
imp 8260 89
= 7059 1121
imp 7119 5522
imp 8263 89
imp 8264 89
imp 5653 8265
imp 8266 89
imp 8267 89
imp 8262 8268
imp 8269 89
imp 8270 89
all 8271
imp 8272 89
imp 8273 89
all 8274
imp 8275 89
imp 8276 89
all 8277
imp 8278 89
imp 8279 89
all 8280
imp 8281 89
imp 8261 8282
imp 8283 89
imp 8257 8284
imp 8285 89
imp 417 3626
imp 3951 8287
imp 3236 8288
imp 3927 8289
imp 8286 8290
all 8291
all 8292
all 8293
= 5717 1167
imp 8295 89
all 8296
imp 8297 89
imp 8298 1112
= 5604 1129
imp 8300 89
all 8301
imp 8302 89
= 7169 3202
imp 5766 7232
imp 8305 89
imp 8306 89
imp 8304 8307
imp 8308 89
imp 8309 89
all 8310
imp 8311 89
imp 8312 89
all 8313
imp 8314 89
imp 8315 89
all 8316
imp 8317 89
imp 8318 89
all 8319
imp 8320 89
imp 8303 8321
imp 8322 89
imp 8299 8323
imp 8324 89
imp 6712 1453
imp 4061 8326
imp 8134 8327
imp 8325 8328
all 8329
all 8330
all 8331
all 8332
spec 8070 390 8071
spec 8333 112 8334
spec 8294 248 8335
spec 8252 17 8336
spec 8209 391 8337
spec 8166 1 8338
mp 8124 8339 2089
mp 8099 8340 2089
mp 1806 8341 2089
mp 6591 8342 7639
mp 5011 8343 2089
refl 7680
law 8345
subst 8098 7680 17 8344 8346
subst 8097 17 7680 8347 7929
subst 7937 17 7677 8094 8348
subst 7690 7693 6536 7934 8349
* 5 112
* 1 8351
* 112 248
* 5 8353
* 1 8354
* 248 389
* 112 8356
* 5 8357
* 1 8358
* 5 7741
* 1 8360
* 5 127
* 1 8362
* 127 248
* 5 8364
* 1 8365
* 127 8356
* 5 8367
* 1 8368
* 127 389
* 5 8370
* 1 8371
+ 8369 8372
+ 8366 8373
+ 8363 8374
+ 8361 8375
+ 8359 8376
+ 8355 8377
+ 8352 8378
= 1 7689
+ 8359 8361
+ 8355 8381
+ 8352 8382
+ 8375 8383
* 17 8356
* 5 8385
* 389 351
* 248 8387
* 17 8388
* 5 8389
* 248 351
* 17 8391
* 5 8392
+ 8390 8393
+ 8386 8394
+ 5134 8395
* 17 127
* 5 8397
* 17 8370
* 5 8399
* 127 8387
* 17 8401
* 5 8402
* 127 351
* 17 8404
* 5 8405
+ 8403 8406
+ 8400 8407
+ 8398 8408
+ 8396 8409
= 8410 1
+ 8361 8374
+ 8359 8412
+ 8355 8413
+ 8352 8414
+ 8363 8415
+ 8406 8395
+ 8403 8417
+ 8400 8418
+ 8398 8419
+ 5134 8420
= 8421 1
+ 8363 8414
+ 8352 8423
+ 5134 8419
+ 8398 8425
+ 8398 1
= 8426 8427
= 8425 1
+ 8363 8413
+ 8355 8430
+ 5134 8418
+ 8400 8432
+ 8400 1
= 8433 8434
= 8432 1
+ 8363 8412
+ 8359 8437
+ 5134 8417
+ 8403 8439
+ 8403 1
= 8440 8441
+ 8406 1
+ 5134 8443
+ 5134 1
+ 8406 8445
= 8444 8446
* 17 7741
+ 8448 8
+ 8448 1
+ 5 8450
= 8449 8451
all 8452
spec 34 8363 2089
spec 8453 8361 8454
spec 8447 8374 8455
refl 8438
law 8457
subst 8442 8437 8376 8456 8458
+ 5134 8441
+ 8403 8445
= 8460 8461
spec 8453 8359 8454
spec 8462 8412 8463
subst 8436 8438 8377 8459 8464
refl 8431
law 8466
subst 8435 8430 8377 8465 8467
+ 5134 8434
+ 8400 8445
= 8469 8470
spec 8453 8355 8454
spec 8471 8413 8472
subst 8429 8431 8378 8468 8473
refl 8424
law 8475
subst 8428 8423 8378 8474 8476
+ 5134 8427
+ 8398 8445
= 8478 8479
spec 8453 8352 8454
spec 8480 8414 8481
subst 8422 8424 8379 8477 8482
+ 8374 8383
+ 8363 8484
+ 8395 8409
+ 5134 8486
= 8487 8445
= 8486 1
+ 8361 8373
+ 8359 8490
+ 8355 8491
+ 8352 8492
+ 8366 8493
+ 8406 8394
+ 8403 8495
+ 8400 8496
+ 8398 8497
+ 8386 8498
= 8499 1
+ 8366 8492
+ 8352 8501
+ 8386 8497
+ 8398 8503
= 8504 8427
= 8503 1
+ 8366 8491
+ 8355 8507
+ 8386 8496
+ 8400 8509
= 8510 8434
= 8509 1
+ 8366 8490
+ 8359 8513
+ 8386 8495
+ 8403 8515
= 8516 8441
+ 8386 8443
+ 8386 1
+ 8406 8519
= 8518 8520
* 112 8387
* 17 8522
+ 8523 8
+ 8523 1
+ 5 8525
= 8524 8526
all 8527
spec 34 8366 2089
spec 8528 8361 8529
spec 8521 8373 8530
refl 8514
law 8532
subst 8517 8513 8412 8531 8533
+ 8386 8441
+ 8403 8519
= 8535 8536
spec 8528 8359 8529
spec 8537 8490 8538
subst 8512 8514 8413 8534 8539
refl 8508
law 8541
subst 8511 8507 8413 8540 8542
+ 8386 8434
+ 8400 8519
= 8544 8545
spec 8528 8355 8529
spec 8546 8491 8547
subst 8506 8508 8414 8543 8548
refl 8502
law 8550
subst 8505 8501 8414 8549 8551
+ 8386 8427
+ 8398 8519
= 8553 8554
spec 8528 8352 8529
spec 8555 8492 8556
subst 8500 8502 8415 8552 8557
+ 8373 8383
+ 8366 8559
+ 8394 8409
+ 8386 8561
= 8562 8519
= 8561 1
+ 8361 8372
+ 8359 8565
+ 8355 8566
+ 8352 8567
+ 8369 8568
+ 8406 8393
+ 8403 8570
+ 8400 8571
+ 8398 8572
+ 8390 8573
= 8574 1
+ 8369 8567
+ 8352 8576
+ 8390 8572
+ 8398 8578
= 8579 8427
= 8578 1
+ 8369 8566
+ 8355 8582
+ 8390 8571
+ 8400 8584
= 8585 8434
= 8584 1
+ 8369 8565
+ 8359 8588
+ 8390 8570
+ 8403 8590
= 8591 8441
+ 8390 8443
+ 8390 1
+ 8406 8594
= 8593 8595
* 351 312
* 389 8597
* 112 8598
* 17 8599
+ 8600 8
+ 8600 1
+ 5 8602
= 8601 8603
all 8604
spec 34 8369 2089
spec 8605 8361 8606
spec 8596 8372 8607
refl 8589
law 8609
subst 8592 8588 8490 8608 8610
+ 8390 8441
+ 8403 8594
= 8612 8613
spec 8605 8359 8606
spec 8614 8565 8615
subst 8587 8589 8491 8611 8616
refl 8583
law 8618
subst 8586 8582 8491 8617 8619
+ 8390 8434
+ 8400 8594
= 8621 8622
spec 8605 8355 8606
spec 8623 8566 8624
subst 8581 8583 8492 8620 8625
refl 8577
law 8627
subst 8580 8576 8492 8626 8628
+ 8390 8427
+ 8398 8594
= 8630 8631
spec 8605 8352 8606
spec 8632 8567 8633
subst 8575 8577 8493 8629 8634
+ 8372 8383
+ 8369 8636
+ 8393 8409
+ 8390 8638
= 8639 8594
= 8638 1
+ 8372 8382
+ 8352 8642
+ 8393 8408
+ 8398 8644
= 8645 8427
= 8644 1
+ 8372 8381
+ 8355 8648
+ 8393 8407
+ 8400 8650
= 8651 8434
= 8650 1
+ 8372 8361
+ 8359 8654
+ 8393 8406
+ 8403 8656
= 8657 8441
+ 8393 1
+ 1 8393
= 8659 8660
spec 15 8372 2089
spec 8661 8361 8662
refl 8655
law 8664
subst 8658 8654 8565 8663 8665
+ 8393 8441
+ 8403 8659
= 8667 8668
* 389 312
* 112 8670
* 17 8671
+ 8672 8
+ 8672 1
+ 5 8674
= 8673 8675
all 8676
spec 34 8372 2089
spec 8677 8359 8678
spec 8669 8361 8679
subst 8653 8655 8566 8666 8680
refl 8649
law 8682
subst 8652 8648 8566 8681 8683
+ 8393 8434
+ 8400 8659
= 8685 8686
spec 8677 8355 8678
spec 8687 8381 8688
subst 8647 8649 8567 8684 8689
refl 8643
law 8691
subst 8646 8642 8567 8690 8692
+ 8393 8427
+ 8398 8659
= 8694 8695
spec 8677 8352 8678
spec 8696 8382 8697
subst 8641 8643 8568 8693 8698
refl 8637
law 8700
subst 8640 8636 8568 8699 8701
+ 8394 1
+ 8390 8659
= 8703 8704
+ 8600 5
+ 8706 1
= 8707 8601
all 8708
spec 23 8369 2089
spec 8709 8372 8710
spec 8705 8383 8711
subst 8564 8637 8569 8702 8712
subst 8564 8569 8493 8635 8713
refl 8560
law 8715
subst 8563 8559 8493 8714 8716
+ 8395 1
+ 8386 8703
= 8718 8719
+ 8523 5
+ 8721 1
= 8722 8524
all 8723
spec 23 8366 2089
spec 8724 8373 8725
spec 8720 8383 8726
subst 8489 8560 8494 8717 8727
subst 8489 8494 8415 8558 8728
refl 8485
law 8730
subst 8488 8484 8415 8729 8731
+ 8396 1
+ 5134 8718
= 8733 8734
+ 8448 5
+ 8736 1
= 8737 8449
all 8738
spec 23 8363 2089
spec 8739 8374 8740
spec 8735 8383 8741
subst 8411 8485 8416 8732 8742
subst 8411 8416 8379 8483 8743
+ 8375 7681
+ 8396 7688
= 8746 8733
= 7688 1
+ 8352 8361
* 7490 8749
+ 8398 8406
* 7374 8751
= 8752 1
+ 8355 8359
+ 8749 8754
+ 8400 8403
+ 8751 8756
= 8757 1
+ 8361 8754
+ 8352 8759
+ 8406 8756
+ 8398 8761
= 8762 8427
= 8761 1
+ 8361 8359
+ 8355 8765
+ 8406 8403
+ 8400 8767
= 8768 8434
+ 1 8406
= 8443 8770
spec 15 8361 2089
spec 8771 8359 8772
refl 8766
law 8774
subst 8769 8765 8381 8773 8775
+ 8406 8434
+ 8400 8443
= 8777 8778
* 248 312
* 112 8780
* 17 8781
+ 8782 8
+ 8782 1
+ 5 8784
= 8783 8785
all 8786
spec 34 8361 2089
spec 8787 8355 8788
spec 8779 8359 8789
subst 8764 8766 8382 8776 8790
refl 8760
law 8792
subst 8763 8759 8382 8791 8793
+ 8751 1
+ 8398 8443
= 8795 8796
* 17 8353
+ 8798 5
+ 8799 1
+ 8798 8
= 8800 8801
all 8802
spec 23 8352 2089
spec 8803 8361 8804
spec 8797 8754 8805
subst 8758 8760 8383 8794 8806
* 51 8749
* 248 8749
+ 8808 8809
* 51 8751
* 389 8751
+ 8811 8812
= 8813 1
+ 8749 8809
+ 8751 8812
= 8816 8795
= 8812 1
* 248 8352
* 248 8361
+ 8819 8820
* 389 8398
* 389 8406
+ 8822 8823
= 8824 1
+ 8355 8820
+ 8400 8823
= 8827 8434
= 8823 1
* 248 8360
* 1 8830
* 389 8405
* 5 8832
= 8833 59
= 8832 1
* 248 7741
* 5 8836
* 389 8404
* 17 8838
= 8839 70
= 8838 1
* 8353 389
* 8370 1
* 127 5121
= 8843 8844
* 5168 1
* 248 59
= 8846 8847
all 8848
spec 86 112 2089
spec 8849 248 8850
spec 8845 389 8851
* 248 112
* 8853 389
* 389 127
* 8855 351
= 8856 6201
spec 5149 112 5150
refl 8854
law 8859
subst 8857 8853 8353 8858 8860
= 1 8856
* 8855 1
* 127 1
* 389 8864
= 8863 8865
spec 5186 112 5187
spec 8866 389 8867
subst 8862 8854 8836 8868 8860
subst 8841 8854 8842 8861 8869
subst 8841 8842 8357 8852 8870
refl 8837
law 8872
subst 8840 8836 8357 8871 8873
* 5155 7741
spec 5160 7741 5166
* 5168 7741
* 5170 8404
* 1 8404
= 8878 8879
refl 8877
law 8881
subst 8880 5168 5155 5174 8882
= 1 8878
spec 5181 7741 5188
subst 8884 8877 8830 8885 8882
subst 8835 8877 8875 8883 8886
subst 8835 8875 8837 8876 8887
subst 8835 8837 8358 8874 8888
refl 8831
law 8890
subst 8834 8830 8358 8889 8891
* 1 248
* 8893 8360
* 6221 1
* 5 5121
= 8895 8896
spec 86 1 2089
spec 85 248 8898
spec 8897 8360 8899
* 248 1
* 8901 8360
* 6229 8405
* 1 8405
= 8903 8904
spec 5149 1 5150
refl 8902
law 8907
subst 8905 8901 8893 8906 8908
= 1 8903
* 6229 1
* 389 59
= 8911 8912
spec 5186 1 5187
spec 8913 8360 8914
subst 8910 8902 8820 8915 8908
subst 8829 8902 8894 8909 8916
subst 8829 8894 8831 8900 8917
subst 8829 8831 8359 8892 8918
refl 8826
law 8920
subst 8828 8820 8359 8919 8921
+ 1 8823
= 8824 8923
= 8822 1
* 248 8351
* 1 8926
* 389 8397
* 5 8928
= 8929 59
= 8928 1
* 5 8853
* 17 8855
= 8933 70
refl 8932
law 8935
subst 8934 8853 8353 8858 8936
* 5155 112
spec 5160 112 5166
* 5168 112
* 5170 127
* 1 127
= 8941 8942
refl 8940
law 8944
subst 8943 5168 5155 5174 8945
= 1 8941
spec 5181 112 5188
subst 8947 8940 8926 8948 8945
subst 8931 8940 8938 8946 8949
subst 8931 8938 8932 8939 8950
subst 8931 8932 8354 8937 8951
refl 8927
law 8953
subst 8930 8926 8354 8952 8954
* 8893 8351
spec 8897 8351 8899
* 8901 8351
* 6229 8397
* 1 8397
= 8959 8960
refl 8958
law 8962
subst 8961 8901 8893 8906 8963
= 1 8959
spec 8913 8351 8914
subst 8965 8958 8819 8966 8963
subst 8925 8958 8956 8964 8967
subst 8925 8956 8927 8957 8968
subst 8925 8927 8355 8955 8969
refl 8821
law 8971
subst 8924 8819 8355 8970 8972
subst 8825 8826 8754 8922 8973
* 389 8427
+ 8822 5121
= 8975 8976
* 351 8
+ 5182 5120
= 8978 8979
all 8980
spec 74 248 2089
spec 8981 8352 8982
spec 8977 8361 8983
subst 8818 8821 8754 8974 8984
refl 8815
law 8986
subst 8817 8809 8754 8985 8987
+ 1 8812
= 8813 8989
= 8811 1
* 51 8352
* 51 8361
+ 8992 8993
* 51 8398
* 51 8406
+ 8995 8996
= 8997 1
+ 8352 8993
+ 8398 8996
= 9000 8427
spec 56 8361 2089
refl 8999
law 9003
subst 9001 8993 8361 9002 9004
+ 1 8996
= 8997 9006
spec 56 8352 2089
refl 8994
law 9009
subst 9007 8992 8352 9008 9010
subst 8998 8999 8749 9005 9011
* 51 8427
+ 8995 55
= 9013 9014
* 51 8
+ 252 55
= 9016 9017
all 9018
spec 74 51 2089
spec 9019 8352 9020
spec 9015 8361 9021
subst 8991 8994 8749 9012 9022
refl 8810
law 9024
subst 8990 8808 8749 9023 9025
subst 8814 8815 8755 8988 9026
spec 7885 8749 7886
subst 8753 8810 8755 9027 9028
subst 8753 8755 8383 8807 9029
* 7490 7680
* 7374 7687
= 9032 7883
= 7687 1
* 1 6221
+ 64 9035
* 9036 112
* 5 6223
+ 5138 9038
* 9039 127
= 9040 1
* 64 112
* 9035 112
+ 9042 9043
* 5138 127
* 9038 127
+ 9045 9046
= 9047 1
+ 8352 9043
+ 8398 9046
= 9050 8427
= 9046 1
* 6221 112
* 1 9053
* 6223 127
* 5 9055
= 9056 59
= 9055 1
* 5 5145
* 351 127
* 17 9060
= 9061 70
spec 6215 112 6216
refl 9059
law 9064
subst 9062 5145 7741 9063 9065
spec 6226 112 6227
subst 9058 9059 8360 9066 9067
refl 9054
law 9069
subst 9057 9053 8360 9068 9070
* 9038 1
* 5 6224
= 9072 9073
spec 85 6221 8898
spec 9074 112 9075
subst 9052 9054 8361 9071 9076
refl 9049
law 9078
subst 9051 9043 8361 9077 9079
+ 1 9046
= 9047 9081
* 5138 1
* 5 70
= 9083 9084
spec 85 5 8898
spec 9085 112 9086
refl 9044
law 9088
subst 9082 9042 8352 9087 9089
subst 9048 9049 8749 9080 9090
* 9039 1
+ 9083 9072
= 9092 9093
+ 5140 5
* 9095 1
+ 5204 59
= 9096 9097
all 9098
spec 80 64 2089
spec 9099 9035 9100
spec 9094 112 9101
subst 9041 9044 8749 9091 9102
= 7687 8942
= 7686 1
+ 5 6221
* 9106 1
+ 17 6223
* 9108 5
= 9109 1
+ 59 8895
* 6223 5
+ 69 9112
= 9113 1
+ 64 8895
+ 5138 9112
+ 5138 1
= 9116 9117
= 9112 1
* 5 5148
* 5 351
* 17 9121
= 9122 1
* 64 389
spec 9085 389 9086
* 69 351
= 9126 6201
* 1 17
= 70 9128
spec 66 5 2089
spec 9129 1 9130
refl 2922
law 9132
subst 9127 59 64 9131 9133
= 1 9126
spec 5164 1 5165
spec 84 389 9136
subst 9135 2922 9120 9137 9133
subst 9123 2922 9124 9134 9138
subst 9123 9124 9035 9125 9139
* 17 5182
= 9141 70
spec 6215 1 6216
refl 8896
law 9144
subst 9142 5121 5148 9143 9145
spec 6226 1 6227
subst 9119 8896 9120 9146 9147
subst 9119 9120 9035 9140 9148
refl 9115
law 9150
subst 9118 8895 9035 9149 9151
+ 1 9112
= 9113 9153
refl 9111
law 9155
subst 9154 59 64 9131 9156
subst 9114 9115 9036 9152 9157
* 9108 1
+ 70 6224
= 9159 9160
* 135 1
+ 492 59
= 9162 9163
all 9164
spec 80 5 2089
spec 9165 6221 9166
spec 9161 1 9167
subst 9110 9111 9036 9158 9168
= 7686 64
= 6536 1
* 7374 5
* 7444 17
= 9173 1
+ 252 6229
+ 7717 6231
= 9176 1
+ 5 6229
+ 17 6231
= 9179 25
refl 9178
law 9181
subst 9180 6229 6221 6234 9182
+ 1 6231
= 9176 9184
spec 56 5 2089
refl 9175
law 9187
subst 9185 252 5 9186 9188
subst 9177 9178 9106 9183 9189
spec 7919 5 7920
subst 9174 9175 9106 9190 9191
= 6536 9128
refl 391
law 9194
subst 9193 390 7374 7481 9195
subst 9171 9172 9106 9192 9196
refl 7679
law 9198
subst 9170 391 9106 9197 9199
subst 9105 9107 9036 9169 9200
subst 9104 7679 9036 9201 8346
subst 9034 9037 8749 9103 9202
refl 9031
law 9204
subst 9033 7680 8749 9203 9205
* 1 7687
= 7688 9207
refl 7681
law 9209
subst 9208 310 7490 7539 9210
subst 8748 9031 8750 9206 9211
subst 8748 8750 8383 9030 9212
refl 8745
law 9214
subst 8747 7681 8383 9213 9215
+ 1 7688
= 7689 9217
= 7685 1
+ 8363 8366
* 7374 9220
+ 5134 8386
* 7444 9222
= 9223 1
+ 9220 8373
+ 9222 1
+ 5134 8519
= 9226 9227
spec 8739 8366 8740
spec 9228 8373 9229
* 51 9220
* 389 9220
+ 9231 9232
* 51 9222
* 351 9222
+ 9234 9235
= 9236 1
+ 9220 9232
+ 9222 9235
= 9239 9226
= 9235 1
+ 8372 8369
spec 8661 8369 8662
* 389 8363
* 389 8366
+ 9244 9245
* 351 5134
* 351 8386
+ 9247 9248
= 9249 1
+ 8372 9245
+ 8393 9248
= 9252 8659
= 9248 1
* 389 8365
* 1 9255
* 351 8385
* 5 9257
= 9258 59
= 9257 1
* 389 8364
* 5 9261
* 351 8356
* 17 9263
= 9264 70
= 9263 1
* 389 248
* 127 9267
* 351 389
* 248 9269
= 9270 8901
spec 6215 248 6216
refl 9268
law 9273
subst 9271 9267 8356 9272 9274
* 8370 248
* 8391 1
* 248 5120
= 9277 9278
all 8913
spec 86 127 2089
spec 9280 389 9281
spec 9279 248 9282
* 8855 248
* 351 248
* 9285 389
= 9286 5148
spec 6215 127 6216
refl 9284
law 9289
subst 9287 8855 8370 9288 9290
= 1 9286
* 9285 1
* 351 8901
= 9293 9294
spec 6246 127 6247
spec 9295 248 9296
subst 9292 9284 9261 9297 9290
subst 9266 9284 9276 9291 9298
subst 9266 9276 9268 9283 9299
subst 9266 9268 8367 9275 9300
refl 9262
law 9302
subst 9265 9261 8367 9301 9303
* 6221 8364
spec 6226 8364 6227
* 6229 8364
* 6231 8356
* 1 8356
= 9308 9309
refl 9307
law 9311
subst 9310 6229 6221 6234 9312
= 1 9308
spec 6241 8364 6248
subst 9314 9307 9255 9315 9312
subst 9260 9307 9305 9313 9316
subst 9260 9305 9262 9306 9317
subst 9260 9262 8368 9304 9318
refl 9256
law 9320
subst 9259 9255 8368 9319 9321
* 5148 8365
* 9121 1
* 5 5120
= 9324 9325
spec 85 389 8898
spec 9326 8365 9327
* 5121 8365
* 5182 8385
* 1 8385
= 9330 9331
refl 9329
law 9333
subst 9332 5121 5148 9143 9334
= 1 9330
spec 6246 1 6247
spec 5185 8365 9337
subst 9336 9329 9245 9338 9334
subst 9254 9329 9323 9335 9339
subst 9254 9323 9256 9328 9340
subst 9254 9256 8369 9322 9341
refl 9251
law 9343
subst 9253 9245 8369 9342 9344
+ 1 9248
= 9249 9346
= 9247 1
* 389 8362
* 1 9349
* 351 5133
* 5 9351
= 9352 59
= 9351 1
* 5 8855
* 17 9285
= 9356 70
refl 9355
law 9358
subst 9357 8855 8370 9288 9359
* 6221 127
spec 6226 127 6227
* 6229 127
* 6231 248
= 9364 8893
refl 9363
law 9366
subst 9365 6229 6221 6234 9367
= 1 9364
spec 6241 127 6248
subst 9369 9363 9349 9370 9367
subst 9354 9363 9361 9368 9371
subst 9354 9361 9355 9362 9372
subst 9354 9355 8371 9360 9373
refl 9350
law 9375
subst 9353 9349 8371 9374 9376
* 5148 8362
spec 9326 8362 9327
* 5121 8362
* 5182 5133
* 1 5133
= 9381 9382
refl 9380
law 9384
subst 9383 5121 5148 9143 9385
= 1 9381
spec 5185 8362 9337
subst 9387 9380 9244 9388 9385
subst 9348 9380 9378 9386 9389
subst 9348 9378 9350 9379 9390
subst 9348 9350 8372 9377 9391
refl 9246
law 9393
subst 9347 9244 8372 9392 9394
subst 9250 9251 9242 9345 9395
* 351 8445
+ 9247 5120
= 9397 9398
* 312 8
* 312 1
+ 6242 9401
= 9400 9402
all 9403
spec 74 389 2089
spec 9404 8363 9405
spec 9399 8366 9406
subst 9241 9246 9242 9396 9407
subst 9241 9242 8373 9243 9408
refl 9238
law 9410
subst 9240 9232 8373 9409 9411
+ 1 9235
= 9236 9413
= 9234 1
* 51 8363
* 51 8366
+ 9416 9417
* 51 5134
* 51 8386
+ 9419 9420
= 9421 1
+ 8363 9417
+ 5134 9420
= 9424 8445
spec 56 8366 2089
refl 9423
law 9427
subst 9425 9417 8366 9426 9428
+ 1 9420
= 9421 9430
spec 56 8363 2089
refl 9418
law 9433
subst 9431 9416 8363 9432 9434
subst 9422 9423 9220 9429 9435
* 51 8445
+ 9419 55
= 9437 9438
spec 9019 8363 9020
spec 9439 8366 9440
subst 9415 9418 9220 9436 9441
refl 9233
law 9443
subst 9414 9231 9220 9442 9444
subst 9237 9238 9225 9412 9445
spec 7919 9220 7920
subst 9224 9233 9225 9446 9447
subst 9224 9225 8375 9230 9448
* 7374 7677
* 7444 7684
= 9451 7917
= 7684 1
* 1 5155
+ 64 9454
* 9455 127
+ 5138 6197
* 9457 248
= 9458 1
* 64 127
* 9454 127
+ 9460 9461
* 6197 248
+ 5203 9463
= 9464 1
+ 8363 9461
+ 5134 9463
= 9467 8445
= 9463 1
* 5155 127
* 1 9470
* 5157 248
* 5 9472
= 9473 59
= 9472 1
* 248 127
* 5 9476
* 17 9267
= 9478 70
spec 5149 127 5150
refl 9477
law 9481
subst 9479 9476 8364 9480 9482
spec 5160 127 5166
subst 9475 9477 8365 9483 9484
refl 9471
law 9486
subst 9474 9470 8365 9485 9487
* 6197 1
* 5 5158
= 9489 9490
spec 85 5155 8898
spec 9491 127 9492
subst 9469 9471 8366 9488 9493
refl 9466
law 9495
subst 9468 9461 8366 9494 9496
+ 1 9463
= 9464 9498
spec 9085 127 9086
refl 9462
law 9501
subst 9499 9460 8363 9500 9502
subst 9465 9466 9220 9497 9503
* 9457 1
+ 9083 9489
= 9505 9506
spec 9099 9454 9100
spec 9507 127 9508
subst 9459 9462 9220 9504 9509
= 7684 8893
= 7683 1
+ 1 8893
* 5 9513
* 17 9106
= 9515 1
* 5 8893
+ 59 9517
* 17 6221
+ 69 9519
= 9520 1
+ 64 9517
+ 5138 9519
= 9523 9117
= 9519 1
* 64 248
spec 9085 248 9086
= 5125 5148
refl 1549
law 9529
subst 9528 59 64 9131 9530
= 1 5125
spec 84 248 9136
subst 9532 1549 9517 9533 9530
subst 9525 1549 9526 9531 9534
subst 9525 9526 9454 9527 9535
refl 9522
law 9537
subst 9524 9517 9454 9536 9538
+ 1 9519
= 9520 9540
refl 9518
law 9542
subst 9541 59 64 9131 9543
subst 9521 9522 9455 9539 9544
* 112 8
+ 148 492
= 9546 9547
all 9548
spec 74 5 2089
spec 9549 1 9550
spec 72 8893 9551
subst 9516 9518 9455 9545 9552
= 7683 70
= 391 1
* 7490 1
= 9172 1
+ 55 8901
= 9175 1
+ 1 8901
= 9178 8
refl 9560
law 9562
subst 9561 8901 8893 8906 9563
+ 1 6229
= 9175 9565
spec 56 1 2089
refl 9558
law 9568
subst 9566 55 1 9567 9569
subst 9559 9560 9513 9564 9570
spec 7885 1 7886
subst 9557 9558 9513 9571 9572
= 391 64
refl 6533
law 9575
subst 9574 310 7490 7539 9576
subst 9555 9556 9513 9573 9577
refl 7676
law 9579
subst 9554 6533 9513 9578 9580
subst 9512 9514 9455 9553 9581
subst 9511 7676 9455 9582 8093
subst 9453 9456 9220 9510 9583
refl 9450
law 9585
subst 9452 7677 9220 9584 9586
* 1 7684
= 7685 9588
refl 7678
law 9590
subst 9589 390 7374 7481 9591
subst 9219 9450 9221 9587 9592
subst 9219 9221 8375 9449 9593
refl 7682
law 9595
subst 9218 7678 8375 9594 9596
subst 7690 8745 8384 9216 9597
subst 7690 8384 8379 8744 9598
subst 8380 7682 8379 9599 9596
* 5 8356
* 1 9601
+ 9602 9035
+ 9454 9603
+ 64 9604
+ 112 127
* 9605 9606
* 17 8387
* 5 9608
+ 9609 9038
+ 6197 9610
+ 5138 9611
+ 127 248
* 9612 9613
= 9614 1
+ 8352 8363
+ 9616 8414
+ 8398 5134
+ 9618 8419
= 9619 1
+ 9618 1
= 9621 8479
spec 8803 8363 8804
spec 9622 8414 9623
subst 9620 8424 8379 8477 9624
* 64 9606
* 9604 9606
+ 9626 9627
* 5138 9613
* 9611 9613
+ 9629 9630
= 9631 1
+ 9616 9627
+ 9618 9630
= 9634 9621
= 9630 1
+ 8355 8366
+ 9637 8491
+ 8400 8386
+ 9639 8496
= 9640 1
+ 9639 1
= 9642 8545
* 112 8391
* 17 9644
+ 9645 5
+ 9646 1
+ 9645 8
= 9647 9648
all 9649
spec 23 8355 2089
spec 9650 8366 9651
spec 9643 8491 9652
subst 9641 8508 8414 8543 9653
* 9454 9606
* 9603 9606
+ 9655 9656
* 6197 9613
* 9610 9613
+ 9658 9659
= 9660 1
+ 9637 9656
+ 9639 9659
= 9663 9642
= 9659 1
+ 8359 8369
+ 9666 8565
+ 8403 8390
+ 9668 8570
= 9669 1
+ 9668 1
= 9671 8613
* 248 8597
* 112 9673
* 17 9674
+ 9675 5
+ 9676 1
+ 9675 8
= 9677 9678
all 9679
spec 23 8359 2089
spec 9680 8369 9681
spec 9672 8565 9682
subst 9670 8589 8491 8611 9683
* 9602 9606
* 9035 9606
+ 9685 9686
* 9609 9613
* 9038 9613
+ 9688 9689
= 9690 1
+ 9666 9686
+ 9668 9689
= 9693 9671
= 9689 1
* 9035 127
+ 9043 9696
* 9038 248
+ 9046 9698
= 9699 1
+ 8361 9696
+ 8406 9698
= 9702 8443
= 9698 1
* 1 9361
* 6223 248
* 5 9706
= 9707 59
= 9706 1
subst 9709 9355 8371 9360 9362
refl 9705
law 9711
subst 9708 9361 8371 9710 9712
spec 9074 127 9075
subst 9704 9705 8372 9713 9714
refl 9701
law 9716
subst 9703 9696 8372 9715 9717
+ 1 9698
= 9699 9719
refl 9697
law 9721
subst 9720 9043 8361 9077 9722
subst 9700 9701 8565 9718 9723
* 9038 128
+ 9046 9072
= 9725 9726
* 112 312
* 17 9728
* 9729 8
* 9729 5
* 9729 1
+ 9731 9732
= 9730 9733
all 9734
spec 74 9035 2089
spec 9735 112 9736
spec 9727 127 9737
subst 9695 9697 8565 9724 9738
refl 9692
law 9740
subst 9694 9686 8565 9739 9741
+ 1 9689
= 9690 9743
= 9688 1
* 9602 112
* 9602 127
+ 9746 9747
* 9609 127
* 9609 248
+ 9749 9750
= 9751 1
+ 8359 9747
+ 8403 9750
= 9754 8441
= 9750 1
* 9601 127
* 1 9757
* 9608 248
* 5 9759
= 9760 59
= 9759 1
* 8356 127
* 5 9763
* 8387 248
* 17 9765
= 9766 70
= 9765 1
* 248 8370
* 389 8391
= 9770 1
* 8364 389
* 8356 1
* 248 5121
= 9773 9774
spec 9280 248 9281
spec 9775 389 9776
* 9476 389
* 9267 351
= 9779 6201
refl 9778
law 9781
subst 9780 9476 8364 9480 9782
= 1 9779
* 9267 1
* 389 8901
= 9785 9786
spec 5186 127 5187
spec 9787 389 9788
subst 9784 9778 9769 9789 9782
subst 9771 9778 9772 9783 9790
subst 9771 9772 8367 9777 9791
* 248 8855
* 389 9285
= 9794 5121
refl 9793
law 9796
subst 9795 8855 8370 9288 9797
* 8387 1
* 389 5120
= 9799 9800
spec 5186 389 5187
spec 9801 127 9802
subst 9768 9793 9769 9798 9803
subst 9768 9769 8367 9792 9804
refl 9764
law 9806
subst 9767 9763 8367 9805 9807
* 9608 1
* 17 9799
= 9809 9810
spec 5164 8356 5165
spec 9811 127 9812
subst 9762 9764 8368 9808 9813
refl 9758
law 9815
subst 9761 9757 8368 9814 9816
* 9609 1
* 5 9809
= 9818 9819
spec 85 9601 8898
spec 9820 127 9821
subst 9756 9758 8369 9817 9822
refl 9753
law 9824
subst 9755 9747 8369 9823 9825
+ 1 9750
= 9751 9827
= 9749 1
* 9601 112
* 1 9830
* 9608 127
* 5 9832
= 9833 59
= 9832 1
* 8356 112
* 5 9836
* 8387 127
* 17 9838
= 9839 70
= 9838 1
* 248 5145
* 389 9060
= 9843 5121
refl 9842
law 9845
subst 9844 5145 7741 9063 9846
spec 9801 112 9802
subst 9841 9842 8836 9847 9848
subst 9841 8836 8357 8871 9849
refl 9837
law 9851
subst 9840 9836 8357 9850 9852
spec 9811 112 9812
subst 9835 9837 8358 9853 9854
refl 9831
law 9856
subst 9834 9830 8358 9855 9857
spec 9820 112 9821
subst 9829 9831 8359 9858 9859
refl 9748
law 9861
subst 9828 9746 8359 9860 9862
subst 9752 9753 9666 9826 9863
* 9609 128
+ 9749 9818
= 9865 9866
* 112 8597
* 17 9868
* 9869 8
* 9869 5
* 9869 1
+ 9871 9872
= 9870 9873
all 9874
spec 74 9602 2089
spec 9875 112 9876
spec 9867 127 9877
subst 9745 9748 9666 9864 9878
refl 9687
law 9880
subst 9744 9685 9666 9879 9881
subst 9691 9692 9667 9742 9882
* 9610 1
+ 9818 9072
= 9884 9885
+ 9869 5
* 9887 1
+ 9872 59
= 9888 9889
all 9890
spec 80 9602 2089
spec 9891 9035 9892
spec 9886 9606 9893
subst 9665 9687 9667 9883 9894
subst 9665 9667 8491 9684 9895
refl 9662
law 9897
subst 9664 9656 8491 9896 9898
+ 1 9659
= 9660 9900
= 9658 1
* 9454 112
+ 9903 9461
* 6197 127
+ 9905 9463
= 9906 1
+ 8355 9461
+ 8400 9463
= 9909 8434
refl 9908
law 9911
subst 9910 9461 8366 9494 9912
= 9906 9498
= 9905 1
* 1 8938
* 5157 127
* 5 9917
= 9918 59
= 9917 1
subst 9920 8932 8354 8937 8939
refl 9916
law 9922
subst 9919 8938 8354 9921 9923
spec 9491 112 9492
subst 9915 9916 8355 9924 9925
refl 9904
law 9927
subst 9914 9903 8355 9926 9928
subst 9907 9908 9637 9913 9929
* 6197 128
+ 9905 9489
= 9931 9932
* 17 7810
* 9934 8
* 9934 5
* 9934 1
+ 9936 9937
= 9935 9938
all 9939
spec 74 9454 2089
spec 9940 112 9941
spec 9933 127 9942
subst 9902 9904 9637 9930 9943
refl 9657
law 9945
subst 9901 9655 9637 9944 9946
subst 9661 9662 9638 9899 9947
* 9611 1
+ 9489 9884
= 9949 9950
+ 9934 5
* 9952 1
+ 9937 59
= 9953 9954
all 9955
spec 80 9454 2089
spec 9956 9603 9957
spec 9951 9606 9958
subst 9636 9657 9638 9948 9959
subst 9636 9638 8414 9654 9960
refl 9633
law 9962
subst 9635 9627 8414 9961 9963
+ 1 9630
= 9631 9965
= 9629 1
+ 9042 9460
+ 9045 5203
= 9969 1
+ 8352 9460
+ 8398 5203
= 9972 8427
refl 9971
law 9974
subst 9973 9460 8363 9500 9975
+ 1 5203
= 9969 9977
refl 9968
law 9979
subst 9978 9042 8352 9087 9980
subst 9970 9971 9616 9976 9981
* 5138 128
+ 9045 9083
= 9983 9984
* 5140 8
* 5140 5
+ 9987 5204
= 9986 9988
all 9989
spec 74 64 2089
spec 9990 112 9991
spec 9985 127 9992
subst 9967 9968 9616 9982 9993
refl 9628
law 9995
subst 9966 9626 9616 9994 9996
subst 9632 9633 9617 9964 9997
* 9612 1
+ 9083 9949
= 9999 10000
spec 9099 9604 9100
spec 10001 9606 10002
subst 9615 9628 9617 9998 10003
subst 9615 9617 8379 9625 10004
* 9605 247
* 9612 1696
= 10007 9999
+ 1 248
= 2190 10009
spec 15 127 2089
spec 10010 112 10011
refl 10006
law 10013
subst 10008 247 9606 10012 10014
* 1 1696
= 7674 10016
= 7673 1
* 9106 9513
* 9108 9106
= 10020 1
+ 9455 9603
+ 9457 1
+ 6197 1
+ 5138 10024
= 10023 10025
+ 9095 1
+ 5140 8
= 10027 10028
all 10029
spec 23 64 2089
spec 10030 9454 10031
spec 10026 9603 10032
* 6221 9513
+ 9514 10034
* 6223 9106
+ 9515 10036
= 10037 1
+ 9455 10034
+ 9457 10036
= 10040 10023
= 10036 1
+ 9035 9602
+ 9038 1
+ 1 9038
= 10044 10045
spec 15 9035 2089
spec 10046 9602 10047
* 6221 8893
+ 8895 10049
* 6223 6221
+ 9112 10051
= 10052 1
+ 9035 10049
+ 9038 10051
= 10055 10044
= 10051 1
* 5 9309
* 5 8387
* 17 10059
= 10060 1
* 64 8356
spec 9085 8356 9086
* 59 8356
* 69 8387
* 1 8387
= 10065 10066
refl 10064
law 10068
subst 10067 59 64 9131 10069
= 1 10065
spec 84 8356 9136
subst 10071 10064 10058 10072 10069
subst 10061 10064 10062 10070 10073
subst 10061 10062 9602 10063 10074
* 389 8893
* 5 10076
* 351 6221
* 17 10078
= 10079 70
= 10078 1
* 1 9267
* 5 9269
= 10083 59
refl 10082
law 10085
subst 10084 9267 8356 9272 10086
* 5148 248
spec 9326 248 9327
* 5121 248
* 5182 389
= 10091 5148
refl 10090
law 10093
subst 10092 5121 5148 9143 10094
= 1 10091
spec 5185 248 9337
subst 10096 10090 10076 10097 10094
subst 10081 10090 10088 10095 10098
subst 10081 10088 10082 10089 10099
subst 10081 10082 9309 10087 10100
refl 10077
law 10102
subst 10080 10076 9309 10101 10103
spec 6226 8893 6227
subst 10057 10077 10058 10104 10105
subst 10057 10058 9602 10075 10106
refl 10054
law 10108
subst 10056 10049 9602 10107 10109
+ 1 10051
= 10052 10111
refl 10050
law 10113
subst 10112 8895 9035 9149 10114
subst 10053 10054 10043 10110 10115
* 6223 8
+ 9112 6224
= 10117 10118
* 9728 8
* 9728 5
* 9728 1
+ 10121 10122
= 10120 10123
all 10124
spec 74 6221 2089
spec 10125 1 10126
spec 10119 8893 10127
subst 10042 10050 10043 10116 10128
subst 10042 10043 9603 10048 10129
refl 10039
law 10131
subst 10041 10034 9603 10130 10132
+ 1 10036
= 10037 10134
refl 10035
law 10136
subst 10135 9514 9455 9553 10137
subst 10038 10039 10022 10133 10138
spec 9161 9513 9167
subst 10021 10035 10022 10139 10140
subst 10021 10022 9605 10033 10141
* 9106 6533
* 9108 391
= 10144 9159
refl 10143
law 10146
subst 10145 6533 9513 9578 10147
* 1 391
= 7673 10149
refl 6534
law 10151
subst 10150 391 9106 9197 10152
subst 10018 10143 10019 10148 10153
subst 10018 10019 9605 10142 10154
refl 6535
law 10156
subst 10017 6534 9605 10155 10157
subst 7675 10006 9607 10015 10158
subst 7675 9607 8379 10005 10159
subst 7675 8379 7682 9600 10160
subst 7675 7682 6536 8350 10161
mp 6537 7672 10162
mp 6532 2089 10163
intro 10164
gen 10165
mp 5013 5014 10166
intro 10167
dne 10168
mp 6500 2089 10169
intro 10170
gen 10171
mp 5013 5014 10172
intro 10173
dne 10174
mp 6467 2089 10175
intro 10176
gen 10177
mp 5013 5014 10178
intro 10179
dne 10180
intro 10181
intro 10182
intro 10183
gen 10184
gen 10185
gen 10186
gen 10187
gen 10188
mp 1734 6442 10189
intro 10190
mp 1221 2089 2089
intro 10192
intro 10193
mp 1223 2089 10194
intro 10195
dne 10196
spec 1116 112 2089
mp 1044 10198 2089
intro 10199
mp 1118 10197 10200
= 5130 112
= 5131 127
* 127 112
* 10204 351
= 10205 248
* 9476 312
= 10207 389
* 9267 341
= 10209 1
= 1 351
= 4016 1132
imp 10212 89
all 10213
imp 10214 89
+ 1137 341
= 17 10216
imp 10217 89
all 10218
imp 10219 89
imp 10220 89
imp 10215 10221
imp 10222 89
imp 10223 89
imp 1128 10224
imp 10225 89
imp 10226 89
imp 266 10227
imp 10228 89
imp 10229 89
all 10230
imp 10231 89
imp 10232 89
all 10233
imp 10234 89
= 5308 3211
imp 10236 89
all 10237
imp 10238 89
+ 3216 267
= 17 10240
imp 10241 89
all 10242
imp 10243 89
imp 10244 89
imp 10239 10245
imp 10246 89
imp 10247 89
imp 3209 10248
imp 10249 89
imp 10250 89
imp 266 10251
imp 10252 89
imp 10253 89
all 10254
imp 10255 89
imp 10256 89
all 10257
imp 10258 89
= 388 3211
imp 10260 89
all 10261
imp 10262 89
+ 3216 112
= 17 10264
imp 10265 89
all 10266
imp 10267 89
imp 10268 89
imp 10263 10269
imp 10270 89
imp 10271 89
imp 3209 10272
imp 10273 89
imp 10274 89
imp 266 10275
imp 10276 89
imp 10277 89
all 10278
imp 10279 89
imp 10280 89
all 10281
imp 10282 89
= 351 1
imp 10283 10284
imp 10259 10285
= 388 4036
imp 10287 89
all 10288
imp 10289 89
+ 4041 112
= 17 10291
imp 10292 89
all 10293
imp 10294 89
imp 10295 89
imp 10290 10296
imp 10297 89
imp 10298 89
imp 4034 10299
imp 10300 89
imp 10301 89
imp 266 10302
imp 10303 89
imp 10304 89
all 10305
imp 10306 89
imp 10307 89
all 10308
imp 10309 89
imp 10310 104
imp 5380 10311
all 10312
spec 1451 267 2089
spec 10313 389 10314
spec 10286 17 10315
mp 10235 10316 2089
mp 1157 10317 2089
refl 389
law 10319
subst 10211 389 17 10318 10320
* 8893 341
= 10322 112
= 1 389
= 3191 1169
imp 10325 89
all 10326
imp 10327 89
+ 1174 312
= 17 10329
imp 10330 89
all 10331
imp 10332 89
imp 10333 89
imp 10328 10334
imp 10335 89
imp 10336 89
imp 1165 10337
imp 10338 89
imp 10339 89
imp 266 10340
imp 10341 89
imp 10342 89
all 10343
imp 10344 89
imp 10345 89
all 10346
imp 10347 89
= 388 1132
imp 10349 89
all 10350
imp 10351 89
+ 1137 112
= 17 10353
imp 10354 89
all 10355
imp 10356 89
imp 10357 89
imp 10352 10358
imp 10359 89
imp 10360 89
imp 1128 10361
imp 10362 89
imp 10363 89
imp 266 10364
imp 10365 89
imp 10366 89
all 10367
imp 10368 89
imp 10369 89
all 10370
imp 10371 89
= 389 1
imp 10372 10373
imp 10235 10374
imp 10283 104
imp 5277 10376
all 10377
spec 1451 341 2089
spec 10378 248 10379
spec 10375 5 10380
mp 10348 10381 2089
mp 1194 10382 2089
refl 248
law 10384
subst 10324 248 5 10383 10385
* 70 341
= 10387 112
= 1 248
= 1107 1523
imp 10390 89
all 10391
imp 10392 89
+ 1528 351
= 17 10394
imp 10395 89
all 10396
imp 10397 89
imp 10398 89
imp 10393 10399
imp 10400 89
imp 10401 89
imp 1520 10402
imp 10403 89
imp 10404 89
imp 266 10405
imp 10406 89
imp 10407 89
all 10408
imp 10409 89
imp 10410 89
all 10411
imp 10412 89
= 3191 1488
imp 10414 89
all 10415
imp 10416 89
+ 1493 312
= 17 10418
imp 10419 89
all 10420
imp 10421 89
imp 10422 89
imp 10417 10423
imp 10424 89
imp 10425 89
imp 1485 10426
imp 10427 89
imp 10428 89
imp 266 10429
imp 10430 89
imp 10431 89
all 10432
imp 10433 89
imp 10434 89
all 10435
imp 10436 89
= 248 1
imp 7576 10438
imp 10437 10439
= 388 1169
imp 10441 89
all 10442
imp 10443 89
+ 1174 112
= 17 10445
imp 10446 89
all 10447
imp 10448 89
imp 10449 89
imp 10444 10450
imp 10451 89
imp 10452 89
imp 1165 10453
imp 10454 89
imp 10455 89
imp 266 10456
imp 10457 89
imp 10458 89
all 10459
imp 10460 89
imp 10461 89
all 10462
imp 10463 89
imp 10464 104
imp 1194 10465
all 10466
spec 1451 351 2089
spec 10467 127 10468
spec 10440 1 10469
mp 10413 10470 2089
imp 744 306
all 10472
all 10473
* 387 5
s 10475
= 350 10476
imp 10477 89
all 10478
imp 10479 89
* 1 10476
+ 10481 127
= 17 10482
imp 10483 89
all 10484
imp 10485 89
imp 10486 89
imp 10480 10487
imp 10488 89
imp 10489 89
imp 10474 10490
imp 10491 89
imp 10492 89
imp 266 10493
imp 10494 89
imp 10495 89
all 10496
imp 10497 89
imp 10498 89
all 10499
imp 10500 89
+ 341 351
= 1119 10502
+ 1 127
+ 1 312
= 10504 10505
= 127 312
imp 10506 10507
= 10009 13
= 248 5
imp 10509 10510
all 10511
spec 46 112 2089
spec 10512 351 10513
spec 10508 341 10514
+ 267 127
= 10516 1
+ 267 312
= 1 10518
refl 10502
law 10520
subst 10519 10502 267 2089 10521
subst 10517 267 10502 10522 2089
mp 10503 10515 10523
subst 10501 112 351 10524 2089
mp 5061 10471 10525
refl 127
law 10527
subst 10389 127 1 10526 10528
subst 10388 1 127 10529 2089
subst 10323 5 248 10386 10530
subst 10210 17 389 10321 10531
intro 10532
mp 1196 2089 2089
intro 10534
intro 10535
mp 1198 2089 10536
intro 10537
dne 10538
mp 1196 10533 10539
intro 10540
mp 417 2089 2089
intro 10542
intro 10543
mp 1198 2089 10544
intro 10545
dne 10546
mp 417 10541 10547
intro 10548
mp 1199 2089 2089
intro 10550
intro 10551
mp 1201 2089 10552
intro 10553
dne 10554
mp 1199 10549 10555
intro 10556
mp 1194 2089 2089
intro 10558
intro 10559
mp 1201 2089 10560
intro 10561
dne 10562
mp 1194 10557 10563
intro 10564
mp 1202 2089 2089
intro 10566
intro 10567
mp 1204 2089 10568
intro 10569
dne 10570
mp 1202 10565 10571
intro 10572
mp 1157 2089 2089
intro 10574
intro 10575
mp 1204 2089 10576
intro 10577
dne 10578
mp 1157 10573 10579
intro 10580
mp 1205 2089 2089
intro 10582
intro 10583
mp 1207 2089 10584
intro 10585
dne 10586
mp 1205 10581 10587
intro 10588
mp 1120 2089 2089
intro 10590
intro 10591
mp 1207 2089 10592
intro 10593
dne 10594
mp 1120 10589 10595
intro 10596
mp 1208 10597 2089
mp 10208 2089 10598
intro 10599
gen 10600
mp 1210 2089 10601
intro 10602
dne 10603
mp 10206 2089 10604
intro 10605
gen 10606
mp 1213 2089 10607
intro 10608
dne 10609
mp 10203 2089 10610
intro 10611
gen 10612
mp 1216 2089 10613
intro 10614
dne 10615
mp 10202 2089 10616
intro 10617
gen 10618
mp 1219 10201 10619
intro 10620
dne 10621
intro 10622
intro 10623
intro 10624
intro 10625
intro 10626
gen 10627
gen 10628
gen 10629
gen 10630
gen 10631
gen 10632
gen 10633
mp 1464 10191 10634
intro 10635
= 350 6351
imp 10637 89
all 10638
imp 10639 89
+ 6356 127
= 17 10641
imp 10642 89
all 10643
imp 10644 89
imp 10645 89
imp 10640 10646
imp 10647 89
imp 10648 89
imp 6349 10649
imp 10650 89
imp 10651 89
imp 266 10652
imp 10653 89
imp 10654 89
all 10655
imp 10656 89
imp 10657 89
all 10658
imp 10659 89
imp 6376 104
imp 10660 10661
all 10662
all 10663
imp 1451 10664
all 10665
imp 1351 104
imp 1292 10667
all 10668
all 10669
ind 1451
spec 1353 5 2089
mp 1292 10672 2089
subst 4338 51 1 6337 10673
intro 10674
intro 10675
gen 10676
gen 10677
mp 10670 10671 10678
= 17 541
imp 10680 89
imp 417 10681
imp 10682 89
imp 10683 89
all 10684
= 169 313
imp 10686 89
all 10687
imp 10688 89
imp 10689 306
all 10690
all 10691
* 2734 5
s 10693
= 388 10694
imp 10695 89
all 10696
imp 10697 89
* 1 10694
+ 10699 112
= 17 10700
imp 10701 89
all 10702
imp 10703 89
imp 10704 89
imp 10698 10705
imp 10706 89
imp 10707 89
imp 10692 10708
imp 10709 89
imp 10710 89
imp 266 10711
imp 10712 89
imp 10713 89
all 10714
imp 10715 89
imp 10716 89
all 10717
imp 10718 89
= 5 799
imp 10720 89
imp 5090 10721
imp 10722 89
imp 10723 89
all 10724
imp 10725 89
imp 10719 10726
spec 1422 17 2089
spec 10727 5 10728
mp 10660 10729 2089
= 17 799
imp 10731 89
imp 5090 10732
imp 10733 89
imp 10734 89
all 10735
= 350 10694
imp 10737 89
all 10738
imp 10739 89
+ 10699 127
= 17 10741
imp 10742 89
all 10743
imp 10744 89
imp 10745 89
imp 10740 10746
imp 10747 89
imp 10748 89
imp 10692 10749
imp 10750 89
imp 10751 89
imp 266 10752
imp 10753 89
imp 10754 89
all 10755
imp 10756 89
imp 10757 89
all 10758
imp 10759 89
= 169 1053
imp 10761 89
all 10762
imp 10763 89
imp 10764 306
all 10765
all 10766
* 3116 5
s 10768
= 388 10769
imp 10770 89
all 10771
imp 10772 89
* 1 10769
+ 10774 112
= 17 10775
imp 10776 89
all 10777
imp 10778 89
imp 10779 89
imp 10773 10780
imp 10781 89
imp 10782 89
imp 10767 10783
imp 10784 89
imp 10785 89
imp 266 10786
imp 10787 89
imp 10788 89
all 10789
imp 10790 89
imp 10791 89
all 10792
imp 10793 89
= 5 6533
imp 10795 89
imp 5011 10796
imp 10797 89
imp 10798 89
all 10799
imp 10800 89
imp 10794 10801
spec 1422 112 2089
spec 10802 5 10803
mp 10760 10804 2089
= 7692 1
mp 10731 2089 2089
intro 10807
intro 10808
mp 10733 2089 10809
intro 10810
dne 10811
subst 3533 17 799 10812 3535
= 7692 6533
imp 5011 4338
imp 340 10815
imp 5596 104
imp 1830 10817
all 10818
spec 10819 5 2089
spec 10816 1 10820
= 112 796
imp 10822 89
imp 379 10823
mp 379 2089 2089
intro 10825
intro 10826
mp 10824 2089 10827
intro 10828
dne 10829
mp 379 10821 10830
mp 5090 2089 2089
intro 10832
intro 10833
mp 10733 2089 10834
intro 10835
dne 10836
mp 5090 10831 10837
refl 796
law 10839
subst 10814 5 1 10838 10840
subst 10806 799 17 10813 10841
mp 10822 2089 2089
intro 10843
intro 10844
mp 10824 2089 10845
intro 10846
dne 10847
subst 5129 796 17 10842 10848
mp 3505 2089 10849
intro 10850
gen 10851
mp 10736 10805 10852
intro 10853
dne 10854
mp 37 2089 10855
intro 10856
gen 10857
mp 10685 10730 10858
intro 10859
dne 10860
intro 10861
intro 10862
gen 10863
gen 10864
intro 10865
gen 10866
mp 10666 10679 10867
mp 1452 10636 10868
intro 10869
imp 10685 89
= 112 799
imp 10872 89
imp 5090 10873
imp 10874 89
imp 10875 89
all 10876
imp 10877 89
s 7692
= 7 10879
imp 10880 89
all 10881
imp 10882 89
* 1 10879
+ 10884 5
= 112 10885
imp 10886 89
all 10887
imp 10888 89
imp 10889 89
imp 10883 10890
imp 10891 89
imp 10892 89
all 10893
= 248 279
imp 10895 89
all 10896
imp 10897 89
imp 10898 89
imp 277 10899
imp 10900 89
imp 10901 89
all 10902
imp 10903 89
all 10904
spec 573 5 2089
spec 10905 1 10906
spec 571 112 10907
= 127 6533
imp 10909 89
imp 5011 10910
imp 10911 89
imp 10912 89
all 10913
imp 10914 89
spec 10913 1 2089
= 127 259
imp 10917 89
all 10918
imp 10919 89
imp 10920 89
imp 257 10921
imp 10922 89
= 389 279
imp 10924 89
all 10925
imp 10926 89
imp 10927 89
imp 277 10928
imp 10929 89
= 389 298
imp 10931 89
all 10932
imp 10933 89
imp 10934 89
imp 296 10935
imp 10936 89
imp 10930 10937
imp 383 10938
all 10939
all 10940
= 169 392
imp 10942 89
all 10943
imp 10944 89
+ 397 17
= 127 10946
imp 10947 89
all 10948
imp 10949 89
imp 10950 89
imp 10945 10951
imp 10952 89
imp 10953 89
imp 10941 10954
imp 10955 89
imp 10956 89
imp 10923 10957
imp 10958 89
imp 10959 89
all 10960
imp 10961 89
spec 5088 17 2089
s 7717
= 251 10964
imp 10965 89
all 10966
imp 10967 89
* 1 10964
+ 10969 51
= 112 10970
imp 10971 89
all 10972
imp 10973 89
imp 10974 89
imp 10968 10975
imp 10976 89
* 290 127
s 10978
= 289 10979
imp 10980 89
all 10981
imp 10982 89
* 1 10979
+ 10984 287
= 248 10985
imp 10986 89
all 10987
imp 10988 89
imp 10989 89
imp 10983 10990
imp 10991 89
imp 972 10992
imp 1382 10993
all 10994
all 10995
imp 10996 10893
imp 10997 89
imp 10998 89
imp 10977 10999
imp 11000 89
spec 10960 5 2089
mp 10977 2089 2089
= 7 617
imp 11004 89
all 11005
imp 11006 89
* 1 617
+ 11008 5
= 389 11009
imp 11010 89
all 11011
imp 11012 89
imp 11013 89
imp 11007 11014
imp 11015 89
+ 10476 1
* 2294 248
s 11018
= 11017 11019
imp 11020 89
all 11021
imp 11022 89
* 1 11019
+ 11024 10475
= 389 11025
imp 11026 89
all 11027
imp 11028 89
imp 11029 89
imp 11023 11030
imp 11031 89
imp 11016 11032
imp 3299 11033
* 290 389
s 11035
= 289 11036
imp 11037 89
all 11038
imp 11039 89
* 1 11036
+ 11041 287
= 351 11042
imp 11043 89
all 11044
imp 11045 89
imp 11046 89
imp 11040 11047
imp 11048 89
imp 759 11049
imp 10764 11050
all 11051
spec 11052 5 2089
spec 11034 1 11053
= 3862 352
imp 11055 89
all 11056
imp 11057 89
= 5247 5
imp 11059 89
all 11060
imp 11061 89
= 388 5
imp 11063 89
all 11064
imp 11065 89
imp 11062 11066
imp 3266 11067
imp 108 3514
imp 2539 11069
all 11070
spec 125 6 2089
spec 11071 389 11072
spec 11068 390 11073
mp 1382 11074 2089
spec 102 389 2089
mp 11058 11075 11076
mp 6346 11054 11077
mp 972 11078 2089
intro 11079
intro 11080
gen 11081
gen 11082
mp 10996 2089 11083
mp 10892 11084 2089
intro 11085
mp 10998 11003 11086
intro 11087
mp 11001 11002 11088
intro 11089
mp 10962 10963 11090
intro 11091
mp 5090 2089 11092
+ 1387 1
* 1653 17
s 11095
= 11094 11096
imp 11097 89
all 11098
imp 11099 89
* 1 11096
+ 11101 1386
= 112 11102
imp 11103 89
all 11104
imp 11105 89
imp 11106 89
imp 11100 11107
imp 11108 89
= 350 11096
imp 11110 89
all 11111
imp 11112 89
+ 11101 127
= 112 11114
imp 11115 89
all 11116
imp 11117 89
imp 11118 89
imp 11113 11119
imp 11120 89
* 2734 112
s 11122
= 311 11123
imp 11124 89
all 11125
imp 11126 89
* 1 11123
+ 11128 248
= 127 11129
imp 11130 89
all 11131
imp 11132 89
imp 11133 89
imp 11127 11134
imp 11135 89
= 7 11123
imp 11137 89
all 11138
imp 11139 89
+ 11128 5
= 127 11141
imp 11142 89
all 11143
imp 11144 89
imp 11145 89
imp 11140 11146
imp 11147 89
imp 11148 5129
imp 11136 11149
* 3116 127
s 11151
= 169 11152
imp 11153 89
all 11154
imp 11155 89
* 1 11152
+ 11157 17
= 248 11158
imp 11159 89
all 11160
imp 11161 89
imp 11162 89
imp 11156 11163
imp 11164 89
= 7 11152
imp 11166 89
all 11167
imp 11168 89
+ 11157 5
= 248 11170
imp 11171 89
all 11172
imp 11173 89
imp 11174 89
imp 11169 11175
imp 11176 89
imp 11177 104
imp 11165 11178
all 11179
= 169 617
imp 11181 89
all 11182
imp 11183 89
+ 11008 17
= 389 11185
imp 11186 89
all 11187
imp 11188 89
imp 11189 89
imp 11184 11190
imp 11191 89
imp 11016 104
imp 11192 11193
all 11194
all 11195
= 351 695
imp 11197 89
all 11198
imp 11199 89
imp 11200 89
imp 693 11201
imp 11202 89
= 351 845
imp 11204 89
all 11205
imp 11206 89
imp 11207 89
imp 844 11208
imp 11209 89
imp 11210 104
imp 11203 11211
all 11212
all 11213
all 11214
spec 858 17 2089
spec 11215 5 11216
spec 11196 349 11217
spec 11180 112 11218
spec 11150 799 11219
mp 11121 11220 2089
= 311 310
imp 11222 89
all 11223
imp 11224 89
= 2674 390
imp 11226 89
all 11227
imp 11228 89
s 7695
= 7 11230
imp 11231 89
all 11232
imp 11233 89
* 1 11230
+ 11235 5
= 127 11236
imp 11237 89
all 11238
imp 11239 89
imp 11240 89
imp 11234 11241
imp 11242 89
+ 392 1
= 11244 11123
imp 11245 89
all 11246
imp 11247 89
+ 11128 391
= 127 11249
imp 11250 89
all 11251
imp 11252 89
imp 11253 89
imp 11248 11254
imp 11255 89
imp 11243 11256
imp 11229 11257
imp 6346 10993
all 11259
spec 11260 127 2089
spec 11258 1 11261
spec 92 349 2089
mp 11225 11262 11263
mp 10892 11264 2089
mp 11109 11221 11265
mp 10872 11093 11266
intro 11267
mp 10875 10916 11268
intro 11269
mp 10915 2089 11270
intro 11271
gen 11272
mp 10894 10908 11273
intro 11274
dne 11275
intro 11276
mp 1366 2089 2089
intro 11278
intro 11279
mp 1368 2089 11280
intro 11281
dne 11282
mp 1366 11277 11283
intro 11284
mp 1004 2089 2089
intro 11286
intro 11287
mp 1368 2089 11288
intro 11289
dne 11290
mp 1004 11285 11291
intro 11292
mp 1369 2089 2089
intro 11294
intro 11295
mp 1371 2089 11296
intro 11297
dne 11298
mp 1369 11293 11299
intro 11300
mp 266 2089 2089
intro 11302
intro 11303
mp 1371 2089 11304
intro 11305
dne 11306
mp 266 11301 11307
intro 11308
mp 1372 11309 2089
mp 10878 2089 11310
intro 11311
gen 11312
mp 1374 2089 11313
intro 11314
dne 11315
mp 10871 2089 11316
intro 11317
gen 11318
mp 1377 2089 11319
intro 11320
dne 11321
intro 11322
gen 11323
gen 11324
mp 1423 10870 11325
intro 11326
= 5 51
= 17 51
= 350 10964
imp 11330 89
all 11331
imp 11332 89
+ 10969 127
= 112 11334
imp 11335 89
all 11336
imp 11337 89
imp 11338 89
imp 11333 11339
imp 11340 89
= 7 10964
imp 11342 89
all 11343
imp 11344 89
+ 10969 5
= 112 11346
imp 11347 89
all 11348
imp 11349 89
imp 11350 89
imp 11345 11351
imp 11352 89
imp 11353 3509
imp 11341 11354
s 7720
= 169 11356
imp 11357 89
all 11358
imp 11359 89
* 1 11356
+ 11361 17
= 127 11362
imp 11363 89
all 11364
imp 11365 89
imp 11366 89
imp 11360 11367
imp 11368 89
= 7 11356
imp 11370 89
all 11371
imp 11372 89
+ 11361 5
= 127 11374
imp 11375 89
all 11376
imp 11377 89
imp 11378 89
imp 11373 11379
imp 11380 89
imp 11381 104
imp 11369 11382
all 11383
= 389 695
imp 11385 89
all 11386
imp 11387 89
imp 11388 89
imp 693 11389
imp 11390 89
= 389 845
imp 11392 89
all 11393
imp 11394 89
imp 11395 89
imp 844 11396
imp 11397 89
imp 11398 104
imp 11391 11399
all 11400
all 11401
all 11402
spec 858 5 2089
spec 11403 1 11404
spec 856 0 11405
spec 11384 17 11406
spec 11355 51 11407
mp 1339 11408 2089
mp 266 11409 2089
intro 11410
mp 1339 2089 2089
intro 11412
intro 11413
mp 1341 2089 11414
intro 11415
dne 11416
mp 1339 11411 11417
intro 11418
mp 457 2089 2089
intro 11420
intro 11421
mp 1341 2089 11422
intro 11423
dne 11424
mp 457 11419 11425
intro 11426
mp 1342 2089 2089
intro 11428
intro 11429
mp 1344 2089 11430
intro 11431
dne 11432
mp 1342 11427 11433
intro 11434
mp 1344 2089 11304
intro 11436
dne 11437
mp 266 11435 11438
intro 11439
mp 1345 11440 2089
mp 11329 2089 11441
intro 11442
gen 11443
mp 1347 2089 11444
intro 11445
dne 11446
mp 11328 2089 11447
intro 11448
gen 11449
mp 1350 2089 11450
intro 11451
dne 11452
intro 11453
gen 11454
mp 1354 11327 11455
intro 11456
imp 204 89
spec 790 1 2089
spec 789 5 11459
mp 11458 11460 2089
mp 186 2089 11461
intro 11462
dne 11463
intro 11464
gen 11465
gen 11466
mp 1327 11457 11467
intro 11468
imp 454 1241
= 2 17
imp 11471 89
all 11472
imp 11473 89
= 1243 248
imp 340 1301
imp 11476 89
imp 11477 89
imp 11475 11478
imp 11479 89
imp 11480 89
all 11481
imp 11482 89
imp 11483 89
all 11484
imp 11485 89
imp 11486 89
all 11487
imp 11488 89
imp 11489 89
all 11490
imp 11491 89
imp 11474 11492
imp 11493 89
imp 11470 11494
imp 11495 89
* 55 51
= 11497 1
+ 0 5
= 11499 5
+ 0 17
= 11501 17
= 11497 5
= 388 0
imp 11504 89
all 11505
imp 11506 89
imp 11507 1241
= 2 112
imp 11509 89
all 11510
imp 11511 89
= 1243 389
imp 1080 1301
imp 11514 89
imp 11515 89
imp 11513 11516
imp 11517 89
imp 11518 89
all 11519
imp 11520 89
imp 11521 89
all 11522
imp 11523 89
imp 11524 89
all 11525
imp 11526 89
imp 11527 89
all 11528
imp 11529 89
imp 11512 11530
imp 11531 89
imp 11508 11532
imp 11533 89
imp 11503 11534
imp 1412 11535
imp 469 11536
imp 1447 11537
imp 11502 11538
= 1243 112
= 350 0
imp 11541 89
all 11542
imp 11543 89
imp 11544 1241
= 2 127
imp 11546 89
all 11547
imp 11548 89
= 1243 351
imp 1806 1301
imp 11551 89
imp 11552 89
imp 11550 11553
imp 11554 89
imp 11555 89
all 11556
imp 11557 89
imp 11558 89
all 11559
imp 11560 89
imp 11561 89
all 11562
imp 11563 89
imp 11564 89
all 11565
imp 11566 89
imp 11549 11567
imp 11568 89
imp 11545 11569
imp 11570 89
imp 1294 11571
imp 417 11572
imp 1292 11573
imp 4740 11574
imp 11540 11575
all 11576
+ 0 127
= 11578 127
= 311 0
imp 11580 89
all 11581
imp 11582 89
imp 11583 1241
= 2 248
imp 11585 89
all 11586
imp 11587 89
= 1243 312
imp 1513 1301
imp 11590 89
imp 11591 89
imp 11589 11592
imp 11593 89
imp 11594 89
all 11595
imp 11596 89
imp 11597 89
all 11598
imp 11599 89
imp 11600 89
all 11601
imp 11602 89
imp 11603 89
all 11604
imp 11605 89
imp 11588 11606
imp 11607 89
imp 11584 11608
imp 11609 89
imp 1294 11610
imp 5090 11611
imp 1292 11612
imp 1268 11613
imp 11579 11614
all 11615
all 11616
= 2674 0
imp 11618 89
all 11619
imp 11620 89
imp 11621 1241
= 2 389
imp 11623 89
all 11624
imp 11625 89
= 1243 341
imp 2708 1301
imp 11628 89
imp 11629 89
imp 11627 11630
imp 11631 89
imp 11632 89
all 11633
imp 11634 89
imp 11635 89
all 11636
imp 11637 89
imp 11638 89
all 11639
imp 11640 89
imp 11641 89
all 11642
imp 11643 89
imp 11626 11644
imp 11645 89
imp 11622 11646
imp 11647 89
imp 1294 11648
imp 417 11649
imp 1292 11650
imp 340 11651
imp 11475 11652
all 11653
all 11654
all 11655
= 1107 0
imp 11657 89
all 11658
imp 11659 89
imp 11660 1112
= 2 351
imp 11662 89
all 11663
imp 11664 89
= 1243 267
imp 1292 1200
imp 11667 89
imp 11668 89
imp 1157 11669
imp 11670 89
imp 11671 89
imp 11666 11672
imp 11673 89
imp 11674 89
all 11675
imp 11676 89
imp 11677 89
all 11678
imp 11679 89
imp 11680 89
all 11681
imp 11682 89
imp 11683 89
all 11684
imp 11685 89
imp 11665 11686
imp 11687 89
imp 11661 11688
imp 11689 89
imp 1106 11690
imp 417 11691
imp 1292 11692
imp 1080 11693
imp 11513 11694
all 11695
all 11696
all 11697
all 11698
spec 4955 0 4956
spec 11699 51 11700
spec 11656 5 11701
spec 11617 1 11702
spec 11577 51 11703
spec 11539 1 11704
spec 3 5 2089
mp 11500 11705 11706
mp 997 11707 2089
mp 469 11708 2089
mp 997 11709 2089
* 252 51
= 11711 1
= 11711 52
refl 11497
law 11714
subst 11713 55 1 9567 11715
subst 11712 52 1 4972 11716
mp 11498 11710 11717
mp 11496 2089 11718
intro 11719
gen 11720
mp 1040 4668 11721
intro 11722
dne 11723
gen 11724
mp 1323 11469 11725
intro 11726
spec 181 389 2089
= 3862 5
imp 11729 89
all 11730
imp 11731 89
= 3191 5
imp 11733 89
all 11734
imp 11735 89
imp 11732 11736
imp 3860 11737
= 4016 17
imp 11739 89
all 11740
imp 11741 89
= 4016 5
imp 11743 89
all 11744
imp 11745 89
imp 108 11746
imp 11742 11747
all 11748
spec 125 390 2089
spec 11749 248 11750
spec 11738 389 11751
mp 1111 11752 2089
mp 1118 11753 10200
mp 4875 11728 11754
intro 11755
dne 11756
intro 11757
mp 1113 2089 11758
+ 312 389
= 11760 341
imp 5596 3627
imp 11762 89
imp 11763 89
imp 2220 11764
imp 11765 89
imp 11766 89
imp 2708 11767
imp 11768 89
imp 11769 89
imp 11761 11770
imp 11771 89
imp 11772 89
all 11773
imp 11774 89
imp 11775 89
all 11776
imp 11777 89
imp 11778 89
all 11779
imp 11780 89
spec 1218 112 2089
+ 351 248
= 11783 312
= 1107 1488
imp 11785 89
all 11786
imp 11787 89
+ 1493 351
= 17 11789
imp 11790 89
all 11791
imp 11792 89
imp 11793 89
imp 11788 11794
imp 11795 89
imp 11796 89
imp 1485 11797
imp 11798 89
imp 11799 89
imp 266 11800
imp 11801 89
imp 11802 89
all 11803
imp 11804 89
imp 11805 89
all 11806
imp 11807 89
imp 7974 89
imp 5011 11809
imp 11810 89
imp 11811 89
imp 1548 11812
imp 11813 89
imp 11814 89
imp 11808 11815
imp 11816 89
imp 11817 89
imp 11784 11818
imp 11819 89
imp 11820 89
all 11821
imp 11822 89
imp 11823 89
all 11824
imp 11825 89
spec 11779 17 2089
= 2993 351
= 2674 1523
imp 11829 89
all 11830
imp 11831 89
+ 1528 389
= 17 11833
imp 11834 89
all 11835
imp 11836 89
imp 11837 89
imp 11832 11838
imp 11839 89
imp 11840 89
imp 1520 11841
imp 11842 89
imp 11843 89
imp 266 11844
imp 11845 89
imp 11846 89
all 11847
imp 11848 89
imp 11849 89
all 11850
imp 11851 89
imp 7966 89
imp 5090 11853
imp 11854 89
imp 11855 89
imp 1080 11856
imp 11857 89
imp 11858 89
imp 11852 11859
imp 11860 89
imp 11861 89
imp 11828 11862
imp 11863 89
imp 11864 89
all 11865
imp 11866 89
spec 11824 5 2089
spec 11865 1 2089
mp 1044 2089 2089
mp 1080 2089 2089
mp 1104 2089 2089
mp 1106 10542 2089
intro 11873
mp 1627 11872 11874
intro 11875
mp 1744 11871 11876
intro 11877
mp 1747 11870 11878
intro 11879
mp 1750 11869 11880
intro 11881
mp 11867 11868 11882
intro 11883
mp 11826 11827 11884
intro 11885
mp 11781 11782 11886
intro 11887
intro 11888
mp 1221 11759 11889
intro 11890
intro 11891
intro 11892
intro 11893
intro 11894
intro 11895
gen 11896
gen 11897
gen 11898
gen 11899
gen 11900
gen 11901
gen 11902
mp 1236 11727 11903
intro 11904
imp 1378 89
all 11906
imp 11907 89
imp 1041 11908
all 11909
imp 1351 89
all 11911
imp 11912 89
ind 1041
spec 11911 51 2089
mp 469 11915 2089
intro 11916
mp 11913 11914 11917
imp 6376 89
all 11919
imp 11920 89
spec 11919 58 2089
* 310 112
s 11923
+ 11924 1
= 11925 6351
imp 11926 89
all 11927
imp 11928 89
+ 6356 11923
= 17 11930
imp 11931 89
all 11932
imp 11933 89
imp 11934 89
imp 11929 11935
imp 11936 89
imp 11937 89
imp 6349 11938
imp 11939 89
imp 11940 89
imp 266 11941
imp 11942 89
imp 11943 89
all 11944
imp 11945 89
imp 11946 89
all 11947
imp 11948 89
imp 1412 11949
spec 1037 5 2089
spec 11950 1 11951
mp 997 11952 2089
mp 1035 11922 11953
intro 11954
mp 11921 2089 11955
intro 11956
gen 11957
mp 1040 2089 11958
intro 11959
dne 11960
intro 11961
gen 11962
mp 11910 11918 11963
mp 1042 11905 11964
intro 11965
* 310 127
s 11967
+ 11968 1
= 11969 6351
imp 11970 89
all 11971
imp 11972 89
+ 6356 11967
= 17 11974
imp 11975 89
all 11976
imp 11977 89
imp 11978 89
imp 11973 11979
imp 11980 89
imp 11981 89
imp 6349 11982
imp 11983 89
imp 11984 89
imp 266 11985
imp 11986 89
imp 11987 89
all 11988
imp 11989 89
imp 11990 89
all 11991
imp 11992 89
* 390 248
s 11994
+ 11995 1
= 11996 10694
imp 11997 89
all 11998
imp 11999 89
+ 10699 11994
= 17 12001
imp 12002 89
all 12003
imp 12004 89
imp 12005 89
imp 12000 12006
imp 12007 89
imp 12008 89
imp 10692 12009
imp 12010 89
imp 12011 89
imp 266 12012
imp 12013 89
imp 12014 89
all 12015
imp 12016 89
imp 12017 89
all 12018
imp 12019 89
= 7 614
imp 12021 89
all 12022
imp 12023 89
* 1 614
+ 12025 5
= 389 12026
imp 12027 89
all 12028
imp 12029 89
imp 12030 89
imp 12024 12031
imp 12032 89
imp 12033 286
imp 10689 12034
all 12035
all 12036
imp 12037 89
imp 12008 12038
imp 12039 89
imp 12040 89
all 12041
imp 12042 89
imp 12043 89
all 12044
imp 759 286
imp 10764 12046
all 12047
all 12048
imp 12049 89
imp 10782 12050
imp 12051 89
imp 12052 89
all 12053
imp 12054 89
imp 12055 89
all 12056
imp 12057 89
* 387 17
= 341 918
imp 12060 89
all 12061
imp 12062 89
imp 12063 89
imp 916 12064
imp 12065 89
imp 12066 286
imp 910 12067
all 12068
all 12069
imp 12070 89
imp 906 12071
imp 12072 89
imp 12073 89
all 12074
imp 12075 89
imp 12076 89
all 12077
imp 12078 89
all 12079
all 12080
spec 941 5 2089
spec 12081 1 12082
spec 939 387 12083
spec 12058 12059 12084
* 352 389
s 12086
+ 12087 1
= 12088 10769
imp 12089 89
all 12090
imp 12091 89
+ 10774 12086
= 17 12093
imp 12094 89
all 12095
imp 12096 89
imp 12097 89
imp 12092 12098
imp 12099 89
imp 12100 89
imp 10767 12101
imp 12102 89
imp 12103 89
imp 266 12104
imp 12105 89
imp 12106 89
all 12107
imp 12108 89
imp 12109 89
all 12110
imp 12111 89
* 313 351
s 12113
+ 12114 1
= 12115 3410
imp 12116 89
all 12117
imp 12118 89
+ 3415 12113
= 17 12120
imp 12121 89
all 12122
imp 12123 89
imp 12124 89
imp 12119 12125
imp 12126 89
imp 12127 89
imp 3408 12128
imp 12129 89
imp 12130 89
imp 266 12131
imp 12132 89
imp 12133 89
all 12134
imp 12135 89
imp 12136 89
all 12137
imp 12138 89
= 112 259
imp 12140 89
all 12141
imp 12142 89
imp 12143 89
imp 257 12144
imp 12145 89
= 248 298
imp 12147 89
all 12148
imp 12149 89
imp 12150 89
imp 296 12151
imp 12152 89
imp 10901 12153
imp 10764 12154
all 12155
all 12156
= 112 12093
imp 12158 89
all 12159
imp 12160 89
imp 12161 89
imp 12092 12162
imp 12163 89
imp 12164 89
imp 12157 12165
imp 12166 89
imp 12167 89
imp 12146 12168
imp 12169 89
imp 12170 89
all 12171
imp 12172 89
spec 12137 5 2089
spec 12171 1 2089
= 251 11356
imp 12176 89
all 12177
imp 12178 89
+ 11361 51
= 127 12180
imp 12181 89
all 12182
imp 12183 89
imp 12184 89
imp 12179 12185
imp 12186 89
= 470 390
imp 12188 89
all 12189
imp 12190 89
= 470 352
imp 12192 89
all 12193
imp 12194 89
* 51 127
s 12196
= 7 12197
imp 12198 89
all 12199
imp 12200 89
* 1 12197
+ 12202 5
= 248 12203
imp 12204 89
all 12205
imp 12206 89
imp 12207 89
imp 12201 12208
imp 12209 89
imp 12210 11353
imp 12195 12211
spec 12036 0 2089
spec 12212 51 12213
spec 474 248 2089
mp 12191 12214 12215
mp 12187 12216 2089
mp 266 2089 12217
= 5 351
imp 12219 89
* 290 248
s 12221
= 289 12222
imp 12223 89
all 12224
imp 12225 89
* 1 12222
+ 12227 287
= 389 12228
imp 12229 89
all 12230
imp 12231 89
imp 12232 89
imp 12226 12233
imp 12234 89
= 3391 313
imp 12236 89
all 12237
imp 12238 89
= 2295 1053
imp 12240 89
all 12241
imp 12242 89
* 2294 389
s 12244
= 7 12245
imp 12246 89
all 12247
imp 12248 89
* 1 12245
+ 12250 5
= 351 12251
imp 12252 89
all 12253
imp 12254 89
imp 12255 89
imp 12249 12256
imp 12257 89
* 2294 127
s 12259
= 7 12260
imp 12261 89
all 12262
imp 12263 89
* 1 12260
+ 12265 5
= 248 12266
imp 12267 89
all 12268
imp 12269 89
imp 12270 89
imp 12264 12271
imp 12272 89
imp 12258 12273
imp 12243 12274
imp 925 12033
imp 3405 12276
all 12277
spec 12278 6 2089
spec 12275 58 12279
= 2295 6
imp 12281 89
all 12282
imp 12283 89
imp 11066 12284
spec 175 6 2089
spec 12285 351 12286
mp 383 12287 2089
mp 12239 12280 12288
= 388 341
imp 12290 89
all 12291
imp 12292 89
* 387 389
s 12294
= 7 12295
imp 12296 89
all 12297
imp 12298 89
* 1 12295
+ 12300 5
= 351 12301
imp 12302 89
all 12303
imp 12304 89
imp 12305 89
imp 12299 12306
imp 12307 89
= 11017 12245
imp 12309 89
all 12310
imp 12311 89
+ 12250 10475
= 351 12313
imp 12314 89
all 12315
imp 12316 89
imp 12317 89
imp 12312 12318
imp 12319 89
imp 12308 12320
imp 12293 12321
* 290 351
s 12323
= 289 12324
imp 12325 89
all 12326
imp 12327 89
* 1 12324
+ 12329 287
= 312 12330
imp 12331 89
all 12332
imp 12333 89
imp 12334 89
imp 12328 12335
imp 12336 89
imp 925 12337
imp 271 12338
all 12339
spec 12340 5 2089
spec 12322 1 12341
mp 383 12342 2089
all 12278
imp 1927 958
all 12345
all 12346
= 388 1053
imp 12348 89
all 12349
imp 12350 89
imp 852 12308
imp 12351 12352
imp 12347 12353
* 168 341
s 12355
= 7 12356
imp 12357 89
all 12358
imp 12359 89
* 1 12356
+ 12361 5
= 267 12362
imp 12363 89
all 12364
imp 12365 89
imp 12366 89
imp 12360 12367
imp 12368 89
imp 12369 925
imp 1593 12370
all 12371
all 12372
imp 12033 925
imp 3405 12374
imp 12373 12375
all 12376
* 168 267
s 12378
= 7 12379
imp 12380 89
all 12381
imp 12382 89
* 1 12379
+ 12384 5
= 1045 12385
imp 12386 89
all 12387
imp 12388 89
imp 12389 89
imp 12383 12390
imp 12391 89
imp 12392 957
imp 744 12393
all 12394
all 12395
imp 759 957
imp 965 12397
imp 12396 12398
all 12399
all 12400
* 168 1045
s 12402
= 7 12403
imp 12404 89
all 12405
imp 12406 89
* 1 12403
+ 12408 5
= 1166 12409
imp 12410 89
all 12411
imp 12412 89
imp 12413 89
imp 12407 12414
imp 12415 89
= 267 752
imp 12417 89
all 12418
imp 12419 89
imp 12420 89
imp 750 12421
imp 12422 89
imp 12416 12423
imp 744 12424
all 12425
all 12426
= 312 871
imp 12428 89
all 12429
imp 12430 89
imp 12431 89
imp 869 12432
imp 12433 89
imp 12434 12369
imp 965 12435
imp 12427 12436
all 12437
all 12438
all 12439
* 168 1166
s 12441
= 7 12442
imp 12443 89
all 12444
imp 12445 89
* 1 12442
+ 12447 5
= 1129 12448
imp 12449 89
all 12450
imp 12451 89
imp 12452 89
imp 12446 12453
imp 12454 89
imp 12455 759
imp 744 12456
all 12457
all 12458
imp 972 12392
imp 965 12460
imp 12459 12461
all 12462
all 12463
all 12464
all 12465
= 1158 950
imp 12467 89
all 12468
imp 12469 89
imp 12470 89
imp 948 12471
imp 12472 89
imp 12473 759
imp 744 12474
all 12475
all 12476
= 1166 752
imp 12478 89
all 12479
imp 12480 89
imp 12481 89
imp 750 12482
imp 12483 89
imp 972 12484
imp 965 12485
imp 12477 12486
all 12487
all 12488
all 12489
all 12490
all 12491
spec 981 248 2089
spec 12492 127 12493
spec 12466 112 12494
spec 12440 17 12495
spec 12401 352 12496
spec 12377 5 12497
spec 12354 1 12498
mp 12344 12499 2089
mp 10689 12500 2089
mp 286 12501 2089
mp 12033 12343 12502
mp 12235 12289 12503
intro 12504
= 25 312
imp 12506 89
all 12507
imp 12508 89
imp 4338 89
imp 12510 11066
imp 121 12511
spec 210 5 2089
spec 12512 351 12513
= 388 6
imp 12515 89
all 12516
imp 12517 89
imp 12518 121
spec 506 5 2089
spec 12519 351 12520
mp 10689 12521 2089
mp 12509 12514 12522
mp 12220 12523 2089
mp 383 12505 12524
mp 305 2089 12525
intro 12526
* 6 17
s 12528
+ 12529 1
s 6
* 12531 127
s 12532
= 12530 12533
imp 12534 89
all 12535
imp 12536 89
* 1 12533
+ 12538 12528
= 248 12539
imp 12540 89
all 12541
imp 12542 89
imp 12543 89
imp 12537 12544
imp 12545 89
subst 4228 5 351 2089 4485
+ 1055 1
* 1931 127
s 12549
= 12548 12550
imp 12551 89
all 12552
imp 12553 89
* 1 12550
+ 12555 1054
= 248 12556
imp 12557 89
all 12558
imp 12559 89
imp 12560 89
imp 12554 12561
imp 12562 89
= 7 6539
imp 12564 89
all 12565
imp 12566 89
* 1 6539
+ 12568 5
= 127 12569
imp 12570 89
all 12571
imp 12572 89
imp 12573 89
imp 12567 12574
imp 12575 89
= 1107 6539
imp 12577 89
all 12578
imp 12579 89
+ 12568 351
= 127 12581
imp 12582 89
all 12583
imp 12584 89
imp 12585 89
imp 12580 12586
imp 12587 89
= 3191 6566
imp 12589 89
all 12590
imp 12591 89
* 1 6566
+ 12593 312
= 248 12594
imp 12595 89
all 12596
imp 12597 89
imp 12598 89
imp 12592 12599
imp 12600 89
= 7 6566
imp 12602 89
all 12603
imp 12604 89
+ 12593 5
= 248 12606
imp 12607 89
all 12608
imp 12609 89
imp 12610 89
imp 12605 12611
imp 12612 89
imp 12613 10284
imp 12601 12614
= 169 6593
imp 12616 89
all 12617
imp 12618 89
* 1 6593
+ 12620 17
= 389 12621
imp 12622 89
all 12623
imp 12624 89
imp 12625 89
imp 12619 12626
imp 12627 89
= 7 6593
imp 12629 89
all 12630
imp 12631 89
+ 12620 5
= 389 12633
imp 12634 89
all 12635
imp 12636 89
imp 12637 89
imp 12632 12638
imp 12639 89
imp 12640 104
imp 12628 12641
all 12642
= 169 12295
imp 12644 89
all 12645
imp 12646 89
+ 12300 17
= 351 12648
imp 12649 89
all 12650
imp 12651 89
imp 12652 89
imp 12647 12653
imp 12654 89
imp 12308 104
imp 12655 12656
all 12657
all 12658
= 312 695
imp 12660 89
all 12661
imp 12662 89
imp 12663 89
imp 693 12664
imp 12665 89
= 312 845
imp 12667 89
all 12668
imp 12669 89
imp 12670 89
imp 844 12671
imp 12672 89
imp 12673 104
imp 12666 12674
all 12675
all 12676
all 12677
spec 858 112 2089
spec 12678 17 12679
spec 12659 351 12680
spec 12643 389 12681
spec 12615 1 12682
* 313 248
s 12684
= 1107 12685
imp 12686 89
all 12687
imp 12688 89
* 1 12685
+ 12690 351
= 389 12691
imp 12692 89
all 12693
imp 12694 89
imp 12695 89
imp 12689 12696
imp 12697 89
= 3191 313
imp 12699 89
all 12700
imp 12701 89
= 4016 1053
imp 12703 89
all 12704
imp 12705 89
* 1053 389
s 12707
= 7 12708
imp 12709 89
all 12710
imp 12711 89
* 1 12708
+ 12713 5
= 351 12714
imp 12715 89
all 12716
imp 12717 89
imp 12718 89
imp 12712 12719
imp 12720 89
imp 12721 12613
imp 12706 12722
spec 12278 351 2089
spec 12723 389 12724
spec 92 352 2089
mp 12702 12725 12726
mp 12698 12727 2089
mp 12588 12683 12728
= 169 658
imp 12730 89
all 12731
imp 12732 89
* 1 658
+ 12734 17
= 248 12735
imp 12736 89
all 12737
imp 12738 89
imp 12739 89
imp 12733 12740
imp 12741 89
subst 12742 5 351 2089 2089
mp 12576 12729 12743
subst 12563 389 1 12744 2089
subst 12546 351 5 12547 12745
mp 305 2089 12746
intro 12747
mp 12220 12527 12748
intro 12749
dne 12750
intro 12751
intro 12752
gen 12753
gen 12754
mp 10692 2089 12755
mp 12008 12756 2089
intro 12757
mp 12011 12218 12758
intro 12759
mp 12014 12175 12760
intro 12761
mp 12173 12174 12762
intro 12763
intro 12764
mp 12037 2089 2089
intro 12766
intro 12767
mp 12039 2089 12768
intro 12769
dne 12770
mp 12037 12765 12771
intro 12772
mp 12008 2089 2089
intro 12774
intro 12775
mp 12039 2089 12776
intro 12777
dne 12778
mp 12008 12773 12779
intro 12780
mp 12040 12781 2089
mp 12139 2089 12782
intro 12783
gen 12784
mp 12042 2089 12785
intro 12786
dne 12787
mp 12112 2089 12788
intro 12789
gen 12790
mp 12045 12085 12791
intro 12792
dne 12793
intro 12794
mp 906 2089 2089
intro 12796
intro 12797
mp 987 2089 12798
intro 12799
dne 12800
mp 906 12795 12801
intro 12802
mp 985 2089 2089
intro 12804
intro 12805
mp 987 2089 12806
intro 12807
dne 12808
mp 985 12803 12809
intro 12810
mp 988 2089 2089
intro 12812
intro 12813
mp 990 2089 12814
intro 12815
dne 12816
mp 988 12811 12817
intro 12818
mp 990 2089 11304
intro 12820
dne 12821
mp 266 12819 12822
intro 12823
mp 991 12824 2089
mp 12020 2089 12825
intro 12826
gen 12827
mp 993 2089 12828
intro 12829
dne 12830
mp 11993 2089 12831
intro 12832
gen 12833
mp 996 2089 12834
intro 12835
dne 12836
intro 12837
gen 12838
gen 12839
mp 1038 11966 12840
intro 12841
* 387 351
s 12843
= 7 12844
imp 12845 89
all 12846
imp 12847 89
* 1 12844
+ 12849 5
= 312 12850
imp 12851 89
all 12852
imp 12853 89
imp 12854 89
imp 12848 12855
imp 12856 89
imp 12857 89
all 12858
imp 957 89
all 12860
imp 12861 89
= 267 279
imp 12863 89
all 12864
imp 12865 89
imp 12866 89
imp 277 12867
imp 12868 89
imp 12869 89
all 12870
imp 12871 89
all 12872
spec 573 389 2089
spec 12873 248 12874
spec 12862 5 12875
= 169 12844
imp 12877 89
all 12878
imp 12879 89
+ 12849 17
= 312 12881
imp 12882 89
all 12883
imp 12884 89
imp 12885 89
imp 12880 12886
imp 12887 89
* 349 312
s 12889
= 7 12890
imp 12891 89
all 12892
imp 12893 89
* 1 12890
+ 12895 5
= 341 12896
imp 12897 89
all 12898
imp 12899 89
imp 12900 89
imp 12894 12901
imp 12902 89
* 349 389
s 12904
= 169 12905
imp 12906 89
all 12907
imp 12908 89
* 1 12905
+ 12910 17
= 351 12911
imp 12912 89
all 12913
imp 12914 89
imp 12915 89
imp 12909 12916
imp 12917 89
= 7 12905
imp 12919 89
all 12920
imp 12921 89
+ 12910 5
= 351 12923
imp 12924 89
all 12925
imp 12926 89
imp 12927 89
imp 12922 12928
imp 12929 89
imp 12930 104
imp 12918 12931
* 310 351
s 12933
= 169 12934
imp 12935 89
all 12936
imp 12937 89
* 1 12934
+ 12939 17
= 312 12940
imp 12941 89
all 12942
imp 12943 89
imp 12944 89
imp 12938 12945
imp 12946 89
= 7 12934
imp 12948 89
all 12949
imp 12950 89
+ 12939 5
= 312 12952
imp 12953 89
all 12954
imp 12955 89
imp 12956 89
imp 12951 12957
imp 12958 89
imp 12959 104
imp 12947 12960
all 12961
* 387 312
s 12963
= 169 12964
imp 12965 89
all 12966
imp 12967 89
* 1 12964
+ 12969 17
= 341 12970
imp 12971 89
all 12972
imp 12973 89
imp 12974 89
imp 12968 12975
imp 12976 89
= 7 12964
imp 12978 89
all 12979
imp 12980 89
+ 12969 5
= 341 12982
imp 12983 89
all 12984
imp 12985 89
imp 12986 89
imp 12981 12987
imp 12988 89
imp 12989 104
imp 12977 12990
all 12991
all 12992
= 267 695
imp 12994 89
all 12995
imp 12996 89
imp 12997 89
imp 693 12998
imp 12999 89
= 267 845
imp 13001 89
all 13002
imp 13003 89
imp 13004 89
imp 844 13005
imp 13006 89
imp 13007 104
imp 13000 13008
all 13009
all 13010
all 13011
spec 858 248 2089
spec 13012 127 13013
spec 12993 17 13014
spec 12962 1 13015
spec 12932 5 13016
imp 12903 12930
imp 1587 13018
imp 910 12370
all 13020
spec 13021 17 2089
spec 13019 1 13022
mp 1921 13023 2089
mp 12857 13024 2089
mp 11016 13017 13025
mp 11192 13026 2089
subst 12903 1 5 13027 2089
mp 12888 2089 13028
intro 13029
gen 13030
mp 12859 12876 13031
intro 13032
dne 13033
intro 13034
intro 13035
intro 13036
gen 13037
gen 13038
gen 13039
gen 13040
gen 13041
gen 13042
gen 13043
mp 982 12842 13044
intro 13045
imp 601 522
imp 483 13047
all 13048
+ 248 17
+ 13050 1
= 13051 5
imp 13052 89
all 13053
imp 13054 89
imp 13055 89
imp 13049 13056
imp 13057 89
imp 13058 89
imp 483 13059
imp 13060 89
imp 13061 89
all 13062
+ 1781 1
= 13064 5
imp 13065 89
all 13066
imp 13067 89
imp 13068 89
imp 525 13069
imp 13070 89
imp 13071 89
imp 483 13072
imp 13073 89
imp 13074 89
all 13075
imp 13076 89
spec 535 113 2089
spec 13077 5 13078
imp 957 286
imp 1382 13080
all 13081
all 13082
imp 13083 89
imp 1435 13084
imp 13085 89
imp 13086 89
all 13087
imp 13088 89
imp 13089 89
all 13090
imp 13091 89
imp 925 878
imp 910 13093
all 13094
all 13095
imp 13096 89
all 13097
imp 3527 522
imp 483 13099
all 13100
= 1114 5
imp 13102 89
all 13103
imp 13104 89
imp 957 878
imp 1382 13106
all 13107
all 13108
imp 13109 89
all 13110
imp 13111 89
imp 13105 13112
imp 13101 13113
imp 483 13114
imp 12369 878
imp 744 13116
all 13117
all 13118
imp 13119 89
all 13120
imp 13121 89
imp 11732 13122
imp 525 13123
imp 483 13124
all 13125
= 1045 752
imp 13127 89
all 13128
imp 13129 89
imp 13130 89
imp 750 13131
imp 13132 89
imp 13133 878
imp 744 13134
all 13135
all 13136
imp 13137 89
all 13138
imp 13139 89
imp 11062 13140
imp 525 13141
imp 483 13142
all 13143
all 13144
spec 891 127 2089
spec 13145 112 13146
spec 13126 17 13147
spec 13115 1 13148
mp 483 13149 2089
mp 13049 13150 2089
= 2190 13050
imp 13152 89
all 13153
imp 13154 89
= 1114 1781
imp 13156 89
all 13157
imp 13158 89
imp 13068 13105
imp 13159 13160
= 3862 17
imp 13162 89
all 13163
imp 13164 89
imp 108 11732
imp 13165 13166
all 13167
spec 125 127 2089
spec 13168 7852 13169
spec 13161 1 13170
= 7852 7852
spec 13153 5 2089
refl 7852
law 13174
mp 13172 13173 13175
intro 13176
mp 13155 13171 13177
mp 13055 13178 2089
mp 2194 13151 13179
imp 12369 286
imp 383 13181
all 13182
all 13183
imp 13184 89
imp 4728 13185
imp 13186 89
imp 13187 89
all 13188
imp 13189 89
imp 13190 89
all 13191
imp 13192 89
= 350 11924
imp 13194 89
all 13195
imp 13196 89
* 1 11924
+ 13198 127
= 5 13199
imp 13200 89
all 13201
imp 13202 89
imp 13203 89
imp 13197 13204
imp 13205 89
= 127 12026
imp 13207 89
all 13208
imp 13209 89
imp 13210 89
imp 12024 13211
imp 13212 89
= 112 12026
imp 13214 89
all 13215
imp 13216 89
imp 13217 89
imp 12024 13218
imp 13219 89
imp 13213 13220
imp 1382 13221
all 13222
all 13223
imp 13224 89
imp 13206 13225
imp 13226 89
imp 13227 89
all 13228
imp 3527 649
imp 483 13230
all 13231
= 8 389
imp 13233 89
all 13234
imp 13235 89
imp 13236 730
imp 483 13237
all 13238
* 390 127
s 13240
= 169 13241
imp 13242 89
all 13243
imp 13244 89
* 1 13241
+ 13246 17
= 5 13247
imp 13248 89
all 13249
imp 13250 89
imp 13251 89
imp 13245 13252
imp 13253 89
= 248 752
imp 13255 89
all 13256
imp 13257 89
imp 13258 89
imp 750 13259
imp 13260 89
imp 13261 766
imp 383 13262
all 13263
all 13264
imp 13265 89
imp 13254 13266
imp 13267 89
imp 13268 89
all 13269
imp 13270 89
imp 518 13271
imp 13239 13272
imp 726 13273
imp 518 605
imp 483 13275
all 13276
= 5 11185
imp 13278 89
all 13279
imp 13280 89
imp 13281 89
imp 11184 13282
imp 13283 89
= 389 918
imp 13285 89
all 13286
imp 13287 89
imp 13288 89
imp 916 13289
imp 13290 89
= 112 918
imp 13292 89
all 13293
imp 13294 89
imp 13295 89
imp 916 13296
imp 13297 89
imp 13291 13298
imp 744 13299
all 13300
all 13301
imp 13302 89
imp 13284 13303
imp 13304 89
imp 13305 89
all 13306
imp 13307 89
imp 601 13308
imp 13277 13309
imp 597 13310
all 13311
spec 782 1 2089
spec 781 5 13313
spec 13312 112 13314
spec 13274 17 13315
mp 479 13316 2089
mp 13232 13317 2089
= 13064 17
imp 13319 89
all 13320
imp 13321 89
= 113 1781
imp 13323 89
all 13324
imp 13325 89
= 128 3697
imp 13327 89
all 13328
imp 13329 89
+ 3697 1
= 13331 5
imp 13332 89
all 13333
imp 13334 89
imp 13335 863
imp 13330 13336
= 2190 17
imp 13338 89
all 13339
imp 13340 89
imp 108 2194
imp 13341 13342
all 13343
spec 125 17 2089
spec 13344 13050 13345
spec 13337 5 13346
+ 17 248
= 13348 13050
spec 13324 248 2089
+ 1 112
= 113 13351
spec 15 17 2089
spec 13352 248 13353
mp 13349 13350 13354
intro 13355
mp 13326 13347 13356
mp 13322 13357 2089
mp 117 13318 13358
= 2674 354
imp 13360 89
all 13361
imp 13362 89
+ 359 389
= 17 13364
imp 13365 89
all 13366
imp 13367 89
imp 13368 89
imp 13363 13369
imp 13370 89
imp 12392 286
imp 345 13372
all 13373
all 13374
imp 13375 89
imp 13371 13376
imp 13377 89
imp 13378 89
all 13379
imp 13380 89
imp 13381 89
all 13382
imp 13383 89
spec 13382 1 2089
imp 957 13220
imp 1382 13386
all 13387
all 13388
imp 13389 89
imp 13206 13390
imp 13391 89
spec 13188 17 2089
mp 13206 2089 2089
= 248 12301
imp 13395 89
all 13396
imp 13397 89
imp 13398 89
imp 12299 13399
imp 13400 89
= 127 12301
imp 13402 89
all 13403
imp 13404 89
imp 13405 89
imp 12299 13406
imp 13407 89
imp 13401 13408
imp 3266 13409
= 248 918
imp 13411 89
all 13412
imp 13413 89
imp 13414 89
imp 916 13415
imp 13416 89
imp 13291 13417
imp 345 13418
all 13419
spec 13420 5 2089
spec 13410 1 13421
mp 1382 13422 2089
* 387 341
s 13424
= 7 13425
imp 13426 89
all 13427
imp 13428 89
* 1 13425
+ 13430 5
= 267 13431
imp 13432 89
all 13433
imp 13434 89
imp 13435 89
imp 13429 13436
imp 13437 89
imp 13438 13401
imp 3266 13439
imp 12392 13291
imp 345 13441
all 13442
spec 13443 5 2089
spec 13440 1 13444
mp 1382 13445 2089
mp 957 13446 2089
mp 13213 13423 13447
intro 13448
intro 13449
gen 13450
gen 13451
mp 13389 13394 13452
intro 13453
mp 13392 13393 13454
intro 13455
mp 13190 13385 13456
intro 13457
intro 13458
mp 13224 2089 2089
intro 13460
intro 13461
mp 13226 2089 13462
intro 13463
dne 13464
mp 13224 13459 13465
intro 13466
intro 13394
intro 13468
mp 13226 2089 13469
intro 13470
dne 13471
mp 13206 13467 13472
intro 13473
mp 13227 13474 2089
mp 13384 2089 13475
intro 13476
gen 13477
mp 13229 13359 13478
intro 13479
dne 13480
mp 13193 2089 13481
intro 13482
gen 13483
mp 13098 13180 13484
intro 13485
dne 13486
intro 13487
mp 13055 2089 2089
intro 13489
intro 13490
mp 13057 2089 13491
intro 13492
dne 13493
mp 13055 13488 13494
intro 13495
mp 13049 2089 2089
intro 13497
intro 13498
mp 13057 2089 13499
intro 13500
dne 13501
mp 13049 13496 13502
intro 13503
mp 13058 2089 2089
intro 13505
intro 13506
mp 13060 2089 13507
intro 13508
dne 13509
mp 13058 13504 13510
intro 13511
mp 483 2089 2089
intro 13513
intro 13514
mp 13060 2089 13515
intro 13516
dne 13517
mp 483 13512 13518
intro 13519
mp 13061 13520 2089
mp 13092 2089 13521
intro 13522
gen 13523
mp 13063 13079 13524
intro 13525
dne 13526
gen 13527
gen 13528
gen 13529
gen 13530
mp 942 13046 13531
intro 13532
= 169 127
imp 13534 89
all 13535
imp 13536 89
imp 925 13220
imp 13537 13538
all 13539
all 13540
imp 13541 89
all 13542
imp 13543 89
imp 518 13544
all 13545
spec 13545 5 2089
spec 92 5 2089
mp 4677 13547 13548
intro 13549
= 169 349
imp 13551 89
all 13552
imp 13553 89
imp 13554 13538
all 13555
all 13556
imp 13557 89
all 13558
imp 13559 89
imp 656 13560
imp 13545 13561
all 13562
imp 454 879
all 13564
all 13565
imp 13566 89
all 13567
imp 13568 89
imp 11474 13569
ind 13545
= 0 279
imp 13572 89
all 13573
imp 13574 89
imp 13575 89
imp 277 13576
imp 13577 89
imp 12033 13578
imp 454 13579
all 13580
all 13581
spec 13567 0 2089
spec 181 5 2089
imp 97 11066
imp 11507 13585
spec 11071 0 11072
spec 13586 5 13587
mp 454 13588 2089
spec 97 5 2089
mp 11474 13589 13590
mp 4672 13584 13591
intro 13592
dne 13593
intro 13594
intro 13595
gen 13596
gen 13597
mp 13582 13583 13598
intro 13599
intro 13600
mp 13570 13571 13601
mp 518 2089 2089
= 169 310
imp 13604 89
all 13605
imp 13606 89
imp 957 766
imp 13607 13608
all 13609
all 13610
imp 13611 89
all 13612
imp 13613 89
imp 12308 89
all 13615
imp 925 89
all 13617
imp 13618 89
= 341 279
imp 13620 89
all 13621
imp 13622 89
imp 13623 89
imp 277 13624
imp 13625 89
imp 13626 89
all 13627
imp 13628 89
all 13629
spec 573 248 2089
spec 13630 127 13631
spec 13619 5 13632
imp 12369 13298
imp 1001 13634
all 13635
all 13636
imp 13637 89
all 13638
imp 13639 89
* 349 248
s 13641
= 169 13642
imp 13643 89
all 13644
imp 13645 89
* 1 13642
+ 13647 17
= 5 13648
imp 13649 89
all 13650
imp 13651 89
imp 13652 89
imp 13646 13653
imp 13654 89
imp 13417 13298
imp 910 13656
all 13657
all 13658
imp 13659 89
imp 13655 13660
imp 13661 89
imp 13662 89
all 13663
= 470 248
imp 13665 89
all 13666
imp 13667 89
= 59 389
imp 13669 89
all 13670
imp 13671 89
imp 3527 13672
imp 483 13673
all 13674
* 310 389
s 13676
= 169 13677
imp 13678 89
all 13679
imp 13680 89
* 1 13677
+ 13682 17
= 5 13683
imp 13684 89
all 13685
imp 13686 89
imp 13687 89
imp 13681 13688
imp 13689 89
= 389 950
imp 13691 89
all 13692
imp 13693 89
imp 13694 89
imp 948 13695
imp 13696 89
= 112 950
imp 13698 89
all 13699
imp 13700 89
imp 13701 89
imp 948 13702
imp 13703 89
imp 13697 13704
imp 1382 13705
all 13706
all 13707
imp 13708 89
imp 13690 13709
imp 13710 89
imp 13711 89
all 13712
imp 13713 89
imp 3527 13714
imp 13675 13715
imp 13668 13716
= 470 389
imp 13718 89
all 13719
imp 13720 89
= 59 351
imp 13722 89
all 13723
imp 13724 89
imp 518 13725
imp 483 13726
all 13727
= 5 12881
imp 13729 89
all 13730
imp 13731 89
imp 13732 89
imp 12880 13733
imp 13734 89
= 351 12362
imp 13736 89
all 13737
imp 13738 89
imp 13739 89
imp 12360 13740
imp 13741 89
= 112 12362
imp 13743 89
all 13744
imp 13745 89
imp 13746 89
imp 12360 13747
imp 13748 89
imp 13742 13749
imp 744 13750
all 13751
all 13752
imp 13753 89
imp 13735 13754
imp 13755 89
imp 13756 89
all 13757
imp 13758 89
imp 13236 13759
imp 13728 13760
imp 13721 13761
all 13762
= 312 752
imp 13764 89
all 13765
imp 13766 89
imp 13767 89
imp 750 13768
imp 13769 89
imp 13770 766
imp 744 13771
all 13772
all 13773
imp 13774 89
imp 740 13775
imp 13776 89
imp 13777 89
all 13778
imp 13779 89
imp 518 13780
imp 733 13781
imp 726 13782
all 13783
all 13784
spec 782 5 2089
spec 13785 112 13786
spec 13763 17 13787
spec 13717 1 13788
mp 597 13789 2089
= 8 351
imp 13791 89
all 13792
imp 13793 89
imp 13794 13672
imp 483 13795
spec 13796 1 2089
mp 483 13797 2089
imp 2194 108
imp 2577 13799
spec 125 1 2089
spec 124 112 13801
spec 13800 248 13802
mp 601 13803 2089
mp 2920 13804 2089
mp 13236 13798 13805
intro 13806
intro 13807
gen 13808
mp 608 13790 13809
= 3862 127
imp 13811 89
all 13812
imp 13813 89
imp 11062 108
imp 12509 13815
spec 124 389 13801
spec 13816 112 13817
* 349 351
s 13819
= 7 13820
imp 13821 89
all 13822
imp 13823 89
* 1 13820
+ 13825 5
= 312 13826
imp 13827 89
all 13828
imp 13829 89
imp 13830 89
imp 13824 13831
imp 13832 89
= 8 312
imp 13834 89
all 13835
imp 13836 89
imp 13833 13837
= 8 341
imp 13839 89
all 13840
imp 13841 89
imp 957 13842
all 13843
= 8 267
imp 13845 89
all 13846
imp 13847 89
imp 12869 13848
all 13849
all 13850
spec 787 389 2089
spec 13851 248 13852
spec 13844 17 13853
spec 13838 1 13854
mp 12308 13855 2089
mp 13794 13818 13856
mp 13814 13857 2089
mp 601 13810 13858
imp 12392 13704
imp 6346 13860
all 13861
all 13862
imp 13863 89
all 13864
imp 13865 89
spec 13864 1 2089
= 5 248
imp 13868 89
= 388 351
imp 13870 89
all 13871
imp 13872 89
= 389 12982
imp 13874 89
all 13875
imp 13876 89
imp 13877 89
imp 12981 13878
imp 13879 89
= 127 12982
imp 13881 89
all 13882
imp 13883 89
imp 13884 89
imp 12981 13885
imp 13886 89
imp 13880 13887
imp 13873 13888
= 248 12362
imp 13890 89
all 13891
imp 13892 89
imp 13893 89
imp 12360 13894
imp 13895 89
imp 13742 13896
imp 383 13897
all 13898
spec 13899 5 2089
spec 13889 1 13900
mp 910 13901 2089
* 387 267
s 13903
= 7 13904
imp 13905 89
all 13906
imp 13907 89
* 1 13904
+ 13909 5
= 1045 13910
imp 13911 89
all 13912
imp 13913 89
imp 13914 89
imp 13908 13915
imp 13916 89
imp 13917 13880
imp 13873 13918
imp 12416 13742
imp 383 13920
all 13921
spec 13922 5 2089
spec 13919 1 13923
mp 910 13924 2089
mp 12369 13925 2089
mp 13417 13902 13926
intro 13927
spec 12512 248 12513
spec 12519 248 12520
mp 1001 13930 2089
mp 2683 13929 13931
mp 13869 13932 2089
mp 910 13928 13933
mp 13298 2089 13934
intro 13935
* 6 312
s 13937
= 169 13938
imp 13939 89
all 13940
imp 13941 89
* 1 13938
+ 13943 17
= 127 13944
imp 13945 89
all 13946
imp 13947 89
imp 13948 89
imp 13942 13949
imp 13950 89
subst 4228 5 248 2089 4485
* 390 341
s 13953
= 7 13954
imp 13955 89
all 13956
imp 13957 89
* 1 13954
+ 13959 5
= 267 13960
imp 13961 89
all 13962
imp 13963 89
imp 13964 89
imp 13958 13965
imp 13966 89
* 352 312
s 13968
= 7 13969
imp 13970 89
all 13971
imp 13972 89
* 1 13969
+ 13974 5
= 127 13975
imp 13976 89
all 13977
imp 13978 89
imp 13979 89
imp 13973 13980
imp 13981 89
= 350 13954
imp 13983 89
all 13984
imp 13985 89
+ 13959 127
= 267 13987
imp 13988 89
all 13989
imp 13990 89
imp 13991 89
imp 13986 13992
imp 13993 89
* 352 267
s 13995
= 311 13996
imp 13997 89
all 13998
imp 13999 89
* 1 13996
+ 14001 248
= 1045 14002
imp 14003 89
all 14004
imp 14005 89
imp 14006 89
imp 14000 14007
imp 14008 89
= 7 13996
imp 14010 89
all 14011
imp 14012 89
+ 14001 5
= 1045 14014
imp 14015 89
all 14016
imp 14017 89
imp 14018 89
imp 14013 14019
imp 14020 89
imp 14021 5129
imp 14009 14022
* 313 1045
s 14024
= 169 14025
imp 14026 89
all 14027
imp 14028 89
* 1 14025
+ 14030 17
= 1166 14031
imp 14032 89
all 14033
imp 14034 89
imp 14035 89
imp 14029 14036
imp 14037 89
= 7 14025
imp 14039 89
all 14040
imp 14041 89
+ 14030 5
= 1166 14043
imp 14044 89
all 14045
imp 14046 89
imp 14047 89
imp 14042 14048
imp 14049 89
imp 14050 104
imp 14038 14051
all 14052
* 387 1166
s 14054
= 169 14055
imp 14056 89
all 14057
imp 14058 89
* 1 14055
+ 14060 17
= 1129 14061
imp 14062 89
all 14063
imp 14064 89
imp 14065 89
imp 14059 14066
imp 14067 89
= 7 14055
imp 14069 89
all 14070
imp 14071 89
+ 14060 5
= 1129 14073
imp 14074 89
all 14075
imp 14076 89
imp 14077 89
imp 14072 14078
imp 14079 89
imp 14080 104
imp 14068 14081
all 14082
all 14083
= 1158 695
imp 14085 89
all 14086
imp 14087 89
imp 14088 89
imp 693 14089
imp 14090 89
= 1158 845
imp 14092 89
all 14093
imp 14094 89
imp 14095 89
imp 844 14096
imp 14097 89
imp 14098 104
imp 14091 14099
all 14100
all 14101
all 14102
spec 858 341 2089
spec 14103 312 14104
spec 14084 248 14105
spec 14053 112 14106
spec 14023 1 14107
mp 13994 14108 2089
mp 13967 14109 2089
subst 13982 112 1 14110 2089
intro 14111
* 6 267
s 14113
= 169 14114
imp 14115 89
all 14116
imp 14117 89
* 1 14114
+ 14119 17
= 1045 14120
imp 14121 89
all 14122
imp 14123 89
imp 14124 89
imp 14118 14125
imp 14126 89
subst 10324 248 5 13952 10385
subst 14127 5 248 14128 2089
mp 13967 14112 14129
subst 13951 248 5 13952 14130
mp 13298 2089 14131
intro 14132
mp 13869 13936 14133
intro 14134
dne 14135
intro 14136
intro 14137
gen 14138
gen 14139
mp 13637 13867 14140
intro 14141
intro 14142
mp 13659 2089 2089
intro 14144
intro 14145
mp 13661 2089 14146
intro 14147
dne 14148
mp 13659 14143 14149
intro 14150
mp 13655 2089 2089
intro 14152
intro 14153
mp 13661 2089 14154
intro 14155
dne 14156
mp 13655 14151 14157
intro 14158
mp 13662 14159 2089
mp 13866 2089 14160
intro 14161
gen 14162
mp 13664 13859 14163
intro 14164
dne 14165
mp 13640 2089 14166
intro 14167
gen 14168
mp 13616 13633 14169
intro 14170
dne 14171
mp 13614 2089 14172
intro 14173
gen 14174
mp 13543 13603 14175
intro 14176
dne 14177
intro 14178
= 25 168
imp 14180 89
all 14181
imp 14182 89
imp 186 108
imp 14183 14184
spec 124 193 13801
spec 14185 17 14186
spec 102 1 2089
mp 102 14187 14188
mp 656 14189 2089
mp 518 14179 14190
intro 14191
intro 14192
gen 14193
mp 13563 13602 14194
mp 13546 13550 14195
intro 14196
intro 14197
intro 14198
gen 14199
gen 14200
gen 14201
gen 14202
mp 892 13533 14203
intro 14204
+ 703 5
= 14206 248
imp 14207 89
all 14208
imp 14209 89
imp 14210 89
imp 844 14211
imp 14212 89
+ 703 17
= 14214 248
imp 14215 89
all 14216
imp 14217 89
imp 14218 89
imp 693 14219
imp 14220 89
= 388 13642
imp 14222 89
all 14223
imp 14224 89
* 13642 1
+ 14226 112
= 14227 389
imp 14228 89
all 14229
imp 14230 89
imp 14231 89
imp 14225 14232
imp 14233 89
= 7 13642
imp 14235 89
all 14236
imp 14237 89
+ 14226 5
= 14239 389
imp 14240 89
all 14241
imp 14242 89
imp 14243 89
imp 14238 14244
imp 14245 89
imp 14246 4338
imp 14234 14247
* 13677 1
+ 14249 17
= 14250 351
imp 14251 89
all 14252
imp 14253 89
imp 14254 89
imp 13681 14255
imp 14256 89
= 7 13677
imp 14258 89
all 14259
imp 14260 89
+ 14249 5
= 14262 351
imp 14263 89
all 14264
imp 14265 89
imp 14266 89
imp 14261 14267
imp 14268 89
imp 14269 104
imp 14257 14270
all 14271
= 815 312
imp 14273 89
all 14274
imp 14275 89
imp 14276 89
imp 814 14277
imp 14278 89
= 542 312
imp 14280 89
all 14281
imp 14282 89
imp 14283 89
imp 540 14284
imp 14285 89
imp 14286 104
imp 14279 14287
all 14288
all 14289
spec 834 127 2089
spec 14290 272 14291
spec 14272 5 14292
spec 14248 1 14293
+ 13647 5
= 389 14295
imp 14296 89
all 14297
imp 14298 89
imp 14299 89
imp 14238 14300
imp 14301 89
imp 14302 14246
* 746 1
+ 14304 5
= 14305 351
imp 14306 89
all 14307
imp 14308 89
imp 14309 89
imp 750 14310
imp 14311 89
imp 759 14312
all 14313
= 312 279
imp 14315 89
all 14316
imp 14317 89
imp 14318 89
imp 277 14319
imp 14320 89
= 556 312
imp 14322 89
all 14323
imp 14324 89
imp 14325 89
imp 277 14326
imp 14327 89
imp 14321 14328
all 14329
all 14330
spec 839 127 2089
spec 14331 112 14332
spec 14314 17 14333
spec 14303 5 14334
mp 702 14335 2089
mp 14221 14294 14336
spec 14303 1 14334
mp 852 14338 2089
mp 14213 14337 14339
intro 14340
intro 14341
gen 14342
gen 14343
gen 14344
gen 14345
gen 14346
mp 859 14205 14347
intro 14348
mp 277 2089 2089
intro 14350
intro 14351
mp 285 2089 14352
intro 14353
dne 14354
mp 277 2089 14355
mp 283 2089 2089
intro 14357
intro 14358
mp 285 2089 14359
intro 14360
dne 14361
spec 14216 1 2089
* 661 5
+ 14364 17
= 14365 1
subst 10389 127 279 2089 10528
= 14365 42
= 703 694
spec 66 273 2089
spec 14369 1 14370
refl 556
law 14372
subst 14368 555 278 14371 14373
subst 14366 279 127 14367 14374
mp 557 14363 14375
intro 14376
mp 14218 2089 14377
intro 14378
gen 14379
mp 282 14362 14380
intro 14381
dne 14382
mp 560 14356 14383
intro 14384
intro 14385
gen 14386
gen 14387
gen 14388
gen 14389
mp 840 14349 14390
intro 14391
imp 801 89
all 14393
+ 796 17
= 797 14395
= 10504 13351
imp 14397 5015
spec 10512 17 10513
spec 14398 796 14399
+ 7692 127
= 14401 1
+ 6533 112
+ 7692 112
= 14403 14404
imp 518 4338
imp 121 14406
spec 214 5 2089
spec 14407 1 14408
= 388 310
imp 14410 89
all 14411
imp 14412 89
+ 1386 112
= 14414 389
+ 6533 127
= 14416 389
imp 14417 204
imp 14415 14418
imp 2991 14419
+ 391 127
= 14421 351
+ 8095 248
= 14423 351
imp 14424 204
imp 14422 14425
imp 3126 14426
all 14427
= 2674 313
imp 14429 89
all 14430
imp 14431 89
+ 353 248
= 14433 312
+ 7935 17
= 14435 312
imp 14436 204
imp 14434 14437
imp 14432 14438
all 14439
all 14440
+ 314 112
= 14442 341
* 313 1
+ 14444 17
= 14445 341
imp 14446 204
imp 14443 14447
imp 4123 14448
all 14449
all 14450
all 14451
= 797 267
= 800 267
imp 14454 204
imp 14453 14455
imp 795 14456
all 14457
all 14458
all 14459
all 14460
spec 809 248 2089
spec 14461 127 14462
spec 14452 17 14463
spec 14441 112 14464
spec 14428 1 14465
spec 14420 5 14466
mp 14413 14467 2089
mp 801 14468 2089
mp 798 14469 2089
mp 108 14409 14470
= 14401 389
= 14403 389
imp 14473 518
imp 14472 14474
imp 3695 14475
+ 391 248
= 14477 351
+ 8095 127
= 14479 351
imp 14480 204
imp 14478 14481
imp 3825 14482
all 14483
+ 353 389
= 14485 312
imp 14486 14437
imp 3984 14487
all 14488
all 14489
spec 14452 112 14463
spec 14490 17 14491
spec 14484 5 14492
spec 14476 1 14493
mp 795 14494 2089
mp 798 14495 2089
mp 801 14496 2089
mp 204 14471 14497
subst 4228 5 1 14498 4485
subst 2485 1 5 14499 2487
refl 14395
law 14501
subst 14405 5 1 14500 14502
= 1 14414
refl 800
law 14505
subst 14504 800 248 2089 14506
subst 10373 800 14395 14503 14507
subst 14402 248 14395 14508 2089
mp 14396 14400 14509
mp 3505 2089 14510
intro 14511
gen 14512
mp 14394 2089 14513
intro 14514
dne 14515
mp 37 2089 14516
intro 14517
gen 14518
mp 818 2089 14519
intro 14520
dne 14521
intro 14522
mp 826 2089 2089
intro 14524
intro 14525
mp 828 2089 14526
intro 14527
dne 14528
mp 826 14523 14529
intro 14530
mp 540 2089 2089
intro 14532
intro 14533
mp 828 2089 14534
intro 14535
dne 14536
mp 540 14531 14537
intro 14538
mp 829 14539 2089
intro 14540
mp 819 2089 2089
intro 14542
intro 14543
mp 821 2089 14544
intro 14545
dne 14546
mp 819 14541 14547
intro 14548
mp 814 2089 2089
intro 14550
intro 14551
mp 821 2089 14552
intro 14553
dne 14554
mp 814 14549 14555
intro 14556
mp 822 14557 2089
intro 14558
intro 14559
gen 14560
gen 14561
gen 14562
gen 14563
mp 835 14392 14564
intro 14565
s 14401
+ 14567 1
= 14568 14401
imp 14569 89
all 14570
imp 14571 89
spec 181 797 2089
+ 14414 1
= 14574 14401
imp 14575 89
all 14576
imp 14577 89
= 14568 14414
imp 14579 89
all 14580
imp 14581 89
+ 7695 248
s 14583
+ 14584 1
+ 7691 127
= 14585 14586
imp 14587 89
all 14588
imp 14589 89
+ 14586 1
= 14591 5
imp 14592 89
all 14593
imp 14594 89
= 14585 5
imp 14596 89
all 14597
imp 14598 89
imp 14595 14599
imp 14590 14600
* 352 127
+ 14602 389
s 14603
+ 14604 1
= 14605 17
imp 14606 89
all 14607
imp 14608 89
= 14605 5
imp 14610 89
all 14611
imp 14612 89
imp 108 14613
imp 14609 14614
all 14615
s 797
spec 125 14617 2089
spec 14616 800 14618
spec 14601 797 14619
+ 7692 310
+ 14621 1
= 14622 14414
imp 14623 89
all 14624
imp 14625 89
= 14568 14621
imp 14627 89
all 14628
imp 14629 89
+ 7695 390
= 14585 14631
imp 14632 89
all 14633
imp 14634 89
+ 14631 1
= 14636 5
imp 14637 89
all 14638
imp 14639 89
imp 14640 14599
imp 14635 14641
+ 796 349
spec 14616 14643 14618
spec 14642 800 14644
+ 7692 349
+ 14646 1
= 14647 14621
imp 14648 89
all 14649
imp 14650 89
= 14568 14646
imp 14652 89
all 14653
imp 14654 89
+ 7695 310
= 14585 14656
imp 14657 89
all 14658
imp 14659 89
+ 14656 1
= 14661 5
imp 14662 89
all 14663
imp 14664 89
imp 14665 14599
imp 14660 14666
+ 796 387
spec 14616 14668 14618
spec 14667 14643 14669
= 14617 14668
= 14567 1
imp 14672 14599
spec 110 14617 2089
spec 14673 14668 14674
= 1 14646
addS 796 112
law 14677
refl 14668
law 14679
subst 14676 14668 14617 14678 14680
mp 14671 14675 14681
mp 14655 14670 14682
+ 7692 1
= 14684 7692
imp 14685 89
all 14686
imp 14687 89
+ 7695 1
= 14689 7695
imp 14690 89
all 14691
imp 14692 89
+ 7695 5
= 14661 14694
imp 14695 89
all 14696
imp 14697 89
imp 3522 14698
imp 14693 14699
+ 14602 1
= 14701 14602
imp 14702 89
all 14703
imp 14704 89
+ 14602 17
+ 14706 1
+ 14602 5
= 14707 14708
imp 14709 89
all 14710
imp 14711 89
imp 108 14712
imp 14705 14713
all 14714
+ 12684 1
= 14716 112
imp 14717 89
all 14718
imp 14719 89
+ 12684 17
+ 14721 1
= 14722 135
imp 14723 89
all 14724
imp 14725 89
imp 108 14726
imp 14720 14727
all 14728
all 14729
spec 144 796 2089
spec 14730 796 14731
spec 14715 387 14732
spec 14700 349 14733
spec 92 796 2089
mp 14688 14734 14735
mp 795 14736 2089
mp 14651 14683 14737
mp 14630 14645 14738
+ 1386 1
= 14740 14414
imp 14741 89
all 14742
imp 14743 89
= 14622 1386
imp 14745 89
all 14746
imp 14747 89
= 14636 7691
imp 14749 89
all 14750
imp 14751 89
+ 7691 1
= 14753 5
imp 14754 89
all 14755
imp 14756 89
imp 14757 14640
imp 14752 14758
+ 14602 352
+ 14760 1
= 14761 17
imp 14762 89
all 14763
imp 14764 89
= 14761 5
imp 14766 89
all 14767
imp 14768 89
imp 108 14769
imp 14765 14770
all 14771
spec 125 14643 2089
spec 14772 799 14773
spec 14759 800 14774
* 310 168
+ 14776 1
= 14777 1386
imp 14778 89
all 14779
imp 14780 89
= 14622 14776
imp 14782 89
all 14783
imp 14784 89
* 390 387
= 14636 14786
imp 14787 89
all 14788
imp 14789 89
+ 14786 1
= 14791 5
imp 14792 89
all 14793
imp 14794 89
imp 14795 14640
imp 14790 14796
* 349 6
spec 14772 14798 14773
spec 14797 799 14799
= 14643 14798
= 14621 1
imp 14802 14640
spec 110 14643 2089
spec 14803 14798 14804
= 1 14776
mulS 349 5
law 14807
refl 14798
law 14809
subst 14806 14798 14643 14808 14810
mp 14801 14805 14811
mp 14785 14800 14812
= 14791 391
imp 14814 89
all 14815
imp 14816 89
imp 11066 14817
imp 11229 14818
= 1107 352
imp 14820 89
all 14821
imp 14822 89
+ 6536 1
= 14824 353
imp 14825 89
all 14826
imp 14827 89
imp 108 14828
imp 14823 14829
all 14830
* 313 17
+ 14832 1
= 14833 148
imp 14834 89
all 14835
imp 14836 89
imp 108 14837
imp 3195 14838
all 14839
all 14840
spec 157 349 2089
spec 14841 349 14842
spec 14831 6 14843
spec 14819 1 14844
mp 11225 14845 11263
mp 186 14846 2089
mp 14781 14813 14847
mp 14748 14775 14848
= 800 800
spec 14742 17 2089
mp 14850 14851 14506
intro 14852
mp 14744 14849 14853
mp 14626 14739 14854
mp 14582 14620 14855
= 800 797
= 14414 1
imp 14858 14595
spec 110 800 2089
spec 14859 797 14860
= 1 14401
refl 797
law 14863
subst 14862 797 248 2089 14864
subst 14858 248 797 14865 2089
mp 14857 14861 14866
mp 14578 14856 14867
mp 14572 14573 14868
intro 14869
mp 186 14870 11461
intro 14871
dne 14872
intro 14873
intro 14874
intro 14875
gen 14876
gen 14877
gen 14878
gen 14879
gen 14880
gen 14881
mp 810 14566 14882
intro 14883
imp 2485 89
spec 210 1 2089
spec 209 5 14886
imp 526 518
spec 206 5 2089
spec 14888 1 14889
mp 200 14890 2089
mp 204 14887 14891
imp 4338 121
spec 110 5 2089
spec 14893 1 14894
subst 2485 1 5 2089 2487
mp 104 14895 14896
mp 108 2089 14897
intro 14898
mp 14885 14892 14899
intro 14900
gen 14901
gen 14902
mp 791 14884 14903
intro 14904
+ 5 278
= 14906 127
spec 2575 278 2089
* 5 661
+ 17 14909
= 14910 1
= 25 42
spec 15 5 2089
spec 14912 278 14913
subst 14911 279 127 14367 14914
mp 14907 14908 14915
intro 14916
mp 2577 2089 14917
intro 14918
gen 14919
mp 282 14362 14920
intro 14921
dne 14922
intro 14923
gen 14924
gen 14925
gen 14926
gen 14927
mp 788 14905 14928
intro 14929
* 6 248
s 14931
* 14932 1
* 13642 17
s 14934
= 14933 14935
imp 14936 89
all 14937
imp 14938 89
imp 2110 14939
all 14940
imp 14941 89
all 14942
imp 204 605
imp 483 14944
all 14945
* 6 389
s 14947
* 14948 1
* 12295 17
s 14950
= 14949 14951
imp 14952 89
all 14953
imp 14954 89
imp 656 14955
all 14956
imp 14957 89
all 14958
imp 14959 89
imp 14946 14960
imp 597 14961
spec 675 17 2089
spec 14962 5 14963
mp 726 14964 2089
mp 733 14965 2089
+ 13647 112
= 5 14967
imp 14968 89
all 14969
imp 14970 89
imp 14971 89
imp 14225 14972
imp 14973 89
imp 925 13298
imp 910 14975
all 14976
all 14977
imp 14978 89
imp 14974 14979
imp 14980 89
imp 14981 89
all 14982
imp 14983 89
s 14364
* 660 248
+ 14986 17
* 14985 14987
+ 248 14988
= 14989 695
imp 14990 89
all 14991
imp 14992 89
imp 14993 89
imp 693 14994
imp 14995 89
* 13677 112
s 14997
* 13676 351
+ 14999 127
* 14998 15000
+ 351 15001
= 15002 752
imp 15003 89
all 15004
imp 15005 89
imp 15006 89
imp 750 15007
imp 15008 89
imp 759 15009
imp 744 15010
all 15011
all 15012
imp 15013 89
imp 14996 15014
imp 15015 89
s 555
* 272 127
+ 15018 5
* 15017 15019
+ 127 15020
spec 14982 15021 2089
= 25 660
imp 15023 89
all 15024
imp 15025 89
imp 121 12518
spec 175 5 2089
spec 15027 272 15028
= 128 660
imp 15030 89
all 15031
imp 15032 89
imp 2194 121
imp 2888 15034
= 128 17
imp 15036 89
all 15037
imp 15038 89
imp 108 863
imp 15039 15040
all 15041
spec 125 5 2089
spec 15042 112 15043
spec 15035 272 15044
mp 2544 15045 2089
+ 12196 1
= 15047 660
imp 15048 89
all 15049
imp 15050 89
= 128 12196
imp 15052 89
all 15053
imp 15054 89
* 51 248
= 2190 15056
imp 15057 89
all 15058
imp 15059 89
+ 15056 1
= 15061 5
imp 15062 89
all 15063
imp 15064 89
imp 15065 2194
imp 15060 15066
= 1114 17
imp 15068 89
all 15069
imp 15070 89
imp 108 13105
imp 15071 15072
all 15073
spec 125 112 2089
spec 15074 7720 15075
spec 15067 272 15076
= 112 7720
imp 5129 2194
spec 110 112 2089
spec 15079 7720 15080
= 1 12196
spec 56 112 2089
refl 7720
law 15084
subst 15082 7720 112 15083 15085
mp 15078 15081 15086
mp 15055 15077 15087
= 15061 796
imp 15089 89
all 15090
imp 15091 89
imp 2194 15092
imp 6396 15093
= 470 310
imp 15095 89
all 15096
imp 15097 89
+ 7717 1
= 15099 1386
imp 15100 89
all 15101
imp 15102 89
imp 108 15103
imp 15098 15104
all 15105
= 15099 148
imp 15107 89
all 15108
imp 15109 89
imp 108 15110
imp 726 15111
all 15112
all 15113
spec 157 51 2089
spec 15114 168 15115
spec 15106 112 15116
spec 15094 112 15117
mp 6392 15118 6405
spec 92 112 2089
mp 4293 15119 15120
mp 15051 15088 15121
mp 15033 15046 15122
mp 15026 15029 15123
mp 693 2089 15124
* 1 15019
+ 15126 127
* 15127 273
+ 15128 5
= 15021 15129
spec 14991 15127 2089
s 703
* 15132 14987
+ 248 15133
* 1 14987
+ 15135 248
* 15136 661
+ 15137 17
= 15134 15138
s 14226
* 13641 389
+ 15141 5
* 15140 15142
+ 389 15143
* 1 15142
+ 15145 389
* 15146 13642
+ 15147 5
= 15144 15148
all 15149
s 14249
* 13676 17
+ 15152 5
* 15151 15153
+ 17 15154
* 1 15153
+ 15156 17
* 15157 13677
+ 15158 5
= 15155 15159
all 15160
all 15161
spec 688 272 2089
spec 15162 127 15163
spec 15150 5 15164
spec 15139 1 15165
mp 15130 15131 15166
intro 15167
mp 14993 15125 15168
intro 15169
mp 14996 2089 15170
= 14304 15001
imp 15172 89
all 15173
imp 15174 89
* 12844 1
= 15176 5
imp 15177 89
all 15178
imp 15179 89
+ 312 5
= 15181 12881
imp 15182 89
all 15183
imp 15184 89
imp 15185 89
imp 12880 15186
imp 15187 89
imp 15180 15188
imp 12888 15189
+ 15141 112
* 14935 15191
= 169 12890
imp 15193 89
all 15194
imp 15195 89
+ 12895 17
= 341 15197
imp 15198 89
all 15199
imp 15200 89
imp 15201 89
imp 15196 15202
imp 15203 89
* 12890 1
= 15205 5
imp 15206 89
all 15207
imp 15208 89
+ 341 5
= 15210 15197
imp 15211 89
all 15212
imp 15213 89
imp 15214 89
imp 15196 15215
imp 15216 89
imp 15209 15217
imp 15204 15218
all 15219
= 169 13425
imp 15221 89
all 15222
imp 15223 89
+ 13430 17
= 267 15225
imp 15226 89
all 15227
imp 15228 89
imp 15229 89
imp 15224 15230
imp 15231 89
* 13425 1
= 15233 5
imp 15234 89
all 15235
imp 15236 89
+ 267 5
= 15238 15225
imp 15239 89
all 15240
imp 15241 89
imp 15242 89
imp 15224 15243
imp 15244 89
imp 15237 15245
imp 15232 15246
all 15247
all 15248
= 1045 695
imp 15250 89
all 15251
imp 15252 89
imp 15253 89
imp 693 15254
imp 15255 89
+ 1045 5
= 15257 695
imp 15258 89
all 15259
imp 15260 89
imp 15261 89
imp 693 15262
imp 15263 89
imp 707 15264
imp 15256 15265
all 15266
all 15267
all 15268
spec 721 389 2089
spec 15269 248 15270
spec 15249 5 15271
spec 15220 1 15272
spec 15190 15192 15273
mp 759 15274 2089
= 14304 14998
imp 15276 89
all 15277
imp 15278 89
* 390 351
s 15280
* 15281 127
s 15282
= 15176 15283
imp 15284 89
all 15285
imp 15286 89
* 15283 5
= 15176 15288
imp 15289 89
all 15290
imp 15291 89
imp 15287 15292
= 15205 17
imp 15294 89
all 15295
imp 15296 89
= 15205 69
imp 15298 89
all 15299
imp 15300 89
imp 15297 15301
all 15302
spec 503 14932 2089
spec 15303 14935 15304
spec 15293 15191 15305
= 7 389
imp 15307 89
all 15308
imp 15309 89
* 6 351
s 15311
* 15312 1
= 15313 15283
imp 15314 89
all 15315
imp 15316 89
imp 15310 15317
spec 15318 5 2089
mp 744 15319 2089
mp 15279 15306 15320
mp 15175 15275 15321
intro 15322
intro 15323
gen 15324
gen 15325
mp 15013 15171 15326
intro 15327
mp 15016 15022 15328
intro 15329
mp 14984 2089 15330
intro 15331
gen 15332
mp 14943 14966 15333
intro 15334
dne 15335
intro 15336
intro 15337
intro 15338
gen 15339
gen 15340
gen 15341
gen 15342
mp 783 14930 15343
intro 15344
mp 693 2089 2089
intro 15346
intro 15347
mp 701 2089 15348
intro 15349
dne 15350
mp 693 2089 15351
mp 699 2089 2089
intro 15353
intro 15354
mp 701 2089 15355
intro 15356
dne 15357
+ 389 17
= 15359 14967
imp 15360 89
all 15361
imp 15362 89
= 14226 17
imp 15364 89
all 15365
+ 13682 127
= 1477 15367
imp 15368 89
all 15369
imp 15370 89
* 8 13642
+ 15372 112
= 15359 15373
spec 15369 8 2089
* 18 13677
+ 15376 127
= 13351 15377
* 5 13642
+ 15379 112
subst 10211 389 15380 2089 10320
* 17 13677
+ 15382 127
+ 15383 1
= 15384 15377
* 13677 5
= 1 15386
refl 14226
law 15388
subst 15387 14226 17 2089 15389
subst 3533 17 14226 15390 3535
+ 15383 15386
= 15392 1
* 1 8364
+ 5155 112
+ 8365 15395
+ 5 15396
+ 8893 15397
+ 15394 15398
+ 1 15399
= 1 15377
= 15377 1
+ 8365 5155
+ 5 15403
+ 8893 15404
+ 15394 15405
+ 1 15406
+ 15407 112
+ 8385 5157
+ 17 15409
+ 6221 15410
+ 9601 15411
+ 5 15412
+ 15413 127
= 15414 1
+ 15406 112
+ 1 15416
+ 15412 127
+ 5 15418
= 15419 8
= 15418 1
+ 15405 112
+ 15394 15422
+ 15411 127
+ 9601 15424
+ 9601 1
= 15425 15426
= 15424 1
+ 15404 112
+ 8893 15429
+ 15410 127
+ 6221 15431
+ 6221 1
= 15432 15433
= 15431 1
+ 15403 112
+ 5 15436
+ 15409 127
+ 17 15438
= 15439 25
+ 15409 1
+ 5157 1
+ 8385 15442
= 15441 15443
+ 8522 5
+ 15445 1
+ 8522 8
= 15446 15447
all 15448
spec 23 8365 2089
spec 15449 5155 15450
spec 15444 112 15451
refl 15437
law 15453
subst 15440 15436 15396 15452 15454
+ 15410 1
+ 17 15441
= 15456 15457
+ 112 8
= 159 15459
all 15460
spec 23 5 2089
spec 15461 15403 15462
spec 15458 112 15463
subst 15435 15437 15397 15455 15464
refl 15430
law 15466
subst 15434 15429 15397 15465 15467
+ 15411 1
+ 6221 15456
= 15469 15470
+ 6223 5
+ 15472 1
+ 6223 8
= 15473 15474
all 15475
spec 23 8893 2089
spec 15476 15404 15477
spec 15471 112 15478
subst 15428 15430 15398 15468 15479
refl 15423
law 15481
subst 15427 15422 15398 15480 15482
+ 15412 1
+ 9601 15469
= 15484 15485
+ 9608 5
+ 15487 1
+ 9608 8
= 15488 15489
all 15490
spec 23 15394 2089
spec 15491 15405 15492
spec 15486 112 15493
subst 15421 15423 15399 15483 15494
refl 15417
law 15496
subst 15420 15416 15399 15495 15497
+ 15413 1
+ 5 15484
= 15499 15500
spec 23 1 2089
spec 22 15406 15502
spec 15501 112 15503
subst 15415 15417 15400 15498 15504
= 15377 10504
= 15376 1
+ 8364 248
+ 51 15508
* 13 15509
+ 5 17
+ 8356 389
+ 51 15512
* 15511 15513
= 15514 1
+ 15394 8893
+ 1 15516
+ 15517 15404
+ 9601 6221
+ 5 15519
+ 15520 15410
= 15521 1
+ 15516 15404
+ 1 15523
+ 15519 15410
+ 5 15525
= 15526 8
+ 15519 1
+ 9601 15433
= 15528 15529
spec 15491 8893 15492
spec 15530 15404 15531
refl 15524
law 15533
subst 15527 15523 15406 15532 15534
+ 15520 1
+ 5 15528
= 15536 15537
spec 22 15516 15502
spec 15538 15404 15539
subst 15522 15524 15407 15535 15540
* 1 15509
* 5 15509
+ 15542 15543
* 5 15513
* 17 15513
+ 15545 15546
= 15547 1
+ 15517 15543
+ 15520 15546
= 15550 15536
= 15546 1
* 5 15508
+ 4969 15553
* 17 51
* 17 15512
+ 15555 15556
= 15557 1
+ 5 15553
+ 17 15556
= 15560 25
+ 8356 1
* 17 15562
+ 8385 70
= 15563 15564
spec 9549 8364 9550
spec 15565 248 15566
refl 15559
law 15568
subst 15561 15553 15403 15567 15569
+ 1 15556
= 15557 15571
spec 53 5 2089
refl 15554
law 15574
subst 15572 4969 5 15573 15575
subst 15558 15559 15404 15570 15576
* 17 470
+ 15555 70
= 15578 15579
spec 9549 51 9550
spec 15580 15508 15581
subst 15552 15554 15404 15577 15582
refl 15549
law 15584
subst 15551 15543 15404 15583 15585
+ 1 15546
= 15547 15587
= 15545 1
* 1 15508
+ 52 15590
* 5 15512
+ 4969 15592
= 15593 1
+ 1 15590
+ 5 15592
= 15596 8
* 5 15562
+ 9601 59
= 15598 15599
spec 74 1 2089
spec 73 8364 15601
spec 15600 248 15602
refl 15595
law 15604
subst 15597 15590 15516 15603 15605
+ 1 15592
= 15593 15607
refl 15591
law 15609
subst 15608 52 1 4972 15610
subst 15594 15595 15517 15606 15611
* 5 470
+ 4969 59
= 15613 15614
spec 73 51 15601
spec 15615 15508 15616
subst 15589 15591 15517 15612 15617
refl 15544
law 15619
subst 15588 15542 15517 15618 15620
subst 15548 15549 15518 15586 15621
* 15511 1
+ 59 70
= 15623 15624
spec 80 1 2089
spec 79 5 15626
spec 15625 15509 15627
subst 15515 15544 15518 15622 15628
subst 15515 15518 15407 15541 15629
* 13 13642
* 15511 13677
= 15632 15623
= 13677 1
+ 15508 51
+ 15512 51
= 15636 1
+ 8364 7490
+ 8356 470
+ 51 15562
= 15639 15640
+ 8387 8
+ 8387 1
+ 5 15643
= 15642 15644
all 15645
spec 34 8364 2089
spec 15646 51 15647
spec 15641 248 15648
+ 8364 7519
+ 8356 7386
= 15651 15562
refl 15650
law 15653
subst 15652 7519 7490 7522 15654
+ 15512 1
+ 8356 1114
= 15656 15657
+ 8387 5
+ 15659 1
= 15660 15642
all 15661
spec 23 8364 2089
spec 15662 248 15663
spec 15658 51 15664
subst 15637 15650 15638 15655 15665
subst 15637 15638 15509 15649 15666
s 15508
= 1 15636
+ 15508 0
s 15670
+ 15512 0
s 15672
= 15673 193
add0 15508
law 15675
refl 15671
law 15677
subst 15674 15670 15508 15676 15678
addS 15508 0
law 15680
subst 15637 15671 15668 15679 15681
refl 15635
law 15683
subst 15669 15635 15668 15682 15684
= 13677 193
= 13676 1
+ 51 127
* 15688 248
* 7490 389
= 15690 1
+ 248 8364
spec 7520 8364 7521
+ 15056 8364
* 51 389
+ 15695 8356
+ 1 8356
= 15696 15697
spec 56 248 2089
refl 15694
law 15700
subst 15698 15056 248 15699 15701
= 9556 9558
spec 7781 127 7782
spec 15703 248 15704
subst 15691 15694 15692 15702 15705
subst 15691 15692 15508 15693 15706
= 13676 5148
= 310 1
+ 127 51
spec 10010 51 10011
= 1 7519
= 7519 1
s 4796
= 7526 193
add0 127
law 15716
refl 15714
law 15718
subst 15715 4796 127 15717 15719
addS 127 0
law 15721
subst 15713 15714 349 15720 15722
refl 15710
law 15724
subst 15712 15710 349 15723 15725
subst 15709 15710 15688 15711 15726
refl 13641
law 15728
subst 15708 349 15688 15727 15729
subst 15687 15689 15508 15707 15730
refl 13642
law 15732
subst 15686 13641 15508 15731 15733
subst 15634 15668 15635 15685 15734
subst 15634 15635 15509 15667 15735
refl 15631
law 15737
subst 15633 13642 15509 15736 15738
= 15376 13682
spec 14912 1 14913
refl 15372
law 15742
subst 15740 8 13 15741 15743
subst 15507 15631 15510 15739 15744
subst 15507 15510 15407 15630 15745
refl 15373
law 15747
subst 15506 15372 15407 15746 15748
subst 15402 15408 15400 15505 15749
subst 15401 15373 15400 15750 15748
+ 15397 15517
+ 5157 127
+ 8385 15753
+ 17 15754
+ 15755 15520
= 15756 1
+ 8893 15396
+ 15394 15758
+ 1 15759
+ 5 15760
+ 6221 15754
+ 9601 15762
+ 5 15763
+ 17 15764
= 15765 1
+ 5 15759
+ 1 15767
+ 17 15763
+ 5 15769
= 15770 8
= 15769 1
+ 5 15758
+ 15394 15773
+ 17 15762
+ 9601 15775
= 15776 15426
+ 17 15433
+ 6221 25
= 15778 15779
+ 5 113
= 15459 15781
all 15782
spec 34 5 2089
spec 15783 8893 15784
spec 15780 15396 15785
refl 15774
law 15787
subst 15777 15773 15398 15786 15788
+ 17 15426
+ 9601 25
= 15790 15791
spec 15783 15394 15784
spec 15792 15758 15793
subst 15772 15774 15399 15789 15794
refl 15768
law 15796
subst 15771 15767 15399 15795 15797
spec 15783 1 15784
spec 32 15759 15799
subst 15766 15768 15400 15798 15800
+ 15396 15517
+ 5 15802
+ 15754 15520
+ 17 15804
= 15805 25
= 15804 1
+ 8893 15395
+ 15394 15808
+ 1 15809
+ 8365 15810
+ 6221 15753
+ 9601 15812
+ 5 15813
+ 8385 15814
= 15815 1
+ 8365 15809
+ 1 15817
+ 8385 15813
+ 5 15819
= 15820 8
= 15819 1
+ 8365 15808
+ 15394 15823
+ 8385 15812
+ 9601 15825
= 15826 15426
+ 8385 15433
+ 8385 1
+ 6221 15829
= 15828 15830
+ 8522 1
+ 5 15832
= 15447 15833
all 15834
spec 34 8365 2089
spec 15835 8893 15836
spec 15831 15395 15837
refl 15824
law 15839
subst 15827 15823 15758 15838 15840
+ 8385 15426
+ 9601 15829
= 15842 15843
spec 15835 15394 15836
spec 15844 15808 15845
subst 15822 15824 15759 15841 15846
refl 15818
law 15848
subst 15821 15817 15759 15847 15849
+ 8385 8
+ 5 15829
= 15851 15852
spec 15835 1 15836
spec 15853 15809 15854
subst 15816 15818 15760 15850 15855
+ 15395 15517
+ 8365 15857
+ 15753 15520
+ 8385 15859
= 15860 15829
= 15859 1
+ 8893 112
+ 15394 15863
+ 1 15864
+ 5155 15865
+ 6221 127
+ 9601 15867
+ 5 15868
+ 5157 15869
= 15870 1
+ 5155 15864
+ 1 15872
+ 5157 15868
+ 5 15874
= 15875 8
= 15874 1
+ 5155 15863
+ 15394 15878
+ 5157 15867
+ 9601 15880
= 15881 15426
+ 5157 15433
+ 6221 15442
= 15883 15884
+ 7810 8
+ 5 7826
= 15886 15887
all 15888
spec 34 5155 2089
spec 15889 8893 15890
spec 15885 112 15891
refl 15879
law 15893
subst 15882 15878 15808 15892 15894
+ 5157 15426
+ 9601 15442
= 15896 15897
spec 15889 15394 15890
spec 15898 15863 15899
subst 15877 15879 15809 15895 15900
refl 15873
law 15902
subst 15876 15872 15809 15901 15903
+ 5157 8
+ 5 15442
= 15905 15906
spec 15889 1 15890
spec 15907 15864 15908
subst 15871 15873 15810 15904 15909
+ 112 15517
+ 5155 15911
+ 127 15520
+ 5157 15913
= 15914 15442
= 15913 1
+ 112 15516
+ 1 15917
+ 127 15519
+ 5 15919
= 15920 8
= 15919 1
+ 112 8893
+ 15394 15923
+ 127 6221
+ 9601 15925
= 15926 15426
= 128 10504
spec 15 112 2089
spec 15928 8893 15929
refl 15924
law 15931
subst 15927 15923 15863 15930 15932
+ 127 15426
+ 9601 128
= 15934 15935
+ 248 8
+ 5 2190
= 15937 15938
all 15939
spec 34 112 2089
spec 15940 15394 15941
spec 15936 8893 15942
subst 15922 15924 15864 15933 15943
refl 15918
law 15945
subst 15921 15917 15864 15944 15946
+ 5 128
= 7854 15948
spec 15940 1 15941
spec 15949 15516 15950
subst 15916 15918 15865 15947 15951
refl 15912
law 15953
subst 15915 15911 15865 15952 15954
+ 15753 1
+ 5157 128
= 15956 15957
+ 7810 5
+ 15959 1
= 15960 15886
all 15961
spec 23 5155 2089
spec 15962 112 15963
spec 15958 15517 15964
subst 15862 15912 15866 15955 15965
subst 15862 15866 15810 15910 15966
refl 15858
law 15968
subst 15861 15857 15810 15967 15969
+ 15754 1
+ 8385 15956
= 15971 15972
spec 15449 15395 15450
spec 15973 15517 15974
subst 15807 15858 15811 15970 15975
subst 15807 15811 15760 15856 15976
refl 15803
law 15978
subst 15806 15802 15760 15977 15979
+ 15755 1
+ 17 15971
= 15981 15982
spec 15461 15396 15462
spec 15983 15517 15984
subst 15757 15803 15761 15980 15985
subst 15757 15761 15400 15801 15986
+ 15397 14226
+ 15755 15386
= 15989 15981
= 15386 1
* 15509 1
* 15513 5
= 15993 1
* 15508 1
+ 55 15995
* 15512 5
+ 252 15997
= 15998 1
+ 1 15995
+ 5 15997
= 16001 8
= 15997 1
* 8364 1
+ 16004 8901
* 8356 5
+ 16006 6229
= 16007 1
+ 15394 8901
+ 9601 6229
= 16010 15426
refl 16009
law 16012
subst 16011 8901 8893 8906 16013
= 16007 9565
= 16006 1
* 127 8893
* 248 6221
= 16018 1
* 8942 248
* 5155 1
* 5 8901
= 16021 16022
spec 85 127 8898
spec 16023 248 16024
* 8864 248
* 5168 389
= 16027 5148
= 8901 8893
spec 66 127 2089
spec 16029 1 16030
refl 16026
law 16032
subst 16028 8864 8942 16031 16033
= 1 16027
spec 9280 1 9281
spec 8848 248 16036
subst 16035 16026 16017 16037 16033
subst 16019 16026 16020 16034 16038
subst 16019 16020 15394 16025 16039
* 127 8901
* 248 6229
= 16042 8901
refl 16041
law 16044
subst 16043 8901 8893 8906 16045
spec 9775 1 9776
subst 16016 16041 16017 16046 16047
subst 16016 16017 15394 16040 16048
refl 16005
law 16050
subst 16015 16004 15394 16049 16051
subst 16008 16009 15516 16014 16052
* 15512 1
+ 9773 5121
= 16054 16055
* 15659 1
+ 9799 59
= 16057 16058
all 16059
spec 80 8364 2089
spec 16060 248 16061
spec 16056 1 16062
subst 16003 16005 15516 16053 16063
refl 16000
law 16065
subst 16002 15995 15516 16064 16066
+ 1 15997
= 15998 16068
refl 15996
law 16070
subst 16069 55 1 9567 16071
subst 15999 16000 15517 16067 16072
* 15513 1
+ 55 16054
= 16074 16075
spec 7781 15508 7782
spec 16076 1 16077
subst 15994 15996 15517 16073 16078
= 15386 64
subst 16080 13642 15509 15736 15389
subst 15991 15992 15517 16079 16081
refl 15988
law 16083
subst 15990 14226 15517 16082 16084
+ 1 15386
= 15392 16086
= 15383 1
= 15383 10504
= 15382 1
= 15382 70
refl 15379
law 16092
subst 16091 13642 15509 15736 16093
subst 16090 15543 15404 15583 16094
refl 15380
law 16096
subst 16089 15379 15404 16095 16097
subst 16088 15429 15397 15465 16098
+ 15380 14226
refl 16100
law 16101
subst 16087 15380 15397 16099 16102
subst 15393 15988 15752 16085 16103
subst 15393 15752 15400 15987 16104
subst 15393 15400 15373 15751 16105
subst 15385 14226 17 15391 16106
subst 15378 15380 389 15381 16107
mp 15374 15375 16108
intro 16109
mp 15371 2089 16110
intro 16111
gen 16112
mp 15366 2089 16113
intro 16114
dne 16115
mp 15363 2089 16116
intro 16117
gen 16118
mp 698 15358 16119
intro 16120
dne 16121
mp 712 15352 16122
intro 16123
intro 16124
intro 16125
gen 16126
gen 16127
gen 16128
gen 16129
gen 16130
mp 722 15345 16131
intro 16132
+ 10204 17
* 893 16134
+ 112 16135
= 16136 1
* 1 5140
* 112 112
* 17 16139
* 1 16140
+ 17 5140
+ 5 16142
+ 16141 16143
+ 16138 16144
+ 8352 16145
+ 64 16146
* 5 16134
+ 16148 112
* 16149 349
+ 16150 17
= 1 16151
= 16151 1
+ 16141 16142
+ 16138 16154
+ 8352 16155
+ 64 16156
+ 16157 5
* 112 127
* 5 16159
* 127 127
* 112 16161
* 5 16162
+ 112 16159
+ 16163 16164
+ 16160 16165
+ 8398 16166
+ 5138 16167
+ 16168 17
= 16169 1
+ 16156 5
+ 64 16171
+ 16167 17
+ 5138 16173
= 16174 9117
= 16173 1
+ 16155 5
+ 8352 16177
+ 16166 17
+ 8398 16179
= 16180 8427
= 16179 1
+ 16154 5
+ 16138 16183
+ 16165 17
+ 16160 16185
+ 16160 1
= 16186 16187
= 16185 1
+ 16142 5
+ 16141 16190
+ 16164 17
+ 16163 16192
+ 16163 1
= 16193 16194
= 16192 1
+ 5 5140
+ 17 16197
+ 112 25
+ 17 113
= 16199 16200
all 15949
spec 34 17 2089
spec 16202 5 16203
spec 16201 5140 16204
+ 17 9095
+ 16159 17
+ 112 16207
= 16208 113
+ 16159 1
+ 1 16159
= 16210 16211
spec 15 5140 2089
spec 16212 5 16213
refl 16206
law 16215
subst 16209 9095 16197 16214 16216
+ 16164 1
+ 112 16210
= 16218 16219
spec 7856 5140 7857
spec 16220 5 16221
subst 16196 16206 16198 16217 16222
subst 16196 16198 16143 16205 16223
refl 16191
law 16225
subst 16195 16190 16143 16224 16226
+ 16165 1
+ 16163 16218
= 16228 16229
* 248 248
* 127 16231
* 17 16232
+ 16233 5
+ 16234 1
+ 16233 8
= 16235 16236
all 16237
spec 23 16141 2089
spec 16238 16142 16239
spec 16230 5 16240
subst 16189 16191 16144 16227 16241
refl 16184
law 16243
subst 16188 16183 16144 16242 16244
+ 16166 1
+ 16160 16228
= 16246 16247
* 17 8364
+ 16249 5
+ 16250 1
+ 16249 8
= 16251 16252
all 16253
spec 23 16138 2089
spec 16254 16154 16255
spec 16248 5 16256
subst 16182 16184 16145 16245 16257
refl 16178
law 16259
subst 16181 16177 16145 16258 16260
+ 16167 1
+ 8398 16246
= 16262 16263
spec 8803 16155 8804
spec 16264 5 16265
subst 16176 16178 16146 16261 16266
refl 16172
law 16268
subst 16175 16171 16146 16267 16269
+ 16168 1
+ 5138 16262
= 16271 16272
spec 10030 16156 10031
spec 16273 5 16274
subst 16170 16172 16147 16270 16275
= 16151 42
= 16150 1
+ 16138 17
+ 64 16279
+ 51 112
* 16280 16281
+ 16160 112
+ 5138 16283
* 16284 15688
= 16285 1
+ 64 8352
+ 16287 16155
+ 5138 8398
+ 16289 1
+ 5138 8427
= 16290 16291
spec 10030 8352 10031
spec 16292 16155 16293
* 64 16281
* 16279 16281
+ 16295 16296
* 5138 15688
* 16283 15688
+ 16298 16299
= 16300 1
+ 16287 16296
+ 16289 16299
= 16303 16290
= 16299 1
+ 16138 16141
+ 16306 16142
+ 16160 16163
+ 16308 1
+ 16160 16194
= 16309 16310
spec 16254 16141 16255
spec 16311 16142 16312
* 16138 16281
* 17 16281
+ 16314 16315
* 16160 15688
* 112 15688
+ 16317 16318
= 16319 1
+ 16306 16315
+ 16308 16318
= 16322 16309
= 16318 1
+ 15555 5140
* 112 51
+ 16326 16159
= 16327 16211
spec 53 17 2089
refl 16325
law 16330
subst 16328 15555 17 16329 16331
* 112 470
+ 16326 492
= 16333 16334
* 127 8
* 127 5
+ 16337 8864
= 16336 16338
all 16339
spec 74 17 2089
spec 16340 51 16341
spec 16335 112 16342
subst 16324 16325 16142 16332 16343
refl 16321
law 16345
subst 16323 16315 16142 16344 16346
+ 1 16318
= 16319 16348
= 16317 1
* 16138 51
* 16138 112
+ 16351 16352
* 16160 51
* 16160 127
+ 16354 16355
= 16356 1
+ 16138 16352
+ 16160 16355
= 16359 16187
= 16355 1
* 5140 112
* 1 16362
* 16159 127
* 5 16364
= 16365 59
* 16159 1
* 112 8864
= 16367 16368
* 16337 1
* 127 59
= 16370 16371
all 16372
spec 86 17 2089
spec 16373 112 16374
spec 16369 112 16375
refl 16363
law 16377
subst 16366 16362 16140 16376 16378
* 16160 1
* 5 16367
= 16380 16381
spec 85 5140 8898
spec 16382 112 16383
subst 16361 16363 16141 16379 16384
refl 16358
law 16386
subst 16360 16352 16141 16385 16387
+ 1 16355
= 16356 16389
spec 53 16138 2089
refl 16353
law 16392
subst 16390 16351 16138 16391 16393
subst 16357 16358 16306 16388 16394
* 16160 470
+ 16354 16380
= 16396 16397
* 16249 8
* 16249 5
* 16249 1
+ 16400 16401
= 16399 16402
all 16403
spec 74 16138 2089
spec 16404 51 16405
spec 16398 112 16406
subst 16350 16353 16306 16395 16407
refl 16316
law 16409
subst 16349 16314 16306 16408 16410
subst 16320 16321 16307 16347 16411
* 16283 1
+ 16380 492
= 16413 16414
* 16250 1
+ 16401 59
= 16416 16417
all 16418
spec 80 16138 2089
spec 16419 17 16420
spec 16415 16281 16421
subst 16305 16316 16307 16412 16422
subst 16305 16307 16155 16313 16423
refl 16302
law 16425
subst 16304 16296 16155 16424 16426
+ 1 16299
= 16300 16428
= 16298 1
* 64 51
+ 16431 9042
* 5138 51
+ 16433 9045
= 16434 1
+ 64 9042
+ 5138 9045
= 16437 9117
refl 16436
law 16439
subst 16438 9042 8352 9087 16440
+ 1 9045
= 16434 16442
spec 53 64 2089
refl 16432
law 16445
subst 16443 16431 64 16444 16446
subst 16435 16436 16287 16441 16447
* 5138 470
+ 16433 9083
= 16449 16450
spec 9990 51 9991
spec 16451 112 16452
subst 16430 16432 16287 16448 16453
refl 16297
law 16455
subst 16429 16295 16287 16454 16456
subst 16301 16302 16288 16427 16457
* 16284 1
+ 9083 16413
= 16459 16460
spec 9099 16279 9100
spec 16461 16281 16462
subst 16286 16297 16288 16458 16463
subst 16286 16288 16157 16294 16464
* 16280 387
* 16284 349
= 16467 16459
= 349 1
+ 112 51
spec 15928 51 15929
= 1 15710
= 15710 1
s 4715
= 15714 193
add0 112
law 16476
refl 16474
law 16478
subst 16475 4715 112 16477 16479
addS 112 0
law 16481
subst 16473 16474 387 16480 16482
refl 16470
law 16484
subst 16472 16470 387 16483 16485
subst 16469 16470 16281 16471 16486
refl 16466
law 16488
subst 16468 387 16281 16487 16489
* 1 349
= 16150 16491
= 16149 1
+ 64 16138
+ 16494 17
+ 5138 16160
+ 16496 1
+ 5138 16187
= 16497 16498
spec 10030 16138 10031
spec 16499 17 16500
= 16149 13351
= 16148 1
* 1 16197
* 5 25
+ 5138 59
= 16505 16506
spec 73 5 15601
spec 16507 5140 16508
= 16148 59
= 16134 1
= 16134 42
= 8864 8942
spec 66 112 2089
spec 16513 17 16514
refl 678
law 16516
subst 16512 586 5140 16515 16517
subst 16511 9095 16197 16214 16518
refl 681
law 16520
subst 16510 678 16197 16519 16521
subst 16503 16504 16494 16509 16522
refl 682
law 16524
subst 16502 681 16494 16523 16525
subst 16493 16495 16280 16501 16526
refl 683
law 16528
subst 16492 682 16280 16527 16529
subst 16278 16466 16282 16490 16530
subst 16278 16282 16157 16465 16531
refl 684
law 16533
subst 16277 683 16157 16532 16534
subst 16153 16158 16147 16276 16535
subst 16152 684 16147 16536 16534
+ 16141 16197
+ 16138 16538
+ 8352 16539
+ 64 16540
+ 17 16541
+ 17 16159
+ 16163 16543
+ 16160 16544
+ 8398 16545
+ 5138 16546
+ 112 16547
= 16548 1
+ 17 16540
+ 64 16550
+ 112 16546
+ 5138 16552
= 16553 9117
= 16552 1
+ 17 16539
+ 8352 16556
+ 112 16545
+ 8398 16558
= 16559 8427
= 16558 1
+ 17 16538
+ 16138 16562
+ 112 16544
+ 16160 16564
= 16565 16187
= 16564 1
+ 16141 16198
+ 112 16543
+ 16163 16569
= 16570 16194
refl 16568
law 16572
subst 16571 16198 16143 16205 16573
+ 112 16194
+ 16163 113
= 16575 16576
spec 16202 16141 16203
spec 16577 16197 16578
subst 16567 16568 16144 16574 16579
refl 16563
law 16581
subst 16566 16562 16144 16580 16582
+ 112 16187
+ 16160 113
= 16584 16585
spec 16202 16138 16203
spec 16586 16538 16587
subst 16561 16563 16145 16583 16588
refl 16557
law 16590
subst 16560 16556 16145 16589 16591
+ 112 8427
+ 8398 113
= 16593 16594
spec 16202 8352 16203
spec 16595 16539 16596
subst 16555 16557 16146 16592 16597
refl 16551
law 16599
subst 16554 16550 16146 16598 16600
+ 112 9117
+ 5138 113
= 16602 16603
spec 16202 64 16203
spec 16604 16540 16605
subst 16549 16551 16147 16601 16606
= 16136 113
= 16135 1
+ 1 5172
+ 51 16610
* 16611 16197
+ 5 8362
+ 51 16613
* 16614 16543
= 16615 1
+ 8352 16306
+ 64 16617
+ 16197 16618
+ 8398 16308
+ 5138 16620
+ 16543 16621
= 16622 1
+ 16141 5140
+ 16138 16624
+ 8352 16625
+ 64 16626
+ 5 16627
+ 16163 16159
+ 16160 16629
+ 8398 16630
+ 5138 16631
+ 17 16632
= 16633 1
+ 5 16626
+ 64 16635
+ 17 16631
+ 5138 16637
= 16638 9117
= 16637 1
+ 5 16625
+ 8352 16641
+ 17 16630
+ 8398 16643
= 16644 8427
= 16643 1
+ 5 16624
+ 16138 16647
+ 17 16629
+ 16160 16649
= 16650 16187
+ 17 16194
+ 16163 25
= 16652 16653
spec 15783 16141 15784
spec 16654 5140 16655
refl 16648
law 16657
subst 16651 16647 16538 16656 16658
+ 17 16187
+ 16160 25
= 16660 16661
spec 15783 16138 15784
spec 16662 16624 16663
subst 16646 16648 16539 16659 16664
refl 16642
law 16666
subst 16645 16641 16539 16665 16667
+ 17 8427
+ 8398 25
= 16669 16670
spec 15783 8352 15784
spec 16671 16625 16672
subst 16640 16642 16540 16668 16673
refl 16636
law 16675
subst 16639 16635 16540 16674 16676
+ 17 9117
+ 5138 25
= 16678 16679
spec 15783 64 15784
spec 16680 16626 16681
subst 16634 16636 16541 16677 16682
+ 5140 16618
+ 5 16684
+ 16159 16621
+ 17 16686
= 16687 25
= 16686 1
+ 5140 16617
+ 64 16690
+ 16159 16620
+ 5138 16692
= 16693 9117
= 16692 1
+ 5140 16306
+ 8352 16696
+ 16159 16308
+ 8398 16698
= 16699 8427
= 16698 1
+ 5140 16141
+ 16138 16702
+ 16159 16163
+ 16160 16704
= 16705 16187
spec 16212 16141 16213
refl 16703
law 16708
subst 16706 16702 16624 16707 16709
+ 16159 16187
+ 16160 16210
= 16711 16712
+ 8364 8
+ 8364 1
+ 5 16715
= 16714 16716
all 16717
spec 34 5140 2089
spec 16718 16138 16719
spec 16713 16141 16720
subst 16701 16703 16625 16710 16721
refl 16697
law 16723
subst 16700 16696 16625 16722 16724
+ 16159 8427
+ 8398 16210
= 16726 16727
spec 16718 8352 16719
spec 16728 16306 16729
subst 16695 16697 16626 16725 16730
refl 16691
law 16732
subst 16694 16690 16626 16731 16733
+ 16159 9117
+ 5138 16210
= 16735 16736
spec 16718 64 16719
spec 16737 16617 16738
subst 16689 16691 16627 16734 16739
refl 16685
law 16741
subst 16688 16684 16627 16740 16742
+ 16543 1
+ 17 16210
= 16744 16745
spec 15461 5140 15462
spec 16746 16618 16747
subst 16623 16685 16628 16743 16748
subst 16623 16628 16541 16683 16749
* 51 16197
* 16610 16197
+ 16751 16752
* 51 16543
* 16613 16543
+ 16754 16755
= 16756 1
+ 16197 16752
+ 16543 16755
= 16759 16744
= 16755 1
+ 8352 16141
+ 16494 16762
+ 8398 16163
+ 16496 16764
= 16765 1
+ 16138 16762
+ 64 16767
+ 16160 16764
+ 5138 16769
= 16770 9117
+ 16160 8427
+ 8398 16187
= 16772 16773
+ 16249 1
+ 5 16775
= 16252 16776
all 16777
spec 34 16138 2089
spec 16778 8352 16779
spec 16774 16141 16780
refl 16768
law 16782
subst 16771 16767 16617 16781 16783
spec 16499 16762 16500
subst 16766 16768 16618 16784 16785
* 5172 16197
+ 16504 16787
* 5 16543
* 8362 16543
+ 16789 16790
= 16791 1
+ 16494 16787
+ 16496 16790
= 16794 16497
= 16790 1
* 5172 5
* 5172 5140
+ 16797 16798
* 8362 17
* 8362 16159
+ 16800 16801
= 16802 1
+ 8352 16798
+ 8398 16801
= 16805 8427
= 16801 1
* 112 5140
* 1 16808
* 127 16159
* 5 16810
= 16811 59
= 16810 1
* 586 112
* 10204 127
= 16815 8942
refl 16814
law 16817
subst 16816 586 5140 16515 16818
= 1 16815
* 10204 1
* 127 492
= 16821 16822
spec 8849 17 8850
spec 16823 112 16824
subst 16820 16814 16808 16825 16818
subst 16813 16814 16362 16819 16826
subst 16813 16362 16140 16376 16827
refl 16809
law 16829
subst 16812 16808 16140 16828 16830
* 8362 1
* 5 8864
= 16832 16833
spec 85 112 8898
spec 16834 5140 16835
subst 16807 16809 16141 16831 16836
refl 16804
law 16838
subst 16806 16798 16141 16837 16839
+ 1 16801
= 16802 16841
= 16800 1
* 1 148
* 5 146
= 16845 59
spec 16513 5 16514
refl 16844
law 16848
subst 16846 148 8351 16847 16849
spec 16834 5 16835
subst 16843 16844 8352 16850 16851
refl 16799
law 16853
subst 16842 16797 8352 16852 16854
subst 16803 16804 16762 16840 16855
* 8362 25
+ 16800 16832
= 16857 16858
* 5133 8
* 5133 5
* 5133 1
+ 16861 16862
= 16860 16863
all 16864
spec 74 5172 2089
spec 16865 5 16866
spec 16859 5140 16867
subst 16796 16799 16762 16856 16868
refl 16793
law 16870
subst 16795 16787 16762 16869 16871
+ 1 16790
= 16791 16873
refl 16788
law 16875
subst 16874 16504 16494 16509 16876
subst 16792 16793 16763 16872 16877
* 16613 1
+ 59 16832
= 16879 16880
spec 79 5172 15626
spec 16881 16197 16882
subst 16761 16788 16763 16878 16883
subst 16761 16763 16618 16786 16884
refl 16758
law 16886
subst 16760 16752 16618 16885 16887
+ 1 16755
= 16756 16889
= 16754 1
* 51 5140
+ 252 16892
* 51 16159
+ 7717 16894
= 16895 1
+ 5 16892
+ 17 16894
= 16898 25
spec 56 5140 2089
refl 16897
law 16901
subst 16899 16892 5140 16900 16902
+ 1 16894
= 16895 16904
refl 16893
law 16906
subst 16905 252 5 9186 16907
subst 16896 16897 16197 16903 16908
* 51 25
+ 7717 55
= 16910 16911
spec 9019 5 9020
spec 16912 5140 16913
subst 16891 16893 16197 16909 16914
refl 16753
law 16916
subst 16890 16751 16197 16915 16917
subst 16757 16758 16619 16888 16918
* 16614 1
+ 55 16879
= 16920 16921
spec 7781 16610 7782
spec 16922 16197 16923
subst 16616 16753 16619 16919 16924
subst 16616 16619 16541 16750 16925
* 16611 678
* 16614 16134
= 16928 16920
refl 16927
law 16930
subst 16929 678 16197 16519 16931
* 1 16134
= 16135 16933
= 893 1
+ 16610 51
+ 16613 51
= 16937 1
+ 51 5172
+ 1 16939
+ 5 470
= 16941 7417
spec 34 1 2089
spec 33 51 16943
spec 16942 5172 16944
+ 5172 51
+ 1 16946
+ 8362 51
+ 5 16948
= 16949 8
+ 8362 1
+ 1 8362
= 16951 16952
spec 15 5172 2089
spec 16953 51 16954
refl 16947
law 16956
subst 16950 16946 16939 16955 16957
+ 16613 1
+ 5 16951
= 16959 16960
spec 22 5172 15502
spec 16961 51 16962
subst 16938 16947 16940 16958 16963
subst 16938 16940 16611 16945 16964
s 16610
= 1 16937
+ 16610 0
s 16968
+ 16613 0
s 16970
= 16971 193
add0 16610
law 16973
refl 16969
law 16975
subst 16972 16968 16610 16974 16976
addS 16610 0
law 16978
subst 16938 16969 16966 16977 16979
refl 16936
law 16981
subst 16967 16936 16966 16980 16982
= 893 193
= 796 1
* 16281 1
* 15688 5
= 16987 1
+ 55 492
+ 252 16337
= 16990 1
+ 1 492
+ 5 16337
= 16993 8
spec 16513 1 16514
refl 16992
law 16996
subst 16994 492 5172 16995 16997
+ 1 16337
= 16990 16999
refl 16989
law 17001
subst 17000 55 1 9567 17002
subst 16991 16992 16610 16998 17003
* 15688 1
+ 55 8864
= 17005 17006
spec 7781 112 7782
spec 17007 1 17008
subst 16988 16989 16610 17004 17009
= 796 64
refl 541
law 17012
subst 17011 387 16281 16487 17013
subst 16985 16986 16610 17010 17014
refl 677
law 17016
subst 16984 541 16610 17015 17017
subst 16935 16966 16936 16983 17018
subst 16935 16936 16611 16965 17019
refl 679
law 17021
subst 16934 677 16611 17020 17022
subst 16609 16927 16612 16932 17023
subst 16609 16612 16541 16926 17024
refl 680
law 17026
subst 16608 679 16541 17025 17027
subst 16137 16542 16147 16607 17028
subst 16137 16147 684 16537 17029
gen 17030
gen 17031
gen 17032
gen 17033
mp 689 16133 17034
intro 17035
imp 656 14939
all 17037
imp 17038 89
all 17039
imp 17040 89
imp 204 17041
all 17042
spec 17042 1 2089
spec 92 1 2089
mp 92 17044 17045
intro 17046
imp 540 14939
all 17048
imp 17049 89
all 17050
imp 17051 89
imp 612 17052
imp 17042 17053
all 17054
imp 1240 667
all 17056
imp 17057 89
all 17058
imp 17059 89
imp 97 17060
ind 17042
* 6 112
s 17063
* 17064 1
* 273 0
s 17066
= 17065 17067
imp 17068 89
all 17069
imp 17070 89
imp 1240 17071
all 17072
spec 17058 0 2089
spec 181 1 2089
imp 97 186
imp 454 17076
imp 108 11066
imp 1741 17078
all 17079
spec 125 193 2089
spec 17080 0 17081
spec 17077 1 17082
mp 1240 17083 2089
mp 97 17084 2449
mp 180 17075 17085
intro 17086
dne 17087
intro 17088
gen 17089
mp 17073 17074 17090
intro 17091
intro 17092
mp 17061 17062 17093
spec 14185 5 14186
mp 102 17095 14188
mp 612 17096 2089
mp 204 2089 17097
* 13677 17
s 17099
= 14949 17100
imp 17101 89
all 17102
imp 17103 89
imp 4499 17104
all 17105
imp 17106 89
all 17107
imp 17108 89
* 617 5
= 17110 15140
imp 17111 89
all 17112
imp 17113 89
imp 17114 89
all 17115
* 746 5
= 17117 15151
imp 17118 89
all 17119
imp 17120 89
imp 17121 89
all 17122
imp 17123 89
imp 2110 17124
imp 4293 17125
imp 13675 17126
imp 13668 17127
imp 13236 13725
imp 483 17129
all 17130
* 912 5
s 15176
= 17132 17133
imp 17134 89
all 17135
imp 17136 89
imp 17137 89
all 17138
imp 17139 89
imp 612 17140
imp 2577 17141
imp 17131 17142
imp 13721 17143
all 17144
= 470 351
imp 17146 89
all 17147
imp 17148 89
= 59 312
imp 17150 89
all 17151
imp 17152 89
imp 601 17153
imp 483 17154
all 17155
* 944 5
* 12964 1
s 17158
= 17157 17159
imp 17160 89
all 17161
imp 17162 89
imp 17163 89
all 17164
imp 17165 89
imp 612 17166
imp 234 17167
imp 17156 17168
imp 17149 17169
all 17170
all 17171
spec 633 112 2089
spec 17172 17 17173
spec 17145 17 17174
spec 17128 5 17175
mp 597 17176 2089
mp 608 17177 2089
spec 92 17 2089
mp 4237 17178 17179
mp 965 17180 2089
= 7 310
imp 17182 89
all 17183
imp 17184 89
* 15281 17
s 17186
= 15313 17187
imp 17188 89
all 17189
imp 17190 89
imp 17185 17191
all 17192
imp 17193 89
all 17194
imp 17195 89
= 7 390
imp 17197 89
all 17198
imp 17199 89
* 13938 1
* 13969 17
s 17202
= 17201 17203
imp 17204 89
all 17205
imp 17206 89
imp 17200 17207
all 17208
imp 17209 89
all 17210
imp 17211 89
* 127 17187
+ 17213 17
* 15281 17214
s 17215
= 15313 17216
imp 17217 89
all 17218
imp 17219 89
imp 17185 17220
all 17221
* 17 15140
+ 17223 1
spec 17210 17224 2089
* 944 1
= 17226 5
imp 17227 89
all 17228
imp 17229 89
s 15386
* 14998 17231
* 112 17231
+ 17233 5
* 13677 17234
s 17235
= 1 17216
* 15281 1
s 17238
* 127 17239
+ 17240 1
* 15281 17241
s 17242
* 15283 17239
= 17243 17244
* 13969 1
s 17246
* 5 17247
+ 17248 1
* 13969 17249
s 17250
* 13969 5
s 17252
* 17253 17247
= 17251 17254
all 17255
spec 644 13677 2089
spec 17256 112 17257
spec 17245 5 17258
refl 17236
law 17260
subst 17237 17236 17232 17259 17261
imp 2876 89
* 15283 17187
= 15313 17264
imp 17265 89
all 17266
imp 17267 89
* 13969 248
s 17269
= 17226 17270
imp 17271 89
all 17272
imp 17273 89
* 17270 5
= 17226 17275
imp 17276 89
all 17277
imp 17278 89
imp 17274 17279
= 15233 17
imp 17281 89
all 17282
imp 17283 89
= 15233 69
imp 17285 89
all 17286
imp 17287 89
imp 17284 17288
all 17289
* 193 389
s 17291
spec 503 17292 2089
spec 17290 14998 17293
spec 17280 17231 17294
= 17201 17270
imp 17296 89
all 17297
imp 17298 89
imp 15310 17299
spec 17300 1 2089
spec 209 127 14886
spec 506 1 2089
spec 505 127 17303
mp 17185 17304 2089
mp 3527 17302 17305
mp 17263 17306 2089
mp 2188 17301 17307
mp 15317 17295 17308
mp 17268 2089 17309
intro 17310
* 13969 112
s 17312
* 17270 17313
= 17201 17314
imp 17315 89
all 17316
imp 17317 89
subst 2485 1 127 2089 2487
* 390 312
s 17320
* 17321 1
= 17322 5
imp 17323 89
all 17324
imp 17325 89
* 17231 14998
= 1 17264
* 15283 1
* 1 15283
= 17329 17330
spec 66 14998 2089
spec 17331 17231 17332
refl 17232
law 17334
subst 17328 17232 17327 17333 17335
* 12934 1
= 17337 17187
imp 17338 89
all 17339
imp 17340 89
= 17322 17313
imp 17342 89
all 17343
imp 17344 89
* 17313 5
= 17322 17346
imp 17347 89
all 17348
imp 17349 89
imp 17345 17350
* 352 341
s 17352
* 17353 1
= 17354 17
imp 17355 89
all 17356
imp 17357 89
= 17354 69
imp 17359 89
all 17360
imp 17361 89
imp 17358 17362
all 17363
spec 503 12905 2089
spec 17364 17231 17365
spec 17351 14998 17366
* 12905 17
= 17368 17231
spec 17339 17 2089
mp 17369 17370 2089
intro 17371
mp 17341 17367 17372
subst 17326 17327 17232 17336 17373
subst 17318 127 1 17319 17374
mp 17268 2089 17375
intro 17376
mp 17263 17311 17377
intro 17378
dne 17379
subst 17230 17232 17236 17262 17380
intro 17381
gen 17382
mp 17222 17225 17383
intro 17384
mp 17212 2089 17385
intro 17386
gen 17387
mp 17113 2089 17388
intro 17389
dne 17390
mp 17196 2089 17391
intro 17392
gen 17393
mp 17116 17181 17394
intro 17395
dne 17396
mp 17109 2089 17397
intro 17398
gen 17399
mp 17040 17098 17400
intro 17401
dne 17402
intro 17403
intro 17404
gen 17405
mp 17055 17094 17406
mp 17043 17047 17407
intro 17408
intro 17409
gen 17410
gen 17411
mp 676 17036 17412
intro 17413
s 148
* 17 17415
+ 17416 5
* 112 17417
s 17418
= 17419 1
* 17 17
* 5 17421
* 1 17422
+ 9128 5138
+ 17423 17424
+ 51 17425
s 586
* 17427 17415
= 1 17428
= 17428 1
+ 51 5138
+ 51 9128
* 17431 17432
+ 51 5140
+ 51 8351
* 17434 17435
= 17436 1
+ 17423 5138
+ 17432 17438
* 5 16140
+ 17440 5140
+ 17435 17441
= 17442 1
+ 9128 17438
+ 51 17444
+ 8351 17441
+ 51 17446
= 17447 470
+ 17440 1
+ 8351 17449
+ 8351 1
+ 17440 17451
= 17450 17452
+ 8397 8
+ 8397 1
+ 5 17455
= 17454 17456
all 17457
spec 34 9128 2089
spec 17458 17423 17459
spec 17453 5138 17460
refl 17445
law 17462
subst 17448 17444 17425 17461 17463
+ 17435 1
+ 51 17451
= 17465 17466
spec 7419 9128 7420
spec 17467 17438 17468
subst 17443 17445 17426 17464 17469
* 51 17432
* 5138 17432
+ 17471 17472
* 51 17435
* 5140 17435
+ 17474 17475
= 17476 1
+ 17432 17472
+ 17435 17475
= 17479 17465
= 17475 1
+ 5138 17423
+ 5140 1
+ 1 5140
= 17483 17484
spec 15 5138 2089
spec 17485 17423 17486
* 5138 9128
+ 16433 17488
* 5140 51
* 5140 8351
+ 17490 17491
= 17492 1
+ 5138 17488
+ 5140 17491
= 17495 17483
= 17491 1
* 1 17421
* 5 17498
* 5 16139
* 17 17500
= 17501 1
* 64 17421
spec 9085 17421 9086
* 59 17421
* 69 16139
* 1 16139
= 17506 17507
refl 17505
law 17509
subst 17508 59 64 9131 17510
= 1 17506
spec 84 17421 9136
subst 17512 17505 17499 17513 17510
subst 17502 17505 17503 17511 17514
subst 17502 17503 17423 17504 17515
* 17 9128
* 5 17517
* 112 8351
* 17 17519
= 17520 70
= 17519 1
* 9128 17
* 8351 1
* 5 492
= 17524 17525
spec 85 17 8898
spec 17526 17 17527
* 70 17
* 148 112
= 17530 5172
spec 5195 1 5196
refl 17529
law 17533
subst 17531 70 9128 17532 17534
= 1 17530
spec 16373 1 16374
spec 5163 17 17537
subst 17536 17529 17517 17538 17534
subst 17522 17529 17523 17535 17539
subst 17522 17523 17498 17528 17540
refl 17518
law 17542
subst 17521 17517 17498 17541 17543
spec 5206 9128 5207
subst 17497 17518 17499 17544 17545
subst 17497 17499 17423 17516 17546
refl 17494
law 17548
subst 17496 17488 17423 17547 17549
+ 1 17491
= 17492 17551
spec 53 5138 2089
refl 17489
law 17554
subst 17552 16433 5138 17553 17555
subst 17493 17494 17482 17550 17556
* 5140 470
+ 17490 5204
= 17558 17559
* 16159 8
* 16159 5
+ 17562 16367
= 17561 17563
all 17564
spec 74 5138 2089
spec 17565 51 17566
spec 17560 9128 17567
subst 17481 17489 17482 17557 17568
subst 17481 17482 17438 17487 17569
refl 17478
law 17571
subst 17480 17472 17438 17570 17572
+ 1 17475
= 17476 17574
= 17474 1
* 51 51
* 51 9128
+ 17577 17578
* 51 8351
+ 17577 17580
= 17581 1
+ 51 17578
+ 51 17580
= 17584 470
spec 56 9128 2089
refl 17583
law 17587
subst 17585 17578 9128 17586 17588
+ 1 17580
= 17581 17590
spec 56 51 2089
refl 17579
law 17593
subst 17591 17577 51 17592 17594
subst 17582 17583 17432 17589 17595
* 51 470
+ 17577 55
= 17597 17598
spec 9019 51 9020
spec 17599 9128 17600
subst 17576 17579 17432 17596 17601
refl 17473
law 17603
subst 17575 17471 17432 17602 17604
subst 17477 17478 17439 17573 17605
* 17434 1
+ 55 5204
= 17607 17608
spec 7781 5138 7782
spec 17609 17432 17610
subst 17437 17473 17439 17606 17611
subst 17437 17439 17426 17470 17612
* 17431 635
* 17434 17415
= 17615 17607
= 17415 1
+ 9128 51
+ 1 8351
= 17451 17619
spec 15 9128 2089
spec 17620 51 17621
s 9128
+ 8351 51
= 1 17624
= 17624 1
+ 9128 0
s 17627
+ 8351 0
s 17629
= 17630 193
add0 9128
law 17632
refl 17628
law 17634
subst 17631 17627 9128 17633 17635
addS 9128 0
law 17637
subst 17626 17628 17623 17636 17638
refl 17618
law 17640
subst 17625 17618 17623 17639 17641
= 17415 193
refl 635
law 17644
subst 17643 70 9128 17532 17645
subst 17617 17623 17618 17642 17646
subst 17617 17618 17432 17622 17647
refl 17614
law 17649
subst 17616 635 17432 17648 17650
* 1 17415
= 17428 17652
= 17427 1
+ 5138 51
spec 17485 51 17486
s 5138
+ 5140 51
= 1 17658
= 17658 1
+ 5138 0
s 17661
+ 5140 0
s 17663
= 17664 193
add0 5138
law 17666
refl 17662
law 17668
subst 17665 17661 5138 17667 17669
addS 5138 0
law 17671
subst 17660 17662 17657 17670 17672
refl 17655
law 17674
subst 17659 17655 17657 17673 17675
= 17427 193
refl 640
law 17678
subst 17677 69 5138 5197 17679
subst 17654 17657 17655 17676 17680
subst 17654 17655 17431 17656 17681
refl 641
law 17683
subst 17653 640 17431 17682 17684
subst 17430 17614 17433 17651 17685
subst 17430 17433 17426 17613 17686
subst 17429 641 17426 17687 17684
+ 17425 51
+ 8351 5140
+ 17440 17690
+ 17691 51
= 17692 1
+ 51 17424
+ 17423 17694
+ 17440 470
+ 51 17449
= 17696 17697
* 17 16162
+ 17699 8
+ 17699 1
+ 5 17701
= 17700 17702
all 17703
spec 34 17423 2089
spec 17704 51 17705
spec 17698 17424 17706
+ 17424 51
+ 17423 17708
+ 17690 51
+ 17440 17710
= 17711 17449
= 17710 1
+ 9128 17431
+ 8351 470
= 17715 17466
spec 17458 51 17459
spec 17716 5138 17717
+ 9128 17655
+ 8351 17658
= 17720 17451
refl 17719
law 17722
subst 17721 17655 17431 17656 17723
+ 17690 1
+ 8351 17483
= 17725 17726
+ 8397 5
+ 17728 1
= 17729 17454
all 17730
spec 23 9128 2089
spec 17731 5138 17732
spec 17727 51 17733
subst 17713 17719 17714 17724 17734
subst 17713 17714 17694 17718 17735
refl 17709
law 17737
subst 17712 17708 17694 17736 17738
+ 17691 1
+ 17440 17725
= 17740 17741
+ 17699 5
+ 17743 1
= 17744 17700
all 17745
spec 23 17423 2089
spec 17746 17424 17747
spec 17742 51 17748
subst 17693 17709 17695 17739 17749
subst 17693 17695 17426 17707 17750
s 17425
= 1 17692
+ 17425 0
s 17754
+ 17691 0
s 17756
= 17757 193
add0 17425
law 17759
refl 17755
law 17761
subst 17758 17754 17425 17760 17762
addS 17425 0
law 17764
subst 17693 17755 17752 17763 17765
refl 17689
law 17767
subst 17753 17689 17752 17766 17768
= 17419 193
= 17418 1
* 1 5138
+ 17772 5
+ 1 17773
* 17 17774
* 5 5140
+ 17776 17
+ 5 17777
* 112 17778
= 17779 1
* 17 17773
+ 70 17781
* 112 17777
+ 148 17783
= 17784 1
+ 9128 17781
+ 8351 17783
= 17787 17451
= 17783 1
* 17 17772
+ 17790 69
* 112 17776
+ 17792 586
= 17793 1
+ 17423 69
+ 17440 586
= 17796 17449
refl 17795
law 17798
subst 17797 69 5138 5197 17799
+ 1 586
= 17793 17801
= 17792 1
* 17 5138
* 1 17804
* 5 16808
= 17806 59
= 16808 1
* 5138 17
spec 5206 17 5207
* 69 17
= 16814 5172
refl 17811
law 17813
subst 17812 69 5138 5197 17814
= 1 16814
* 586 1
* 112 70
= 17817 17818
spec 16373 5 16374
spec 17819 17 17820
subst 17816 17811 17804 17821 17814
subst 17808 17811 17809 17815 17822
subst 17808 17809 17422 17810 17823
refl 17805
law 17825
subst 17807 17804 17422 17824 17826
* 9128 5138
spec 17526 5138 17527
* 70 5138
* 148 5140
= 17831 16138
refl 17830
law 17833
subst 17832 70 9128 17532 17834
= 1 17831
spec 5163 5138 17537
subst 17836 17830 17790 17837 17834
subst 17803 17830 17828 17835 17838
subst 17803 17828 17805 17829 17839
subst 17803 17805 17423 17827 17840
refl 17791
law 17842
subst 17802 17790 17423 17841 17843
subst 17794 17795 17438 17800 17844
+ 17776 1
* 112 17846
+ 17792 492
= 17847 17848
spec 16340 17772 16341
spec 17849 5 17850
subst 17789 17791 17438 17845 17851
refl 17786
law 17853
subst 17788 17781 17438 17852 17854
+ 1 17783
= 17784 17856
refl 17782
law 17858
subst 17857 70 9128 17532 17859
subst 17785 17786 17444 17855 17860
spec 16340 1 16341
spec 9548 17773 17862
subst 17780 17782 17444 17861 17863
subst 17780 17444 17425 17461 17864
= 17418 492
= 17417 1
+ 17773 1
+ 17777 5
= 17869 1
+ 17772 13
+ 17776 8
+ 5 17846
= 17872 17873
* 17 16159
+ 17875 8
+ 17875 1
+ 5 17877
= 17876 17878
all 17879
spec 34 17772 2089
spec 17880 1 17881
spec 17874 5 17882
+ 17772 8
+ 17776 18
= 17885 17846
refl 17884
law 17887
subst 17886 8 13 15741 17888
+ 17777 1
+ 17776 25
= 17890 17891
+ 17875 5
+ 17893 1
= 17894 17876
all 17895
spec 23 17772 2089
spec 17896 5 17897
spec 17892 1 17898
subst 17870 17884 17871 17889 17899
subst 17870 17871 17774 17883 17900
= 17417 13
= 17416 1
* 5 17432
* 17 17435
= 17905 1
+ 5 17772
spec 14912 17772 14913
* 5 9128
+ 4969 17909
* 17 8351
+ 15555 17911
= 17912 1
+ 5 17909
+ 17 17911
= 17915 25
= 17911 1
* 64 17
spec 9085 17 9086
* 59 17
* 69 112
= 17921 5172
refl 17920
law 17923
subst 17922 59 64 9131 17924
= 1 17921
spec 84 17 9136
subst 17926 17920 17909 17927 17924
subst 17917 17920 17918 17925 17928
subst 17917 17918 17772 17919 17929
refl 17914
law 17931
subst 17916 17909 17772 17930 17932
+ 1 17911
= 17912 17934
refl 17910
law 17936
subst 17935 4969 5 15573 17937
subst 17913 17914 17907 17933 17938
spec 15580 9128 15581
subst 17906 17910 17907 17939 17940
subst 17906 17907 17773 17908 17941
= 17416 70
refl 636
law 17944
subst 17943 635 17432 17648 17945
subst 17903 17904 17773 17942 17946
refl 637
law 17948
subst 17902 636 17773 17947 17949
subst 17867 17868 17774 17901 17950
refl 638
law 17952
subst 17866 637 17774 17951 17953
subst 17771 17775 17425 17865 17954
refl 639
law 17956
subst 17770 638 17425 17955 17957
subst 17420 17752 17689 17769 17958
subst 17420 17689 17426 17751 17959
subst 17420 17426 641 17688 17960
gen 17961
gen 17962
gen 17963
mp 645 17414 17964
intro 17965
* 12295 5
* 12905 1
s 17968
= 17967 17969
imp 17970 89
all 17971
imp 17972 89
imp 17973 89
all 17974
imp 17975 89
= 58 248
imp 17977 89
all 17978
spec 13674 193 2089
spec 474 1 2089
mp 474 17980 17981
imp 863 186
imp 13537 17983
spec 17080 17 17081
spec 17984 112 17985
+ 193 5
= 17987 17
spec 654 5 2089
+ 6 17
= 17990 1
+ 51 13
+ 168 5
= 1 17993
= 17993 1
+ 51 17
+ 17996 5
= 17997 1
+ 51 18
= 17999 470
refl 7417
law 18001
subst 18000 8 13 15741 18002
+ 17996 1
+ 51 25
= 18004 18005
spec 7419 5 7420
spec 18006 1 18007
subst 17998 7417 17992 18003 18008
= 17993 13
= 168 1
+ 5 51
spec 14912 51 14913
+ 17 51
= 1 18014
= 18014 1
s 4705
s 4707
= 18018 193
refl 18017
law 18020
subst 18019 4705 5 4964 18021
addS 5 0
law 18023
subst 18016 18017 6 18022 18024
refl 18012
law 18026
subst 18015 18012 6 18025 18027
subst 18011 18012 2258 18013 18028
refl 7
law 18030
subst 18010 6 2258 18029 18031
subst 17995 7416 17992 18009 18032
subst 17994 7 17992 18033 18031
+ 470 5
spec 7419 1 7420
spec 7418 5 18036
= 17990 42
= 6 1
+ 1 51
spec 15 1 2089
spec 14 51 18041
= 1 18012
= 18012 1
+ 1 0
s 18045
= 18017 193
add0 1
law 18048
refl 18046
law 18050
subst 18047 18045 1 18049 18051
addS 1 0
law 18053
subst 18044 18046 193 18052 18054
refl 18040
law 18056
subst 18043 18040 193 18055 18057
subst 18039 18040 470 18042 18058
refl 17987
law 18060
subst 18038 193 470 18059 18061
subst 17991 18035 17992 18037 18062
subst 17991 17992 7 18034 18063
subst 17991 7 17 2089 18064
mp 17988 17989 18065
intro 18066
mp 656 17986 18067
mp 1780 18068 2089
mp 2110 17982 18069
* 13820 5
s 17337
= 18071 18072
imp 18073 89
all 18074
imp 18075 89
imp 18076 89
all 18077
imp 18078 89
* 12295 1
* 12294 12294
* 12294 18081
s 18082
= 18080 18083
imp 18084 89
all 18085
= 470 12294
imp 18087 89
all 18088
imp 18089 89
spec 584 613 2089
spec 6402 248 6403
mp 6392 18092 6405
mp 13721 18093 2089
mp 18090 18091 18094
* 310 312
s 18096
* 18097 5
s 17322
= 18098 18099
imp 18100 89
all 18101
imp 18102 89
imp 18103 89
all 18104
imp 18105 89
* 349 17
* 349 13819
* 18107 18108
+ 18109 5
* 13820 18110
= 18111 18072
imp 18112 89
all 18113
imp 18114 89
* 387 12294
* 10475 18116
+ 18117 1
spec 18104 18118 2089
* 12295 18118
* 12905 18117
s 18121
= 18120 18122
spec 18113 18117 2089
= 18111 1
* 12295 18117
+ 18126 18080
* 13820 18109
+ 18128 18071
= 18129 1
+ 18126 18083
* 13819 13819
* 13819 18132
s 18133
+ 18128 18134
= 18135 1
* 745 18117
s 18137
+ 18126 18138
* 12843 18109
s 18140
+ 18128 18141
= 18142 1
+ 12295 745
* 18144 18117
s 18145
+ 13820 12843
* 18147 18109
s 18148
* 1 18109
s 18150
= 18149 18151
= 1 12934
= 12934 1
+ 387 168
* 18155 389
s 18156
+ 349 387
* 18158 351
s 18159
= 18160 1
+ 12294 745
s 18162
= 1 18147
+ 13820 1
+ 13819 1
s 18166
= 18165 18167
spec 11 12294 2089
spec 18168 745 18169
refl 18144
law 18171
subst 18164 18144 18163 18170 18172
= 18160 193
* 18158 1
+ 799 541
= 18175 18176
+ 310 5
* 18178 1
+ 6533 59
= 18179 18180
all 18181
spec 80 387 2089
spec 18182 168 18183
spec 18177 389 18184
refl 18157
law 18186
subst 18174 18156 18162 18185 18187
subst 18161 18163 18144 18173 18188
s 6201
= 12934 18190
s 1465
= 1 18158
addS 387 17
law 18194
refl 18155
law 18196
subst 18193 18155 18192 18195 18197
= 310 193
+ 349 112
= 1 18200
refl 1465
law 18202
subst 18201 1465 127 2089 18203
refl 349
law 18205
subst 18199 127 1465 18204 18206
subst 15709 18192 18155 18198 18207
refl 12905
law 18209
subst 18191 349 18155 18208 18210
subst 18154 18157 18144 18189 18211
subst 18153 12905 18144 18212 18210
refl 18146
law 18214
subst 18152 18144 12905 18213 18215
+ 18126 18137
s 18217
+ 18128 18140
s 18219
= 18220 193
= 1 18148
* 18147 1
* 13820 1
* 12843 1
+ 18224 18225
= 18223 18226
+ 18097 5
* 18228 1
* 18097 1
+ 18230 59
= 18229 18231
all 18232
spec 80 12295 2089
spec 18233 745 18234
spec 18227 18117 18235
refl 18145
law 18237
subst 18222 18145 18217 18236 18238
refl 18218
law 18240
subst 18221 18217 18145 18239 18241
addS 18126 18137
law 18243
subst 18143 18218 18146 18242 18244
subst 18143 18146 18122 18216 18245
+ 18128 193
= 18135 18247
= 1 18140
= 18140 1
* 168 10475
* 389 18116
* 18251 18252
* 351 18108
* 1 18254
= 18255 18133
* 387 18107
= 1 18257
= 18257 1
* 387 287
* 349 12059
= 18261 799
refl 18260
law 18263
subst 18262 287 389 2089 18264
+ 17776 8351
+ 5138 18266
+ 5 18267
= 1 18261
= 18261 1
+ 5 5138
* 16281 18271
* 15688 16142
= 18273 1
+ 18271 18266
+ 16142 1
+ 17 17483
= 18276 18277
spec 15461 5138 15462
spec 18278 18266 18279
* 51 18271
* 112 18271
+ 18281 18282
* 51 16142
* 127 16142
+ 18284 18285
= 18286 1
+ 18271 18282
+ 16142 18285
= 18289 18276
= 18285 1
+ 8351 17776
+ 1 8397
= 17455 18293
spec 15 8351 2089
spec 18294 17776 18295
* 112 5138
+ 148 18297
* 127 5140
+ 146 18299
= 18300 1
+ 8351 18297
+ 8397 18299
= 18303 17455
= 18299 1
* 5 586
* 17 10204
= 18307 70
refl 18306
law 18309
subst 18308 586 5140 16515 18310
* 8351 17
* 8397 1
* 17 8864
= 18313 18314
spec 5164 112 5165
spec 18315 17 18316
* 148 17
* 146 112
= 18319 5172
refl 18318
law 18321
subst 18320 148 8351 16847 18322
= 1 18319
* 146 1
* 127 70
= 18325 18326
spec 8849 5 8850
spec 18327 17 18328
subst 18324 18318 18297 18329 18322
subst 18305 18318 18312 18323 18330
subst 18305 18312 18306 18317 18331
subst 18305 18306 17776 18311 18332
refl 18302
law 18334
subst 18304 18297 17776 18333 18335
+ 1 18299
= 18300 18337
refl 18298
law 18339
subst 18338 148 8351 16847 18340
subst 18301 18302 18292 18336 18341
* 127 25
+ 146 8864
= 18343 18344
* 248 8
+ 5168 8901
= 18346 18347
all 18348
spec 74 112 2089
spec 18349 5 18350
spec 18345 5138 18351
subst 18291 18298 18292 18342 18352
subst 18291 18292 18266 18296 18353
refl 18288
law 18355
subst 18290 18282 18266 18354 18356
+ 1 18285
= 18286 18358
= 18284 1
* 51 5138
+ 252 18361
+ 7717 16892
= 18363 1
+ 5 18361
+ 17 16892
= 18366 25
spec 56 5138 2089
refl 18365
law 18369
subst 18367 18361 5138 18368 18370
+ 1 16892
= 18363 18372
refl 18362
law 18374
subst 18373 252 5 9186 18375
subst 18364 18365 18271 18371 18376
spec 16912 5138 16913
subst 18360 18362 18271 18377 18378
refl 18283
law 18380
subst 18359 18281 18271 18379 18381
subst 18287 18288 18275 18357 18382
spec 17007 18271 17008
subst 18274 18283 18275 18383 18384
subst 18274 18275 18268 18280 18385
* 16281 287
* 15688 12059
= 18388 17005
= 12059 1
* 17996 5
* 16281 17
= 18392 1
+ 252 69
+ 7717 586
= 18395 1
+ 5 69
+ 17 586
= 18398 25
refl 18397
law 18400
subst 18399 69 5138 5197 18401
= 18395 17801
refl 18394
law 18404
subst 18403 252 5 9186 18405
subst 18396 18397 18271 18402 18406
= 16986 16989
spec 7781 17 7782
spec 18408 5 18409
subst 18393 18394 18271 18407 18410
= 12059 9128
= 387 1
spec 13352 51 13353
= 1 16470
= 16470 1
= 16474 193
add0 17
law 18418
refl 18018
law 18420
subst 18417 4707 17 18419 18421
addS 17 0
law 18423
subst 18416 18018 168 18422 18424
refl 18014
law 18426
subst 18415 18014 168 18425 18427
subst 18413 18014 17996 18414 18428
refl 287
law 18430
subst 18412 168 17996 18429 18431
subst 18390 18391 18271 18411 18432
refl 18387
law 18434
subst 18389 287 18271 18433 18435
* 1 12059
= 18261 18437
subst 18438 387 16281 16487 18264
subst 18270 18387 18272 18436 18439
subst 18270 18272 18268 18386 18440
subst 18269 18260 18268 18441 18264
+ 5 8351
* 17996 18443
+ 17 8397
* 16281 18445
= 18446 1
+ 5138 17776
+ 18443 18448
+ 5140 17875
+ 18445 18450
= 18451 1
+ 8351 18448
+ 5 18453
+ 8397 18450
+ 17 18455
= 18456 25
= 18455 1
+ 5138 18292
+ 8397 17875
+ 5140 18460
= 18461 17483
refl 18459
law 18463
subst 18462 18292 18266 18296 18464
+ 8397 17483
+ 5140 17455
= 18466 18467
+ 8353 8
+ 8353 1
+ 5 18470
= 18469 18471
all 18472
spec 34 8351 2089
spec 18473 5138 18474
spec 18468 17776 18475
subst 18458 18459 18267 18465 18476
refl 18454
law 18478
subst 18457 18453 18267 18477 18479
+ 18445 1
+ 17 17455
= 18481 18482
spec 15461 8351 15462
spec 18483 18448 18484
subst 18452 18454 18268 18480 18485
* 51 18443
* 17 18443
+ 18487 18488
* 51 18445
* 112 18445
+ 18490 18491
= 18492 1
+ 18443 18488
+ 18445 18491
= 18495 18481
= 18491 1
+ 69 17911
* 112 8397
+ 586 18499
= 18500 1
+ 5138 17911
+ 5140 18499
= 18503 17483
= 18499 1
* 5138 112
spec 5206 112 5207
* 586 127
= 18508 8942
refl 17921
law 18510
subst 18509 69 5138 5197 18511
= 1 18508
spec 17819 112 17820
subst 18513 17921 17911 18514 18511
subst 18505 17921 18506 18512 18515
subst 18505 18506 17776 18507 18516
refl 18502
law 18518
subst 18504 17911 17776 18517 18519
+ 1 18499
= 18500 18521
refl 18498
law 18523
subst 18522 69 5138 5197 18524
subst 18501 18502 18448 18520 18525
* 112 25
+ 586 492
= 18527 18528
spec 16340 5 16341
spec 18529 8351 18530
subst 18497 18498 18448 18526 18531
refl 18494
law 18533
subst 18496 18488 18448 18532 18534
+ 1 18491
= 18492 18536
= 18490 1
+ 252 17580
* 51 8397
+ 7717 18540
= 18541 1
+ 5 17580
+ 17 18540
= 18544 25
spec 56 8351 2089
refl 18543
law 18547
subst 18545 17580 8351 18546 18548
+ 1 18540
= 18541 18550
refl 18539
law 18552
subst 18551 252 5 9186 18553
subst 18542 18543 18443 18549 18554
spec 16912 8351 16913
subst 18538 18539 18443 18555 18556
refl 18489
law 18558
subst 18537 18487 18443 18557 18559
subst 18493 18494 18449 18535 18560
spec 18408 18443 18409
subst 18447 18489 18449 18561 18562
subst 18447 18449 18268 18486 18563
* 17996 10475
* 16281 18107
= 18566 16986
= 18107 1
* 16281 5
* 15688 17
= 18570 1
+ 252 148
+ 7717 146
= 18573 1
+ 5 148
+ 17 146
= 18576 25
refl 18575
law 18578
subst 18577 148 8351 16847 18579
+ 1 146
= 18573 18581
refl 18572
law 18583
subst 18582 252 5 9186 18584
subst 18574 18575 18443 18580 18585
spec 17007 5 17008
subst 18571 18572 18443 18586 18587
= 18107 9128
refl 10475
law 18590
subst 18589 387 16281 16487 18591
subst 18568 18569 18443 18588 18592
refl 18565
law 18594
subst 18567 10475 18443 18593 18595
* 1 18107
= 18257 18597
refl 18251
law 18599
subst 18598 168 17996 18429 18600
subst 18259 18565 18444 18596 18601
subst 18259 18444 18268 18564 18602
subst 18259 18268 18260 18442 18603
subst 18259 18260 12294 18265 18604
subst 18258 18251 12294 18605 18600
* 13819 1
= 18607 18133
= 1 18254
= 18254 1
* 389 387
* 18611 12294
* 351 349
* 18613 13819
* 1 13819
= 18614 18615
spec 6215 387 6216
refl 18612
law 18618
subst 18616 18611 12294 18617 18619
= 1 18614
* 18613 1
* 351 799
= 18622 18623
spec 6246 387 6247
spec 18624 12294 18625
subst 18621 18612 18252 18626 18619
subst 18610 18612 18081 18620 18627
refl 18252
law 18629
subst 18609 18252 18081 18628 18630
refl 18082
law 18632
subst 18608 18081 18252 18631 18633
subst 18256 12294 18251 18606 18634
* 18107 1
* 12843 18636
* 18257 5120
= 18637 18638
* 12889 59
* 796 9401
= 18640 18641
all 18642
* 7692 59
* 1386 70
= 18644 18645
all 18646
all 18647
spec 592 168 2089
spec 18648 389 18649
spec 18643 10475 18650
spec 18639 18116 18651
subst 18250 18253 18082 18635 18652
refl 18137
law 18654
subst 18249 18137 18082 18653 18655
refl 18131
law 18657
subst 18248 18082 18137 18656 18658
subst 18136 18139 18122 18246 18659
+ 18128 1
= 18129 18661
refl 18127
law 18663
subst 18662 18080 18083 2089 18664
subst 18130 18131 18122 18660 18665
+ 18109 1
* 13820 18667
+ 18128 18224
= 18668 18669
* 18097 8
+ 18098 18230
= 18671 18672
all 18673
spec 74 12295 2089
spec 18674 18117 18675
spec 18670 1 18676
subst 18125 18127 18122 18666 18677
mp 18123 18124 18678
intro 18679
mp 18115 18119 18680
intro 18681
mp 18106 2089 18682
intro 18683
gen 18684
mp 18086 18095 18685
intro 18686
dne 18687
mp 18079 2089 18688
intro 18689
gen 18690
mp 17979 18070 18691
intro 18692
dne 18693
mp 17976 2089 18694
intro 18695
gen 18696
mp 611 2089 18697
intro 18698
dne 18699
intro 18700
intro 18701
intro 18702
intro 18703
gen 18704
gen 18705
gen 18706
gen 18707
mp 634 17966 18708
intro 18709
* 10204 69
= 18711 1
* 112 83
* 112 69
* 127 18714
= 18715 1
* 112 9084
* 146 148
= 1 18718
spec 18327 70 18328
refl 588
law 18721
subst 18719 588 18717 18720 18722
= 18715 8864
= 18714 1
* 17 148
= 1 18726
= 18726 1
= 18726 70
refl 9084
law 18730
subst 18729 70 9128 17532 18731
subst 18728 17909 17772 17930 18732
subst 18727 9084 17772 18733 18731
* 17 64
= 18297 1
* 1 69
= 18306 59
refl 18737
law 18739
subst 18738 69 5138 5197 18740
* 9128 5
spec 17526 5 17527
* 70 5
= 18318 9128
refl 18744
law 18746
subst 18745 70 9128 17532 18747
= 1 18318
spec 5163 5 17537
subst 18749 18744 18735 18750 18747
subst 18736 18744 18742 18748 18751
subst 18736 18742 18737 18743 18752
subst 18736 18737 17772 18741 18753
= 18714 492
refl 83
law 18756
subst 18755 59 64 9131 18757
subst 18725 18735 17772 18754 18758
subst 18725 17772 9084 18734 18759
refl 18713
law 18761
subst 18724 83 9084 18760 18762
subst 18716 18717 588 18723 18763
spec 16823 59 16824
subst 18712 18713 588 18764 18765
gen 18766
gen 18767
gen 18768
gen 18769
mp 593 18710 18770
intro 18771
spec 575 1 2089
mp 483 18773 2089
* 17 17421
s 18775
= 1413 18776
imp 18777 89
all 18778
imp 18779 89
s 59
* 6 18781
= 18782 579
spec 18778 18781 2089
s 64
* 193 18785
* 1 1
* 1 18787
s 18788
= 18786 18789
subst 4228 5 193 2089 4485
* 6 5
s 18792
* 12531 18793
= 18794 1
+ 18787 18788
+ 18787 18796
+ 18787 18797
+ 1 18798
+ 1 18799
+ 1 18800
+ 51 18801
+ 51 18802
* 193 193
* 193 18804
s 18805
* 6 6
* 6 18807
s 18808
= 1 18809
= 18809 1
+ 18802 51
+ 577 578
+ 577 18813
+ 577 18814
+ 5 18815
+ 5 18816
+ 5 18817
+ 51 18818
+ 18819 51
= 18820 1
+ 18801 51
+ 51 18822
+ 18818 51
+ 51 18824
= 18825 470
= 18824 1
+ 51 18800
+ 1 18828
spec 16942 18800 16944
+ 18800 51
+ 1 18831
+ 18817 51
+ 5 18833
= 18834 8
= 18833 1
+ 51 18799
+ 1 18837
spec 16942 18799 16944
+ 18799 51
+ 1 18840
+ 18816 51
+ 5 18842
= 18843 8
= 18842 1
+ 51 18798
+ 1 18846
spec 16942 18798 16944
+ 18798 51
+ 1 18849
+ 18815 51
+ 5 18851
= 18852 8
= 18851 1
+ 51 18797
+ 18787 18855
+ 577 470
+ 577 1
+ 51 18858
= 18857 18859
+ 17421 8
+ 17421 1
+ 5 18862
= 18861 18863
all 18864
spec 34 18787 2089
spec 18865 51 18866
spec 18860 18797 18867
+ 18797 51
+ 18787 18869
+ 18814 51
+ 577 18871
= 18872 18858
= 18871 1
+ 51 18796
+ 18787 18875
spec 18860 18796 18867
+ 18796 51
+ 18787 18878
+ 18813 51
+ 577 18880
= 18881 18858
= 18880 1
+ 51 18788
+ 18787 18884
spec 18860 18788 18867
+ 18788 51
+ 18787 18887
+ 578 51
+ 577 18889
= 18890 18858
+ 578 1
+ 1 578
= 18892 18893
spec 15 18788 2089
spec 18894 51 18895
refl 18888
law 18897
subst 18891 18887 18884 18896 18898
+ 18813 1
+ 577 18892
= 18900 18901
+ 17421 5
+ 18903 1
= 18904 18861
all 18905
spec 23 18787 2089
spec 18906 18788 18907
spec 18902 51 18908
subst 18883 18888 18885 18899 18909
subst 18883 18885 18875 18886 18910
refl 18879
law 18912
subst 18882 18878 18875 18911 18913
+ 18814 1
+ 577 18900
= 18915 18916
spec 18906 18796 18907
spec 18917 51 18918
subst 18874 18879 18876 18914 18919
subst 18874 18876 18855 18877 18920
refl 18870
law 18922
subst 18873 18869 18855 18921 18923
+ 18815 1
+ 577 18915
= 18925 18926
spec 18906 18797 18907
spec 18927 51 18928
subst 18854 18870 18856 18924 18929
subst 18854 18856 18846 18868 18930
refl 18850
law 18932
subst 18853 18849 18846 18931 18933
+ 18816 1
+ 5 18925
= 18935 18936
spec 22 18798 15502
spec 18937 51 18938
subst 18845 18850 18847 18934 18939
subst 18845 18847 18837 18848 18940
refl 18841
law 18942
subst 18844 18840 18837 18941 18943
+ 18817 1
+ 5 18935
= 18945 18946
spec 22 18799 15502
spec 18947 51 18948
subst 18836 18841 18838 18944 18949
subst 18836 18838 18828 18839 18950
refl 18832
law 18952
subst 18835 18831 18828 18951 18953
+ 18818 1
+ 5 18945
= 18955 18956
spec 22 18800 15502
spec 18957 51 18958
subst 18827 18832 18829 18954 18959
subst 18827 18829 18802 18830 18960
refl 18823
law 18962
subst 18826 18822 18802 18961 18963
+ 18819 1
+ 51 18955
= 18965 18966
spec 7419 18801 7420
spec 18967 51 18968
subst 18821 18823 18803 18964 18969
s 18802
= 1 18820
+ 18802 0
s 18973
+ 18819 0
s 18975
= 18976 193
add0 18802
law 18978
refl 18974
law 18980
subst 18977 18973 18802 18979 18981
addS 18802 0
law 18983
subst 18821 18974 18971 18982 18984
refl 18812
law 18986
subst 18972 18812 18971 18985 18987
= 18809 193
= 18808 1
+ 1 18787
+ 1 18991
+ 51 18992
* 470 18993
+ 5 577
+ 5 18995
+ 51 18996
* 2258 18997
= 18998 1
+ 1 18797
+ 18993 19000
+ 5 18814
+ 18997 19002
= 19003 1
+ 18992 19000
+ 51 19005
+ 18996 19002
+ 51 19007
= 19008 470
= 19007 1
+ 18991 19000
+ 1 19011
+ 18995 19002
+ 5 19013
= 19014 8
= 19013 1
+ 18787 19000
+ 1 19017
+ 577 19002
+ 5 19019
= 19020 8
+ 577 8
+ 5 18858
= 19022 19023
spec 18865 1 18866
spec 19024 18797 19025
refl 19018
law 19027
subst 19021 19017 18799 19026 19028
+ 18995 1
= 19030 19023
spec 22 18787 15502
spec 19031 19000 19032
subst 19016 19018 18800 19029 19033
refl 19012
law 19035
subst 19015 19011 18800 19034 19036
+ 18996 1
+ 5 19030
= 19038 19039
spec 22 18991 15502
spec 19040 19000 19041
subst 19010 19012 18801 19037 19042
refl 19006
law 19044
subst 19009 19005 18801 19043 19045
+ 18997 1
+ 51 19038
= 19047 19048
spec 7419 18992 7420
spec 19049 19000 19050
subst 19004 19006 18802 19046 19051
* 51 18993
* 1 18993
+ 19053 19054
* 51 18997
* 5 18997
+ 19056 19057
= 19058 1
+ 18993 19054
+ 18997 19057
= 19061 19047
= 19057 1
* 1 18992
+ 52 19064
* 5 18996
+ 4969 19066
= 19067 1
+ 1 19064
+ 5 19066
= 19070 8
= 19066 1
* 1 18991
+ 18787 19073
* 5 18995
+ 577 19075
= 19076 18858
* 5 8
+ 577 59
= 19078 19079
spec 73 1 15601
spec 19080 18787 19081
refl 19074
law 19083
subst 19077 19073 18796 19082 19084
spec 19080 18991 19081
subst 19072 19074 18797 19085 19086
refl 19069
law 19088
subst 19071 19064 18797 19087 19089
+ 1 19066
= 19067 19091
refl 19065
law 19093
subst 19092 52 1 4972 19094
subst 19068 19069 19000 19090 19095
spec 15615 18992 15616
subst 19063 19065 19000 19096 19097
refl 19060
law 19099
subst 19062 19054 19000 19098 19100
+ 1 19057
= 19058 19102
= 19056 1
* 51 18992
+ 17577 19105
* 51 18996
+ 17577 19107
= 19108 1
+ 51 19105
+ 51 19107
= 19111 470
= 19107 1
* 51 18991
+ 55 19114
* 51 18995
+ 252 19116
= 19117 1
+ 1 19114
+ 5 19116
= 19120 8
= 19116 1
* 51 18787
+ 55 19123
* 51 577
+ 252 19125
= 19126 1
+ 1 19123
+ 5 19125
= 19129 8
spec 56 18787 2089
refl 19128
law 19132
subst 19130 19123 18787 19131 19133
+ 1 19125
= 19126 19135
refl 19124
law 19137
subst 19136 55 1 9567 19138
subst 19127 19128 18991 19134 19139
spec 9019 1 9020
spec 9018 18787 19141
subst 19122 19124 18991 19140 19142
refl 19119
law 19144
subst 19121 19114 18991 19143 19145
+ 1 19116
= 19117 19147
refl 19115
law 19149
subst 19148 55 1 9567 19150
subst 19118 19119 18992 19146 19151
spec 9018 18991 19141
subst 19113 19115 18992 19152 19153
refl 19110
law 19155
subst 19112 19105 18992 19154 19156
+ 1 19107
= 19108 19158
refl 19106
law 19160
subst 19159 17577 51 17592 19161
subst 19109 19110 18993 19157 19162
spec 17599 18992 17600
subst 19104 19106 18993 19163 19164
refl 19055
law 19166
subst 19103 19053 18993 19165 19167
subst 19059 19060 19001 19101 19168
spec 7781 1 7782
spec 7780 18993 19170
subst 18999 19055 19001 19169 19171
subst 18999 19001 18802 19052 19172
* 470 18804
* 2258 18807
= 19175 7778
= 18807 1
* 470 470
* 2258 2258
= 19179 1
+ 470 18991
spec 7418 18991 18036
* 1 470
+ 17597 19183
* 51 2258
* 5 2258
+ 19185 19186
= 19187 1
+ 470 19183
+ 2258 19186
= 19190 7416
= 19186 1
+ 52 18787
+ 4969 577
+ 1 577
= 19194 19195
refl 19193
law 19197
subst 19196 52 1 4972 19198
spec 15615 1 15616
subst 19192 19193 18991 19199 19200
refl 19189
law 19202
subst 19191 19183 18991 19201 19203
+ 1 19186
= 19187 19205
= 19185 1
+ 17577 252
= 19208 1
+ 51 55
+ 51 252
= 19211 470
refl 19210
law 19213
subst 19212 55 1 9567 19214
+ 1 252
= 19208 19216
refl 17598
law 19218
subst 19217 17577 51 17592 19219
subst 19209 19210 470 19215 19220
spec 17599 1 17600
subst 19207 17598 470 19221 19222
refl 19184
law 19224
subst 19206 17597 470 19223 19225
subst 19188 19189 19181 19204 19226
spec 7780 470 19170
subst 19180 19184 19181 19227 19228
subst 19180 19181 18993 19182 19229
* 470 193
* 2258 6
= 19232 7778
refl 19231
law 19234
subst 19233 193 470 18059 19235
* 1 6
= 18807 19237
refl 18804
law 19239
subst 19238 193 470 18059 19240
subst 19177 19231 19178 19236 19241
subst 19177 19178 18993 19230 19242
refl 19174
law 19244
subst 19176 18804 18993 19243 19245
* 1 18807
= 18808 19247
refl 18805
law 19249
subst 19248 193 470 18059 19250
subst 18990 19174 18994 19246 19251
subst 18990 18994 18802 19173 19252
refl 18806
law 19254
subst 18989 18805 18802 19253 19255
subst 18811 18971 18812 18988 19256
subst 18811 18812 18803 18970 19257
subst 18810 18806 18803 19258 19255
+ 51 470
+ 51 18991
* 19260 19261
+ 51 2258
+ 51 18995
* 19263 19264
= 19265 1
+ 1 19000
+ 51 19267
+ 19261 19268
+ 5 19002
+ 51 19270
+ 19264 19271
= 19272 1
+ 18991 19268
+ 51 19274
+ 18995 19271
+ 51 19276
= 19277 470
= 19276 1
+ 18787 19268
+ 1 19280
+ 577 19271
+ 5 19282
= 19283 8
= 19282 1
+ 18787 19267
+ 51 19286
+ 577 19270
+ 51 19288
= 19289 470
= 19288 1
spec 19024 19000 19025
subst 19291 19018 18800 19029 19292
refl 19287
law 19294
subst 19290 19286 18800 19293 19295
spec 18860 19267 18867
subst 19285 19287 18828 19296 19297
refl 19281
law 19299
subst 19284 19280 18828 19298 19300
spec 19031 19268 19032
subst 19279 19281 18829 19301 19302
subst 19279 18829 18802 18830 19303
refl 19275
law 19305
subst 19278 19274 18802 19304 19306
+ 19264 1
+ 51 19030
= 19308 19309
spec 7419 18991 7420
spec 19310 19268 19311
subst 19273 19275 18803 19307 19312
* 51 19261
* 470 19261
+ 19314 19315
* 51 19264
* 2258 19264
+ 19317 19318
= 19319 1
+ 19261 19315
+ 19264 19318
= 19322 19308
= 19318 1
+ 1 18796
+ 19261 19325
+ 5 18813
+ 19264 19327
= 19328 1
+ 18991 19325
+ 51 19330
+ 18995 19327
+ 51 19332
= 19333 470
= 19332 1
+ 18787 19325
+ 1 19336
+ 577 19327
+ 5 19338
= 19339 8
spec 19024 18796 19025
refl 19337
law 19342
subst 19340 19336 19000 19341 19343
spec 19031 19325 19032
subst 19335 19337 19267 19344 19345
refl 19331
law 19347
subst 19334 19330 19267 19346 19348
spec 19310 19325 19311
subst 19329 19331 19268 19349 19350
* 1 19261
+ 19314 19352
* 5 19264
+ 19317 19354
= 19355 1
+ 19261 19352
+ 19264 19354
= 19358 19308
= 19354 1
+ 52 19073
+ 4969 19075
= 19362 1
+ 1 19073
+ 5 19075
= 19365 8
refl 19364
law 19367
subst 19366 19073 18796 19082 19368
+ 1 19075
= 19362 19370
refl 19361
law 19372
subst 19371 52 1 4972 19373
subst 19363 19364 19325 19369 19374
spec 15615 18991 15616
subst 19360 19361 19325 19375 19376
refl 19357
law 19378
subst 19359 19352 19325 19377 19379
+ 1 19354
= 19355 19381
= 19317 1
+ 17577 19114
+ 17577 19116
= 19385 1
+ 51 19114
+ 51 19116
= 19388 470
refl 19387
law 19390
subst 19389 19114 18991 19143 19391
= 19385 19147
refl 19384
law 19394
subst 19393 17577 51 17592 19395
subst 19386 19387 19261 19392 19396
spec 17599 18991 17600
subst 19383 19384 19261 19397 19398
refl 19353
law 19400
subst 19382 19314 19261 19399 19401
subst 19356 19357 19326 19380 19402
spec 7780 19261 19170
subst 19324 19353 19326 19403 19404
subst 19324 19326 19268 19351 19405
refl 19321
law 19407
subst 19323 19315 19268 19406 19408
+ 1 19318
= 19319 19410
refl 19316
law 19412
subst 19411 19314 19261 19399 19413
subst 19320 19321 19269 19409 19414
* 19263 1
+ 55 7778
= 19416 19417
spec 7781 470 7782
spec 19418 19261 19419
subst 19266 19316 19269 19415 19420
subst 19266 19269 18803 19313 19421
* 193 1
s 19423
* 19260 19424
* 19263 18793
= 19426 19416
= 18793 1
+ 18991 51
+ 18995 51
= 19430 1
+ 51 18787
+ 1 19432
spec 16942 18787 16944
+ 18787 51
+ 1 19435
+ 577 51
+ 5 19437
= 19438 8
= 18858 19195
spec 15 18787 2089
spec 19440 51 19441
refl 19436
law 19443
subst 19439 19435 19432 19442 19444
spec 19031 51 19032
subst 19431 19436 19433 19445 19446
subst 19431 19433 19261 19434 19447
s 18991
= 1 19430
+ 18991 0
s 19451
+ 18995 0
s 19453
= 19454 193
add0 18991
law 19456
refl 19452
law 19458
subst 19455 19451 18991 19457 19459
addS 18991 0
law 19461
subst 19431 19452 19449 19460 19462
refl 19429
law 19464
subst 19450 19429 19449 19463 19465
= 18793 193
= 18792 1
* 470 1
* 2258 5
= 19470 1
+ 55 18787
+ 252 577
= 19473 19195
refl 19472
law 19475
subst 19474 55 1 9567 19476
spec 7780 1 19170
subst 19471 19472 18991 19477 19478
= 18792 64
refl 19423
law 19481
subst 19480 193 470 18059 19482
subst 19468 19469 18991 19479 19483
refl 19424
law 19485
subst 19467 19423 18991 19484 19486
subst 19428 19449 19429 19466 19487
subst 19428 19429 19261 19448 19488
refl 19425
law 19490
subst 19427 19424 19261 19489 19491
* 1 18793
= 18794 19493
s 193
= 12531 1
+ 470 51
+ 2258 51
= 19498 1
+ 51 18040
+ 51 18012
= 19501 470
refl 19500
law 19503
subst 19502 18040 470 18042 19504
spec 7418 51 18036
subst 19499 19500 19260 19505 19506
s 470
= 1 19498
+ 470 0
s 19510
+ 2258 0
s 19512
= 19513 193
add0 470
law 19515
refl 19511
law 19517
subst 19514 19510 470 19516 19518
addS 470 0
law 19520
subst 19499 19511 19508 19519 19521
refl 19497
law 19523
subst 19509 19497 19508 19522 19524
= 12531 193
refl 19495
law 19527
subst 19526 193 470 18059 19528
subst 19496 19508 19497 19525 19529
subst 19496 19497 19260 19507 19530
* 19495 19424
refl 19532
law 19533
subst 19494 19495 19260 19531 19534
subst 18795 19425 19262 19492 19535
subst 18795 19262 18803 19422 19536
subst 18795 18803 18806 19259 19537
subst 18790 193 5 18791 19538
mp 18783 18784 19539
intro 19540
mp 18780 2089 19541
intro 19542
gen 19543
mp 196 18774 19544
intro 19545
dne 19546
intro 19547
gen 19548
mp 585 18772 19549
intro 19550
spec 5027 1 5028
mp 483 19552 2089
mp 2443 19553 2488
intro 19554
mp 192 2500 19555
intro 19556
gen 19557
mp 576 19551 19558
intro 19559
imp 563 89
all 19561
= 14206 17
imp 19563 89
all 19564
imp 19565 89
imp 19566 89
imp 844 19567
imp 19568 89
imp 19569 89
all 19570
imp 19571 89
* 193 5
spec 553 19573 2089
spec 19572 17 19574
imp 852 89
all 19576
imp 19577 89
spec 19576 1 2089
imp 14213 852
* 614 1
+ 19581 5
= 19582 389
imp 19583 89
all 19584
imp 19585 89
imp 19586 89
imp 12024 19587
imp 19588 89
imp 19589 12033
all 19590
= 556 351
imp 19592 89
all 19593
imp 19594 89
imp 19595 89
imp 277 19596
imp 19597 89
= 351 279
imp 19599 89
all 19600
imp 19601 89
imp 19602 89
imp 277 19603
imp 19604 89
imp 19598 19605
all 19606
all 19607
spec 567 112 2089
spec 19608 17 19609
spec 19591 5 19610
spec 19580 1 19611
mp 563 19612 2089
mp 286 19579 19613
intro 19614
mp 19578 2089 19615
intro 19616
gen 19617
mp 19562 19575 19618
intro 19619
dne 19620
gen 19621
gen 19622
gen 19623
mp 574 19560 19624
intro 19625
mp 562 2089 14352
intro 19627
dne 19628
mp 277 2089 19629
mp 560 2089 2089
intro 19631
intro 19632
mp 562 2089 19633
intro 19634
dne 19635
spec 697 1 2089
= 1 14365
subst 19638 556 127 2089 14373
subst 10438 556 279 14374 19639
mp 280 19637 19640
intro 19641
mp 699 2089 19642
intro 19643
gen 19644
mp 559 19636 19645
intro 19646
dne 19647
mp 283 19630 19648
intro 19649
intro 19650
gen 19651
gen 19652
gen 19653
gen 19654
mp 568 19626 19655
intro 19656
= 542 168
imp 19658 89
all 19659
imp 19660 89
imp 19661 89
imp 540 19662
imp 19663 89
imp 19664 89
all 19665
imp 19666 89
imp 552 19667
all 19668
= 7 168
imp 19670 89
all 19671
imp 19672 89
+ 1413 5
= 19674 0
imp 19675 89
all 19676
imp 19677 89
imp 19678 89
imp 19673 19679
imp 19680 89
imp 19681 89
all 19682
imp 19683 89
ind 552
+ 58 0
= 19686 0
imp 19687 89
all 19688
imp 19689 89
imp 19690 89
imp 474 19691
imp 19692 89
spec 19682 0 2089
mp 474 2089 17981
* 193 0
+ 19696 0
= 19697 0
spec 19688 0 2089
* 6 0
+ 19700 0
= 19701 1
mul0 193
law 19703
add0 19696
law 19705
subst 19702 19696 0 19704 19706
mp 19698 19699 19707
intro 19708
mp 19690 19695 19709
intro 19710
mp 19693 19694 19711
intro 19712
mp 19684 19685 19713
+ 799 5
= 19715 387
imp 19716 89
all 19717
imp 19718 89
imp 19719 89
imp 4499 19720
imp 19721 89
imp 19722 89
all 19723
imp 19724 89
mp 546 2089 2089
intro 19726
intro 19727
mp 548 2089 19728
intro 19729
dne 19730
+ 6533 5
= 19732 349
imp 19733 89
all 19734
imp 19735 89
imp 19736 89
imp 17185 19737
imp 19738 89
imp 19739 89
all 19740
imp 19741 89
= 6 387
imp 19743 89
= 3391 349
imp 19745 89
all 19746
imp 19747 89
+ 799 168
= 19749 387
imp 19750 89
all 19751
imp 19752 89
imp 19753 89
imp 19748 19754
imp 19755 89
spec 19740 6 2089
imp 18011 89
imp 19758 3461
imp 11066 19759
spec 210 6 2089
spec 19760 387 19761
mp 13554 19762 2089
mp 19744 19763 2089
mp 19748 2089 19764
+ 541 6
= 19766 168
spec 19751 1 2089
+ 796 168
= 19769 1
s 542
s 14395
= 19772 193
refl 19771
law 19774
subst 19773 542 17 2089 19775
addS 541 5
law 19777
subst 19770 19771 168 19776 19778
mp 19767 19768 19779
intro 19780
mp 19753 19765 19781
intro 19782
mp 19756 19757 19783
intro 19784
mp 19742 2089 19785
intro 19786
+ 799 0
= 19788 387
imp 19789 89
all 19790
imp 19791 89
imp 19792 89
imp 6396 19793
imp 19794 89
spec 19740 0 2089
spec 474 112 2089
mp 6396 2089 19797
* 387 193
+ 19799 0
= 19800 168
spec 19790 193 2089
+ 14798 0
= 19803 1
+ 541 387
= 14643 1
+ 64 1
+ 64 168
= 19807 19808
= 1 349
= 1 168
refl 6
law 19812
subst 19811 6 387 2089 19813
refl 387
law 19815
subst 19810 387 6 19814 19816
+ 58 6
refl 19818
law 19819
subst 19809 6 387 19817 19820
subst 19806 19766 168 19779 19821
mulS 387 1
law 19823
add0 19799
law 19825
subst 19804 19799 19805 19824 19826
subst 19804 19805 168 19822 19827
mp 19801 19802 19828
intro 19829
mp 19792 19798 19830
intro 19831
mp 19795 19796 19832
intro 19833
mp 19742 2089 19834
intro 19835
mp 19744 19787 19836
intro 19837
dne 19838
mp 19742 2089 19839
intro 19840
gen 19841
mp 545 19731 19842
intro 19843
dne 19844
intro 19845
mp 548 2089 14534
intro 19847
dne 19848
mp 540 19846 19849
mp 19725 2089 19850
intro 19851
gen 19852
mp 551 2089 19853
intro 19854
dne 19855
intro 19856
gen 19857
mp 19669 19714 19858
gen 19859
mp 554 19657 19860
intro 19861
imp 3466 522
imp 483 19863
all 19864
imp 19865 526
imp 19866 89
imp 19867 89
imp 483 19868
imp 19869 89
imp 19870 89
all 19871
imp 19872 89
imp 534 19873
all 19874
imp 2416 522
imp 483 19876
all 19877
imp 19878 200
imp 19879 89
imp 19880 89
imp 483 19881
imp 19882 89
imp 19883 89
all 19884
imp 19885 89
ind 534
= 59 168
imp 19888 89
all 19889
imp 19890 89
imp 2416 19891
imp 483 19892
all 19893
imp 102 89
imp 19894 19895
imp 19896 89
imp 19897 89
imp 474 19898
imp 19899 89
spec 19884 193 2089
= 470 0
imp 19902 89
all 19903
imp 19904 89
spec 181 0 2089
imp 108 483
imp 479 19907
all 19908
spec 125 51 2089
spec 19909 1 19910
spec 19908 0 19911
mp 483 19912 2089
mp 2416 19913 2089
mp 19905 19906 19914
intro 19915
dne 19916
intro 19917
intro 19918
gen 19919
mp 19894 2089 19920
mp 102 19921 14188
intro 19922
mp 19897 19695 19923
intro 19924
mp 19900 19901 19925
intro 19926
mp 19886 19887 19927
= 8 349
imp 19929 89
all 19930
imp 19931 89
imp 19932 522
imp 483 19933
all 19934
imp 863 89
imp 19935 19936
imp 19937 89
imp 19938 89
imp 483 19939
imp 19940 89
imp 19941 89
all 19942
imp 19943 89
* 5 168
= 470 19945
imp 19946 89
all 19947
imp 19948 89
* 17 387
= 59 19950
imp 19951 89
all 19952
imp 19953 89
imp 3466 19954
imp 483 19955
all 19956
= 113 19945
imp 19958 89
all 19959
imp 19960 89
imp 19961 89
imp 19957 19962
imp 19963 89
imp 19964 89
imp 19949 19965
imp 19966 89
spec 19942 19237 2089
= 470 168
imp 19969 89
all 19970
imp 19971 89
spec 490 1 2089
spec 489 6 19973
mp 483 19974 2089
spec 474 5 2089
mp 19972 19975 19976
mp 19949 2089 19977
imp 19811 89
= 70 112
imp 19980 89
all 19981
imp 19982 89
= 70 148
imp 19984 89
all 19985
imp 19986 89
imp 19983 19987
spec 503 1 2089
spec 502 5 19989
spec 19988 168 19990
imp 601 649
imp 483 19992
spec 19993 1 2089
mp 483 19994 2089
spec 505 17 17303
spec 209 168 14886
mp 3466 19997 2089
mp 19979 19998 2089
mp 540 19996 19999
mp 518 19995 20000
mp 522 19991 20001
mp 19954 2089 20002
intro 20003
= 64 19945
spec 19952 5 2089
= 9128 19950
subst 2485 1 168 2089 2487
* 1 387
= 541 20009
spec 66 168 2089
spec 20010 5 20011
subst 20007 168 1 20008 20012
mp 20005 20006 20013
intro 20014
mp 19954 2089 20015
intro 20016
mp 19979 20004 20017
intro 20018
dne 20019
intro 20020
intro 20021
gen 20022
mp 19957 2089 20023
= 8 19945
imp 20025 89
all 20026
imp 20027 89
spec 13344 1 13345
spec 15041 19237 20029
mp 121 20030 2089
spec 513 1 2089
spec 512 6 20032
mp 19972 20033 19976
mp 20028 20031 20034
mp 19961 20024 20035
intro 20036
mp 19964 19978 20037
intro 20038
mp 19967 19968 20039
intro 20040
intro 20041
mp 121 2089 2089
intro 20043
intro 20044
mp 527 2089 20045
intro 20046
dne 20047
mp 121 20042 20048
intro 20049
mp 525 2089 2089
intro 20051
intro 20052
mp 527 2089 20053
intro 20054
dne 20055
mp 525 20050 20056
intro 20057
mp 528 2089 2089
intro 20059
intro 20060
mp 530 2089 20061
intro 20062
dne 20063
mp 528 20058 20064
intro 20065
mp 530 2089 13515
intro 20067
dne 20068
mp 483 20066 20069
intro 20070
mp 531 20071 2089
mp 19944 2089 20072
intro 20073
gen 20074
mp 533 2089 20075
intro 20076
dne 20077
intro 20078
gen 20079
mp 19875 19928 20080
gen 20081
mp 536 19862 20082
intro 20083
+ 15555 1
= 20085 69
imp 20086 89
all 20087
imp 20088 89
= 25 15555
imp 20090 89
all 20091
imp 20092 89
= 113 16326
imp 20094 89
all 20095
imp 20096 89
+ 16326 1
= 20098 5
imp 20099 89
all 20100
imp 20101 89
imp 20102 121
imp 20097 20103
spec 15042 4969 15043
spec 20104 59 20105
= 5 4969
spec 14893 4969 14894
= 1 15555
refl 4969
law 20110
subst 20109 4969 5 15573 20111
mp 20107 20108 20112
mp 20093 20106 20113
= 20098 148
imp 20115 89
all 20116
imp 20117 89
imp 483 20118
imp 4237 20119
= 147 16337
imp 20121 89
all 20122
imp 20123 89
imp 108 20124
imp 4293 20125
all 20126
= 2190 112
imp 20128 89
all 20129
imp 20130 89
+ 5143 1
= 20132 148
imp 20133 89
all 20134
imp 20135 89
imp 108 20136
imp 20131 20137
all 20138
all 20139
spec 157 5 2089
spec 20140 5 20141
spec 20127 51 20142
spec 20120 1 20143
mp 4677 20144 13548
mp 483 20145 2089
mp 20089 20114 20146
intro 20147
gen 20148
gen 20149
mp 514 20084 20150
intro 20151
+ 18014 1
= 20153 18012
imp 20154 89
all 20155
imp 20156 89
= 7853 18
imp 20158 89
all 20159
imp 20160 89
imp 20161 15039
all 20162
spec 166 5 2089
spec 20163 1 20164
spec 164 51 20165
= 169 18012
imp 20167 89
all 20168
imp 20169 89
= 20153 168
imp 20171 89
all 20172
imp 20173 89
+ 16470 1
= 20175 387
imp 20176 89
all 20177
imp 20178 89
= 20175 5
imp 20180 89
all 20181
imp 20182 89
imp 11066 20183
imp 20179 20184
+ 15710 1
= 20186 17
imp 20187 89
all 20188
imp 20189 89
= 20186 5
imp 20191 89
all 20192
imp 20193 89
imp 108 20194
imp 20190 20195
all 20196
spec 125 18012 2089
spec 20197 6 20198
spec 20185 18040 20199
= 18012 6
imp 18016 20183
spec 110 18012 2089
spec 20202 6 20203
subst 19811 6 2258 18029 19813
subst 18016 2258 6 20205 18013
mp 20201 20204 20206
mp 20174 20200 20207
= 7 18012
imp 20209 89
all 20210
imp 20211 89
= 388 168
imp 20213 89
all 20214
imp 20215 89
imp 186 11066
imp 20216 20217
spec 11071 193 11072
spec 20218 18040 20219
mp 173 20220 2089
= 193 18040
imp 18039 186
spec 110 193 2089
spec 20223 18040 20224
subst 18043 18040 470 18042 18057
subst 18039 470 18040 20226 18059
mp 20222 20225 20227
mp 20212 20221 20228
mp 20170 20208 20229
mp 20157 20166 20230
intro 20231
gen 20232
gen 20233
mp 507 20152 20234
intro 20235
= 8864 586
imp 20237 89
all 20238
imp 20239 89
* 112 64
= 20241 69
spec 20238 64 2089
* 127 5138
= 20244 1
* 492 5
* 16337 17
= 20247 9128
refl 20246
law 20249
subst 20248 492 17 2089 20250
= 1 20247
spec 8849 1 8850
spec 16372 5 20253
subst 20252 20246 20241 20254 20250
subst 20245 20246 69 20251 20255
mp 20242 20243 20256
intro 20257
mp 20240 2089 20258
intro 20259
gen 20260
mp 495 2089 20261
intro 20262
dne 20263
intro 20264
gen 20265
gen 20266
gen 20267
mp 504 20236 20268
intro 20269
+ 17577 1
= 20271 69
imp 20272 89
all 20273
imp 20274 89
= 470 17577
imp 20276 89
all 20277
imp 20278 89
= 20271 5
imp 20280 89
all 20281
imp 20282 89
imp 20283 483
imp 20279 20284
spec 19909 17577 19910
spec 20285 59 20286
= 51 17577
= 51 1
imp 20289 483
spec 110 51 2089
spec 20290 17577 20291
= 1 17577
refl 17577
law 20294
subst 20293 17577 51 17592 20295
mp 20288 20292 20296
mp 20279 20287 20297
= 20271 148
imp 20299 89
all 20300
imp 20301 89
imp 483 20302
imp 726 20303
= 15099 16337
imp 20305 89
all 20306
imp 20307 89
imp 108 20308
imp 597 20309
all 20310
spec 15114 5 15115
spec 20311 51 20312
spec 20304 1 20313
mp 479 20314 2089
mp 483 20315 2089
mp 20275 20298 20316
intro 20317
intro 20318
gen 20319
gen 20320
mp 491 20270 20321
intro 20322
imp 97 474
spec 175 0 2089
spec 20324 1 20325
mp 97 20326 2449
gen 20327
mp 475 20323 20328
intro 20329
= 51 259
imp 20331 89
all 20332
imp 20333 89
imp 20334 89
imp 257 20335
imp 20336 89
= 51 279
imp 20338 89
all 20339
imp 20340 89
imp 20341 89
imp 277 20342
imp 20343 89
= 51 298
imp 20345 89
all 20346
imp 20347 89
imp 20348 89
imp 296 20349
imp 20350 89
imp 20344 20351
imp 454 20352
all 20353
all 20354
imp 20337 89
imp 20355 20356
imp 20357 89
imp 20358 89
imp 20337 20359
imp 20360 89
imp 20361 89
all 20362
imp 20363 89
spec 467 51 2089
s 17577
= 251 20366
imp 20367 89
all 20368
imp 20369 89
* 1 20366
+ 20371 51
= 51 20372
imp 20373 89
all 20374
imp 20375 89
imp 20376 89
imp 20370 20377
imp 20378 89
* 168 51
s 20380
= 7 20381
imp 20382 89
all 20383
imp 20384 89
* 1 20381
+ 20386 5
= 51 20387
imp 20388 89
all 20389
imp 20390 89
imp 20391 89
imp 20385 20392
imp 20393 89
* 290 51
s 20395
= 289 20396
imp 20397 89
all 20398
imp 20399 89
* 1 20396
+ 20401 287
= 51 20402
imp 20403 89
all 20404
imp 20405 89
imp 20406 89
imp 20400 20407
imp 20408 89
imp 20394 20409
imp 454 20410
all 20411
all 20412
imp 20379 89
imp 20413 20414
imp 20415 89
imp 20416 89
imp 20379 20417
imp 20418 89
spec 20362 51 2089
+ 250 0
= 20421 20366
spec 20368 0 2089
= 20421 1
+ 51 51
= 1 20366
= 20366 1
= 1 20425
= 20425 1
+ 51 0
s 20430
= 20431 193
refl 20431
law 20433
subst 20432 20430 51 4507 20434
addS 51 0
law 20436
subst 20429 20431 250 20435 20437
refl 20425
law 20439
subst 20428 20425 250 20438 20440
= 20366 193
refl 20366
law 20443
subst 20442 17577 51 17592 20444
subst 20427 250 20425 20441 20445
subst 20426 20366 20425 20446 20444
+ 20425 0
add0 20425
law 20449
= 20421 18045
refl 20421
law 20452
subst 20451 250 20425 20441 20453
subst 20424 20448 20425 20450 20454
subst 20424 20425 20366 20447 20455
mp 20422 20423 20456
intro 20457
mp 20370 2089 20458
* 0 20366
+ 20460 51
= 51 20461
spec 20374 0 2089
= 1 20461
= 20461 1
+ 0 51
spec 3 51 2089
= 20461 18040
= 20460 1
* 0 20425
spec 49 20425 2089
= 20460 48
refl 20460
law 20473
subst 20472 20366 20425 20446 20474
subst 20469 20470 0 20471 20475
refl 20461
law 20477
subst 20468 20460 0 20476 20478
subst 20465 20466 51 20467 20479
subst 20464 20461 51 20480 20478
mp 20462 20463 20481
intro 20482
mp 20376 20459 20483
intro 20484
mp 20379 2089 20485
mp 20413 2089 13598
mp 20379 20487 20485
intro 20488
mp 20416 20486 20489
intro 20490
mp 20419 20420 20491
intro 20492
mp 20364 20365 20493
intro 20494
mp 469 20330 20495
intro 20496
intro 2452
mp 246 2089 20498
spec 11071 1 11072
spec 17079 5 20500
mp 186 20501 2089
mp 204 20502 2089
mp 4672 13584 20503
intro 20504
dne 20505
intro 20506
mp 444 20499 20507
intro 20508
intro 20509
gen 20510
gen 20511
mp 450 20497 20512
intro 20513
imp 1780 231
imp 132 191
imp 20516 89
imp 20515 20517
imp 20518 89
imp 20519 89
all 20520
imp 20521 89
spec 20520 1 2089
intro 2089
mp 235 2089 20524
mp 117 2089 2089
intro 20526
dne 20527
intro 20528
mp 236 20525 20529
intro 20530
mp 239 20523 20531
intro 20532
mp 20522 2089 20533
intro 20534
gen 20535
mp 203 14891 20536
intro 20537
dne 20538
mp 242 2089 20539
intro 20540
= 18045 5
imp 204 20542
imp 108 245
imp 20544 89
imp 20543 20545
imp 20546 89
spec 240 0 2089
= 4705 1
spec 214 1 2089
spec 213 5 20550
mp 204 20551 2089
mp 108 20552 2089
subst 20549 1 5 20553 18049
intro 20554
mp 20543 2089 20555
mp 20544 20556 20498
intro 20557
mp 20547 20548 20558
intro 20559
mp 242 2089 20560
intro 20561
mp 200 20541 20562
intro 20563
dne 20564
gen 20565
gen 20566
mp 244 20514 20567
intro 20568
imp 117 89
= 221 220
* 112 193
= 220 20572
imp 20573 3507
imp 1780 20574
= 20572 221
= 112 5
imp 20576 20577
imp 15039 20578
all 20579
spec 226 5 2089
spec 20580 17 20581
spec 20575 1 20582
imp 19936 601
spec 206 17 2089
spec 20584 5 20585
mp 20570 20586 2089
mp 234 20583 20587
* 112 6
= 1 20589
refl 220
law 20591
subst 20590 220 221 2089 20592
mp 20571 20588 20593
subst 4228 5 17 20594 4485
mp 37 2089 20595
intro 20596
= 20572 220
imp 20598 3505
imp 132 20599
* 127 193
= 20601 221
= 127 5
imp 20602 20603
imp 13341 20604
all 20605
spec 226 17 2089
spec 20606 5 20607
spec 20600 1 20608
mp 117 20609 2089
mp 222 20610 2089
mp 37 2089 20611
intro 20612
mp 20570 20597 20613
intro 20614
dne 20615
intro 20616
gen 20617
gen 20618
gen 20619
mp 230 20569 20620
intro 20621
= 19237 0
= 127 128
= 1 4796
refl 4715
law 20626
subst 20625 4715 112 16477 20627
subst 20624 0 1 2488 20628
subst 5129 113 17 2089 20629
intro 20630
= 19807 0
= 9117 0
imp 20633 191
spec 218 64 2089
spec 20634 1 20635
+ 5138 5
= 20637 1
= 1 19945
mulS 1 5
law 20640
refl 19237
law 20642
subst 20639 19237 19807 20641 20643
subst 20638 19237 0 2089 20644
mp 20632 20636 20645
mp 191 20631 20646
intro 20647
+ 20589 19237
+ 20589 0
= 20649 20650
+ 1 19945
= 20652 18045
= 19945 0
imp 20653 20654
+ 1 19950
= 20656 13
= 19950 5
imp 20657 20658
all 20659
spec 46 19237 2089
spec 20660 0 20661
spec 20655 20589 20662
* 127 168
+ 20664 19945
= 20665 1
* 113 6
* 7852 168
= 20668 1
* 17 6
* 112 168
= 20671 1
+ 20664 0
= 1 20673
add0 20589
law 20675
refl 20650
law 20677
subst 20674 20650 20589 20676 20678
= 1 20664
refl 20589
law 20681
subst 20680 20589 20670 2089 20682
subst 20672 20589 20650 20679 20683
* 1 168
= 20668 20685
refl 20667
law 20687
subst 20686 113 17 2089 20688
subst 20669 20670 20650 20684 20689
+ 8351 112
+ 64 20691
+ 1 20692
= 1 20668
* 13351 2258
+ 5 127
* 20696 17996
= 20697 1
+ 1 64
+ 20699 20691
+ 18271 1
+ 5 9117
= 20701 20702
spec 22 64 15502
spec 20703 20691 20704
* 1 2258
* 112 2258
+ 20706 20707
* 5 17996
* 127 17996
+ 20709 20710
= 20711 1
+ 20699 20707
+ 18271 20710
= 20714 20701
= 20710 1
+ 112 8351
spec 15928 8351 15929
+ 16326 148
* 127 51
+ 20720 146
= 20721 1
+ 112 148
+ 127 146
= 20724 128
refl 20723
law 20726
subst 20725 148 8351 16847 20727
= 20721 18581
spec 53 112 2089
refl 20719
law 20731
subst 20729 16326 112 20730 20732
subst 20722 20723 20717 20728 20733
* 127 470
+ 20720 8864
= 20735 20736
spec 18349 51 18350
spec 20737 5 20738
subst 20716 20719 20717 20734 20739
subst 20716 20717 20691 20718 20740
refl 20713
law 20742
subst 20715 20707 20691 20741 20743
+ 1 20710
= 20711 20745
= 20709 1
+ 52 64
+ 4969 5138
+ 1 5138
= 20749 20750
refl 20748
law 20752
subst 20751 52 1 4972 20753
spec 15615 5 15616
subst 20747 20748 20699 20754 20755
refl 20708
law 20757
subst 20746 20706 20699 20756 20758
subst 20712 20713 20700 20744 20759
* 20696 1
+ 59 8864
= 20761 20762
spec 79 112 15626
spec 20763 2258 20764
subst 20698 20708 20700 20760 20765
subst 20698 20700 20693 20705 20766
* 13351 6
* 20696 168
= 20769 20761
refl 20768
law 20771
subst 20770 6 2258 18029 20772
spec 15928 1 15929
subst 20686 113 13351 20774 20688
subst 20669 20768 20695 20773 20775
subst 20669 20695 20693 20767 20776
subst 20694 20667 20693 20777 20688
+ 20691 20699
+ 8397 127
+ 20780 18271
= 20781 1
+ 64 112
+ 1 20783
+ 8351 20784
+ 5138 127
+ 5 20786
+ 8397 20787
= 20788 1
+ 8351 20783
+ 1 20790
+ 8397 20786
+ 5 20792
= 20793 8
+ 8397 9117
+ 5138 17455
= 20795 20796
spec 18473 64 18474
spec 20797 112 20798
refl 20791
law 20800
subst 20794 20790 20692 20799 20801
spec 18473 1 18474
spec 17457 20783 20803
subst 20789 20791 20693 20802 20804
+ 112 20699
+ 8351 20806
+ 127 18271
+ 8397 20808
= 20809 17455
= 20808 1
+ 112 64
+ 1 20812
+ 127 5138
+ 5 20814
= 20815 8
spec 15928 64 15929
refl 20813
law 20818
subst 20816 20812 20783 20817 20819
spec 15949 64 15950
subst 20811 20813 20784 20820 20821
refl 20807
law 20823
subst 20810 20806 20784 20822 20824
+ 20780 1
+ 8397 128
= 20826 20827
+ 8353 5
+ 20829 1
= 20830 18469
all 20831
spec 23 8351 2089
spec 20832 112 20833
spec 20828 20699 20834
subst 20782 20807 20785 20825 20835
subst 20782 20785 20693 20805 20836
+ 20691 19237
+ 20780 19945
= 20839 20826
= 19945 1
= 19945 59
subst 20842 6 2258 18029 20643
subst 20841 20706 20699 20756 20843
refl 20838
law 20845
subst 20840 19237 20699 20844 20846
= 20665 20652
= 20664 1
= 20664 8864
subst 20850 6 2258 18029 20682
subst 20849 20707 20691 20741 20851
refl 20649
law 20853
subst 20848 20589 20691 20852 20854
subst 20666 20838 20779 20847 20855
subst 20666 20779 20693 20837 20856
subst 20666 20693 20667 20778 20857
subst 20666 20667 20650 20690 20858
mp 20651 20663 20859
mp 20623 20648 20860
mp 3505 2089 20861
intro 20862
gen 20863
mp 116 2089 20864
intro 20865
dne 20866
intro 20867
intro 20868
gen 20869
gen 20870
gen 20871
mp 227 20622 20872
intro 20873
+ 5 193
= 20875 0
= 193 0
imp 20876 20877
imp 217 20878
all 20879
= 18045 0
imp 20881 245
ind 217
mp 20882 20883 20498
= 9 0
nz 8
law 20886
s 18
= 20888 1
+ 17 6
= 1 20890
addS 5 1
law 20892
refl 20875
law 20894
subst 20891 20875 9 20893 20895
subst 20889 20875 0 2089 20896
mp 20885 20887 20897
intro 20898
dne 20899
intro 20900
intro 20901
gen 20902
mp 20880 20884 20903
gen 20904
mp 219 20874 20905
intro 20906
spec 12512 1 12513
mp 108 20908 2089
mp 187 20909 2089
mp 186 20501 20910
mp 204 20911 2089
mp 4672 13584 20912
intro 20913
dne 20914
intro 20915
intro 20916
gen 20917
gen 20918
mp 215 20907 20919
intro 20920
spec 1773 1 2089
= 3612 1
= 1 133
refl 135
law 20925
subst 20924 135 17 2089 20926
subst 3533 17 135 20927 3535
= 3612 128
+ 51 13351
+ 112 193
+ 127 6
= 1 20932
= 20932 1
+ 112 470
+ 127 2258
= 20936 1
+ 51 113
+ 51 7852
= 20939 470
refl 20938
law 20941
subst 20940 113 13351 20774 20942
+ 127 470
+ 51 128
= 20944 20945
spec 15940 51 15941
spec 20946 1 20947
subst 20937 20938 20930 20943 20948
= 20932 128
refl 20931
law 20951
subst 20950 193 470 18059 20952
subst 20934 20935 20930 20949 20953
subst 20933 20931 20930 20954 20952
+ 16281 1
+ 15688 5
= 20957 1
+ 15688 1
= 20959 20945
spec 7419 112 7420
spec 20960 1 20961
subst 20958 20938 20930 20943 20962
= 3612 13
refl 388
law 20965
subst 20964 387 16281 16487 20966
subst 20923 20956 20930 20963 20967
subst 20923 20930 20931 20955 20968
subst 20929 193 5 18791 20969
subst 20923 135 17 20928 20970
mp 1738 20922 20971
intro 20972
mp 1775 2089 20973
intro 20974
gen 20975
mp 196 2501 20976
intro 20977
dne 20978
mp 1741 2089 20979
intro 20980
= 112 113
= 1 4715
refl 4707
law 20984
subst 20983 4707 17 18419 20985
subst 20982 0 1 2488 20986
subst 3509 25 5 2089 20987
mp 37 2089 20988
intro 20989
dne 20990
mp 1741 2089 20991
intro 20992
mp 192 20981 20993
intro 20994
dne 20995
mp 1741 2089 20996
intro 20997
gen 20998
mp 107 2089 20999
intro 21000
dne 21001
intro 21002
intro 21003
gen 21004
gen 21005
mp 211 20921 21006
intro 21007
imp 1324 3400
all 21009
imp 206 21010
all 21011
imp 97 89
imp 21013 2416
all 21014
ind 206
mp 97 2089 2449
intro 21017
dne 21018
intro 21019
gen 21020
mp 21015 21016 21021
spec 175 1 2089
spec 174 17 21023
spec 20584 1 2089
= 350 6
imp 21026 89
all 21027
imp 21028 89
imp 863 21029
spec 175 17 2089
spec 21030 1 21031
mp 121 21032 2089
subst 3514 193 5 18791 21033
mp 1741 2089 21034
intro 21035
mp 526 21025 21036
mp 518 21024 21037
subst 19932 193 5 18791 21038
mp 2304 2089 21039
intro 21040
gen 21041
mp 196 2501 21042
intro 21043
dne 21044
mp 3400 2089 21045
intro 21046
spec 97 6 2089
subst 3466 0 1 2488 21048
mp 3400 2089 21049
intro 21050
mp 192 21047 21051
intro 21052
dne 21053
intro 21054
gen 21055
intro 21056
gen 21057
mp 21012 21022 21058
mp 207 21008 21059
intro 21060
imp 20877 89
= 6 193
imp 21063 89
all 21064
imp 21065 89
imp 21062 21066
imp 198 21067
all 21068
imp 245 89
= 0 193
imp 21071 89
all 21072
imp 21073 89
imp 21070 21074
ind 198
mp 245 2089 2452
intro 21077
dne 21078
intro 21079
mp 21075 21076 21080
= 193 193
spec 21064 1 2089
refl 193
law 21084
mp 21082 21083 21085
intro 21086
intro 21087
intro 21088
gen 21089
mp 21069 21081 21090
mp 199 21061 21091
intro 21092
spec 110 1 2089
spec 109 5 21094
subst 4228 5 1 2089 4485
mp 2485 21095 21096
mp 204 20502 21097
mp 4672 13584 21098
intro 21099
intro 21100
gen 21101
gen 21102
mp 190 21093 21103
intro 21104
nz 1
law 21106
= 20875 4705
+ 1 6
= 21109 18045
= 6 0
imp 21110 21111
+ 1 168
= 21113 13
= 168 5
imp 21114 21115
all 21116
spec 46 193 2089
spec 21117 0 21118
spec 21112 5 21119
= 20890 1
= 1 4707
refl 4705
law 21123
subst 21122 4705 5 4964 21124
subst 17995 5 4705 21125 2089
+ 17 2258
= 21127 1
+ 17 470
= 21129 18005
spec 15783 51 15784
spec 21130 1 21131
subst 21128 7417 17992 18003 21132
= 20890 25
subst 21134 193 470 18059 20895
subst 21121 16941 17992 21133 21135
subst 21121 17992 7 18034 21136
subst 21121 7 4705 21126 21137
mp 21108 21120 21138
mp 20877 21107 21139
mp 89 2089 21140
intro 21141
gen 21142
mp 179 2089 21143
intro 21144
dne 21145
intro 21146
gen 21147
mp 182 21105 21148
intro 21149
spec 20214 1 2089
+ 387 5
= 21152 193
= 1 135
refl 25
law 21155
subst 21154 25 5 2089 21156
subst 4228 5 25 21157 4485
= 21152 1
+ 51 42
s 25
s 135
= 1 21162
= 21162 1
+ 42 51
+ 5 112
+ 21166 51
= 21167 1
+ 1 17996
spec 16942 17 16944
+ 1 18014
+ 5 16470
= 21172 8
refl 21171
law 21174
subst 21173 18014 17996 18414 21175
+ 21166 1
= 21177 15781
spec 22 17 15502
spec 21178 51 21179
subst 21168 21171 21169 21176 21180
subst 21168 21169 21160 21170 21181
s 42
= 1 21167
+ 42 0
s 21185
+ 21166 0
s 21187
= 21188 193
add0 42
law 21190
refl 21186
law 21192
subst 21189 21185 42 21191 21193
addS 42 0
law 21195
subst 21168 21186 21183 21194 21196
refl 21165
law 21198
subst 21184 21165 21183 21197 21199
= 21162 193
spec 13352 1 13353
refl 21161
law 21203
subst 21201 25 42 21202 21204
subst 21164 21183 21165 21200 21205
subst 21164 21165 21160 21182 21206
subst 21163 21161 21160 21207 21204
+ 16281 5
= 21209 1
+ 51 135
= 21211 470
refl 18005
law 21213
subst 21212 25 42 21202 21214
= 20956 20938
spec 7419 17 7420
spec 21216 1 21217
subst 21210 18005 21160 21215 21218
= 21152 13
refl 169
law 21221
subst 21220 168 17996 18429 21222
subst 21159 18004 21160 21219 21223
subst 21159 21160 21161 21208 21224
subst 21153 25 5 21158 21225
mp 170 21151 21226
intro 21227
mp 20216 2089 21228
intro 21229
gen 21230
mp 107 2089 21231
intro 21232
dne 21233
intro 21234
gen 21235
gen 21236
mp 176 21150 21237
intro 21238
spec 130 1 2089
+ 113 5
= 21241 18
= 7853 113
= 7852 112
imp 21243 21244
= 13051 8
= 13050 5
imp 21246 21247
all 21248
spec 40 113 2089
spec 21249 17 21250
spec 21245 5 21251
+ 7852 17
= 21253 1
+ 1 21166
+ 133 5
= 1 21256
= 21256 1
+ 17 127
+ 21259 5
= 21260 1
+ 5 13351
spec 32 112 15799
+ 17 7852
= 21264 25
refl 15781
law 21266
subst 21265 113 13351 20774 21267
+ 21259 1
+ 17 128
= 21269 21270
spec 15461 112 15462
spec 21271 1 21272
subst 21261 15781 21262 21268 21273
subst 21261 21262 21255 21263 21274
= 21256 13
spec 15928 5 15929
refl 159
law 21278
subst 21276 135 21166 21277 21279
subst 21258 21177 21255 21275 21280
subst 21257 159 21255 21281 21279
+ 13351 5
+ 20696 17
= 21284 1
+ 1 135
+ 5 133
= 21287 8
refl 21286
law 21289
subst 21288 135 21166 21277 21290
+ 20696 1
= 21292 15948
spec 22 112 15502
spec 21293 5 21294
subst 21285 21286 21255 21291 21295
= 21253 42
refl 21241
law 21298
subst 21297 113 13351 20774 21299
subst 21254 21283 21255 21296 21300
subst 21254 21255 159 21282 21301
subst 21254 159 18 2089 21302
mp 21242 21252 21303
mp 114 21240 21304
intro 21305
mp 132 2089 21306
intro 21307
gen 21308
mp 162 2089 21309
intro 21310
dne 21311
intro 21312
gen 21313
gen 21314
gen 21315
mp 167 21239 21316
intro 21317
+ 8853 1
= 21319 146
imp 21320 89
all 21321
imp 21322 89
+ 8855 1
= 21324 8853
imp 21325 89
all 21326
imp 21327 89
+ 8351 8864
+ 8853 21329
= 21330 146
spec 21326 21329 2089
+ 8397 64
+ 8855 21333
= 21334 5172
= 1 15359
refl 708
law 21337
subst 21336 708 127 2089 21338
subst 10389 127 708 21339 10528
* 15359 5
+ 8397 21341
+ 8855 21342
* 15359 1
= 21343 21344
= 1 7852
refl 113
law 21347
subst 21346 113 17 2089 21348
subst 3533 17 113 21349 3535
= 21343 1
+ 8351 8353
+ 8893 21352
+ 64 21353
* 708 113
* 15359 7852
= 1 21356
= 21356 1
+ 5 248
* 21359 13351
+ 17 389
* 21361 20696
= 21362 1
+ 64 8351
+ 8893 8353
+ 21364 21365
+ 5138 8397
+ 6221 8370
+ 21367 21368
= 21369 1
+ 8351 21365
+ 64 21371
+ 8397 21368
+ 5138 21373
= 21374 9117
+ 8397 15433
+ 6221 17455
= 21376 21377
spec 18473 8893 18474
spec 21378 8353 21379
refl 21372
law 21381
subst 21375 21371 21353 21380 21382
+ 21367 1
= 21384 20796
spec 10030 8351 10031
spec 21385 21365 21386
subst 21370 21372 21354 21383 21387
* 5 13351
* 248 13351
+ 21389 21390
* 17 20696
* 389 20696
+ 21392 21393
= 21394 1
+ 21364 21390
+ 21367 21393
= 21397 21384
= 21393 1
+ 8901 8853
+ 6229 8855
= 21401 1
+ 8893 8853
+ 6221 8855
= 21404 15433
refl 21403
law 21406
subst 21405 8853 8353 8858 21407
+ 1 8855
= 21401 21409
refl 21400
law 21411
subst 21410 8901 8893 8906 21412
subst 21402 21403 21365 21408 21413
* 389 8
+ 6229 5121
= 21415 21416
spec 8981 1 8982
spec 21417 112 21418
subst 21399 21400 21365 21414 21419
refl 21396
law 21421
subst 21398 21390 21365 21420 21422
+ 1 21393
= 21394 21424
= 21392 1
+ 59 8351
+ 69 8397
= 21428 18293
refl 21427
law 21430
subst 21429 59 64 9131 21431
spec 72 112 9551
subst 21426 21427 21364 21432 21433
refl 21391
law 21435
subst 21425 21389 21364 21434 21436
subst 21395 21396 21366 21423 21437
* 21361 1
+ 70 5121
= 21439 21440
spec 9165 248 9166
spec 21441 13351 21442
subst 21363 21391 21366 21438 21443
subst 21363 21366 21354 21388 21444
* 21359 113
* 21361 7852
= 21447 21439
refl 21446
law 21449
subst 21448 113 13351 20774 21450
* 1 7852
= 21356 21452
spec 7520 5 7521
refl 21355
law 21455
subst 21453 708 21359 21454 21456
subst 21358 21446 21360 21451 21457
subst 21358 21360 21354 21445 21458
subst 21357 21355 21354 21459 21456
+ 8893 8351
+ 64 21461
+ 8353 21462
+ 6221 8397
+ 5138 21464
+ 8370 21465
= 21466 1
+ 8353 21461
+ 64 21468
+ 8370 21464
+ 5138 21470
= 21471 9117
= 21470 1
+ 8353 8351
+ 8893 21474
+ 8370 8397
+ 6221 21476
= 21477 15433
+ 8370 1
+ 1 8370
= 21479 21480
spec 15 8353 2089
spec 21481 8351 21482
refl 21475
law 21484
subst 21478 21474 21352 21483 21485
+ 8370 15433
+ 6221 21479
= 21487 21488
+ 8391 8
+ 8391 1
+ 5 21491
= 21490 21492
all 21493
spec 34 8353 2089
spec 21494 8893 21495
spec 21489 8351 21496
subst 21473 21475 21353 21486 21497
refl 21469
law 21499
subst 21472 21468 21353 21498 21500
+ 8370 9117
+ 5138 21479
= 21502 21503
spec 21494 64 21495
spec 21504 21461 21505
subst 21467 21469 21354 21501 21506
* 708 1
+ 8351 21508
+ 8353 21509
+ 8370 21342
= 21511 21479
= 21342 1
+ 64 8893
+ 8351 21514
+ 5138 6221
+ 8397 21516
= 21517 1
+ 8351 8893
+ 64 21519
+ 8397 6221
+ 5138 21521
= 21522 9117
spec 18294 8893 18295
refl 21520
law 21525
subst 21523 21519 21461 21524 21526
spec 20797 8893 20798
subst 21518 21520 21462 21527 21528
= 21342 17455
= 21341 1
* 21359 1
* 21361 5
= 21533 1
+ 59 8901
+ 69 6229
= 21536 1
+ 64 8901
+ 5138 6229
= 21539 9117
refl 21538
law 21541
subst 21540 8901 8893 8906 21542
= 21536 9565
refl 21535
law 21545
subst 21544 59 64 9131 21546
subst 21537 21538 21514 21543 21547
spec 21441 1 21442
subst 21534 21535 21514 21548 21549
= 21341 64
refl 21508
law 21552
subst 21551 708 21359 21454 21553
subst 21531 21532 21514 21550 21554
refl 21509
law 21556
subst 21530 21508 21514 21555 21557
subst 21513 21515 21462 21529 21558
refl 21510
law 21560
subst 21512 21509 21462 21559 21561
+ 1 21342
= 21343 21563
+ 8853 21509
refl 21565
law 21566
subst 21564 8853 8353 8858 21567
subst 21351 21510 21463 21562 21568
subst 21351 21463 21354 21507 21569
subst 21351 21354 21355 21460 21570
subst 21345 113 17 21350 21571
subst 21335 708 127 21340 21572
mp 21331 21332 21573
intro 21574
mp 21328 2089 21575
intro 21576
gen 21577
mp 116 2089 21578
intro 21579
dne 21580
mp 21323 2089 21581
intro 21582
gen 21583
mp 131 2089 21584
intro 21585
dne 21586
intro 21587
intro 21588
gen 21589
gen 21590
gen 21591
gen 21592
mp 158 21318 21593
intro 21594
+ 1043 1
= 21596 133
imp 21597 89
all 21598
imp 21599 89
+ 2993 1
= 21601 1043
imp 21602 89
all 21603
imp 21604 89
+ 1043 8
= 21606 133
spec 21603 8 2089
+ 2993 18
= 21609 13351
+ 15359 1
= 21609 21611
= 21609 1
+ 112 248
+ 5 21614
+ 1 21615
+ 708 113
+ 15359 7852
= 1 21618
= 21618 1
+ 21359 13351
+ 21361 20696
= 21622 1
+ 1 21614
+ 5 21624
spec 32 21614 15799
+ 248 13351
+ 5 21627
+ 389 20696
+ 17 21629
= 21630 25
= 21629 1
+ 1 1043
+ 5 2993
= 21634 8
spec 7520 112 7521
refl 21633
law 21637
subst 21635 1043 21614 21636 21638
+ 389 8
+ 5 1114
= 21640 21641
spec 7382 1 7383
spec 21642 112 21643
subst 21632 21633 21624 21639 21644
refl 21628
law 21646
subst 21631 21627 21624 21645 21647
+ 21361 1
+ 17 1114
= 21649 21650
spec 15461 248 15462
spec 21651 13351 21652
subst 21623 21628 21625 21648 21653
subst 21623 21625 21616 21626 21654
+ 21359 113
+ 21361 7852
= 21657 21649
refl 21656
law 21659
subst 21658 113 13351 20774 21660
+ 1 7852
= 21618 21662
refl 21617
law 21664
subst 21663 708 21359 21454 21665
subst 21620 21656 21621 21661 21666
subst 21620 21621 21616 21655 21667
subst 21619 21617 21616 21668 21665
+ 21614 13
+ 127 389
+ 21671 15511
= 21672 1
+ 1 21359
+ 112 21674
+ 5 21361
+ 127 21676
= 21677 1
+ 112 21359
+ 1 21679
+ 127 21361
+ 5 21681
= 21682 8
+ 127 25
= 21684 21270
spec 15940 5 15941
spec 21685 248 21686
refl 21680
law 21688
subst 21683 21679 21615 21687 21689
spec 15949 21359 15950
subst 21678 21680 21616 21690 21691
+ 248 13
+ 112 21693
+ 389 15511
+ 127 21695
= 21696 128
= 21695 1
+ 1 708
+ 5 15359
= 21700 8
refl 21699
law 21702
subst 21701 708 21359 21454 21703
spec 21642 5 21643
subst 21698 21699 21674 21704 21705
refl 21694
law 21707
subst 21697 21693 21674 21706 21708
+ 21671 1
+ 127 1114
= 21710 21711
+ 708 1
= 21713 15937
all 21714
spec 23 112 2089
spec 21715 248 21716
spec 21712 13 21717
subst 21673 21694 21675 21709 21718
subst 21673 21675 21616 21692 21719
+ 21614 8
+ 21671 18
= 21722 21710
refl 21721
law 21724
subst 21723 8 13 15741 21725
+ 1 18
= 21609 21727
refl 21606
law 21729
subst 21728 1043 21614 21636 21730
subst 21613 21721 21670 21726 21731
subst 21613 21670 21616 21720 21732
subst 21613 21616 21617 21669 21733
subst 21612 113 17 21350 21734
subst 21610 708 127 21340 21735
mp 21607 21608 21736
intro 21737
mp 21605 2089 21738
intro 21739
gen 21740
mp 116 2089 21741
intro 21742
dne 21743
mp 21600 2089 21744
intro 21745
gen 21746
mp 131 2089 21747
intro 21748
dne 21749
intro 21750
intro 21751
gen 21752
gen 21753
gen 21754
gen 21755
mp 145 21595 21756
intro 21757
= 7854 17
spec 20129 8 2089
+ 248 18
= 21761 1
= 21761 13
= 1 13050
subst 21764 7852 112 2089 13175
subst 2876 112 7852 21765 2878
+ 1 20696
+ 13050 5
= 1 21768
= 21768 1
+ 13348 5
= 21771 1
+ 5 10504
spec 32 127 15799
+ 17 708
= 21775 25
spec 10010 1 10011
refl 15948
law 21778
subst 21776 128 10504 21777 21779
+ 13348 1
+ 17 2190
= 21781 21782
spec 15461 127 15462
spec 21783 1 21784
subst 21772 15948 21773 21780 21785
subst 21772 21773 21767 21774 21786
= 21768 13
spec 10010 5 10011
refl 7853
law 21790
subst 21788 7852 20696 21789 21791
subst 21770 21292 21767 21787 21792
subst 21769 7853 21767 21793 21791
+ 127 13
+ 248 15511
= 21796 1
+ 5 13050
= 21798 8
refl 21662
law 21800
subst 21799 7852 20696 21789 21801
all 21642
spec 34 127 2089
spec 21803 1 21804
spec 15939 5 21805
subst 21797 21662 21767 21802 21806
= 21761 2190
refl 7854
law 21809
subst 21808 8 13 15741 21810
subst 21762 21795 21767 21807 21811
subst 21762 21767 7853 21794 21812
subst 21763 7852 112 21766 21813
subst 21762 113 17 21350 21814
mp 21759 21760 21815
intro 21816
mp 20131 2089 21817
intro 21818
gen 21819
mp 116 2089 21820
intro 21821
dne 21822
mp 15039 2089 21823
intro 21824
gen 21825
mp 116 2089 21826
intro 21827
dne 21828
intro 21829
intro 21830
gen 21831
gen 21832
gen 21833
mp 126 21758 21834
intro 21835
spec 106 0 2089
= 4707 1
subst 21838 5 1 2089 4964
mp 20549 21837 21839
intro 21840
intro 21841
gen 21842
gen 21843
mp 111 21836 21844
intro 21845
= 18040 193
spec 100 51 2089
= 1 6
subst 21849 193 470 18059 21085
subst 18044 470 193 21850 18042
mp 21847 21848 21851
intro 21852
gen 21853
mp 103 21846 21854
intro 21855
spec 95 1 2089
spec 3 1 2089
mp 3 21857 21858
intro 21859
gen 21860
mp 98 21856 21861
intro 21862
= 18045 1
spec 90 0 2089
mp 21864 21865 18049
intro 21866
gen 21867
mp 93 21863 21868
intro 21869
* 69 193
* 17 221
= 21871 21872
imp 84 21873
all 21874
* 1 0
* 5 21876
= 418 21877
ind 84
* 69 0
= 21880 1
* 5 0
* 17 0
= 21883 70
= 1 21882
mul0 1
law 21886
refl 21876
law 21888
subst 21885 21876 0 21887 21889
refl 21882
law 21891
subst 21884 0 21876 21890 21892
= 1 21883
mul0 5
law 21895
subst 21894 21882 0 21896 21892
subst 2443 21882 21877 21893 21897
mul0 59
law 21899
subst 21881 0 21877 21898 21900
mp 21878 21879 21901
* 586 6
= 21903 1
+ 82 69
* 586 5
+ 21906 586
= 21907 1
+ 83 69
+ 18714 586
= 21910 1
+ 59 5
* 17 21912
+ 69 17
* 112 21914
= 21915 492
= 1 20670
mulS 5 1
law 21918
refl 221
law 21920
subst 21917 221 21912 21919 21921
refl 21913
law 21923
subst 21916 21912 221 21922 21924
= 1 21915
+ 69 1
* 112 21927
+ 18714 492
= 21928 21929
spec 16340 59 16341
spec 21930 5 21931
subst 21926 21913 21909 21932 21924
subst 21911 21913 21872 21925 21933
= 21907 17801
refl 21905
law 21936
subst 21935 82 83 2089 21937
subst 21908 21909 21872 21934 21938
mulS 69 1
law 21940
subst 21904 21905 21872 21939 21941
intro 21942
gen 21943
mp 21875 21902 21944
gen 21945
gen 21946
mp 87 21870 21947
intro 21948
* 2053 5
= 21950 1
* 1 18
* 5 2053
= 21953 1
+ 9128 64
+ 8351 5138
= 21956 1
+ 70 64
+ 148 5138
+ 148 1
= 21959 21960
spec 66 1 2089
spec 65 5 21962
refl 21958
law 21964
subst 21961 64 59 21963 21965
= 21956 20750
spec 65 17 21962
refl 21955
law 21969
subst 21967 9128 70 21968 21970
subst 21957 21958 77 21966 21971
* 5 113
+ 8351 59
= 21973 21974
spec 73 17 15601
spec 21975 5 21976
subst 21954 21955 77 21972 21977
* 2053 1
* 1 2053
= 21979 21980
spec 66 18 2089
spec 21981 1 21982
subst 21951 21952 77 21978 21983
gen 21984
gen 21985
gen 21986
mp 81 21949 21987
intro 21988
* 17 20875
+ 69 220
= 21990 21991
imp 72 21992
all 21993
* 5 18045
+ 59 21882
= 21995 21996
ind 72
* 17 4705
= 21999 1
= 69 1
+ 59 0
+ 69 0
= 22003 21927
refl 22002
law 22005
subst 22004 0 21882 21897 22006
= 1 22003
add0 59
law 22009
subst 22008 22002 59 22010 22006
subst 22001 22002 21996 22007 22011
= 21999 70
refl 21995
law 22014
subst 22013 18045 1 18049 22015
subst 22000 59 21996 22012 22016
mp 21997 21998 22017
* 112 20890
= 22019 1
* 17 9
* 112 20888
= 22022 1
+ 68 17
* 112 18
+ 22025 112
= 22026 1
+ 71 17
+ 586 148
+ 22029 112
= 22030 1
+ 70 17
+ 69 22032
+ 148 112
+ 586 22034
+ 586 1
= 22035 22036
mulS 17 1
law 22038
subst 20590 220 22032 22039 20592
refl 22033
law 22041
subst 22037 22032 220 22040 22042
+ 22029 1
+ 586 21960
= 22044 22045
+ 10204 5
+ 22047 1
+ 10204 8
= 22048 22049
all 22050
spec 23 69 2089
spec 22051 70 22052
spec 22046 17 22053
subst 22031 22033 21991 22043 22054
= 22026 13351
refl 22024
law 22057
subst 22056 68 71 2089 22058
subst 22027 22028 21991 22055 22059
mulS 17 8
law 22061
subst 22023 22024 21991 22060 22062
= 22019 492
refl 21990
law 22065
subst 22064 20875 9 20893 22066
subst 22020 22021 21991 22063 22067
intro 22068
gen 22069
mp 21994 22018 22070
gen 22071
gen 22072
mp 75 21989 22073
intro 22074
= 221 19573
imp 65 22076
all 22077
= 21876 48
ind 65
= 21882 1
* 0 5
= 1 22082
spec 49 1 2089
refl 48
law 22085
subst 22083 48 0 22084 22086
subst 22081 0 48 22087 21887
mp 22079 22080 22088
= 20670 1
= 21914 1
+ 64 5
= 1 12528
spec 62 1 2089
spec 61 5 22094
refl 19573
law 22096
subst 22093 19573 22092 22095 22097
= 21914 42
refl 21912
law 22100
subst 22099 59 64 2089 22101
subst 22091 22092 19573 22098 22102
subst 22090 21912 19573 22103 21919
intro 22104
gen 22105
mp 22078 22089 22106
gen 22107
mp 67 22075 22108
intro 22109
* 6 193
+ 221 193
= 22111 22112
imp 61 22113
all 22114
+ 21876 0
= 19696 22116
ind 61
= 19700 1
+ 21882 0
= 1 22120
add0 21876
law 22122
refl 22116
law 22124
subst 22121 22116 21876 22123 22125
subst 2443 21876 22116 22126 21890
subst 22119 0 22116 22127 19704
mp 22117 22118 22128
* 168 6
= 22130 1
+ 287 168
= 22132 1
+ 60 6
+ 69 5
+ 22135 168
= 22136 1
+ 60 5
s 22138
+ 22135 17
s 22140
= 22141 1
+ 21912 1
s 22143
+ 21914 5
s 22145
= 22146 1
+ 21912 193
+ 21914 6
= 22149 21109
refl 22148
law 22151
subst 22150 21912 221 21922 22152
= 1 22149
addS 21912 1
law 22155
subst 22154 22148 22144 22156 22152
subst 22147 22148 22112 22153 22157
= 22141 193
+ 22135 1
+ 21927 5
= 22160 22161
+ 678 1
+ 22036 5
= 22163 22164
all 22165
spec 29 59 2089
spec 22166 1 22167
spec 22162 5 22168
refl 22139
law 22170
subst 22159 22138 22143 22169 22171
subst 22142 22144 22112 22158 22172
addS 60 5
law 22174
subst 22137 22139 22112 22173 22175
= 22132 21113
subst 22177 58 60 2089 19820
subst 22133 22134 22112 22176 22178
mulS 6 1
law 22180
subst 22131 19818 22112 22179 22181
intro 22182
gen 22183
mp 22115 22129 22184
gen 22185
mp 63 22110 22186
intro 22187
* 51 193
= 22189 193
imp 56 22190
all 22191
* 51 0
= 22193 0
ind 56
mul0 51
law 22196
mp 22194 22195 22197
* 51 6
= 22199 1
+ 55 51
+ 252 51
= 22202 1
+ 55 0
s 22204
+ 252 0
s 22206
= 22207 1
s 55
= 253 193
refl 22209
law 22211
subst 22210 55 1 2089 22212
= 22207 193
add0 55
law 22215
refl 22205
law 22217
subst 22214 22204 55 22216 22218
subst 22208 22209 193 22213 22219
addS 55 0
law 22221
subst 22203 22205 193 22220 22222
mulS 51 1
law 22224
subst 22200 22201 193 22223 22225
intro 22226
gen 22227
mp 22192 22198 22228
mp 57 22188 22229
intro 22230
= 4969 1
+ 21876 1
+ 21882 5
= 22234 1
= 22234 13
refl 22233
law 22237
subst 22236 21876 0 21887 22238
subst 22235 2 1 21858 22239
mulS 1 0
law 22241
subst 22232 22233 1 22240 22242
gen 22243
mp 54 22231 22244
intro 22245
* 0 193
= 22247 0
imp 49 22248
all 22249
* 0 0
= 22251 0
ind 49
mul0 0
law 22254
mp 22252 22253 22255
* 0 6
= 22257 1
+ 48 0
+ 22082 0
= 22260 1
add0 48
law 22262
subst 22261 48 0 2089 22263
mulS 0 1
law 22265
subst 22258 22259 0 22264 22266
intro 22267
gen 22268
mp 22250 22256 22269
mp 50 22246 22270
intro 22271
= 113 25
imp 22273 3505
= 128 8
imp 22275 20603
all 22276
spec 40 17 2089
spec 22277 5 22278
spec 22274 1 22279
= 135 1
= 21166 1
spec 14 5 18041
subst 22282 13 8 22283 2089
subst 22281 42 8 22284 21202
mp 36 22280 22285
intro 22286
gen 22287
gen 22288
gen 22289
mp 47 22272 22290
intro 22291
+ 17 193
= 22293 20875
imp 22294 37
imp 38 22295
all 22296
= 4705 18045
imp 22298 104
ind 38
subst 21838 18045 1 18049 2089
subst 4338 4705 1 22301 21125
intro 22302
mp 22299 22300 22303
= 21161 9
inj 25 8
law 22306
+ 112 6
= 22308 1
subst 22309 20875 9 20893 2089
= 1 22308
addS 17 1
law 22312
refl 22293
law 22314
subst 22311 22293 21161 22313 22315
subst 21164 22293 9 22310 22316
mp 22305 22307 22317
mp 36 2089 22318
intro 22319
intro 22320
gen 22321
mp 22297 22304 22322
gen 22323
gen 22324
mp 41 22292 22325
intro 22326
+ 112 18
= 22328 1
+ 2053 5
= 22330 1
+ 15511 1
+ 17 112
+ 22333 1
= 22334 16200
spec 15461 17 15462
spec 22335 1 22336
= 22330 13
spec 13352 5 13353
refl 19
law 22340
subst 22338 18 15511 22339 22341
subst 22331 22332 31 22337 22342
= 1 22330
= 2060 16199
spec 7856 5 7857
spec 22345 1 22346
subst 22344 19 20 22347 22341
subst 22329 19 31 22343 22348
gen 22349
gen 22350
gen 22351
mp 35 22327 22352
intro 22353
+ 17 13
+ 135 17
= 1 22356
spec 7856 1 7857
spec 15460 5 22358
refl 26
law 22360
subst 22357 26 22355 22359 22361
= 22328 113
refl 20
law 22364
subst 22363 8 13 15741 22365
subst 22329 22355 26 22362 22366
subst 22331 20 26 22367 22347
gen 22368
gen 22369
gen 22370
mp 30 22354 22371
intro 22372
+ 18 193
+ 17 20875
= 22374 22375
imp 21 22376
all 22377
+ 8 0
+ 5 18045
= 22379 22380
ind 21
+ 18 0
= 22383 1
= 18 25
= 1 4705
refl 18045
law 22387
subst 22386 18045 1 18049 22388
subst 22385 1 18045 22389 4511
add0 8
law 22391
subst 22384 8 22380 22390 22392
mp 22381 22382 22393
+ 2053 6
= 22395 1
s 19
s 22330
= 22398 1
s 20
s 22328
= 22401 1
+ 17 9
+ 112 20888
= 22404 113
refl 22403
law 22406
subst 22405 9 20875 20896 22407
= 1 22404
addS 17 8
law 22410
subst 22409 22403 22400 22411 22407
subst 22402 22403 22375 22408 22412
= 22398 193
refl 22397
law 22415
subst 22414 19 20 2089 22416
subst 22399 22400 22375 22413 22417
addS 18 1
law 22419
subst 22396 22397 22375 22418 22420
intro 22421
gen 22422
mp 22378 22394 22423
gen 22424
gen 22425
mp 24 22373 22426
intro 22427
= 20875 17987
imp 14 22429
all 22430
= 18045 2
ind 14
= 1 11499
refl 2
law 22435
subst 22434 2 1 21858 22436
subst 20549 1 2 22437 18049
mp 22432 22433 22438
s 13
= 1 17990
spec 11 1 2089
spec 10 5 22442
subst 22441 17987 22440 22443 18061
= 20888 193
refl 9
law 22446
subst 22445 8 13 2089 22447
subst 20889 22440 17987 22444 22448
subst 21121 9 17987 22449 20893
intro 22450
gen 22451
mp 22431 22439 22452
gen 22453
mp 16 22428 22454
intro 22455
+ 6 193
s 20875
= 22457 22458
imp 10 22459
all 22460
+ 193 0
= 22462 18046
ind 10
+ 6 0
= 22465 1
subst 21063 1 18045 22389 21085
add0 193
law 22468
subst 22466 193 18046 22467 22469
mp 22463 22464 22470
+ 168 6
= 22472 1
s 7
s 17993
= 22475 1
s 9
s 20888
= 22478 193
refl 22477
law 22480
subst 22479 9 20875 20896 22481
= 22475 193
refl 22474
law 22484
subst 22483 7 9 2089 22485
subst 22476 22477 22458 22482 22486
addS 6 1
law 22488
subst 22473 22474 22458 22487 22489
intro 22490
gen 22491
mp 22461 22471 22492
gen 22493
mp 12 22456 22494
intro 22495
+ 0 193
= 22497 193
imp 3 22498
all 22499
+ 0 0
= 22501 0
ind 3
mp 22502 22503 4607
+ 0 6
= 22505 1
s 2
s 11499
= 22508 193
refl 22507
law 22510
subst 22509 2 1 2089 22511
addS 0 1
law 22513
subst 22506 22507 193 22512 22514
intro 22515
gen 22516
mp 22500 22504 22517
mp 4 22496 22518"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 8
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 6
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 8 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 6 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, ((((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (n0 + n1)) → False)) → False) → (((Nat.succ 0) + n3) = (n0 + n1))) → ((((∀ n4 : Nat, ((((n0 + n1) + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = n3) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n3) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n3) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n2) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ 0) + n4) = (n0 + n1))) → (((Nat.succ 0) + n3) = (n0 + n1))) ∧ ((∃ n4 : Nat, (((n0 + n1) + n4) = (Nat.succ 0))) → (n3 = 0))) ∧ (((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n3)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = n3) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n3)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n3) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n2) = n5)))))))))))))))) :=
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
