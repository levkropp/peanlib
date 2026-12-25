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
= 26 0
imp 32 251
* 214 4
= 253 33
imp 254 8
imp 213 255
imp 256 8
imp 257 8
imp 174 258
imp 259 8
imp 260 8
imp 135 261
imp 262 8
imp 263 8
imp 43 264
imp 265 8
imp 266 8
all 267
imp 268 8
imp 269 8
all 270
imp 271 8
imp 272 8
all 273
imp 274 8
imp 275 8
all 276
imp 277 8
imp 40 278
imp 279 8
imp 252 280
imp 281 8
imp 282 8
imp 25 283
imp 284 8
imp 285 8
all 286
imp 287 8
= 26 2
imp 288 289
imp 250 290
all 291
all 292
all 293
all 294"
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
= 7 17
imp 231 89
all 232
imp 233 89
imp 200 234
all 235
all 236
imp 186 89
imp 238 204
all 239
all 240
s 51
+ 242 1
* 51 5
s 244
= 243 245
imp 246 89
all 247
imp 248 89
* 1 245
+ 250 51
= 17 251
imp 252 89
all 253
imp 254 89
imp 255 89
imp 249 256
imp 257 89
= 169 0
imp 259 89
all 260
imp 261 89
* 168 112
s 263
= 7 264
imp 265 89
all 266
imp 267 89
* 1 264
+ 269 5
= 127 270
imp 271 89
all 272
imp 273 89
imp 274 89
imp 268 275
imp 276 89
* 168 5
s 278
+ 279 1
s 168
* 281 112
s 282
= 280 283
imp 284 89
all 285
imp 286 89
* 1 283
+ 288 278
= 127 289
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 277 296
imp 262 297
all 298
all 299
imp 258 89
imp 300 301
imp 302 89
imp 303 89
imp 258 304
imp 305 89
imp 306 89
all 307
imp 308 89
imp 309 89
all 310
imp 311 89
+ 51 1
= 313 6
imp 314 89
all 315
imp 316 89
all 317
= 313 17
imp 319 89
all 320
imp 321 89
= 313 5
imp 323 89
all 324
imp 325 89
= 313 69
imp 327 89
all 328
imp 329 89
imp 326 330
imp 322 331
all 332
all 333
* 112 1
= 335 17
imp 336 89
all 337
imp 338 89
= 335 69
imp 340 89
all 341
imp 342 89
imp 339 343
all 344
all 345
all 346
imp 173 108
all 348
all 349
= 25 69
imp 351 89
all 352
imp 353 89
imp 326 354
all 355
all 356
= 8 112
imp 358 89
all 359
imp 360 89
= 59 17
imp 362 89
all 363
imp 364 89
imp 361 365
imp 326 366
all 367
imp 121 89
imp 368 369
imp 370 89
imp 371 89
imp 326 372
imp 373 89
imp 374 89
all 375
imp 376 89
all 377
all 378
s 112
= 7 380
imp 381 89
all 382
imp 383 89
* 380 1
+ 385 5
= 386 17
imp 387 89
all 388
imp 389 89
imp 390 89
imp 384 391
imp 392 89
imp 393 89
all 394
imp 395 89
all 396
all 397
* 264 1
+ 399 5
= 400 127
imp 401 89
all 402
imp 403 89
imp 404 89
imp 268 405
imp 406 89
imp 407 277
all 408
all 409
all 410
all 411
imp 277 89
all 413
imp 414 89
all 415
all 416
all 417
imp 326 197
all 419
* 5 5
* 5 421
s 422
= 58 423
imp 424 89
all 425
imp 426 89
imp 326 427
all 428
* 112 17
* 430 59
* 148 70
= 431 432
all 433
all 434
all 435
all 436
= 313 127
imp 438 89
all 439
imp 440 89
= 8 127
imp 442 89
all 443
imp 444 89
v n5
= 59 446
imp 447 89
all 448
imp 449 89
imp 445 450
imp 326 451
all 452
= 25 112
imp 454 89
all 455
imp 456 89
* 168 446
s 458
* 459 5
* 380 446
s 461
* 462 1
s 463
= 460 464
imp 465 89
all 466
imp 467 89
imp 468 89
all 469
imp 470 89
imp 234 471
imp 457 472
imp 453 473
imp 441 474
all 475
all 476
all 477
all 478
s 70
* 5 480
+ 481 1
* 17 482
s 483
s 69
* 485 480
= 484 486
all 487
all 488
all 489
= 59 112
imp 491 89
all 492
imp 493 89
imp 204 494
imp 326 495
all 496
= 7 112
imp 498 89
all 499
imp 500 89
* 6 127
s 502
* 503 1
* 380 127
s 505
* 506 17
s 507
= 504 508
imp 509 89
all 510
imp 511 89
imp 501 512
all 513
imp 514 89
all 515
imp 516 89
imp 497 517
imp 322 518
all 519
all 520
s 385
+ 430 5
* 522 523
+ 17 524
* 1 523
+ 526 17
* 527 380
+ 528 5
= 525 529
all 530
all 531
all 532
all 533
= 169 506
imp 535 89
all 536
imp 537 89
* 1 506
+ 539 17
= 446 540
imp 541 89
all 542
imp 543 89
imp 544 89
imp 538 545
imp 546 89
* 506 1
= 548 5
imp 549 89
all 550
imp 551 89
+ 446 5
= 553 540
imp 554 89
all 555
imp 556 89
imp 557 89
imp 538 558
imp 559 89
imp 552 560
imp 547 561
all 562
all 563
all 564
all 565
all 566
= 313 112
imp 568 89
all 569
imp 570 89
= 59 127
imp 572 89
all 573
imp 574 89
imp 361 575
imp 326 576
all 577
= 5 540
imp 579 89
all 580
imp 581 89
imp 582 89
imp 538 583
imp 584 89
= 169 446
imp 586 89
all 587
imp 588 89
v n6
* 168 590
s 591
= 7 592
imp 593 89
all 594
imp 595 89
v n7
* 1 592
+ 598 5
= 597 599
imp 600 89
all 601
imp 602 89
imp 603 89
imp 596 604
imp 605 89
= 112 599
imp 607 89
all 608
imp 609 89
imp 610 89
imp 596 611
imp 612 89
imp 606 613
imp 589 614
all 615
all 616
imp 617 89
imp 585 618
imp 619 89
imp 620 89
all 621
imp 622 89
imp 361 623
imp 578 624
imp 571 625
all 626
all 627
all 628
all 629
imp 277 445
all 631
all 632
all 633
all 634
s 127
+ 636 1
s 446
= 637 638
imp 639 89
all 640
imp 641 89
* 636 5
+ 643 112
= 644 446
* 636 1
+ 646 17
= 647 446
imp 648 204
imp 645 649
imp 642 650
all 651
all 652
all 653
all 654
all 655
all 656
= 169 380
imp 658 89
all 659
imp 660 89
+ 385 17
= 662 127
imp 663 89
all 664
imp 665 89
imp 666 89
imp 661 667
imp 668 89
= 386 127
imp 670 89
all 671
imp 672 89
imp 673 89
imp 384 674
imp 675 89
imp 676 104
imp 669 677
all 678
all 679
all 680
all 681
imp 277 407
all 683
all 684
all 685
all 686
= 7 506
imp 688 89
all 689
imp 690 89
+ 539 5
= 446 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 691 697
imp 698 89
imp 699 104
imp 547 700
all 701
all 702
all 703
all 704
all 705
= 128 5
imp 707 89
all 708
imp 709 89
* 168 127
s 711
= 7 712
imp 713 89
all 714
imp 715 89
* 1 712
+ 717 5
= 112 718
imp 719 89
all 720
imp 721 89
imp 722 89
imp 716 723
imp 724 89
imp 606 725
imp 589 726
all 727
all 728
imp 729 89
all 730
imp 731 89
imp 710 732
imp 368 733
imp 326 734
all 735
all 736
all 737
all 738
+ 380 1
s 643
= 740 741
imp 742 89
all 743
imp 744 89
* 1 741
+ 746 112
= 17 747
imp 748 89
all 749
imp 750 89
imp 751 89
imp 745 752
imp 753 89
= 169 590
imp 755 89
all 756
imp 757 89
* 168 597
s 759
= 7 760
imp 761 89
all 762
imp 763 89
v n8
* 1 760
+ 766 5
= 765 767
imp 768 89
all 769
imp 770 89
imp 771 89
imp 764 772
imp 773 89
imp 774 277
imp 758 775
all 776
all 777
imp 778 89
imp 754 779
imp 780 89
imp 781 89
all 782
imp 783 89
imp 784 89
all 785
imp 786 89
all 787
all 788
all 789
all 790
* 168 765
s 792
= 7 793
imp 794 89
all 795
imp 796 89
v n9
* 1 793
+ 799 5
= 798 800
imp 801 89
all 802
imp 803 89
imp 804 89
imp 797 805
imp 806 89
imp 807 606
imp 589 808
all 809
all 810
= 169 112
imp 812 89
all 813
imp 814 89
= 446 718
imp 816 89
all 817
imp 818 89
imp 819 89
imp 716 820
imp 821 89
imp 822 606
imp 815 823
imp 811 824
all 825
all 826
all 827
all 828
all 829
all 830
all 831
imp 758 297
all 833
all 834
imp 754 89
imp 835 836
imp 837 89
imp 838 89
imp 258 839
imp 840 89
imp 841 89
all 842
imp 843 89
imp 844 89
all 845
imp 846 89
s 590
= 169 848
imp 849 89
all 850
imp 851 89
imp 852 297
all 853
all 854
* 636 112
s 856
+ 857 1
s 636
* 859 5
s 860
= 858 861
imp 862 89
all 863
imp 864 89
* 1 861
+ 866 856
= 17 867
imp 868 89
all 869
imp 870 89
imp 871 89
imp 865 872
imp 873 89
imp 874 89
imp 855 875
imp 876 89
imp 877 89
imp 258 878
imp 879 89
imp 880 89
all 881
imp 882 89
imp 883 89
all 884
imp 885 89
imp 847 886
all 887
all 888
imp 847 89
all 890
imp 891 89
all 892
= 740 245
imp 894 89
all 895
imp 896 89
+ 250 112
= 17 898
imp 899 89
all 900
imp 901 89
imp 902 89
imp 897 903
imp 904 89
imp 905 89
imp 300 906
imp 907 89
imp 908 89
imp 258 909
imp 910 89
imp 911 89
all 912
imp 913 89
imp 914 89
all 915
imp 916 89
= 1 51
imp 917 918
all 919
= 740 861
imp 921 89
all 922
imp 923 89
+ 866 112
= 17 925
imp 926 89
all 927
imp 928 89
imp 929 89
imp 924 930
imp 931 89
imp 932 89
imp 855 933
imp 934 89
imp 935 89
imp 258 936
imp 937 89
imp 938 89
all 939
imp 940 89
imp 941 89
all 942
imp 943 89
= 169 597
imp 945 89
all 946
imp 947 89
imp 948 297
all 949
all 950
* 638 5
s 952
= 740 953
imp 954 89
all 955
imp 956 89
* 1 953
+ 958 112
= 17 959
imp 960 89
all 961
imp 962 89
imp 963 89
imp 957 964
imp 965 89
imp 966 89
imp 951 967
imp 968 89
imp 969 89
imp 258 970
imp 971 89
imp 972 89
all 973
imp 974 89
imp 975 89
all 976
imp 977 89
* 168 1
= 5 979
imp 980 89
imp 978 981
imp 982 89
imp 983 89
all 984
imp 985 89
imp 944 986
all 987
all 988
imp 847 326
all 990
all 991
= 637 953
imp 993 89
all 994
imp 995 89
+ 958 127
= 17 997
imp 998 89
all 999
imp 1000 89
imp 1001 89
imp 996 1002
imp 1003 89
imp 1004 89
imp 951 1005
imp 1006 89
imp 1007 89
imp 258 1008
imp 1009 89
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
all 1014
imp 1015 89
imp 978 104
imp 1016 1017
all 1018
all 1019
all 1020
s 597
+ 1022 1
= 1023 590
imp 1024 89
all 1025
imp 1026 89
= 127 0
imp 1027 1028
+ 590 1
= 1030 597
imp 1031 89
all 1032
imp 1033 89
+ 798 112
v n10
= 1035 1036
v n15
= 169 1038
imp 1039 89
all 1040
imp 1041 89
imp 1042 297
all 1043
all 1044
+ 638 1
v n13
s 1047
* 1048 5
s 1049
= 1046 1050
imp 1051 89
all 1052
imp 1053 89
* 1 1050
+ 1055 446
= 17 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1054 1061
imp 1062 89
imp 1063 89
imp 1045 1064
imp 1065 89
imp 1066 89
imp 258 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
v n14
= 169 1076
imp 1077 89
all 1078
imp 1079 89
imp 1080 297
all 1081
all 1082
v n12
s 1084
* 1085 5
s 1086
= 637 1087
imp 1088 89
all 1089
imp 1090 89
* 1 1087
+ 1092 127
= 17 1093
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
imp 1091 1098
imp 1099 89
imp 1100 89
imp 1083 1101
imp 1102 89
imp 1103 89
imp 258 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
= 169 765
imp 1113 89
all 1114
imp 1115 89
imp 1116 297
all 1117
all 1118
* 848 5
s 1120
= 740 1121
imp 1122 89
all 1123
imp 1124 89
* 1 1121
+ 1126 112
= 17 1127
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
imp 1125 1132
imp 1133 89
imp 1134 89
imp 1119 1135
imp 1136 89
imp 1137 89
imp 258 1138
imp 1139 89
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
* 59 765
= 1147 17
imp 1148 89
imp 1146 1149
imp 1150 89
imp 1151 89
imp 1112 1152
imp 1153 89
imp 1154 89
imp 1075 1155
imp 1156 89
imp 1157 89
imp 1037 1158
imp 1159 89
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
imp 1034 1172
imp 1173 89
imp 1029 1174
imp 1175 89
+ 446 112
= 1177 590
v n11
= 169 1179
imp 1180 89
all 1181
imp 1182 89
imp 1183 297
all 1184
all 1185
s 798
* 1187 5
s 1188
= 1046 1189
imp 1190 89
all 1191
imp 1192 89
* 1 1189
+ 1194 446
= 17 1195
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
imp 1193 1200
imp 1201 89
imp 1202 89
imp 1186 1203
imp 1204 89
imp 1205 89
imp 258 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
= 169 1036
imp 1215 89
all 1216
imp 1217 89
imp 1218 297
all 1219
all 1220
s 765
* 1222 5
s 1223
= 637 1224
imp 1225 89
all 1226
imp 1227 89
* 1 1224
+ 1229 127
= 17 1230
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
imp 1228 1235
imp 1236 89
imp 1237 89
imp 1221 1238
imp 1239 89
imp 1240 89
imp 258 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
* 59 127
= 1250 17
imp 1146 1251
imp 1249 1252
imp 1214 1253
imp 1178 1254
imp 1176 1255
all 1256
all 1257
all 1258
all 1259
all 1260
all 1261
all 1262
= 740 17
imp 1264 89
all 1265
imp 1266 89
imp 1267 191
imp 1251 89
imp 1146 1269
imp 1270 89
imp 1271 89
imp 1249 1272
imp 1273 89
imp 1274 89
imp 1214 1275
imp 1276 89
imp 1277 89
imp 1178 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
imp 457 1292
imp 1293 89
imp 1268 1294
imp 1295 89
imp 1296 191
imp 1267 1297
all 1298
all 1299
all 1300
= 637 112
imp 1302 89
all 1303
imp 1304 89
= 5 0
imp 1305 1306
= 113 127
imp 1308 89
all 1309
imp 1310 89
+ 590 112
= 1312 597
= 169 1084
imp 1314 89
all 1315
imp 1316 89
imp 1317 297
all 1318
all 1319
s 1036
* 1321 5
s 1322
= 1046 1323
imp 1324 89
all 1325
imp 1326 89
* 1 1323
+ 1328 446
= 17 1329
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
imp 1327 1334
imp 1335 89
imp 1336 89
imp 1320 1337
imp 1338 89
imp 1339 89
imp 258 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
= 637 1189
imp 1349 89
all 1350
imp 1351 89
+ 1194 127
= 17 1353
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
imp 1352 1358
imp 1359 89
imp 1360 89
imp 1186 1361
imp 1362 89
imp 1363 89
imp 258 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
* 59 446
= 1373 17
imp 1374 89
imp 1146 1375
imp 1376 89
imp 1377 89
imp 1372 1378
imp 1379 89
imp 1380 89
imp 1348 1381
imp 1382 89
imp 1383 89
imp 1313 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
imp 1311 1398
imp 1399 89
imp 1307 1400
imp 1401 89
imp 1305 191
imp 1372 1272
imp 1404 89
imp 1405 89
imp 1348 1406
imp 1407 89
imp 1408 89
imp 1313 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
imp 1311 1423
imp 1424 89
imp 1403 1425
imp 1426 89
imp 1427 104
imp 1402 1428
all 1429
all 1430
all 1431
all 1432
= 18 112
imp 1311 1434
imp 132 1306
imp 1436 89
imp 1435 1437
imp 1438 89
imp 1311 454
imp 132 191
imp 1441 89
imp 1440 1442
imp 1443 89
imp 1444 104
imp 1439 1445
all 1446
all 1447
all 1448
all 1449
+ 446 127
= 313 1451
imp 1452 89
all 1453
imp 1454 89
+ 127 112
= 313 1456
imp 1455 1457
+ 1451 1
= 1459 51
imp 1460 89
all 1461
imp 1462 89
imp 1463 191
imp 1464 89
imp 1458 1465
imp 1466 89
= 7 127
imp 1468 89
all 1469
imp 1470 89
= 17 0
imp 1471 1472
+ 597 112
= 1474 127
= 169 798
imp 1476 89
all 1477
imp 1478 89
imp 1479 297
all 1480
all 1481
* 1022 5
s 1483
= 1046 1484
imp 1485 89
all 1486
imp 1487 89
* 1 1484
+ 1489 446
= 17 1490
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
imp 1488 1495
imp 1496 89
imp 1497 89
imp 1482 1498
imp 1499 89
imp 1500 89
imp 258 1501
imp 1502 89
imp 1503 89
all 1504
imp 1505 89
imp 1506 89
all 1507
imp 1508 89
= 637 1323
imp 1510 89
all 1511
imp 1512 89
+ 1328 127
= 17 1514
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
imp 1513 1519
imp 1520 89
imp 1521 89
imp 1320 1522
imp 1523 89
imp 1524 89
imp 258 1525
imp 1526 89
imp 1527 89
all 1528
imp 1529 89
imp 1530 89
all 1531
imp 1532 89
* 59 590
= 1534 17
imp 1535 89
imp 1146 1536
imp 1537 89
imp 1538 89
imp 1533 1539
imp 1540 89
imp 1541 89
imp 1509 1542
imp 1543 89
imp 1544 89
imp 1475 1545
imp 1546 89
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
all 1551
imp 1552 89
imp 1553 89
all 1554
imp 1555 89
imp 1556 89
all 1557
imp 1558 89
imp 710 1559
imp 1560 89
imp 1473 1561
imp 1562 89
imp 1563 89
imp 1467 1564
imp 1565 89
imp 1566 89
all 1567
imp 1568 89
imp 1457 89
all 1570
imp 1571 89
+ 112 17
= 313 1573
imp 1572 1574
+ 1456 1
= 1576 51
imp 1577 89
all 1578
imp 1579 89
imp 1580 191
imp 1581 89
imp 1575 1582
imp 1583 89
imp 501 1306
= 1312 127
imp 1509 1381
imp 1587 89
imp 1588 89
imp 1586 1589
imp 1590 89
imp 1591 89
all 1592
imp 1593 89
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
all 1598
imp 1599 89
imp 1600 89
all 1601
imp 1602 89
imp 121 1603
imp 1604 89
imp 1585 1605
imp 1606 89
imp 1584 1607
imp 1569 1608
all 1609
all 1610
all 1611
all 1612
hyp
imp 1471 1306
imp 1533 1378
imp 1616 89
imp 1617 89
imp 1509 1618
imp 1619 89
imp 1620 89
imp 1475 1621
imp 1622 89
imp 1623 89
all 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 710 1635
imp 1636 89
imp 1615 1637
imp 1638 89
= 112 0
imp 589 1640
+ 446 1
= 1642 17
imp 1643 89
all 1644
imp 1645 89
+ 765 112
= 1647 446
= 1046 1224
imp 1649 89
all 1650
imp 1651 89
+ 1229 446
= 17 1653
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
imp 1652 1658
imp 1659 89
imp 1660 89
imp 1221 1661
imp 1662 89
imp 1663 89
imp 258 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
imp 1669 89
all 1670
imp 1671 89
= 169 1047
imp 1673 89
all 1674
imp 1675 89
imp 1676 297
all 1677
all 1678
s 1179
* 1680 5
s 1681
= 637 1682
imp 1683 89
all 1684
imp 1685 89
* 1 1682
+ 1687 127
= 17 1688
imp 1689 89
all 1690
imp 1691 89
imp 1692 89
imp 1686 1693
imp 1694 89
imp 1695 89
imp 1679 1696
imp 1697 89
imp 1698 89
imp 258 1699
imp 1700 89
imp 1701 89
all 1702
imp 1703 89
imp 1704 89
all 1705
imp 1706 89
* 59 597
= 1708 17
imp 1709 89
imp 1146 1710
imp 1711 89
imp 1712 89
imp 1707 1713
imp 1714 89
imp 1715 89
imp 1672 1716
imp 1717 89
imp 1718 89
imp 1648 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
imp 1724 89
all 1725
imp 1726 89
imp 1727 89
all 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
imp 1646 1733
imp 1734 89
imp 1641 1735
imp 1736 89
imp 589 191
imp 1707 1272
imp 1739 89
imp 1740 89
imp 1672 1741
imp 1742 89
imp 1743 89
imp 1648 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
all 1753
imp 1754 89
imp 1755 89
all 1756
imp 1757 89
imp 1646 1758
imp 1759 89
imp 1738 1760
imp 1761 89
= 112 1
imp 1762 1763
imp 1737 1764
= 740 590
imp 1766 89
all 1767
imp 1768 89
imp 1769 1306
= 1030 112
imp 1771 89
all 1772
imp 1773 89
= 1035 590
imp 1112 1378
imp 1776 89
imp 1777 89
imp 1214 1778
imp 1779 89
imp 1780 89
imp 1775 1781
imp 1782 89
imp 1783 89
all 1784
imp 1785 89
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
imp 1792 89
all 1793
imp 1794 89
imp 1774 1795
imp 1796 89
imp 1770 1797
imp 1798 89
imp 1769 191
imp 1112 1272
imp 1801 89
imp 1802 89
imp 1214 1803
imp 1804 89
imp 1805 89
imp 1775 1806
imp 1807 89
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
all 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
imp 1774 1820
imp 1821 89
imp 1800 1822
imp 1823 89
imp 1824 104
imp 1799 1825
all 1826
spec 1432 1 1614
spec 1431 112 1828
spec 1827 17 1829
spec 1765 5 1830
mp 1563 1831 1614
+ 590 446
= 313 1833
imp 1834 89
all 1835
imp 1836 89
imp 1837 1452
+ 1833 1
= 1839 51
imp 1840 89
all 1841
imp 1842 89
imp 1843 191
imp 1844 89
imp 1838 1845
imp 1846 89
= 7 446
imp 1848 89
all 1849
imp 1850 89
imp 1851 1472
= 1642 5
imp 1853 89
all 1854
imp 1855 89
= 1647 127
imp 1707 1539
imp 1858 89
imp 1859 89
imp 1509 1860
imp 1861 89
imp 1862 89
imp 1857 1863
imp 1864 89
imp 1865 89
all 1866
imp 1867 89
imp 1868 89
all 1869
imp 1870 89
imp 1871 89
all 1872
imp 1873 89
imp 1874 89
all 1875
imp 1876 89
imp 1856 1877
imp 1878 89
imp 1852 1879
imp 1880 89
imp 1881 89
imp 1847 1882
imp 1883 89
imp 1884 89
all 1885
imp 1886 89
+ 597 590
= 313 1888
imp 1889 89
all 1890
imp 1891 89
imp 1892 1834
+ 1888 1
= 1894 51
imp 1895 89
all 1896
imp 1897 89
imp 1898 191
imp 1899 89
imp 1893 1900
imp 1901 89
= 7 590
imp 1903 89
all 1904
imp 1905 89
imp 1906 1640
= 1030 5
imp 1908 89
all 1909
imp 1910 89
= 1035 127
imp 1112 1713
imp 1913 89
imp 1914 89
imp 1509 1915
imp 1916 89
imp 1917 89
imp 1912 1918
imp 1919 89
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
all 1927
imp 1928 89
imp 1929 89
all 1930
imp 1931 89
imp 1911 1932
imp 1933 89
imp 1907 1934
imp 1935 89
imp 1936 89
imp 1902 1937
imp 1938 89
imp 1939 89
all 1940
imp 1941 89
imp 1847 1881
imp 1942 1943
+ 765 597
= 313 1945
imp 1946 89
all 1947
imp 1948 89
imp 1949 1889
+ 1945 1
= 1951 51
imp 1952 89
all 1953
imp 1954 89
imp 1955 191
imp 1956 89
imp 1950 1957
imp 1958 89
= 7 597
imp 1960 89
all 1961
imp 1962 89
imp 1963 1472
+ 597 1
= 1965 5
imp 1966 89
all 1967
imp 1968 89
+ 1036 112
= 1970 127
= 637 1050
imp 1972 89
all 1973
imp 1974 89
+ 1055 127
= 17 1976
imp 1977 89
all 1978
imp 1979 89
imp 1980 89
imp 1975 1981
imp 1982 89
imp 1983 89
imp 1045 1984
imp 1985 89
imp 1986 89
imp 258 1987
imp 1988 89
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
all 1993
imp 1994 89
imp 1995 1539
imp 1996 89
imp 1997 89
imp 1509 1998
imp 1999 89
imp 2000 89
imp 1971 2001
imp 2002 89
imp 2003 89
all 2004
imp 2005 89
imp 2006 89
all 2007
imp 2008 89
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
all 2013
imp 2014 89
imp 1969 2015
imp 2016 89
imp 1964 2017
imp 2018 89
imp 2019 89
imp 1959 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
imp 1906 1306
imp 1509 1778
imp 2027 89
imp 2028 89
imp 1912 2029
imp 2030 89
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
all 2035
imp 2036 89
imp 2037 89
all 2038
imp 2039 89
imp 2040 89
all 2041
imp 2042 89
imp 1911 2043
imp 2044 89
imp 2026 2045
imp 2046 89
imp 1902 2047
imp 2025 2048
all 2049
+ 798 127
= 313 2051
imp 2052 89
all 2053
imp 2054 89
= 313 1647
imp 2055 2056
+ 2051 1
= 2058 51
imp 2059 89
all 2060
imp 2061 89
imp 2062 191
imp 2063 89
imp 2057 2064
imp 2065 89
imp 2066 1564
imp 2067 89
imp 2068 89
all 2069
imp 2070 89
imp 2056 89
all 2072
imp 2073 89
+ 597 17
= 313 2075
imp 2074 2076
+ 1647 1
= 2078 51
imp 2079 89
all 2080
imp 2081 89
imp 2082 191
imp 2083 89
imp 2077 2084
imp 2085 89
imp 2086 1607
imp 2071 2087
all 2088
all 2089
spec 1612 127 1614
spec 2090 112 2091
spec 2050 5 2092
spec 1944 1 2093
mp 1887 2094 1614
mp 1467 2095 1614
mp 1639 1832 2096
intro 2097
mp 1563 1614 1614
intro 2099
intro 2100
mp 1565 1614 2101
intro 2102
dne 2103
mp 1563 2098 2104
intro 2105
mp 1467 1614 1614
intro 2107
intro 2108
mp 1565 1614 2109
intro 2110
dne 2111
mp 1467 2106 2112
intro 2113
mp 1566 2114 1614
mp 37 1614 2115
intro 2116
gen 2117
mp 1568 1614 2118
intro 2119
dne 2120
intro 2121
intro 2122
gen 2123
gen 2124
gen 2125
gen 2126
intro 2127
= 169 127
imp 2129 89
all 2130
imp 2131 89
imp 2132 1472
= 128 17
imp 2134 89
all 2135
imp 2136 89
= 1474 446
imp 1672 1542
imp 2139 89
imp 2140 89
imp 2138 2141
imp 2142 89
imp 2143 89
all 2144
imp 2145 89
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
all 2150
imp 2151 89
imp 2152 89
all 2153
imp 2154 89
imp 2137 2155
imp 2156 89
imp 2133 2157
imp 2158 89
imp 1851 1640
imp 1509 1716
imp 2161 89
imp 2162 89
imp 1857 2163
imp 2164 89
imp 2165 89
all 2166
imp 2167 89
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
all 2172
imp 2173 89
imp 2174 89
all 2175
imp 2176 89
imp 1856 2177
imp 2178 89
imp 2160 2179
imp 2180 89
+ 51 5
= 2182 1456
imp 1455 2183
imp 1463 1306
imp 2185 89
imp 2184 2186
imp 2187 89
= 2182 1451
imp 1837 2189
imp 1843 1306
imp 2191 89
imp 2190 2192
imp 2193 89
imp 1847 104
imp 2194 2195
= 2182 1833
imp 1892 2197
imp 1898 1306
imp 2199 89
imp 2198 2200
imp 2201 89
imp 1902 104
imp 2202 2203
all 2204
= 113 1945
imp 2206 89
all 2207
imp 2208 89
= 18 1888
imp 2209 2210
= 1951 112
imp 2212 89
all 2213
imp 2214 89
imp 2215 1306
imp 2216 89
imp 2211 2217
imp 2218 89
= 25 1888
imp 2209 2220
imp 2215 191
imp 2222 89
imp 2221 2223
imp 2224 89
imp 2225 104
imp 2219 2226
all 2227
all 2228
spec 1449 1456 1614
spec 2229 51 2230
spec 2205 1 2231
spec 2196 5 2232
mp 1467 2233 1614
mp 2188 2234 1614
subst 2181 1 5 2235 1614
intro 2236
mp 1563 2237 2104
intro 2238
mp 1467 2239 2112
intro 2240
mp 1566 2241 1614
mp 2159 1614 2242
intro 2243
gen 2244
mp 1568 1614 2245
intro 2246
dne 2247
intro 2248
intro 2249
gen 2250
gen 2251
gen 2252
gen 2253
mp 1613 2128 2254
intro 2255
imp 132 89
= 18 25
+ 1 112
= 2259 13
= 112 5
imp 2260 2261
all 2262
spec 46 5 1614
spec 2263 1 2264
spec 44 17 2265
= 1573 1
= 1 135
mp 1440 1614 1614
intro 2269
intro 2270
mp 1443 1614 2271
intro 2272
dne 2273
imp 1856 89
= 8 446
imp 2276 89
all 2277
imp 2278 89
imp 2275 2279
spec 206 112 1614
spec 2280 17 2281
mp 2257 2282 1614
mp 1311 2274 2283
refl 25
law 2285
subst 2268 25 112 2284 2286
mp 1435 1614 1614
intro 2288
intro 2289
mp 1438 1614 2290
intro 2291
dne 2292
mp 1311 2293 2283
subst 2267 112 25 2287 2294
mp 2258 2266 2295
mp 104 1614 2296
intro 2297
= 17 1
= 1 5
mp 1441 1614 1614
intro 2301
intro 2302
mp 1443 1614 2303
intro 2304
dne 2305
mp 132 2306 1614
refl 1
law 2308
subst 2300 1 0 2307 2309
mp 1436 1614 1614
intro 2311
intro 2312
mp 1438 1614 2313
intro 2314
dne 2315
mp 132 2316 1614
subst 2299 0 1 2310 2317
mp 104 1614 2318
intro 2319
mp 2257 2298 2320
intro 2321
dne 2322
intro 2323
intro 2324
gen 2325
gen 2326
gen 2327
gen 2328
mp 1450 2256 2329
intro 2330
imp 1305 89
= 1046 5
imp 2333 89
all 2334
imp 2335 89
imp 2336 89
imp 2337 2279
spec 240 112 1614
spec 2338 17 2339
mp 2332 2340 1614
= 740 1224
imp 2342 89
all 2343
imp 2344 89
+ 1229 112
= 17 2346
imp 2347 89
all 2348
imp 2349 89
imp 2350 89
imp 2345 2351
imp 2352 89
imp 2353 89
imp 1221 2354
imp 2355 89
imp 2356 89
imp 258 2357
imp 2358 89
imp 2359 89
all 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
all 2366
spec 892 127 1614
= 112 17
= 127 112
imp 1146 89
all 2371
spec 892 17 1614
= 446 127
= 69 193
imp 2375 89
all 2376
= 59 0
imp 2378 89
spec 198 59 1614
= 0 59
= 0 1
imp 2382 89
imp 326 2383
spec 189 0 1614
spec 2384 59 2385
= 313 148
imp 2387 89
all 2388
imp 2389 89
imp 326 2390
imp 571 2391
spec 333 5 1614
spec 2392 1 2393
= 740 1323
imp 2395 89
all 2396
imp 2397 89
+ 1328 112
= 17 2399
imp 2400 89
all 2401
imp 2402 89
imp 2403 89
imp 2398 2404
imp 2405 89
imp 2406 89
imp 1320 2407
imp 2408 89
imp 2409 89
imp 258 2410
imp 2411 89
imp 2412 89
all 2413
imp 2414 89
imp 2415 89
all 2416
imp 2417 89
imp 2418 326
spec 991 590 1614
spec 2419 5 2420
mp 1372 2421 1614
mp 322 2394 2422
= 740 1484
imp 2424 89
all 2425
imp 2426 89
+ 1489 112
= 17 2428
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
imp 2427 2433
imp 2434 89
imp 2435 89
imp 1482 2436
imp 2437 89
imp 2438 89
imp 258 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
imp 2447 326
spec 991 112 1614
spec 2448 1 2449
mp 1146 2450 1614
mp 326 2423 2451
mp 330 2386 2452
= 1 69
refl 59
law 2455
subst 2454 59 0 1614 2456
mp 2381 2453 2457
intro 2458
mp 2379 2380 2459
= 590 446
* 590 193
* 446 193
= 2462 2463
* 597 193
= 2465 2462
= 597 590
imp 2466 2467
* 765 193
= 2469 221
= 765 5
imp 2470 2471
all 2472
spec 229 590 1614
spec 2473 446 2474
spec 2468 1 2475
* 597 1
* 590 1
= 2477 2478
* 597 430
= 2480 1
* 69 590
* 446 69
* 430 597
= 2484 1
= 127 1
* 69 446
* 430 590
= 2488 1
* 17 446
* 5 2490
* 590 430
= 1 2492
= 2492 1
* 5 17
* 446 2495
* 17 112
* 590 2497
= 2498 1
* 446 17
* 5 2500
* 590 112
* 17 2502
= 2503 70
* 1 590
= 2478 2505
spec 66 446 1614
spec 2506 17 2507
refl 2501
law 2509
subst 2504 2500 2490 2508 2510
* 5 446
* 2512 17
* 17 590
* 2514 1
* 17 2478
= 2515 2516
* 148 1
* 112 59
= 2518 2519
all 2520
spec 86 5 1614
spec 2521 446 2522
spec 2517 17 2523
* 446 5
* 2525 17
* 590 17
* 2527 112
* 1 112
= 2528 2529
spec 2506 5 2507
refl 2526
law 2532
subst 2530 2525 2512 2531 2533
= 1 2528
* 2527 1
* 590 70
= 2536 2537
* 597 5
* 2539 1
* 597 59
= 2540 2541
all 2542
spec 86 446 1614
spec 2543 5 2544
spec 2538 17 2545
subst 2535 2526 2496 2546 2533
subst 2499 2526 2513 2534 2547
subst 2499 2513 2501 2524 2548
subst 2499 2501 2491 2511 2549
= 2492 2478
= 335 2529
spec 66 17 1614
spec 2552 5 2553
refl 2483
law 2555
subst 2551 69 2495 2554 2556
subst 2494 2496 2491 2550 2557
subst 2493 2483 2491 2558 2556
* 2495 446
* 2497 1
* 17 335
= 2561 2562
spec 2521 17 2522
spec 2563 446 2564
= 2488 2505
refl 2487
law 2567
subst 2566 69 2495 2554 2568
subst 2489 2560 2491 2565 2569
subst 2489 2491 2483 2559 2570
= 1 2488
= 637 1484
imp 2573 89
all 2574
imp 2575 89
+ 1489 127
= 17 2577
imp 2578 89
all 2579
imp 2580 89
imp 2581 89
imp 2576 2582
imp 2583 89
imp 2584 89
imp 1482 2585
imp 2586 89
imp 2587 89
imp 258 2588
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
+ 848 1
= 2597 1682
imp 2598 89
all 2599
imp 2600 89
+ 1687 590
= 17 2602
imp 2603 89
all 2604
imp 2605 89
imp 2606 89
imp 2601 2607
imp 2608 89
imp 2609 89
imp 1679 2610
imp 2611 89
imp 2612 89
imp 258 2613
imp 2614 89
imp 2615 89
all 2616
imp 2617 89
imp 2618 89
all 2619
imp 2620 89
+ 597 127
= 2622 765
+ 1187 1
= 2624 765
imp 2625 89
all 2626
imp 2627 89
= 446 0
imp 2628 2629
+ 765 1
= 2631 798
imp 2632 89
all 2633
imp 2634 89
+ 1179 112
= 2636 1084
v n17
= 169 2638
imp 2639 89
all 2640
imp 2641 89
imp 2642 297
all 2643
all 2644
s 1038
* 2646 5
s 2647
= 1046 2648
imp 2649 89
all 2650
imp 2651 89
* 1 2648
+ 2653 446
= 17 2654
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
imp 2652 2659
imp 2660 89
imp 2661 89
imp 2645 2662
imp 2663 89
imp 2664 89
imp 258 2665
imp 2666 89
imp 2667 89
all 2668
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
v n16
= 169 2674
imp 2675 89
all 2676
imp 2677 89
imp 2678 297
all 2679
all 2680
s 1076
* 2682 5
s 2683
= 637 2684
imp 2685 89
all 2686
imp 2687 89
* 1 2684
+ 2689 127
= 17 2690
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
imp 2688 2695
imp 2696 89
imp 2697 89
imp 2681 2698
imp 2699 89
imp 2700 89
imp 258 2701
imp 2702 89
imp 2703 89
all 2704
imp 2705 89
imp 2706 89
all 2707
imp 2708 89
* 59 798
= 2710 17
imp 2711 89
imp 1146 2712
imp 2713 89
imp 2714 89
imp 2709 2715
imp 2716 89
imp 2717 89
imp 2673 2718
imp 2719 89
imp 2720 89
imp 2637 2721
imp 2722 89
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
all 2727
imp 2728 89
imp 2729 89
all 2730
imp 2731 89
imp 2732 89
all 2733
imp 2734 89
imp 2635 2735
imp 2736 89
imp 2630 2737
imp 2738 89
+ 1321 1
= 2740 798
imp 2741 89
all 2742
imp 2743 89
= 590 0
imp 2744 2745
+ 798 1
= 2747 1036
imp 2748 89
all 2749
imp 2750 89
+ 1084 112
= 2752 1047
v n18
= 169 2754
imp 2755 89
all 2756
imp 2757 89
imp 2758 297
all 2759
all 2760
s 2674
* 2762 5
s 2763
= 1046 2764
imp 2765 89
all 2766
imp 2767 89
* 1 2764
+ 2769 446
= 17 2770
imp 2771 89
all 2772
imp 2773 89
imp 2774 89
imp 2768 2775
imp 2776 89
imp 2777 89
imp 2761 2778
imp 2779 89
imp 2780 89
imp 258 2781
imp 2782 89
imp 2783 89
all 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
= 637 2648
imp 2790 89
all 2791
imp 2792 89
+ 2653 127
= 17 2794
imp 2795 89
all 2796
imp 2797 89
imp 2798 89
imp 2793 2799
imp 2800 89
imp 2801 89
imp 2645 2802
imp 2803 89
imp 2804 89
imp 258 2805
imp 2806 89
imp 2807 89
all 2808
imp 2809 89
imp 2810 89
all 2811
imp 2812 89
* 59 1036
= 2814 17
imp 2815 89
imp 1146 2816
imp 2817 89
imp 2818 89
imp 2813 2819
imp 2820 89
imp 2821 89
imp 2789 2822
imp 2823 89
imp 2824 89
imp 2753 2825
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
imp 2830 89
all 2831
imp 2832 89
imp 2833 89
all 2834
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
imp 2751 2839
imp 2840 89
imp 2746 2841
imp 2842 89
+ 765 446
= 2844 798
= 1023 1087
imp 2846 89
all 2847
imp 2848 89
+ 1092 597
= 17 2850
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
imp 2849 2855
imp 2856 89
imp 2857 89
imp 1083 2858
imp 2859 89
imp 2860 89
imp 258 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
imp 2866 89
all 2867
imp 2868 89
* 335 590
= 2870 127
imp 2365 2871
imp 2621 2872
imp 2869 2873
imp 2845 2874
imp 2843 2875
+ 1680 1
= 2877 1036
imp 2878 89
all 2879
imp 2880 89
= 597 0
imp 2881 2882
+ 1036 1
= 2884 1179
imp 2885 89
all 2886
imp 2887 89
+ 1047 112
= 2889 1076
v n19
= 169 2891
imp 2892 89
all 2893
imp 2894 89
imp 2895 297
all 2896
all 2897
s 2638
* 2899 5
s 2900
= 1046 2901
imp 2902 89
all 2903
imp 2904 89
* 1 2901
+ 2906 446
= 17 2907
imp 2908 89
all 2909
imp 2910 89
imp 2911 89
imp 2905 2912
imp 2913 89
imp 2914 89
imp 2898 2915
imp 2916 89
imp 2917 89
imp 258 2918
imp 2919 89
imp 2920 89
all 2921
imp 2922 89
imp 2923 89
all 2924
imp 2925 89
= 637 2764
imp 2927 89
all 2928
imp 2929 89
+ 2769 127
= 17 2931
imp 2932 89
all 2933
imp 2934 89
imp 2935 89
imp 2930 2936
imp 2937 89
imp 2938 89
imp 2761 2939
imp 2940 89
imp 2941 89
imp 258 2942
imp 2943 89
imp 2944 89
all 2945
imp 2946 89
imp 2947 89
all 2948
imp 2949 89
* 59 1179
= 2951 17
imp 2952 89
imp 1146 2953
imp 2954 89
imp 2955 89
imp 2950 2956
imp 2957 89
imp 2958 89
imp 2926 2959
imp 2960 89
imp 2961 89
imp 2890 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
imp 2973 89
all 2974
imp 2975 89
imp 2888 2976
imp 2977 89
imp 2883 2978
imp 2979 89
+ 798 590
= 2981 1036
+ 1222 1
= 2983 1050
imp 2984 89
all 2985
imp 2986 89
+ 1055 765
= 17 2988
imp 2989 89
all 2990
imp 2991 89
imp 2992 89
imp 2987 2993
imp 2994 89
imp 2995 89
imp 1045 2996
imp 2997 89
imp 2998 89
imp 258 2999
imp 3000 89
imp 3001 89
all 3002
imp 3003 89
imp 3004 89
all 3005
imp 3006 89
= 740 1189
imp 3008 89
all 3009
imp 3010 89
+ 1194 112
= 17 3012
imp 3013 89
all 3014
imp 3015 89
imp 3016 89
imp 3011 3017
imp 3018 89
imp 3019 89
imp 1186 3020
imp 3021 89
imp 3022 89
imp 258 3023
imp 3024 89
imp 3025 89
all 3026
imp 3027 89
imp 3028 89
all 3029
imp 3030 89
= 1708 446
imp 3031 3032
imp 1112 3033
imp 3007 3034
imp 2982 3035
imp 2980 3036
all 3037
+ 1085 1
= 3039 1179
imp 3040 89
all 3041
imp 3042 89
= 765 0
imp 3043 3044
+ 1179 1
= 3046 1084
imp 3047 89
all 3048
imp 3049 89
+ 1076 112
= 3051 1038
v n20
= 169 3053
imp 3054 89
all 3055
imp 3056 89
imp 3057 297
all 3058
all 3059
s 2754
* 3061 5
s 3062
= 1046 3063
imp 3064 89
all 3065
imp 3066 89
* 1 3063
+ 3068 446
= 17 3069
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
imp 3067 3074
imp 3075 89
imp 3076 89
imp 3060 3077
imp 3078 89
imp 3079 89
imp 258 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
all 3086
imp 3087 89
= 637 2901
imp 3089 89
all 3090
imp 3091 89
+ 2906 127
= 17 3093
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
imp 3092 3098
imp 3099 89
imp 3100 89
imp 2898 3101
imp 3102 89
imp 3103 89
imp 258 3104
imp 3105 89
imp 3106 89
all 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
* 59 1084
= 3113 17
imp 3114 89
imp 1146 3115
imp 3116 89
imp 3117 89
imp 3112 3118
imp 3119 89
imp 3120 89
imp 3088 3121
imp 3122 89
imp 3123 89
imp 3052 3124
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
all 3130
imp 3131 89
imp 3132 89
all 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
imp 3050 3138
imp 3139 89
imp 3045 3140
imp 3141 89
+ 1036 597
= 3143 1179
= 1046 2684
imp 3145 89
all 3146
imp 3147 89
+ 2689 446
= 17 3149
imp 3150 89
all 3151
imp 3152 89
imp 3153 89
imp 3148 3154
imp 3155 89
imp 3156 89
imp 2681 3157
imp 3158 89
imp 3159 89
imp 258 3160
imp 3161 89
imp 3162 89
all 3163
imp 3164 89
imp 3165 89
all 3166
imp 3167 89
imp 2418 1148
imp 1995 3169
imp 3168 3170
imp 3144 3171
imp 3142 3172
all 3173
all 3174
+ 1048 1
= 3176 1084
imp 3177 89
all 3178
imp 3179 89
= 798 0
imp 3180 3181
+ 1084 1
= 3183 1047
imp 3184 89
all 3185
imp 3186 89
+ 1038 112
= 3188 2674
v n21
= 169 3190
imp 3191 89
all 3192
imp 3193 89
imp 3194 297
all 3195
all 3196
s 2891
* 3198 5
s 3199
= 1046 3200
imp 3201 89
all 3202
imp 3203 89
* 1 3200
+ 3205 446
= 17 3206
imp 3207 89
all 3208
imp 3209 89
imp 3210 89
imp 3204 3211
imp 3212 89
imp 3213 89
imp 3197 3214
imp 3215 89
imp 3216 89
imp 258 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
imp 3222 89
all 3223
imp 3224 89
= 637 3063
imp 3226 89
all 3227
imp 3228 89
+ 3068 127
= 17 3230
imp 3231 89
all 3232
imp 3233 89
imp 3234 89
imp 3229 3235
imp 3236 89
imp 3237 89
imp 3060 3238
imp 3239 89
imp 3240 89
imp 258 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
all 3247
imp 3248 89
* 59 1047
= 3250 17
imp 3251 89
imp 1146 3252
imp 3253 89
imp 3254 89
imp 3249 3255
imp 3256 89
imp 3257 89
imp 3225 3258
imp 3259 89
imp 3260 89
imp 3189 3261
imp 3262 89
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
all 3267
imp 3268 89
imp 3269 89
all 3270
imp 3271 89
imp 3272 89
all 3273
imp 3274 89
imp 3187 3275
imp 3276 89
imp 3182 3277
imp 3278 89
imp 1146 2711
imp 2709 3280
imp 2673 3281
imp 2637 3282
imp 3279 3283
all 3284
all 3285
all 3286
+ 2682 1
= 3288 1047
imp 3289 89
all 3290
imp 3291 89
imp 3292 1028
+ 1047 1
= 3294 1076
imp 3295 89
all 3296
imp 3297 89
+ 2674 112
= 3299 2638
v n22
= 169 3301
imp 3302 89
all 3303
imp 3304 89
imp 3305 297
all 3306
all 3307
s 3053
* 3309 5
s 3310
= 1046 3311
imp 3312 89
all 3313
imp 3314 89
* 1 3311
+ 3316 446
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
imp 258 3328
imp 3329 89
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
= 637 3200
imp 3337 89
all 3338
imp 3339 89
+ 3205 127
= 17 3341
imp 3342 89
all 3343
imp 3344 89
imp 3345 89
imp 3340 3346
imp 3347 89
imp 3348 89
imp 3197 3349
imp 3350 89
imp 3351 89
imp 258 3352
imp 3353 89
imp 3354 89
all 3355
imp 3356 89
imp 3357 89
all 3358
imp 3359 89
imp 3360 1152
imp 3361 89
imp 3362 89
imp 3336 3363
imp 3364 89
imp 3365 89
imp 3300 3366
imp 3367 89
imp 3368 89
all 3369
imp 3370 89
imp 3371 89
all 3372
imp 3373 89
imp 3374 89
all 3375
imp 3376 89
imp 3377 89
all 3378
imp 3379 89
imp 3298 3380
imp 3381 89
imp 3293 3382
imp 3383 89
imp 2813 1252
imp 2789 3385
imp 2753 3386
imp 3384 3387
all 3388
all 3389
all 3390
all 3391
+ 2646 1
= 3393 590
imp 3394 89
all 3395
imp 3396 89
imp 3397 1028
= 1030 1038
imp 3399 89
all 3400
imp 3401 89
= 1035 2754
v n23
= 169 3404
imp 3405 89
all 3406
imp 3407 89
imp 3408 297
all 3409
all 3410
s 3190
* 3412 5
s 3413
= 1046 3414
imp 3415 89
all 3416
imp 3417 89
* 1 3414
+ 3419 446
= 17 3420
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
imp 3418 3425
imp 3426 89
imp 3427 89
imp 3411 3428
imp 3429 89
imp 3430 89
imp 258 3431
imp 3432 89
imp 3433 89
all 3434
imp 3435 89
imp 3436 89
all 3437
imp 3438 89
imp 3439 1155
imp 3440 89
imp 3441 89
imp 3403 3442
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
imp 3453 89
all 3454
imp 3455 89
imp 3402 3456
imp 3457 89
imp 3398 3458
imp 3459 89
= 1177 1076
imp 2926 1253
imp 3461 3462
imp 3460 3463
all 3464
all 3465
all 3466
all 3467
all 3468
spec 1262 765 1614
spec 3469 597 3470
spec 3392 446 3471
spec 3287 127 3472
spec 3175 112 3473
spec 3038 17 3474
spec 2876 5 3475
mp 2739 3476 1614
mp 2623 3477 1614
mp 2621 3478 1614
mp 1348 3479 1614
mp 2596 3480 1614
subst 2572 2487 112 3481 2568
subst 2486 2487 2483 2571 3482
imp 2628 2745
imp 2709 2819
imp 3485 89
imp 3486 89
imp 2673 3487
imp 3488 89
imp 3489 89
imp 2637 3490
imp 3491 89
imp 3492 89
all 3493
imp 3494 89
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
imp 2635 3504
imp 3505 89
imp 3484 3506
imp 3507 89
imp 2744 2882
imp 2813 2956
imp 3510 89
imp 3511 89
imp 2789 3512
imp 3513 89
imp 3514 89
imp 2753 3515
imp 3516 89
imp 3517 89
all 3518
imp 3519 89
imp 3520 89
all 3521
imp 3522 89
imp 3523 89
all 3524
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
imp 2751 3529
imp 3530 89
imp 3509 3531
imp 3532 89
* 335 597
= 3534 127
imp 2365 3535
imp 2621 3536
imp 2869 3537
imp 2845 3538
imp 3533 3539
imp 2881 3044
imp 2950 3118
imp 3542 89
imp 3543 89
imp 2926 3544
imp 3545 89
imp 3546 89
imp 2890 3547
imp 3548 89
imp 3549 89
all 3550
imp 3551 89
imp 3552 89
all 3553
imp 3554 89
imp 3555 89
all 3556
imp 3557 89
imp 3558 89
all 3559
imp 3560 89
imp 2888 3561
imp 3562 89
imp 3541 3563
imp 3564 89
= 1147 446
imp 3031 3566
imp 1112 3567
imp 3007 3568
imp 2982 3569
imp 3565 3570
all 3571
imp 3043 3181
imp 3112 3255
imp 3574 89
imp 3575 89
imp 3088 3576
imp 3577 89
imp 3578 89
imp 3052 3579
imp 3580 89
imp 3581 89
all 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
all 3588
imp 3589 89
imp 3590 89
all 3591
imp 3592 89
imp 3050 3593
imp 3594 89
imp 3573 3595
imp 3596 89
imp 2418 2711
imp 1995 3598
imp 3168 3599
imp 3144 3600
imp 3597 3601
all 3602
all 3603
= 1036 0
imp 3180 3605
* 59 1076
= 3607 17
imp 3608 89
imp 1146 3609
imp 3610 89
imp 3611 89
imp 3249 3612
imp 3613 89
imp 3614 89
imp 3225 3615
imp 3616 89
imp 3617 89
imp 3189 3618
imp 3619 89
imp 3620 89
all 3621
imp 3622 89
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
imp 3629 89
all 3630
imp 3631 89
imp 3187 3632
imp 3633 89
imp 3606 3634
imp 3635 89
imp 1146 2815
imp 2709 3637
imp 2673 3638
imp 2637 3639
imp 3636 3640
all 3641
all 3642
all 3643
spec 3392 590 3471
spec 3644 127 3645
spec 3604 112 3646
spec 3572 17 3647
spec 3540 5 3648
mp 3508 3649 1614
mp 2623 3650 1614
mp 2621 3651 1614
mp 1348 3652 1614
mp 2596 3653 1614
subst 2485 112 2483 3483 3654
* 5 2514
= 1 2484
* 2495 590
spec 2563 590 2564
* 1 597
= 2484 3660
refl 2482
law 3662
subst 3661 69 2495 2554 3663
subst 2485 3658 3656 3659 3664
subst 3657 2482 3656 3665 3663
* 590 2495
* 597 2497
= 3668 1
* 5 2527
* 597 112
* 17 3671
= 3672 70
= 2477 3660
spec 66 590 1614
spec 3674 17 3675
refl 3670
law 3677
subst 3673 2527 2514 3676 3678
* 5 590
* 3680 17
* 17 597
* 3682 1
* 17 2477
= 3683 3684
spec 2521 590 2522
spec 3685 17 3686
* 590 5
* 3688 17
* 597 17
* 3690 112
= 3691 2529
spec 3674 5 3675
refl 3689
law 3694
subst 3692 3688 3680 3693 3695
= 1 3691
* 3690 1
* 597 70
= 3698 3699
* 765 5
* 3701 1
* 765 59
= 3702 3703
all 3704
spec 86 590 1614
spec 3705 5 3706
spec 3700 17 3707
subst 3697 3689 3667 3708 3695
subst 3669 3689 3681 3696 3709
subst 3669 3681 3670 3687 3710
subst 3669 3670 3656 3679 3711
= 2480 2477
* 590 69
refl 3714
law 3715
subst 3713 69 2495 2554 3716
subst 2481 3667 3656 3712 3717
subst 2481 3656 2482 3666 3718
subst 2481 2482 2483 3655 3719
subst 2479 69 193 1614 3720
mp 2464 2476 3721
mp 2461 1614 3722
intro 3723
gen 3724
mp 2377 2460 3725
intro 3726
dne 3727
mp 2374 1614 3728
intro 3729
gen 3730
mp 2372 2373 3731
intro 3732
dne 3733
mp 2370 1614 3734
intro 3735
gen 3736
mp 2367 2368 3737
intro 3738
dne 3739
mp 2369 1614 3740
intro 3741
gen 3742
mp 2367 2368 3743
intro 3744
dne 3745
mp 37 1614 3746
intro 3747
gen 3748
mp 1310 2341 3749
intro 3750
dne 3751
mp 104 1614 3752
intro 3753
= 1046 127
imp 3755 89
all 3756
imp 3757 89
imp 3758 191
= 128 446
imp 3760 89
all 3761
imp 3762 89
= 1474 765
= 1046 1682
imp 3765 89
all 3766
imp 3767 89
+ 1687 446
= 17 3769
imp 3770 89
all 3771
imp 3772 89
imp 3773 89
imp 3768 3774
imp 3775 89
imp 3776 89
imp 1679 3777
imp 3778 89
imp 3779 89
imp 258 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
imp 3785 89
all 3786
imp 3787 89
imp 1533 1272
imp 3789 89
imp 3790 89
imp 3788 3791
imp 3792 89
imp 3793 89
imp 3764 3794
imp 3795 89
imp 3796 89
all 3797
imp 3798 89
imp 3799 89
all 3800
imp 3801 89
imp 3802 89
all 3803
imp 3804 89
imp 3805 89
all 3806
imp 3807 89
imp 3763 3808
imp 3809 89
imp 3759 3810
imp 3811 89
imp 3812 191
imp 3758 3813
= 2597 17
imp 3815 89
all 3816
imp 3817 89
imp 3818 191
= 25 590
imp 3820 89
all 3821
imp 3822 89
= 1177 798
= 1046 1087
imp 3825 89
all 3826
imp 3827 89
+ 1092 446
= 17 3829
imp 3830 89
all 3831
imp 3832 89
imp 3833 89
imp 3828 3834
imp 3835 89
imp 3836 89
imp 1083 3837
imp 3838 89
imp 3839 89
imp 258 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
imp 3845 89
all 3846
imp 3847 89
imp 3848 1275
imp 3849 89
imp 3850 89
imp 3824 3851
imp 3852 89
imp 3853 89
all 3854
imp 3855 89
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
imp 3823 3865
imp 3866 89
imp 3819 3867
imp 3868 89
imp 3869 191
imp 3818 3870
all 3871
spec 1300 112 1614
spec 3872 17 3873
spec 3814 1 3874
mp 1305 3875 1614
mp 1427 3876 1614
subst 2300 1 0 3877 2309
spec 3814 5 3874
mp 1305 3879 1614
mp 1402 3880 1614
subst 2299 0 1 3878 3881
mp 104 1614 3882
intro 3883
mp 2332 3754 3884
intro 3885
dne 3886
intro 3887
intro 3888
gen 3889
gen 3890
gen 3891
gen 3892
mp 1433 2331 3893
intro 3894
mp 1268 1614 1614
intro 3896
intro 3897
mp 1295 1614 3898
intro 3899
dne 3900
mp 1267 3901 1614
intro 3902
intro 3903
gen 3904
gen 3905
gen 3906
mp 1301 3895 3907
intro 3908
mp 1173 1614 1614
intro 3910
intro 3911
mp 1175 1614 3912
intro 3913
dne 3914
spec 1032 112 1614
mp 1178 3916 1614
intro 3917
mp 1034 3915 3918
= 2487 112
= 2488 127
* 127 112
* 3922 597
= 3923 446
* 446 127
* 3925 765
= 3926 590
* 590 446
* 3928 798
= 3929 1
= 1 597
= 2624 1050
imp 3932 89
all 3933
imp 3934 89
+ 1055 798
= 17 3936
imp 3937 89
all 3938
imp 3939 89
imp 3940 89
imp 3935 3941
imp 3942 89
imp 3943 89
imp 1045 3944
imp 3945 89
imp 3946 89
imp 258 3947
imp 3948 89
imp 3949 89
all 3950
imp 3951 89
imp 3952 89
all 3953
imp 3954 89
= 2740 2684
imp 3956 89
all 3957
imp 3958 89
+ 2689 1036
= 17 3960
imp 3961 89
all 3962
imp 3963 89
imp 3964 89
imp 3959 3965
imp 3966 89
imp 3967 89
imp 2681 3968
imp 3969 89
imp 3970 89
imp 258 3971
imp 3972 89
imp 3973 89
all 3974
imp 3975 89
imp 3976 89
all 3977
imp 3978 89
= 740 2684
imp 3980 89
all 3981
imp 3982 89
+ 2689 112
= 17 3984
imp 3985 89
all 3986
imp 3987 89
imp 3988 89
imp 3983 3989
imp 3990 89
imp 3991 89
imp 2681 3992
imp 3993 89
imp 3994 89
imp 258 3995
imp 3996 89
imp 3997 89
all 3998
imp 3999 89
imp 4000 89
all 4001
imp 4002 89
= 597 1
imp 4003 4004
imp 3979 4005
= 740 2648
imp 4007 89
all 4008
imp 4009 89
+ 2653 112
= 17 4011
imp 4012 89
all 4013
imp 4014 89
imp 4015 89
imp 4010 4016
imp 4017 89
imp 4018 89
imp 2645 4019
imp 4020 89
imp 4021 89
imp 258 4022
imp 4023 89
imp 4024 89
all 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
imp 4030 104
imp 2813 4031
all 4032
spec 1020 1036 1614
spec 4033 590 4034
spec 4006 17 4035
mp 3955 4036 1614
mp 1075 4037 1614
refl 590
law 4039
subst 3931 590 17 4038 4040
* 1 446
* 4042 798
= 4043 112
= 1 590
= 2983 1087
imp 4046 89
all 4047
imp 4048 89
+ 1092 765
= 17 4050
imp 4051 89
all 4052
imp 4053 89
imp 4054 89
imp 4049 4055
imp 4056 89
imp 4057 89
imp 1083 4058
imp 4059 89
imp 4060 89
imp 258 4061
imp 4062 89
imp 4063 89
all 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
= 740 1050
imp 4070 89
all 4071
imp 4072 89
+ 1055 112
= 17 4074
imp 4075 89
all 4076
imp 4077 89
imp 4078 89
imp 4073 4079
imp 4080 89
imp 4081 89
imp 1045 4082
imp 4083 89
imp 4084 89
imp 258 4085
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
imp 4090 89
all 4091
imp 4092 89
= 590 1
imp 4093 4094
imp 3955 4095
imp 4003 104
imp 2709 4097
all 4098
spec 1020 798 1614
spec 4099 446 4100
spec 4096 5 4101
mp 4069 4102 1614
mp 1112 4103 1614
refl 446
law 4105
subst 4045 446 5 4104 4106
* 70 798
= 4108 112
= 1 446
= 1023 1323
imp 4111 89
all 4112
imp 4113 89
+ 1328 597
= 17 4115
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
imp 4114 4120
imp 4121 89
imp 4122 89
imp 1320 4123
imp 4124 89
imp 4125 89
imp 258 4126
imp 4127 89
imp 4128 89
all 4129
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
= 2983 1682
imp 4135 89
all 4136
imp 4137 89
+ 1687 765
= 17 4139
imp 4140 89
all 4141
imp 4142 89
imp 4143 89
imp 4138 4144
imp 4145 89
imp 4146 89
imp 1679 4147
imp 4148 89
imp 4149 89
imp 258 4150
imp 4151 89
imp 4152 89
all 4153
imp 4154 89
imp 4155 89
all 4156
imp 4157 89
= 740 1682
imp 4159 89
all 4160
imp 4161 89
+ 1687 112
= 17 4163
imp 4164 89
all 4165
imp 4166 89
imp 4167 89
imp 4162 4168
imp 4169 89
imp 4170 89
imp 1679 4171
imp 4172 89
imp 4173 89
imp 258 4174
imp 4175 89
imp 4176 89
all 4177
imp 4178 89
imp 4179 89
all 4180
imp 4181 89
= 446 1
imp 4182 4183
imp 4158 4184
= 740 1087
imp 4186 89
all 4187
imp 4188 89
+ 1092 112
= 17 4190
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
imp 4189 4195
imp 4196 89
imp 4197 89
imp 1083 4198
imp 4199 89
imp 4200 89
imp 258 4201
imp 4202 89
imp 4203 89
all 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
imp 4209 104
imp 1112 4210
all 4211
spec 1020 597 1614
spec 4212 127 4213
spec 4185 1 4214
mp 4134 4215 1614
imp 589 297
all 4217
all 4218
* 380 5
s 4220
= 637 4221
imp 4222 89
all 4223
imp 4224 89
* 1 4221
+ 4226 127
= 17 4227
imp 4228 89
all 4229
imp 4230 89
imp 4231 89
imp 4225 4232
imp 4233 89
imp 4234 89
imp 4219 4235
imp 4236 89
imp 4237 89
imp 258 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
+ 798 597
= 1035 4247
+ 1 127
+ 1 765
= 4249 4250
= 127 765
imp 4251 4252
+ 1 446
= 4254 13
= 446 5
imp 4255 4256
all 4257
spec 46 112 1614
spec 4258 597 4259
spec 4253 798 4260
+ 1036 127
= 4262 1
+ 1036 765
= 1 4264
refl 4247
law 4266
subst 4265 4247 1036 1614 4267
subst 4263 1036 4247 4268 1614
mp 4248 4261 4269
subst 4246 112 597 4270 1614
mp 2418 4216 4271
refl 127
law 4273
subst 4110 127 1 4272 4274
subst 4109 1 127 4275 1614
subst 4044 5 446 4107 4276
subst 3930 17 590 4041 4277
intro 4278
mp 1148 1614 1614
intro 4280
intro 4281
mp 1150 1614 4282
intro 4283
dne 4284
mp 1148 4279 4285
intro 4286
mp 1146 1614 1614
intro 4288
intro 4289
mp 1150 1614 4290
intro 4291
dne 4292
mp 1146 4287 4293
intro 4294
mp 1151 1614 1614
intro 4296
intro 4297
mp 1153 1614 4298
intro 4299
dne 4300
mp 1151 4295 4301
intro 4302
mp 1112 1614 1614
intro 4304
intro 4305
mp 1153 1614 4306
intro 4307
dne 4308
mp 1112 4303 4309
intro 4310
mp 1154 1614 1614
intro 4312
intro 4313
mp 1156 1614 4314
intro 4315
dne 4316
mp 1154 4311 4317
intro 4318
mp 1075 1614 1614
intro 4320
intro 4321
mp 1156 1614 4322
intro 4323
dne 4324
mp 1075 4319 4325
intro 4326
mp 1157 1614 1614
intro 4328
intro 4329
mp 1159 1614 4330
intro 4331
dne 4332
mp 1157 4327 4333
intro 4334
mp 1037 1614 1614
intro 4336
intro 4337
mp 1159 1614 4338
intro 4339
dne 4340
mp 1037 4335 4341
intro 4342
mp 1160 4343 1614
mp 3927 1614 4344
intro 4345
gen 4346
mp 1162 1614 4347
intro 4348
dne 4349
mp 3924 1614 4350
intro 4351
gen 4352
mp 1165 1614 4353
intro 4354
dne 4355
mp 3921 1614 4356
intro 4357
gen 4358
mp 1168 1614 4359
intro 4360
dne 4361
mp 3920 1614 4362
intro 4363
gen 4364
mp 1171 3919 4365
intro 4366
dne 4367
intro 4368
intro 4369
intro 4370
intro 4371
intro 4372
gen 4373
gen 4374
gen 4375
gen 4376
gen 4377
gen 4378
gen 4379
mp 1263 3909 4380
intro 4381
= 169 1022
imp 4383 89
all 4384
imp 4385 89
imp 4386 297
all 4387
all 4388
s 638
* 4390 5
s 4391
= 637 4392
imp 4393 89
all 4394
imp 4395 89
* 1 4392
+ 4397 127
= 17 4398
imp 4399 89
all 4400
imp 4401 89
imp 4402 89
imp 4396 4403
imp 4404 89
imp 4405 89
imp 4389 4406
imp 4407 89
imp 4408 89
imp 258 4409
imp 4410 89
imp 4411 89
all 4412
imp 4413 89
imp 4414 89
all 4415
imp 4416 89
= 740 4392
imp 4418 89
all 4419
imp 4420 89
+ 4397 112
= 17 4422
imp 4423 89
all 4424
imp 4425 89
imp 4426 89
imp 4421 4427
imp 4428 89
imp 4429 89
imp 4389 4430
imp 4431 89
imp 4432 89
imp 258 4433
imp 4434 89
imp 4435 89
all 4436
imp 4437 89
imp 4438 89
all 4439
imp 4440 89
imp 4441 104
imp 4417 4442
all 4443
all 4444
imp 1020 4445
all 4446
= 637 245
imp 4448 89
all 4449
imp 4450 89
+ 250 127
= 17 4452
imp 4453 89
all 4454
imp 4455 89
imp 4456 89
imp 4451 4457
imp 4458 89
imp 4459 89
imp 300 4460
imp 4461 89
imp 4462 89
imp 258 4463
imp 4464 89
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
all 4469
imp 4470 89
imp 917 104
imp 4471 4472
all 4473
all 4474
ind 1020
spec 919 1 1614
mp 917 4477 1614
subst 2300 1 51 4478 2309
spec 919 5 1614
mp 4471 4480 1614
subst 2299 51 1 4479 4481
intro 4482
intro 4483
gen 4484
gen 4485
mp 4475 4476 4486
= 17 385
imp 4488 89
imp 1146 4489
imp 4490 89
imp 4491 89
all 4492
= 169 1222
imp 4494 89
all 4495
imp 4496 89
imp 4497 297
all 4498
all 4499
s 848
* 4501 5
s 4502
= 740 4503
imp 4504 89
all 4505
imp 4506 89
* 1 4503
+ 4508 112
= 17 4509
imp 4510 89
all 4511
imp 4512 89
imp 4513 89
imp 4507 4514
imp 4515 89
imp 4516 89
imp 4500 4517
imp 4518 89
imp 4519 89
imp 258 4520
imp 4521 89
imp 4522 89
all 4523
imp 4524 89
imp 4525 89
all 4526
imp 4527 89
= 5 646
imp 4529 89
imp 2447 4530
imp 4531 89
imp 4532 89
all 4533
imp 4534 89
imp 4528 4535
spec 988 17 1614
spec 4536 5 4537
mp 4417 4538 1614
= 17 646
imp 4540 89
imp 2447 4541
imp 4542 89
imp 4543 89
all 4544
= 637 4503
imp 4546 89
all 4547
imp 4548 89
+ 4508 127
= 17 4550
imp 4551 89
all 4552
imp 4553 89
imp 4554 89
imp 4549 4555
imp 4556 89
imp 4557 89
imp 4500 4558
imp 4559 89
imp 4560 89
imp 258 4561
imp 4562 89
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
all 4567
imp 4568 89
= 169 1187
imp 4570 89
all 4571
imp 4572 89
imp 4573 297
all 4574
all 4575
s 1022
* 4577 5
s 4578
= 740 4579
imp 4580 89
all 4581
imp 4582 89
* 1 4579
+ 4584 112
= 17 4585
imp 4586 89
all 4587
imp 4588 89
imp 4589 89
imp 4583 4590
imp 4591 89
imp 4592 89
imp 4576 4593
imp 4594 89
imp 4595 89
imp 258 4596
imp 4597 89
imp 4598 89
all 4599
imp 4600 89
imp 4601 89
all 4602
imp 4603 89
* 638 1
= 5 4605
imp 4606 89
imp 2365 4607
imp 4608 89
imp 4609 89
all 4610
imp 4611 89
imp 4604 4612
spec 988 112 1614
spec 4613 5 4614
mp 4569 4615 1614
* 638 17
= 4617 1
= 1 112
mp 4540 1614 1614
intro 4620
intro 4621
mp 4542 1614 4622
intro 4623
dne 4624
refl 17
law 4626
subst 4619 17 646 4625 4627
= 4617 4605
imp 2365 2299
imp 1672 4630
imp 3031 104
imp 1372 4632
all 4633
spec 4634 5 1614
spec 4631 1 4635
= 112 643
imp 4637 89
imp 2596 4638
mp 2596 1614 1614
intro 4640
intro 4641
mp 4639 1614 4642
intro 4643
dne 4644
mp 2596 4636 4645
mp 2447 1614 1614
intro 4647
intro 4648
mp 4542 1614 4649
intro 4650
dne 4651
mp 2447 4646 4652
refl 643
law 4654
subst 4629 5 1 4653 4655
subst 4618 646 17 4628 4656
mp 4637 1614 1614
intro 4658
intro 4659
mp 4639 1614 4660
intro 4661
dne 4662
subst 2486 643 17 4657 4663
mp 2369 1614 4664
intro 4665
gen 4666
mp 4545 4616 4667
intro 4668
dne 4669
mp 37 1614 4670
intro 4671
gen 4672
mp 4493 4539 4673
intro 4674
dne 4675
intro 4676
intro 4677
gen 4678
gen 4679
intro 4680
gen 4681
mp 4447 4487 4682
mp 1021 4382 4683
intro 4684
imp 944 326
all 4686
imp 991 4687
all 4688
imp 917 326
all 4690
ind 991
spec 317 0 1614
subst 326 51 1 4479 4693
intro 4694
gen 4695
mp 4691 4692 4696
= 5 385
imp 4698 89
imp 1146 4699
imp 4700 89
imp 4701 89
all 4702
imp 4703 89
imp 4441 4704
spec 988 5 1614
spec 4705 1 4706
mp 944 4707 1614
= 1 17
refl 5
law 4710
subst 4709 5 979 1614 4711
= 313 380
imp 4713 89
all 4714
imp 4715 89
= 313 636
imp 4717 89
all 4718
imp 4719 89
= 313 643
imp 4721 89
all 4722
imp 4723 89
imp 326 4724
imp 4720 4725
spec 333 168 1614
spec 4726 1 4727
spec 317 17 1614
mp 4716 4728 4729
imp 1146 326
spec 4731 1 1614
mp 978 4732 1614
mp 326 4730 4733
subst 326 979 5 4712 4734
intro 4735
mp 980 1614 1614
intro 4737
intro 4738
mp 982 1614 4739
intro 4740
dne 4741
mp 980 4736 4742
intro 4743
mp 978 1614 1614
intro 4745
intro 4746
mp 982 1614 4747
intro 4748
dne 4749
mp 978 4744 4750
intro 4751
mp 983 4752 1614
mp 322 1614 4753
intro 4754
gen 4755
mp 985 4708 4756
intro 4757
dne 4758
intro 4759
gen 4760
intro 4761
gen 4762
mp 4689 4697 4763
mp 992 4685 4764
intro 4765
imp 4493 89
= 112 646
imp 4768 89
imp 2447 4769
imp 4770 89
imp 4771 89
all 4772
imp 4773 89
s 4617
= 7 4775
imp 4776 89
all 4777
imp 4778 89
* 1 4775
+ 4780 5
= 112 4781
imp 4782 89
all 4783
imp 4784 89
imp 4785 89
imp 4779 4786
imp 4787 89
imp 4788 89
all 4789
= 446 270
imp 4791 89
all 4792
imp 4793 89
imp 4794 89
imp 268 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
all 4800
spec 417 5 1614
spec 4801 1 4802
spec 415 112 4803
= 127 4605
imp 4805 89
imp 2365 4806
imp 4807 89
imp 4808 89
all 4809
imp 4810 89
spec 4809 1 1614
= 127 251
imp 4813 89
all 4814
imp 4815 89
imp 4816 89
imp 249 4817
imp 4818 89
= 590 270
imp 4820 89
all 4821
imp 4822 89
imp 4823 89
imp 268 4824
imp 4825 89
= 590 289
imp 4827 89
all 4828
imp 4829 89
imp 4830 89
imp 287 4831
imp 4832 89
imp 4826 4833
imp 1116 4834
all 4835
all 4836
= 169 1121
imp 4838 89
all 4839
imp 4840 89
+ 1126 17
= 127 4842
imp 4843 89
all 4844
imp 4845 89
imp 4846 89
imp 4841 4847
imp 4848 89
imp 4849 89
imp 4837 4850
imp 4851 89
imp 4852 89
imp 4819 4853
imp 4854 89
imp 4855 89
all 4856
imp 4857 89
spec 2445 17 1614
* 51 17
s 4860
= 243 4861
imp 4862 89
all 4863
imp 4864 89
* 1 4861
+ 4866 51
= 112 4867
imp 4868 89
all 4869
imp 4870 89
imp 4871 89
imp 4865 4872
imp 4873 89
* 281 127
s 4875
= 280 4876
imp 4877 89
all 4878
imp 4879 89
* 1 4876
+ 4881 278
= 446 4882
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
imp 4880 4887
imp 4888 89
imp 822 4889
imp 948 4890
all 4891
all 4892
imp 4893 4789
imp 4894 89
imp 4895 89
imp 4874 4896
imp 4897 89
spec 4856 5 1614
mp 4874 1614 1614
= 740 1222
imp 4901 89
all 4902
imp 4903 89
= 7 462
imp 4905 89
all 4906
imp 4907 89
* 1 462
+ 4909 5
= 590 4910
imp 4911 89
all 4912
imp 4913 89
imp 4914 89
imp 4908 4915
imp 4916 89
+ 4221 1
s 380
* 4919 446
s 4920
= 4918 4921
imp 4922 89
all 4923
imp 4924 89
* 1 4921
+ 4926 4220
= 590 4927
imp 4928 89
all 4929
imp 4930 89
imp 4931 89
imp 4925 4932
imp 4933 89
imp 4917 4934
imp 4904 4935
* 281 590
s 4937
= 280 4938
imp 4939 89
all 4940
imp 4941 89
* 1 4938
+ 4943 278
= 597 4944
imp 4945 89
all 4946
imp 4947 89
imp 4948 89
imp 4942 4949
imp 4950 89
imp 606 4951
imp 4573 4952
all 4953
spec 4954 5 1614
spec 4936 1 4955
= 1965 1022
imp 4957 89
all 4958
imp 4959 89
= 740 765
imp 4961 89
all 4962
imp 4963 89
= 2631 5
imp 4965 89
all 4966
imp 4967 89
= 740 5
imp 4969 89
all 4970
imp 4971 89
imp 4968 4972
imp 4964 4973
= 637 17
imp 4975 89
all 4976
imp 4977 89
= 637 5
imp 4979 89
all 4980
imp 4981 89
imp 108 4982
imp 4978 4983
all 4984
spec 125 6 1614
spec 4985 590 4986
spec 4974 848 4987
mp 948 4988 1614
spec 102 590 1614
mp 4960 4989 4990
mp 4386 4956 4991
mp 822 4992 1614
intro 4993
intro 4994
gen 4995
gen 4996
mp 4893 1614 4997
mp 4788 4998 1614
intro 4999
mp 4895 4900 5000
intro 5001
mp 4898 4899 5002
intro 5003
mp 4858 4859 5004
intro 5005
mp 2447 1614 5006
+ 953 1
* 4390 17
s 5009
= 5008 5010
imp 5011 89
all 5012
imp 5013 89
* 1 5010
+ 5015 952
= 112 5016
imp 5017 89
all 5018
imp 5019 89
imp 5020 89
imp 5014 5021
imp 5022 89
= 637 5010
imp 5024 89
all 5025
imp 5026 89
+ 5015 127
= 112 5028
imp 5029 89
all 5030
imp 5031 89
imp 5032 89
imp 5027 5033
imp 5034 89
* 4501 112
s 5036
= 1046 5037
imp 5038 89
all 5039
imp 5040 89
* 1 5037
+ 5042 446
= 127 5043
imp 5044 89
all 5045
imp 5046 89
imp 5047 89
imp 5041 5048
imp 5049 89
= 7 5037
imp 5051 89
all 5052
imp 5053 89
+ 5042 5
= 127 5055
imp 5056 89
all 5057
imp 5058 89
imp 5059 89
imp 5054 5060
imp 5061 89
imp 5062 2486
imp 5050 5063
* 4577 127
s 5065
= 169 5066
imp 5067 89
all 5068
imp 5069 89
* 1 5066
+ 5071 17
= 446 5072
imp 5073 89
all 5074
imp 5075 89
imp 5076 89
imp 5070 5077
imp 5078 89
= 7 5066
imp 5080 89
all 5081
imp 5082 89
+ 5071 5
= 446 5084
imp 5085 89
all 5086
imp 5087 89
imp 5088 89
imp 5083 5089
imp 5090 89
imp 5091 104
imp 5079 5092
all 5093
= 169 462
imp 5095 89
all 5096
imp 5097 89
+ 4909 17
= 590 5099
imp 5100 89
all 5101
imp 5102 89
imp 5103 89
imp 5098 5104
imp 5105 89
imp 4917 104
imp 5106 5107
all 5108
all 5109
= 597 540
imp 5111 89
all 5112
imp 5113 89
imp 5114 89
imp 538 5115
imp 5116 89
= 597 692
imp 5118 89
all 5119
imp 5120 89
imp 5121 89
imp 691 5122
imp 5123 89
imp 5124 104
imp 5117 5125
all 5126
all 5127
all 5128
spec 705 17 1614
spec 5129 5 5130
spec 5110 636 5131
spec 5094 112 5132
spec 5064 646 5133
mp 5035 5134 1614
= 1046 638
imp 5136 89
all 5137
imp 5138 89
= 2597 848
imp 5140 89
all 5141
imp 5142 89
* 848 112
s 5144
= 7 5145
imp 5146 89
all 5147
imp 5148 89
* 1 5145
+ 5150 5
= 127 5151
imp 5152 89
all 5153
imp 5154 89
imp 5155 89
imp 5149 5156
imp 5157 89
+ 1121 1
= 5159 5037
imp 5160 89
all 5161
imp 5162 89
+ 5042 1120
= 127 5164
imp 5165 89
all 5166
imp 5167 89
imp 5168 89
imp 5163 5169
imp 5170 89
imp 5158 5171
imp 5143 5172
imp 4386 4890
all 5174
spec 5175 127 1614
spec 5173 1 5176
spec 92 636 1614
mp 5139 5177 5178
mp 4788 5179 1614
mp 5023 5135 5180
mp 4768 5007 5181
intro 5182
mp 4771 4812 5183
intro 5184
mp 4811 1614 5185
intro 5186
gen 5187
mp 4790 4804 5188
intro 5189
dne 5190
intro 5191
mp 932 1614 1614
intro 5193
intro 5194
mp 934 1614 5195
intro 5196
dne 5197
mp 932 5192 5198
intro 5199
mp 855 1614 1614
intro 5201
intro 5202
mp 934 1614 5203
intro 5204
dne 5205
mp 855 5200 5206
intro 5207
mp 935 1614 1614
intro 5209
intro 5210
mp 937 1614 5211
intro 5212
dne 5213
mp 935 5208 5214
intro 5215
mp 258 1614 1614
intro 5217
intro 5218
mp 937 1614 5219
intro 5220
dne 5221
mp 258 5216 5222
intro 5223
mp 938 5224 1614
mp 4774 1614 5225
intro 5226
gen 5227
mp 940 1614 5228
intro 5229
dne 5230
mp 4767 1614 5231
intro 5232
gen 5233
mp 943 1614 5234
intro 5235
dne 5236
intro 5237
gen 5238
gen 5239
mp 989 4766 5240
intro 5241
= 5 51
= 17 51
= 637 4861
imp 5245 89
all 5246
imp 5247 89
+ 4866 127
= 112 5249
imp 5250 89
all 5251
imp 5252 89
imp 5253 89
imp 5248 5254
imp 5255 89
= 7 4861
imp 5257 89
all 5258
imp 5259 89
+ 4866 5
= 112 5261
imp 5262 89
all 5263
imp 5264 89
imp 5265 89
imp 5260 5266
imp 5267 89
imp 5268 1763
imp 5256 5269
* 51 112
s 5271
= 169 5272
imp 5273 89
all 5274
imp 5275 89
* 1 5272
+ 5277 17
= 127 5278
imp 5279 89
all 5280
imp 5281 89
imp 5282 89
imp 5276 5283
imp 5284 89
= 7 5272
imp 5286 89
all 5287
imp 5288 89
+ 5277 5
= 127 5290
imp 5291 89
all 5292
imp 5293 89
imp 5294 89
imp 5289 5295
imp 5296 89
imp 5297 104
imp 5285 5298
all 5299
= 590 540
imp 5301 89
all 5302
imp 5303 89
imp 5304 89
imp 538 5305
imp 5306 89
= 590 692
imp 5308 89
all 5309
imp 5310 89
imp 5311 89
imp 691 5312
imp 5313 89
imp 5314 104
imp 5307 5315
all 5316
all 5317
all 5318
spec 705 5 1614
spec 5319 1 5320
spec 703 0 5321
spec 5300 17 5322
spec 5270 51 5323
mp 905 5324 1614
mp 258 5325 1614
intro 5326
mp 905 1614 1614
intro 5328
intro 5329
mp 907 1614 5330
intro 5331
dne 5332
mp 905 5327 5333
intro 5334
mp 300 1614 1614
intro 5336
intro 5337
mp 907 1614 5338
intro 5339
dne 5340
mp 300 5335 5341
intro 5342
mp 908 1614 1614
intro 5344
intro 5345
mp 910 1614 5346
intro 5347
dne 5348
mp 908 5343 5349
intro 5350
mp 910 1614 5219
intro 5352
dne 5353
mp 258 5351 5354
intro 5355
mp 911 5356 1614
mp 5244 1614 5357
intro 5358
gen 5359
mp 913 1614 5360
intro 5361
dne 5362
mp 5243 1614 5363
intro 5364
gen 5365
mp 916 1614 5366
intro 5367
dne 5368
intro 5369
gen 5370
mp 920 5242 5371
intro 5372
imp 944 89
all 5374
imp 5375 89
imp 892 5376
all 5377
imp 917 89
all 5379
imp 5380 89
ind 892
spec 5379 51 1614
mp 312 5383 1614
intro 5384
mp 5381 5382 5385
imp 4441 89
all 5387
imp 5388 89
spec 5387 58 1614
* 638 112
s 5391
+ 5392 1
= 5393 4392
imp 5394 89
all 5395
imp 5396 89
+ 4397 5391
= 17 5398
imp 5399 89
all 5400
imp 5401 89
imp 5402 89
imp 5397 5403
imp 5404 89
imp 5405 89
imp 4389 5406
imp 5407 89
imp 5408 89
imp 258 5409
imp 5410 89
imp 5411 89
all 5412
imp 5413 89
imp 5414 89
all 5415
imp 5416 89
imp 978 5417
spec 888 5 1614
spec 5418 1 5419
mp 847 5420 1614
mp 886 5390 5421
intro 5422
mp 5389 1614 5423
intro 5424
gen 5425
mp 891 1614 5426
intro 5427
dne 5428
intro 5429
gen 5430
mp 5378 5386 5431
mp 893 5373 5432
intro 5433
* 638 127
s 5435
+ 5436 1
= 5437 4392
imp 5438 89
all 5439
imp 5440 89
+ 4397 5435
= 17 5442
imp 5443 89
all 5444
imp 5445 89
imp 5446 89
imp 5441 5447
imp 5448 89
imp 5449 89
imp 4389 5450
imp 5451 89
imp 5452 89
imp 258 5453
imp 5454 89
imp 5455 89
all 5456
imp 5457 89
imp 5458 89
all 5459
imp 5460 89
* 848 446
s 5462
+ 5463 1
= 5464 4503
imp 5465 89
all 5466
imp 5467 89
+ 4508 5462
= 17 5469
imp 5470 89
all 5471
imp 5472 89
imp 5473 89
imp 5468 5474
imp 5475 89
imp 5476 89
imp 4500 5477
imp 5478 89
imp 5479 89
imp 258 5480
imp 5481 89
imp 5482 89
all 5483
imp 5484 89
imp 5485 89
all 5486
imp 5487 89
= 7 459
imp 5489 89
all 5490
imp 5491 89
* 1 459
+ 5493 5
= 590 5494
imp 5495 89
all 5496
imp 5497 89
imp 5498 89
imp 5492 5499
imp 5500 89
imp 5501 277
imp 4497 5502
all 5503
all 5504
imp 5505 89
imp 5476 5506
imp 5507 89
imp 5508 89
all 5509
imp 5510 89
imp 5511 89
all 5512
imp 606 277
imp 4573 5514
all 5515
all 5516
imp 5517 89
imp 4592 5518
imp 5519 89
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
all 5524
imp 5525 89
* 380 17
= 798 767
imp 5528 89
all 5529
imp 5530 89
imp 5531 89
imp 764 5532
imp 5533 89
imp 5534 277
imp 758 5535
all 5536
all 5537
imp 5538 89
imp 754 5539
imp 5540 89
imp 5541 89
all 5542
imp 5543 89
imp 5544 89
all 5545
imp 5546 89
all 5547
all 5548
spec 790 5 1614
spec 5549 1 5550
spec 788 380 5551
spec 5526 5527 5552
* 1022 590
s 5554
+ 5555 1
= 5556 4579
imp 5557 89
all 5558
imp 5559 89
+ 4584 5554
= 17 5561
imp 5562 89
all 5563
imp 5564 89
imp 5565 89
imp 5560 5566
imp 5567 89
imp 5568 89
imp 4576 5569
imp 5570 89
imp 5571 89
imp 258 5572
imp 5573 89
imp 5574 89
all 5575
imp 5576 89
imp 5577 89
all 5578
imp 5579 89
= 169 1321
imp 5581 89
all 5582
imp 5583 89
imp 5584 297
all 5585
all 5586
* 1222 597
s 5588
+ 5589 1
s 1222
* 5591 5
s 5592
= 5590 5593
imp 5594 89
all 5595
imp 5596 89
* 1 5593
+ 5598 5588
= 17 5599
imp 5600 89
all 5601
imp 5602 89
imp 5603 89
imp 5597 5604
imp 5605 89
imp 5606 89
imp 5587 5607
imp 5608 89
imp 5609 89
imp 258 5610
imp 5611 89
imp 5612 89
all 5613
imp 5614 89
imp 5615 89
all 5616
imp 5617 89
= 112 251
imp 5619 89
all 5620
imp 5621 89
imp 5622 89
imp 249 5623
imp 5624 89
= 446 289
imp 5626 89
all 5627
imp 5628 89
imp 5629 89
imp 287 5630
imp 5631 89
imp 4797 5632
imp 4573 5633
all 5634
all 5635
= 112 5561
imp 5637 89
all 5638
imp 5639 89
imp 5640 89
imp 5560 5641
imp 5642 89
imp 5643 89
imp 5636 5644
imp 5645 89
imp 5646 89
imp 5625 5647
imp 5648 89
imp 5649 89
all 5650
imp 5651 89
spec 5616 5 1614
spec 5650 1 1614
= 243 5272
imp 5655 89
all 5656
imp 5657 89
+ 5277 51
= 127 5659
imp 5660 89
all 5661
imp 5662 89
imp 5663 89
imp 5658 5664
imp 5665 89
= 313 848
imp 5667 89
all 5668
imp 5669 89
= 313 1022
imp 5671 89
all 5672
imp 5673 89
* 51 127
s 5675
= 7 5676
imp 5677 89
all 5678
imp 5679 89
* 1 5676
+ 5681 5
= 446 5682
imp 5683 89
all 5684
imp 5685 89
imp 5686 89
imp 5680 5687
imp 5688 89
imp 5689 5268
imp 5674 5690
spec 5504 0 1614
spec 5691 51 5692
spec 317 446 1614
mp 5670 5693 5694
mp 5666 5695 1614
mp 258 1614 5696
= 5 597
imp 5698 89
* 281 446
s 5700
= 280 5701
imp 5702 89
all 5703
imp 5704 89
* 1 5701
+ 5706 278
= 590 5707
imp 5708 89
all 5709
imp 5710 89
imp 5711 89
imp 5705 5712
imp 5713 89
+ 281 1
= 5715 1222
imp 5716 89
all 5717
imp 5718 89
+ 4919 1
= 5720 1187
imp 5721 89
all 5722
imp 5723 89
* 4919 590
s 5725
= 7 5726
imp 5727 89
all 5728
imp 5729 89
* 1 5726
+ 5731 5
= 597 5732
imp 5733 89
all 5734
imp 5735 89
imp 5736 89
imp 5730 5737
imp 5738 89
* 4919 127
s 5740
= 7 5741
imp 5742 89
all 5743
imp 5744 89
* 1 5741
+ 5746 5
= 446 5747
imp 5748 89
all 5749
imp 5750 89
imp 5751 89
imp 5745 5752
imp 5753 89
imp 5739 5754
imp 5724 5755
imp 774 5501
imp 5584 5757
all 5758
spec 5759 6 1614
spec 5756 58 5760
= 5720 6
imp 5762 89
all 5763
imp 5764 89
imp 4972 5765
spec 175 6 1614
spec 5766 597 5767
mp 1116 5768 1614
mp 5719 5761 5769
= 740 798
imp 5771 89
all 5772
imp 5773 89
* 380 590
s 5775
= 7 5776
imp 5777 89
all 5778
imp 5779 89
* 1 5776
+ 5781 5
= 597 5782
imp 5783 89
all 5784
imp 5785 89
imp 5786 89
imp 5780 5787
imp 5788 89
= 4918 5726
imp 5790 89
all 5791
imp 5792 89
+ 5731 4220
= 597 5794
imp 5795 89
all 5796
imp 5797 89
imp 5798 89
imp 5793 5799
imp 5800 89
imp 5789 5801
imp 5774 5802
* 281 597
s 5804
= 280 5805
imp 5806 89
all 5807
imp 5808 89
* 1 5805
+ 5810 278
= 765 5811
imp 5812 89
all 5813
imp 5814 89
imp 5815 89
imp 5809 5816
imp 5817 89
imp 774 5818
imp 1218 5819
all 5820
spec 5821 5 1614
spec 5803 1 5822
mp 1116 5823 1614
all 5759
= 169 1680
imp 5826 89
all 5827
imp 5828 89
imp 5829 808
all 5830
all 5831
= 740 1187
imp 5833 89
all 5834
imp 5835 89
imp 699 5789
imp 5836 5837
imp 5832 5838
= 169 1085
imp 5840 89
all 5841
imp 5842 89
* 168 798
s 5844
= 7 5845
imp 5846 89
all 5847
imp 5848 89
* 1 5845
+ 5850 5
= 1036 5851
imp 5852 89
all 5853
imp 5854 89
imp 5855 89
imp 5849 5856
imp 5857 89
imp 5858 774
imp 5843 5859
all 5860
all 5861
imp 5501 774
imp 5584 5863
imp 5862 5864
all 5865
* 168 1036
s 5867
= 7 5868
imp 5869 89
all 5870
imp 5871 89
* 1 5868
+ 5873 5
= 1179 5874
imp 5875 89
all 5876
imp 5877 89
imp 5878 89
imp 5872 5879
imp 5880 89
imp 5881 807
imp 589 5882
all 5883
all 5884
imp 606 807
imp 815 5886
imp 5885 5887
all 5888
all 5889
* 168 1179
s 5891
= 7 5892
imp 5893 89
all 5894
imp 5895 89
* 1 5892
+ 5897 5
= 1084 5898
imp 5899 89
all 5900
imp 5901 89
imp 5902 89
imp 5896 5903
imp 5904 89
= 1036 599
imp 5906 89
all 5907
imp 5908 89
imp 5909 89
imp 596 5910
imp 5911 89
imp 5905 5912
imp 589 5913
all 5914
all 5915
= 765 718
imp 5917 89
all 5918
imp 5919 89
imp 5920 89
imp 716 5921
imp 5922 89
imp 5923 5858
imp 815 5924
imp 5916 5925
all 5926
all 5927
all 5928
* 168 1084
s 5930
= 7 5931
imp 5932 89
all 5933
imp 5934 89
* 1 5931
+ 5936 5
= 1047 5937
imp 5938 89
all 5939
imp 5940 89
imp 5941 89
imp 5935 5942
imp 5943 89
imp 5944 606
imp 589 5945
all 5946
all 5947
imp 822 5881
imp 815 5949
imp 5948 5950
all 5951
all 5952
all 5953
all 5954
= 1076 800
imp 5956 89
all 5957
imp 5958 89
imp 5959 89
imp 797 5960
imp 5961 89
imp 5962 606
imp 589 5963
all 5964
all 5965
= 1084 599
imp 5967 89
all 5968
imp 5969 89
imp 5970 89
imp 596 5971
imp 5972 89
imp 822 5973
imp 815 5974
imp 5966 5975
all 5976
all 5977
all 5978
all 5979
all 5980
spec 831 446 1614
spec 5981 127 5982
spec 5955 112 5983
spec 5929 17 5984
spec 5890 1022 5985
spec 5866 5 5986
spec 5839 1 5987
mp 5825 5988 1614
mp 4497 5989 1614
mp 277 5990 1614
mp 5501 5824 5991
mp 5714 5770 5992
intro 5993
= 25 765
imp 5995 89
all 5996
imp 5997 89
imp 2299 89
imp 5999 4972
imp 121 6000
spec 210 5 1614
spec 6001 597 6002
= 740 6
imp 6004 89
all 6005
imp 6006 89
imp 6007 121
spec 349 5 1614
spec 6008 597 6009
mp 4497 6010 1614
mp 5998 6003 6011
mp 5699 6012 1614
mp 1116 5994 6013
mp 296 1614 6014
intro 6015
* 6 17
s 6017
+ 6018 1
s 6
* 6020 127
s 6021
= 6019 6022
imp 6023 89
all 6024
imp 6025 89
* 1 6022
+ 6027 6017
= 446 6028
imp 6029 89
all 6030
imp 6031 89
imp 6032 89
imp 6026 6033
imp 6034 89
subst 4709 5 597 1614 4711
+ 1189 1
s 1187
* 6038 127
s 6039
= 6037 6040
imp 6041 89
all 6042
imp 6043 89
* 1 6040
+ 6045 1188
= 446 6046
imp 6047 89
all 6048
imp 6049 89
imp 6050 89
imp 6044 6051
imp 6052 89
* 1222 112
s 6054
= 7 6055
imp 6056 89
all 6057
imp 6058 89
* 1 6055
+ 6060 5
= 127 6061
imp 6062 89
all 6063
imp 6064 89
imp 6065 89
imp 6059 6066
imp 6067 89
= 1023 6055
imp 6069 89
all 6070
imp 6071 89
+ 6060 597
= 127 6073
imp 6074 89
all 6075
imp 6076 89
imp 6077 89
imp 6072 6078
imp 6079 89
* 1187 127
s 6081
= 2983 6082
imp 6083 89
all 6084
imp 6085 89
* 1 6082
+ 6087 765
= 446 6088
imp 6089 89
all 6090
imp 6091 89
imp 6092 89
imp 6086 6093
imp 6094 89
= 7 6082
imp 6096 89
all 6097
imp 6098 89
+ 6087 5
= 446 6100
imp 6101 89
all 6102
imp 6103 89
imp 6104 89
imp 6099 6105
imp 6106 89
imp 6107 4004
imp 6095 6108
* 1321 446
s 6110
= 169 6111
imp 6112 89
all 6113
imp 6114 89
* 1 6111
+ 6116 17
= 590 6117
imp 6118 89
all 6119
imp 6120 89
imp 6121 89
imp 6115 6122
imp 6123 89
= 7 6111
imp 6125 89
all 6126
imp 6127 89
+ 6116 5
= 590 6129
imp 6130 89
all 6131
imp 6132 89
imp 6133 89
imp 6128 6134
imp 6135 89
imp 6136 104
imp 6124 6137
all 6138
= 169 5776
imp 6140 89
all 6141
imp 6142 89
+ 5781 17
= 597 6144
imp 6145 89
all 6146
imp 6147 89
imp 6148 89
imp 6143 6149
imp 6150 89
imp 5789 104
imp 6151 6152
all 6153
all 6154
= 765 540
imp 6156 89
all 6157
imp 6158 89
imp 6159 89
imp 538 6160
imp 6161 89
= 765 692
imp 6163 89
all 6164
imp 6165 89
imp 6166 89
imp 691 6167
imp 6168 89
imp 6169 104
imp 6162 6170
all 6171
all 6172
all 6173
spec 705 112 1614
spec 6174 17 6175
spec 6155 597 6176
spec 6139 590 6177
spec 6109 1 6178
* 1222 446
s 6180
= 1023 6181
imp 6182 89
all 6183
imp 6184 89
* 1 6181
+ 6186 597
= 590 6187
imp 6188 89
all 6189
imp 6190 89
imp 6191 89
imp 6185 6192
imp 6193 89
= 2983 1222
imp 6195 89
all 6196
imp 6197 89
= 2624 1187
imp 6199 89
all 6200
imp 6201 89
* 1187 590
s 6203
= 7 6204
imp 6205 89
all 6206
imp 6207 89
* 1 6204
+ 6209 5
= 597 6210
imp 6211 89
all 6212
imp 6213 89
imp 6214 89
imp 6208 6215
imp 6216 89
imp 6217 6107
imp 6202 6218
spec 5759 597 1614
spec 6219 590 6220
spec 92 1022 1614
mp 6198 6221 6222
mp 6194 6223 1614
mp 6080 6179 6224
= 169 503
imp 6226 89
all 6227
imp 6228 89
* 1 503
+ 6230 17
= 446 6231
imp 6232 89
all 6233
imp 6234 89
imp 6235 89
imp 6229 6236
imp 6237 89
subst 6238 5 597 1614 1614
mp 6068 6225 6239
subst 6053 590 1 6240 1614
subst 6035 597 5 6036 6241
mp 296 1614 6242
intro 6243
mp 5699 6016 6244
intro 6245
dne 6246
intro 6247
intro 6248
gen 6249
gen 6250
mp 4500 1614 6251
mp 5476 6252 1614
intro 6253
mp 5479 5697 6254
intro 6255
mp 5482 5654 6256
intro 6257
mp 5652 5653 6258
intro 6259
intro 6260
mp 5505 1614 1614
intro 6262
intro 6263
mp 5507 1614 6264
intro 6265
dne 6266
mp 5505 6261 6267
intro 6268
mp 5476 1614 1614
intro 6270
intro 6271
mp 5507 1614 6272
intro 6273
dne 6274
mp 5476 6269 6275
intro 6276
mp 5508 6277 1614
mp 5618 1614 6278
intro 6279
gen 6280
mp 5510 1614 6281
intro 6282
dne 6283
mp 5580 1614 6284
intro 6285
gen 6286
mp 5513 5553 6287
intro 6288
dne 6289
intro 6290
mp 754 1614 1614
intro 6292
intro 6293
mp 837 1614 6294
intro 6295
dne 6296
mp 754 6291 6297
intro 6298
mp 835 1614 1614
intro 6300
intro 6301
mp 837 1614 6302
intro 6303
dne 6304
mp 835 6299 6305
intro 6306
mp 838 1614 1614
intro 6308
intro 6309
mp 840 1614 6310
intro 6311
dne 6312
mp 838 6307 6313
intro 6314
mp 840 1614 5219
intro 6316
dne 6317
mp 258 6315 6318
intro 6319
mp 841 6320 1614
mp 5488 1614 6321
intro 6322
gen 6323
mp 843 1614 6324
intro 6325
dne 6326
mp 5461 1614 6327
intro 6328
gen 6329
mp 846 1614 6330
intro 6331
dne 6332
intro 6333
gen 6334
gen 6335
mp 889 5434 6336
intro 6337
* 380 597
s 6339
= 7 6340
imp 6341 89
all 6342
imp 6343 89
* 1 6340
+ 6345 5
= 765 6346
imp 6347 89
all 6348
imp 6349 89
imp 6350 89
imp 6344 6351
imp 6352 89
imp 6353 89
all 6354
imp 807 89
all 6356
imp 6357 89
= 1036 270
imp 6359 89
all 6360
imp 6361 89
imp 6362 89
imp 268 6363
imp 6364 89
imp 6365 89
all 6366
imp 6367 89
all 6368
spec 417 590 1614
spec 6369 446 6370
spec 6358 5 6371
= 169 6340
imp 6373 89
all 6374
imp 6375 89
+ 6345 17
= 765 6377
imp 6378 89
all 6379
imp 6380 89
imp 6381 89
imp 6376 6382
imp 6383 89
* 636 765
s 6385
= 7 6386
imp 6387 89
all 6388
imp 6389 89
* 1 6386
+ 6391 5
= 798 6392
imp 6393 89
all 6394
imp 6395 89
imp 6396 89
imp 6390 6397
imp 6398 89
* 636 590
s 6400
= 169 6401
imp 6402 89
all 6403
imp 6404 89
* 1 6401
+ 6406 17
= 597 6407
imp 6408 89
all 6409
imp 6410 89
imp 6411 89
imp 6405 6412
imp 6413 89
= 7 6401
imp 6415 89
all 6416
imp 6417 89
+ 6406 5
= 597 6419
imp 6420 89
all 6421
imp 6422 89
imp 6423 89
imp 6418 6424
imp 6425 89
imp 6426 104
imp 6414 6427
* 638 597
s 6429
= 169 6430
imp 6431 89
all 6432
imp 6433 89
* 1 6430
+ 6435 17
= 765 6436
imp 6437 89
all 6438
imp 6439 89
imp 6440 89
imp 6434 6441
imp 6442 89
= 7 6430
imp 6444 89
all 6445
imp 6446 89
+ 6435 5
= 765 6448
imp 6449 89
all 6450
imp 6451 89
imp 6452 89
imp 6447 6453
imp 6454 89
imp 6455 104
imp 6443 6456
all 6457
* 380 765
s 6459
= 169 6460
imp 6461 89
all 6462
imp 6463 89
* 1 6460
+ 6465 17
= 798 6466
imp 6467 89
all 6468
imp 6469 89
imp 6470 89
imp 6464 6471
imp 6472 89
= 7 6460
imp 6474 89
all 6475
imp 6476 89
+ 6465 5
= 798 6478
imp 6479 89
all 6480
imp 6481 89
imp 6482 89
imp 6477 6483
imp 6484 89
imp 6485 104
imp 6473 6486
all 6487
all 6488
= 1036 540
imp 6490 89
all 6491
imp 6492 89
imp 6493 89
imp 538 6494
imp 6495 89
= 1036 692
imp 6497 89
all 6498
imp 6499 89
imp 6500 89
imp 691 6501
imp 6502 89
imp 6503 104
imp 6496 6504
all 6505
all 6506
all 6507
spec 705 446 1614
spec 6508 127 6509
spec 6489 17 6510
spec 6458 1 6511
spec 6428 5 6512
= 740 127
imp 6514 89
all 6515
imp 6516 89
= 637 446
imp 6518 89
all 6519
imp 6520 89
imp 6399 6426
imp 6521 6522
imp 758 5859
all 6524
spec 6525 17 1614
spec 6523 1 6526
mp 6517 6527 1614
mp 6353 6528 1614
mp 4917 6513 6529
mp 5106 6530 1614
subst 6399 1 5 6531 1614
mp 6384 1614 6532
intro 6533
gen 6534
mp 6355 6372 6535
intro 6536
dne 6537
intro 6538
intro 6539
intro 6540
gen 6541
gen 6542
gen 6543
gen 6544
gen 6545
gen 6546
gen 6547
mp 832 6338 6548
intro 6549
imp 445 365
imp 326 6551
all 6552
+ 446 17
+ 6554 1
= 6555 5
imp 6556 89
all 6557
imp 6558 89
imp 6559 89
imp 6553 6560
imp 6561 89
imp 6562 89
imp 326 6563
imp 6564 89
imp 6565 89
all 6566
+ 1312 1
= 6568 5
imp 6569 89
all 6570
imp 6571 89
imp 6572 89
imp 368 6573
imp 6574 89
imp 6575 89
imp 326 6576
imp 6577 89
imp 6578 89
all 6579
imp 6580 89
spec 378 113 1614
spec 6581 5 6582
imp 807 277
imp 948 6584
all 6585
all 6586
imp 6587 89
imp 1004 6588
imp 6589 89
imp 6590 89
all 6591
imp 6592 89
imp 6593 89
all 6594
imp 6595 89
imp 774 725
imp 758 6597
all 6598
all 6599
imp 6600 89
all 6601
imp 2279 365
imp 326 6603
all 6604
imp 807 725
imp 948 6606
all 6607
all 6608
imp 6609 89
all 6610
imp 6611 89
imp 1911 6612
imp 6605 6613
imp 326 6614
imp 5858 725
imp 589 6616
all 6617
all 6618
imp 6619 89
all 6620
imp 6621 89
imp 1969 6622
imp 368 6623
imp 326 6624
all 6625
= 1179 599
imp 6627 89
all 6628
imp 6629 89
imp 6630 89
imp 596 6631
imp 6632 89
imp 6633 725
imp 589 6634
all 6635
all 6636
imp 6637 89
all 6638
imp 6639 89
imp 4968 6640
imp 368 6641
imp 326 6642
all 6643
all 6644
spec 738 127 1614
spec 6645 112 6646
spec 6626 17 6647
spec 6615 1 6648
mp 326 6649 1614
mp 6553 6650 1614
= 1642 6554
imp 6652 89
all 6653
imp 6654 89
= 1030 1312
imp 6656 89
all 6657
imp 6658 89
imp 6572 1911
imp 6659 6660
= 1965 17
imp 6662 89
all 6663
imp 6664 89
imp 108 1969
imp 6665 6666
all 6667
+ 127 5
spec 125 127 1614
spec 6668 6669 6670
spec 6661 1 6671
= 6669 6669
spec 6653 5 1614
refl 6669
law 6675
mp 6673 6674 6676
intro 6677
mp 6655 6672 6678
mp 6559 6679 1614
mp 1856 6651 6680
= 1046 1121
imp 6682 89
all 6683
imp 6684 89
+ 1126 446
= 17 6686
imp 6687 89
all 6688
imp 6689 89
imp 6690 89
imp 6685 6691
imp 6692 89
imp 5858 277
imp 1116 6694
all 6695
all 6696
imp 6697 89
imp 6693 6698
imp 6699 89
imp 6700 89
all 6701
imp 6702 89
imp 6703 89
all 6704
imp 6705 89
= 637 5392
imp 6707 89
all 6708
imp 6709 89
* 1 5392
+ 6711 127
= 5 6712
imp 6713 89
all 6714
imp 6715 89
imp 6716 89
imp 6710 6717
imp 6718 89
= 127 5494
imp 6720 89
all 6721
imp 6722 89
imp 6723 89
imp 5492 6724
imp 6725 89
= 112 5494
imp 6727 89
all 6728
imp 6729 89
imp 6730 89
imp 5492 6731
imp 6732 89
imp 6726 6733
imp 948 6734
all 6735
all 6736
imp 6737 89
imp 6719 6738
imp 6739 89
imp 6740 89
all 6741
imp 2279 494
imp 326 6743
all 6744
= 8 590
imp 6746 89
all 6747
imp 6748 89
imp 6749 575
imp 326 6750
all 6751
* 848 127
s 6753
= 169 6754
imp 6755 89
all 6756
imp 6757 89
* 1 6754
+ 6759 17
= 5 6760
imp 6761 89
all 6762
imp 6763 89
imp 6764 89
imp 6758 6765
imp 6766 89
= 446 599
imp 6768 89
all 6769
imp 6770 89
imp 6771 89
imp 596 6772
imp 6773 89
imp 6774 613
imp 1116 6775
all 6776
all 6777
imp 6778 89
imp 6767 6779
imp 6780 89
imp 6781 89
all 6782
imp 6783 89
imp 361 6784
imp 6752 6785
imp 571 6786
imp 361 450
imp 326 6788
all 6789
= 5 5099
imp 6791 89
all 6792
imp 6793 89
imp 6794 89
imp 5098 6795
imp 6796 89
= 590 767
imp 6798 89
all 6799
imp 6800 89
imp 6801 89
imp 764 6802
imp 6803 89
= 112 767
imp 6805 89
all 6806
imp 6807 89
imp 6808 89
imp 764 6809
imp 6810 89
imp 6804 6811
imp 589 6812
all 6813
all 6814
imp 6815 89
imp 6797 6816
imp 6817 89
imp 6818 89
all 6819
imp 6820 89
imp 445 6821
imp 6790 6822
imp 441 6823
all 6824
spec 629 1 1614
spec 628 5 6826
spec 6825 112 6827
spec 6787 17 6828
mp 322 6829 1614
mp 6745 6830 1614
= 6568 17
imp 6832 89
all 6833
imp 6834 89
= 113 1312
imp 6836 89
all 6837
imp 6838 89
= 128 2622
imp 6840 89
all 6841
imp 6842 89
+ 2622 1
= 6844 5
imp 6845 89
all 6846
imp 6847 89
imp 6848 710
imp 6843 6849
imp 108 1856
imp 1646 6851
all 6852
spec 125 17 1614
spec 6853 6554 6854
spec 6850 5 6855
+ 17 446
= 6857 6554
spec 6837 446 1614
= 113 2259
spec 15 17 1614
spec 6860 446 6861
mp 6858 6859 6862
intro 6863
mp 6839 6856 6864
mp 6835 6865 1614
mp 117 6831 6866
= 2597 1484
imp 6868 89
all 6869
imp 6870 89
+ 1489 590
= 17 6872
imp 6873 89
all 6874
imp 6875 89
imp 6876 89
imp 6871 6877
imp 6878 89
imp 5881 277
imp 1479 6880
all 6881
all 6882
imp 6883 89
imp 6879 6884
imp 6885 89
imp 6886 89
all 6887
imp 6888 89
imp 6889 89
all 6890
imp 6891 89
spec 6890 1 1614
imp 807 6733
imp 948 6894
all 6895
all 6896
imp 6897 89
imp 6719 6898
imp 6899 89
spec 6701 17 1614
mp 6719 1614 1614
= 446 5782
imp 6903 89
all 6904
imp 6905 89
imp 6906 89
imp 5780 6907
imp 6908 89
= 127 5782
imp 6910 89
all 6911
imp 6912 89
imp 6913 89
imp 5780 6914
imp 6915 89
imp 6909 6916
imp 4964 6917
= 446 767
imp 6919 89
all 6920
imp 6921 89
imp 6922 89
imp 764 6923
imp 6924 89
imp 6804 6925
imp 1479 6926
all 6927
spec 6928 5 1614
spec 6918 1 6929
mp 948 6930 1614
* 380 798
s 6932
= 7 6933
imp 6934 89
all 6935
imp 6936 89
* 1 6933
+ 6938 5
= 1036 6939
imp 6940 89
all 6941
imp 6942 89
imp 6943 89
imp 6937 6944
imp 6945 89
imp 6946 6909
imp 4964 6947
imp 5881 6804
imp 1479 6949
all 6950
spec 6951 5 1614
spec 6948 1 6952
mp 948 6953 1614
mp 807 6954 1614
mp 6726 6931 6955
intro 6956
intro 6957
gen 6958
gen 6959
mp 6897 6902 6960
intro 6961
mp 6900 6901 6962
intro 6963
mp 6703 6893 6964
intro 6965
intro 6966
mp 6737 1614 1614
intro 6968
intro 6969
mp 6739 1614 6970
intro 6971
dne 6972
mp 6737 6967 6973
intro 6974
intro 6902
intro 6976
mp 6739 1614 6977
intro 6978
dne 6979
mp 6719 6975 6980
intro 6981
mp 6740 6982 1614
mp 6892 1614 6983
intro 6984
gen 6985
mp 6742 6867 6986
intro 6987
dne 6988
mp 6706 1614 6989
intro 6990
gen 6991
mp 6602 6681 6992
intro 6993
dne 6994
intro 6995
mp 6559 1614 1614
intro 6997
intro 6998
mp 6561 1614 6999
intro 7000
dne 7001
mp 6559 6996 7002
intro 7003
mp 6553 1614 1614
intro 7005
intro 7006
mp 6561 1614 7007
intro 7008
dne 7009
mp 6553 7004 7010
intro 7011
mp 6562 1614 1614
intro 7013
intro 7014
mp 6564 1614 7015
intro 7016
dne 7017
mp 6562 7012 7018
intro 7019
mp 326 1614 1614
intro 7021
intro 7022
mp 6564 1614 7023
intro 7024
dne 7025
mp 326 7020 7026
intro 7027
mp 6565 7028 1614
mp 6596 1614 7029
intro 7030
gen 7031
mp 6567 6583 7032
intro 7033
dne 7034
gen 7035
gen 7036
gen 7037
gen 7038
mp 791 6550 7039
intro 7040
imp 774 6733
imp 2132 7042
all 7043
all 7044
imp 7045 89
all 7046
imp 7047 89
imp 361 7048
all 7049
= 25 17
imp 7051 89
all 7052
imp 7053 89
spec 7049 5 1614
spec 92 5 1614
mp 7054 7055 7056
intro 7057
= 169 636
imp 7059 89
all 7060
imp 7061 89
imp 7062 7042
all 7063
all 7064
imp 7065 89
all 7066
imp 7067 89
imp 501 7068
imp 7049 7069
all 7070
= 2 17
imp 7072 89
all 7073
imp 7074 89
imp 262 726
all 7076
all 7077
imp 7078 89
all 7079
imp 7080 89
imp 7075 7081
ind 7049
= 0 270
imp 7084 89
all 7085
imp 7086 89
imp 7087 89
imp 268 7088
imp 7089 89
imp 5501 7090
imp 262 7091
all 7092
all 7093
spec 7079 0 1614
= 169 17
imp 7096 89
all 7097
imp 7098 89
spec 181 5 1614
= 740 0
imp 7101 89
all 7102
imp 7103 89
imp 97 4972
imp 7104 7105
spec 4985 0 4986
spec 7106 5 7107
mp 262 7108 1614
spec 97 5 1614
mp 7075 7109 7110
mp 7099 7100 7111
intro 7112
dne 7113
intro 7114
intro 7115
gen 7116
gen 7117
mp 7094 7095 7118
intro 7119
intro 7120
mp 7082 7083 7121
mp 361 1614 1614
= 169 638
imp 7124 89
all 7125
imp 7126 89
imp 807 613
imp 7127 7128
all 7129
all 7130
imp 7131 89
all 7132
imp 7133 89
imp 5789 89
all 7135
imp 774 89
all 7137
imp 7138 89
= 798 270
imp 7140 89
all 7141
imp 7142 89
imp 7143 89
imp 268 7144
imp 7145 89
imp 7146 89
all 7147
imp 7148 89
all 7149
spec 417 446 1614
spec 7150 127 7151
spec 7139 5 7152
imp 5858 6811
imp 852 7154
all 7155
all 7156
imp 7157 89
all 7158
imp 7159 89
* 636 446
s 7161
= 169 7162
imp 7163 89
all 7164
imp 7165 89
* 1 7162
+ 7167 17
= 5 7168
imp 7169 89
all 7170
imp 7171 89
imp 7172 89
imp 7166 7173
imp 7174 89
imp 6925 6811
imp 758 7176
all 7177
all 7178
imp 7179 89
imp 7175 7180
imp 7181 89
imp 7182 89
all 7183
= 313 446
imp 7185 89
all 7186
imp 7187 89
= 59 590
imp 7189 89
all 7190
imp 7191 89
imp 2279 7192
imp 326 7193
all 7194
* 638 590
s 7196
= 169 7197
imp 7198 89
all 7199
imp 7200 89
* 1 7197
+ 7202 17
= 5 7203
imp 7204 89
all 7205
imp 7206 89
imp 7207 89
imp 7201 7208
imp 7209 89
= 590 800
imp 7211 89
all 7212
imp 7213 89
imp 7214 89
imp 797 7215
imp 7216 89
= 112 800
imp 7218 89
all 7219
imp 7220 89
imp 7221 89
imp 797 7222
imp 7223 89
imp 7217 7224
imp 948 7225
all 7226
all 7227
imp 7228 89
imp 7210 7229
imp 7230 89
imp 7231 89
all 7232
imp 7233 89
imp 2279 7234
imp 7195 7235
imp 7188 7236
= 313 590
imp 7238 89
all 7239
imp 7240 89
= 59 597
imp 7242 89
all 7243
imp 7244 89
imp 361 7245
imp 326 7246
all 7247
= 5 6377
imp 7249 89
all 7250
imp 7251 89
imp 7252 89
imp 6376 7253
imp 7254 89
= 597 5851
imp 7256 89
all 7257
imp 7258 89
imp 7259 89
imp 5849 7260
imp 7261 89
= 112 5851
imp 7263 89
all 7264
imp 7265 89
imp 7266 89
imp 5849 7267
imp 7268 89
imp 7262 7269
imp 589 7270
all 7271
all 7272
imp 7273 89
imp 7255 7274
imp 7275 89
imp 7276 89
all 7277
imp 7278 89
imp 6749 7279
imp 7248 7280
imp 7241 7281
all 7282
= 765 599
imp 7284 89
all 7285
imp 7286 89
imp 7287 89
imp 596 7288
imp 7289 89
imp 7290 613
imp 589 7291
all 7292
all 7293
imp 7294 89
imp 585 7295
imp 7296 89
imp 7297 89
all 7298
imp 7299 89
imp 361 7300
imp 578 7301
imp 571 7302
all 7303
all 7304
spec 629 5 1614
spec 7305 112 7306
spec 7283 17 7307
spec 7237 1 7308
mp 441 7309 1614
= 8 597
imp 7311 89
all 7312
imp 7313 89
imp 7314 7192
imp 326 7315
spec 7316 1 1614
mp 326 7317 1614
= 128 590
imp 7319 89
all 7320
imp 7321 89
= 25 446
imp 7323 89
all 7324
imp 7325 89
imp 1856 108
imp 7326 7327
spec 125 1 1614
spec 124 112 7329
spec 7328 446 7330
mp 445 7331 1614
mp 7322 7332 1614
mp 6749 7318 7333
intro 7334
intro 7335
gen 7336
mp 453 7310 7337
= 1965 127
imp 7339 89
all 7340
imp 7341 89
imp 4968 108
imp 5998 7343
spec 124 590 7329
spec 7344 112 7345
* 636 597
s 7347
= 7 7348
imp 7349 89
all 7350
imp 7351 89
* 1 7348
+ 7353 5
= 765 7354
imp 7355 89
all 7356
imp 7357 89
imp 7358 89
imp 7352 7359
imp 7360 89
= 8 765
imp 7362 89
all 7363
imp 7364 89
imp 7361 7365
= 8 798
imp 7367 89
all 7368
imp 7369 89
imp 807 7370
all 7371
= 8 1036
imp 7373 89
all 7374
imp 7375 89
imp 6365 7376
all 7377
all 7378
spec 634 590 1614
spec 7379 446 7380
spec 7372 17 7381
spec 7366 1 7382
mp 5789 7383 1614
mp 7314 7346 7384
mp 7342 7385 1614
mp 445 7338 7386
imp 5881 7224
imp 4386 7388
all 7389
all 7390
imp 7391 89
all 7392
imp 7393 89
spec 7392 1 1614
= 5 446
imp 7396 89
= 740 597
imp 7398 89
all 7399
imp 7400 89
= 590 6478
imp 7402 89
all 7403
imp 7404 89
imp 7405 89
imp 6477 7406
imp 7407 89
= 127 6478
imp 7409 89
all 7410
imp 7411 89
imp 7412 89
imp 6477 7413
imp 7414 89
imp 7408 7415
imp 7401 7416
= 446 5851
imp 7418 89
all 7419
imp 7420 89
imp 7421 89
imp 5849 7422
imp 7423 89
imp 7262 7424
imp 1116 7425
all 7426
spec 7427 5 1614
spec 7417 1 7428
mp 758 7429 1614
* 380 1036
s 7431
= 7 7432
imp 7433 89
all 7434
imp 7435 89
* 1 7432
+ 7437 5
= 1179 7438
imp 7439 89
all 7440
imp 7441 89
imp 7442 89
imp 7436 7443
imp 7444 89
imp 7445 7408
imp 7401 7446
imp 5905 7262
imp 1116 7448
all 7449
spec 7450 5 1614
spec 7447 1 7451
mp 758 7452 1614
mp 5858 7453 1614
mp 6925 7430 7454
intro 7455
spec 6001 446 6002
spec 6008 446 6009
mp 852 7458 1614
mp 3823 7457 7459
mp 7397 7460 1614
mp 758 7456 7461
mp 6811 1614 7462
intro 7463
* 6 765
s 7465
= 169 7466
imp 7467 89
all 7468
imp 7469 89
* 1 7466
+ 7471 17
= 127 7472
imp 7473 89
all 7474
imp 7475 89
imp 7476 89
imp 7470 7477
imp 7478 89
subst 4709 5 446 1614 4711
* 848 798
s 7481
= 7 7482
imp 7483 89
all 7484
imp 7485 89
* 1 7482
+ 7487 5
= 1036 7488
imp 7489 89
all 7490
imp 7491 89
imp 7492 89
imp 7486 7493
imp 7494 89
* 1022 765
s 7496
= 7 7497
imp 7498 89
all 7499
imp 7500 89
* 1 7497
+ 7502 5
= 127 7503
imp 7504 89
all 7505
imp 7506 89
imp 7507 89
imp 7501 7508
imp 7509 89
= 637 7482
imp 7511 89
all 7512
imp 7513 89
+ 7487 127
= 1036 7515
imp 7516 89
all 7517
imp 7518 89
imp 7519 89
imp 7514 7520
imp 7521 89
* 1022 1036
s 7523
= 1046 7524
imp 7525 89
all 7526
imp 7527 89
* 1 7524
+ 7529 446
= 1179 7530
imp 7531 89
all 7532
imp 7533 89
imp 7534 89
imp 7528 7535
imp 7536 89
= 7 7524
imp 7538 89
all 7539
imp 7540 89
+ 7529 5
= 1179 7542
imp 7543 89
all 7544
imp 7545 89
imp 7546 89
imp 7541 7547
imp 7548 89
imp 7549 2486
imp 7537 7550
* 1222 1179
s 7552
= 169 7553
imp 7554 89
all 7555
imp 7556 89
* 1 7553
+ 7558 17
= 1084 7559
imp 7560 89
all 7561
imp 7562 89
imp 7563 89
imp 7557 7564
imp 7565 89
= 7 7553
imp 7567 89
all 7568
imp 7569 89
+ 7558 5
= 1084 7571
imp 7572 89
all 7573
imp 7574 89
imp 7575 89
imp 7570 7576
imp 7577 89
imp 7578 104
imp 7566 7579
all 7580
* 380 1084
s 7582
= 169 7583
imp 7584 89
all 7585
imp 7586 89
* 1 7583
+ 7588 17
= 1047 7589
imp 7590 89
all 7591
imp 7592 89
imp 7593 89
imp 7587 7594
imp 7595 89
= 7 7583
imp 7597 89
all 7598
imp 7599 89
+ 7588 5
= 1047 7601
imp 7602 89
all 7603
imp 7604 89
imp 7605 89
imp 7600 7606
imp 7607 89
imp 7608 104
imp 7596 7609
all 7610
all 7611
= 1076 540
imp 7613 89
all 7614
imp 7615 89
imp 7616 89
imp 538 7617
imp 7618 89
= 1076 692
imp 7620 89
all 7621
imp 7622 89
imp 7623 89
imp 691 7624
imp 7625 89
imp 7626 104
imp 7619 7627
all 7628
all 7629
all 7630
spec 705 798 1614
spec 7631 765 7632
spec 7612 446 7633
spec 7581 112 7634
spec 7551 1 7635
mp 7522 7636 1614
mp 7495 7637 1614
subst 7510 112 1 7638 1614
intro 7639
* 6 1036
s 7641
= 169 7642
imp 7643 89
all 7644
imp 7645 89
* 1 7642
+ 7647 17
= 1179 7648
imp 7649 89
all 7650
imp 7651 89
imp 7652 89
imp 7646 7653
imp 7654 89
subst 4045 446 5 7480 4106
subst 7655 5 446 7656 1614
mp 7495 7640 7657
subst 7479 446 5 7480 7658
mp 6811 1614 7659
intro 7660
mp 7397 7464 7661
intro 7662
dne 7663
intro 7664
intro 7665
gen 7666
gen 7667
mp 7157 7395 7668
intro 7669
intro 7670
mp 7179 1614 1614
intro 7672
intro 7673
mp 7181 1614 7674
intro 7675
dne 7676
mp 7179 7671 7677
intro 7678
mp 7175 1614 1614
intro 7680
intro 7681
mp 7181 1614 7682
intro 7683
dne 7684
mp 7175 7679 7685
intro 7686
mp 7182 7687 1614
mp 7394 1614 7688
intro 7689
gen 7690
mp 7184 7387 7691
intro 7692
dne 7693
mp 7160 1614 7694
intro 7695
gen 7696
mp 7136 7153 7697
intro 7698
dne 7699
mp 7134 1614 7700
intro 7701
gen 7702
mp 7047 7123 7703
intro 7704
dne 7705
intro 7706
= 25 168
imp 7708 89
all 7709
imp 7710 89
imp 186 108
imp 7711 7712
spec 124 193 7329
spec 7713 17 7714
spec 102 1 1614
mp 102 7715 7716
mp 501 7717 1614
mp 361 7707 7718
intro 7719
intro 7720
gen 7721
mp 7071 7122 7722
mp 7050 7058 7723
intro 7724
intro 7725
intro 7726
gen 7727
gen 7728
gen 7729
gen 7730
mp 739 7041 7731
intro 7732
+ 548 5
= 7734 446
imp 7735 89
all 7736
imp 7737 89
imp 7738 89
imp 691 7739
imp 7740 89
+ 548 17
= 7742 446
imp 7743 89
all 7744
imp 7745 89
imp 7746 89
imp 538 7747
imp 7748 89
= 740 7162
imp 7750 89
all 7751
imp 7752 89
* 7162 1
+ 7754 112
= 7755 590
imp 7756 89
all 7757
imp 7758 89
imp 7759 89
imp 7753 7760
imp 7761 89
= 7 7162
imp 7763 89
all 7764
imp 7765 89
+ 7754 5
= 7767 590
imp 7768 89
all 7769
imp 7770 89
imp 7771 89
imp 7766 7772
imp 7773 89
imp 7774 2299
imp 7762 7775
* 7197 1
+ 7777 17
= 7778 597
imp 7779 89
all 7780
imp 7781 89
imp 7782 89
imp 7201 7783
imp 7784 89
= 7 7197
imp 7786 89
all 7787
imp 7788 89
+ 7777 5
= 7790 597
imp 7791 89
all 7792
imp 7793 89
imp 7794 89
imp 7789 7795
imp 7796 89
imp 7797 104
imp 7785 7798
all 7799
= 662 765
imp 7801 89
all 7802
imp 7803 89
imp 7804 89
imp 661 7805
imp 7806 89
= 386 765
imp 7808 89
all 7809
imp 7810 89
imp 7811 89
imp 384 7812
imp 7813 89
imp 7814 104
imp 7807 7815
all 7816
all 7817
spec 681 127 1614
spec 7818 263 7819
spec 7800 5 7820
spec 7776 1 7821
+ 7167 5
= 590 7823
imp 7824 89
all 7825
imp 7826 89
imp 7827 89
imp 7766 7828
imp 7829 89
imp 7830 7774
* 592 1
+ 7832 5
= 7833 597
imp 7834 89
all 7835
imp 7836 89
imp 7837 89
imp 596 7838
imp 7839 89
imp 606 7840
all 7841
= 765 270
imp 7843 89
all 7844
imp 7845 89
imp 7846 89
imp 268 7847
imp 7848 89
= 400 765
imp 7850 89
all 7851
imp 7852 89
imp 7853 89
imp 268 7854
imp 7855 89
imp 7849 7856
all 7857
all 7858
spec 686 127 1614
spec 7859 112 7860
spec 7842 17 7861
spec 7831 5 7862
mp 547 7863 1614
mp 7749 7822 7864
spec 7831 1 7862
mp 699 7866 1614
mp 7741 7865 7867
intro 7868
intro 7869
gen 7870
gen 7871
gen 7872
gen 7873
gen 7874
mp 706 7733 7875
intro 7876
mp 268 1614 1614
intro 7878
intro 7879
mp 276 1614 7880
intro 7881
dne 7882
mp 268 1614 7883
mp 274 1614 1614
intro 7885
intro 7886
mp 276 1614 7887
intro 7888
dne 7889
spec 7744 1 1614
* 506 5
+ 7892 17
= 7893 1
subst 4110 127 270 1614 4274
= 7893 42
= 548 539
spec 66 264 1614
spec 7897 1 7898
refl 400
law 7900
subst 7896 399 269 7899 7901
subst 7894 270 127 7895 7902
mp 401 7891 7903
intro 7904
mp 7746 1614 7905
intro 7906
gen 7907
mp 273 7890 7908
intro 7909
dne 7910
mp 404 7884 7911
intro 7912
intro 7913
gen 7914
gen 7915
gen 7916
gen 7917
mp 687 7877 7918
intro 7919
imp 648 89
all 7921
+ 643 17
= 644 7923
= 4249 2259
imp 7925 2370
spec 4258 17 4259
spec 7926 643 7927
+ 4617 127
= 7929 1
+ 4605 112
+ 4617 112
= 7931 7932
imp 361 2299
imp 121 7934
spec 214 5 1614
spec 7935 1 7936
= 740 638
imp 7938 89
all 7939
imp 7940 89
= 637 848
imp 7942 89
all 7943
imp 7944 89
+ 952 112
= 7946 590
+ 4605 127
= 7948 590
imp 7949 204
imp 7947 7950
imp 7945 7951
= 1046 1022
imp 7953 89
all 7954
imp 7955 89
+ 1120 127
= 7957 597
* 848 1
+ 7959 446
= 7960 597
imp 7961 204
imp 7958 7962
imp 7956 7963
all 7964
= 2597 1222
imp 7966 89
all 7967
imp 7968 89
+ 1483 446
= 7970 765
* 1022 1
+ 7972 17
= 7973 765
imp 7974 204
imp 7971 7975
imp 7969 7976
all 7977
all 7978
= 637 1187
imp 7980 89
all 7981
imp 7982 89
+ 1223 112
= 7984 798
* 1222 1
+ 7986 17
= 7987 798
imp 7988 204
imp 7985 7989
imp 7983 7990
all 7991
all 7992
all 7993
= 644 1036
= 647 1036
imp 7996 204
imp 7995 7997
imp 642 7998
all 7999
all 8000
all 8001
all 8002
spec 656 446 1614
spec 8003 127 8004
spec 7994 17 8005
spec 7979 112 8006
spec 7965 1 8007
spec 7952 5 8008
mp 7941 8009 1614
mp 648 8010 1614
mp 645 8011 1614
mp 108 7937 8012
= 1046 848
imp 8014 89
all 8015
imp 8016 89
= 7929 590
= 7931 590
imp 8019 361
imp 8018 8020
imp 8017 8021
= 2597 1022
imp 8023 89
all 8024
imp 8025 89
+ 1120 446
= 8027 597
+ 7959 127
= 8029 597
imp 8030 204
imp 8028 8031
imp 8026 8032
all 8033
= 1023 1222
imp 8035 89
all 8036
imp 8037 89
+ 1483 590
= 8039 765
imp 8040 7975
imp 8038 8041
all 8042
all 8043
spec 7994 112 8005
spec 8044 17 8045
spec 8034 5 8046
spec 8022 1 8047
mp 642 8048 1614
mp 645 8049 1614
mp 648 8050 1614
mp 204 8013 8051
subst 4709 5 1 8052 4711
subst 2300 1 5 8053 2309
refl 7923
law 8055
subst 7933 5 1 8054 8056
= 1 7946
refl 647
law 8059
subst 8058 647 446 1614 8060
subst 4094 647 7923 8057 8061
subst 7930 446 7923 8062 1614
mp 7924 7928 8063
mp 2369 1614 8064
intro 8065
gen 8066
mp 7922 1614 8067
intro 8068
dne 8069
mp 37 1614 8070
intro 8071
gen 8072
mp 665 1614 8073
intro 8074
dne 8075
intro 8076
mp 673 1614 1614
intro 8078
intro 8079
mp 675 1614 8080
intro 8081
dne 8082
mp 673 8077 8083
intro 8084
mp 384 1614 1614
intro 8086
intro 8087
mp 675 1614 8088
intro 8089
dne 8090
mp 384 8085 8091
intro 8092
mp 676 8093 1614
intro 8094
mp 666 1614 1614
intro 8096
intro 8097
mp 668 1614 8098
intro 8099
dne 8100
mp 666 8095 8101
intro 8102
mp 661 1614 1614
intro 8104
intro 8105
mp 668 1614 8106
intro 8107
dne 8108
mp 661 8103 8109
intro 8110
mp 669 8111 1614
intro 8112
intro 8113
gen 8114
gen 8115
gen 8116
gen 8117
mp 682 7920 8118
intro 8119
s 7929
+ 8121 1
= 8122 7929
imp 8123 89
all 8124
imp 8125 89
spec 181 644 1614
+ 7946 1
= 8128 7929
imp 8129 89
all 8130
imp 8131 89
= 8122 7946
imp 8133 89
all 8134
imp 8135 89
+ 5144 446
s 8137
+ 8138 1
* 848 17
+ 8140 127
= 8139 8141
imp 8142 89
all 8143
imp 8144 89
+ 8141 1
= 8146 5
imp 8147 89
all 8148
imp 8149 89
= 8139 5
imp 8151 89
all 8152
imp 8153 89
imp 8150 8154
imp 8145 8155
* 1022 127
+ 8157 590
s 8158
+ 8159 1
= 8160 17
imp 8161 89
all 8162
imp 8163 89
= 8160 5
imp 8165 89
all 8166
imp 8167 89
imp 108 8168
imp 8164 8169
all 8170
s 644
spec 125 8172 1614
spec 8171 647 8173
spec 8156 644 8174
+ 4617 638
+ 8176 1
= 8177 7946
imp 8178 89
all 8179
imp 8180 89
= 8122 8176
imp 8182 89
all 8183
imp 8184 89
+ 5144 848
= 8139 8186
imp 8187 89
all 8188
imp 8189 89
+ 8186 1
= 8191 5
imp 8192 89
all 8193
imp 8194 89
imp 8195 8154
imp 8190 8196
+ 643 636
spec 8171 8198 8173
spec 8197 647 8199
+ 4617 636
+ 8201 1
= 8202 8176
imp 8203 89
all 8204
imp 8205 89
= 8122 8201
imp 8207 89
all 8208
imp 8209 89
+ 5144 638
= 8139 8211
imp 8212 89
all 8213
imp 8214 89
+ 8211 1
= 8216 5
imp 8217 89
all 8218
imp 8219 89
imp 8220 8154
imp 8215 8221
+ 643 380
spec 8171 8223 8173
spec 8222 8198 8224
= 8172 8223
= 8121 1
imp 8227 8154
spec 110 8172 1614
spec 8228 8223 8229
= 1 8201
addS 643 112
law 8232
refl 8223
law 8234
subst 8231 8223 8172 8233 8235
mp 8226 8230 8236
mp 8210 8225 8237
+ 4617 1
= 8239 4617
imp 8240 89
all 8241
imp 8242 89
+ 5144 1
= 8244 5144
imp 8245 89
all 8246
imp 8247 89
+ 5144 5
= 8216 8249
imp 8250 89
all 8251
imp 8252 89
imp 2336 8253
imp 8248 8254
+ 8157 1
= 8256 8157
imp 8257 89
all 8258
imp 8259 89
+ 8157 17
+ 8261 1
+ 8157 5
= 8262 8263
imp 8264 89
all 8265
imp 8266 89
imp 108 8267
imp 8260 8268
all 8269
+ 6180 1
= 8271 112
imp 8272 89
all 8273
imp 8274 89
+ 6180 17
+ 8276 1
= 8277 135
imp 8278 89
all 8279
imp 8280 89
imp 108 8281
imp 8275 8282
all 8283
all 8284
spec 144 643 1614
spec 8285 643 8286
spec 8270 380 8287
spec 8255 636 8288
spec 92 643 1614
mp 8243 8289 8290
mp 642 8291 1614
mp 8206 8238 8292
mp 8185 8200 8293
+ 952 1
= 8295 7946
imp 8296 89
all 8297
imp 8298 89
= 8177 952
imp 8300 89
all 8301
imp 8302 89
= 8191 8140
imp 8304 89
all 8305
imp 8306 89
+ 8140 1
= 8308 5
imp 8309 89
all 8310
imp 8311 89
imp 8312 8195
imp 8307 8313
+ 8157 1022
+ 8315 1
= 8316 17
imp 8317 89
all 8318
imp 8319 89
= 8316 5
imp 8321 89
all 8322
imp 8323 89
imp 108 8324
imp 8320 8325
all 8326
spec 125 8198 1614
spec 8327 646 8328
spec 8314 647 8329
* 638 168
+ 8331 1
= 8332 952
imp 8333 89
all 8334
imp 8335 89
= 8177 8331
imp 8337 89
all 8338
imp 8339 89
* 848 380
= 8191 8341
imp 8342 89
all 8343
imp 8344 89
+ 8341 1
= 8346 5
imp 8347 89
all 8348
imp 8349 89
imp 8350 8195
imp 8345 8351
* 636 6
spec 8327 8353 8328
spec 8352 646 8354
= 8198 8353
= 8176 1
imp 8357 8195
spec 110 8198 1614
spec 8358 8353 8359
= 1 8331
mulS 636 5
law 8362
refl 8353
law 8364
subst 8361 8353 8198 8363 8365
mp 8356 8360 8366
mp 8340 8355 8367
= 8346 1120
imp 8369 89
all 8370
imp 8371 89
imp 4972 8372
imp 5143 8373
= 1023 1022
imp 8375 89
all 8376
imp 8377 89
* 1022 17
+ 8379 1
= 8380 1483
imp 8381 89
all 8382
imp 8383 89
imp 108 8384
imp 8378 8385
all 8386
= 2983 112
imp 8388 89
all 8389
imp 8390 89
* 1222 17
+ 8392 1
= 8393 148
imp 8394 89
all 8395
imp 8396 89
imp 108 8397
imp 8391 8398
all 8399
all 8400
spec 157 636 1614
spec 8401 636 8402
spec 8387 6 8403
spec 8374 1 8404
mp 5139 8405 5178
mp 186 8406 1614
mp 8336 8368 8407
mp 8303 8330 8408
= 647 647
spec 8297 17 1614
mp 8410 8411 8060
intro 8412
mp 8299 8409 8413
mp 8181 8294 8414
mp 8136 8175 8415
= 647 644
= 7946 1
imp 8418 8150
spec 110 647 1614
spec 8419 644 8420
= 1 7929
refl 644
law 8423
subst 8422 644 446 1614 8424
subst 8418 446 644 8425 1614
mp 8417 8421 8426
mp 8132 8416 8427
mp 8126 8127 8428
intro 8429
imp 204 89
spec 236 1 1614
spec 235 5 8432
mp 8431 8433 1614
mp 186 8430 8434
intro 8435
dne 8436
intro 8437
intro 8438
intro 8439
gen 8440
gen 8441
gen 8442
gen 8443
gen 8444
gen 8445
mp 657 8120 8446
intro 8447
+ 5 269
= 8449 127
spec 7324 269 1614
* 5 506
+ 17 8452
= 8453 1
= 25 42
spec 15 5 1614
spec 8455 269 8456
subst 8454 270 127 7895 8457
mp 8450 8451 8458
intro 8459
mp 7326 1614 8460
intro 8461
gen 8462
mp 273 7890 8463
intro 8464
dne 8465
intro 8466
gen 8467
gen 8468
gen 8469
gen 8470
mp 635 8448 8471
intro 8472
* 6 446
s 8474
* 8475 1
* 7162 17
s 8477
= 8476 8478
imp 8479 89
all 8480
imp 8481 89
imp 1471 8482
all 8483
imp 8484 89
all 8485
imp 204 450
imp 326 8487
all 8488
* 6 590
s 8490
* 8491 1
* 5776 17
s 8493
= 8492 8494
imp 8495 89
all 8496
imp 8497 89
imp 501 8498
all 8499
imp 8500 89
all 8501
imp 8502 89
imp 8489 8503
imp 441 8504
spec 520 17 1614
spec 8505 5 8506
mp 571 8507 1614
mp 578 8508 1614
+ 7167 112
= 5 8510
imp 8511 89
all 8512
imp 8513 89
imp 8514 89
imp 7753 8515
imp 8516 89
imp 774 6811
imp 758 8518
all 8519
all 8520
imp 8521 89
imp 8517 8522
imp 8523 89
imp 8524 89
all 8525
imp 8526 89
s 7892
* 505 446
+ 8529 17
* 8528 8530
+ 446 8531
= 8532 540
imp 8533 89
all 8534
imp 8535 89
imp 8536 89
imp 538 8537
imp 8538 89
* 7197 112
s 8540
* 7196 597
+ 8542 127
* 8541 8543
+ 597 8544
= 8545 599
imp 8546 89
all 8547
imp 8548 89
imp 8549 89
imp 596 8550
imp 8551 89
imp 606 8552
imp 589 8553
all 8554
all 8555
imp 8556 89
imp 8539 8557
imp 8558 89
s 399
* 263 127
+ 8561 5
* 8560 8562
+ 127 8563
spec 8525 8564 1614
= 25 505
imp 8566 89
all 8567
imp 8568 89
imp 121 6007
spec 175 5 1614
spec 8570 263 8571
= 128 505
imp 8573 89
all 8574
imp 8575 89
= 25 127
imp 8577 89
all 8578
imp 8579 89
= 113 446
imp 8581 89
all 8582
imp 8583 89
imp 1856 121
imp 8584 8585
imp 108 710
imp 2137 8587
all 8588
spec 125 5 1614
spec 8589 112 8590
spec 8586 263 8591
mp 8580 8592 1614
+ 5675 1
= 8594 505
imp 8595 89
all 8596
imp 8597 89
= 128 5675
imp 8599 89
all 8600
imp 8601 89
* 51 446
= 1642 8603
imp 8604 89
all 8605
imp 8606 89
+ 8603 1
= 8608 5
imp 8609 89
all 8610
imp 8611 89
imp 8612 1856
imp 8607 8613
= 1030 17
imp 8615 89
all 8616
imp 8617 89
imp 108 1911
imp 8618 8619
all 8620
spec 125 112 1614
spec 8621 5271 8622
spec 8614 263 8623
= 112 5271
imp 2486 1856
spec 110 112 1614
spec 8626 5271 8627
= 1 5675
spec 56 112 1614
refl 5271
law 8631
subst 8629 5271 112 8630 8632
mp 8625 8628 8633
mp 8602 8624 8634
= 128 127
imp 8636 89
all 8637
imp 8638 89
= 8608 643
imp 8640 89
all 8641
imp 8642 89
imp 1856 8643
imp 4720 8644
= 313 638
imp 8646 89
all 8647
imp 8648 89
+ 4860 1
= 8650 952
imp 8651 89
all 8652
imp 8653 89
imp 108 8654
imp 8649 8655
all 8656
= 8650 148
imp 8658 89
all 8659
imp 8660 89
imp 108 8661
imp 571 8662
all 8663
all 8664
spec 157 51 1614
spec 8665 168 8666
spec 8657 112 8667
spec 8645 112 8668
mp 4716 8669 4729
spec 92 112 1614
mp 8639 8670 8671
mp 8598 8635 8672
mp 8576 8593 8673
mp 8569 8572 8674
mp 538 1614 8675
* 1 8562
+ 8677 127
* 8678 264
+ 8679 5
= 8564 8680
spec 8534 8678 1614
s 548
* 8683 8530
+ 446 8684
* 1 8530
+ 8686 446
* 8687 506
+ 8688 17
= 8685 8689
s 7754
* 7161 590
+ 8692 5
* 8691 8693
+ 590 8694
* 1 8693
+ 8696 590
* 8697 7162
+ 8698 5
= 8695 8699
all 8700
s 7777
* 7196 17
+ 8703 5
* 8702 8704
+ 17 8705
* 1 8704
+ 8707 17
* 8708 7197
+ 8709 5
= 8706 8710
all 8711
all 8712
spec 533 263 1614
spec 8713 127 8714
spec 8701 5 8715
spec 8690 1 8716
mp 8681 8682 8717
intro 8718
mp 8536 8676 8719
intro 8720
mp 8539 1614 8721
= 7832 8544
imp 8723 89
all 8724
imp 8725 89
* 6340 1
= 8727 5
imp 8728 89
all 8729
imp 8730 89
+ 765 5
= 8732 6377
imp 8733 89
all 8734
imp 8735 89
imp 8736 89
imp 6376 8737
imp 8738 89
imp 8731 8739
imp 6384 8740
+ 8692 112
* 8478 8742
= 169 6386
imp 8744 89
all 8745
imp 8746 89
+ 6391 17
= 798 8748
imp 8749 89
all 8750
imp 8751 89
imp 8752 89
imp 8747 8753
imp 8754 89
* 6386 1
= 8756 5
imp 8757 89
all 8758
imp 8759 89
+ 798 5
= 8761 8748
imp 8762 89
all 8763
imp 8764 89
imp 8765 89
imp 8747 8766
imp 8767 89
imp 8760 8768
imp 8755 8769
all 8770
= 169 6933
imp 8772 89
all 8773
imp 8774 89
+ 6938 17
= 1036 8776
imp 8777 89
all 8778
imp 8779 89
imp 8780 89
imp 8775 8781
imp 8782 89
* 6933 1
= 8784 5
imp 8785 89
all 8786
imp 8787 89
+ 1036 5
= 8789 8776
imp 8790 89
all 8791
imp 8792 89
imp 8793 89
imp 8775 8794
imp 8795 89
imp 8788 8796
imp 8783 8797
all 8798
all 8799
= 1179 540
imp 8801 89
all 8802
imp 8803 89
imp 8804 89
imp 538 8805
imp 8806 89
+ 1179 5
= 8808 540
imp 8809 89
all 8810
imp 8811 89
imp 8812 89
imp 538 8813
imp 8814 89
imp 552 8815
imp 8807 8816
all 8817
all 8818
all 8819
spec 566 590 1614
spec 8820 446 8821
spec 8800 5 8822
spec 8771 1 8823
spec 8741 8743 8824
mp 606 8825 1614
= 7832 8541
imp 8827 89
all 8828
imp 8829 89
* 848 597
s 8831
* 8832 127
s 8833
= 8727 8834
imp 8835 89
all 8836
imp 8837 89
* 8834 5
= 8727 8839
imp 8840 89
all 8841
imp 8842 89
imp 8838 8843
= 8756 17
imp 8845 89
all 8846
imp 8847 89
= 8756 69
imp 8849 89
all 8850
imp 8851 89
imp 8848 8852
all 8853
spec 346 8475 1614
spec 8854 8478 8855
spec 8844 8742 8856
* 6 597
s 8858
* 8859 1
= 8860 8834
imp 8861 89
all 8862
imp 8863 89
imp 1906 8864
spec 8865 5 1614
mp 589 8866 1614
mp 8830 8857 8867
mp 8726 8826 8868
intro 8869
intro 8870
gen 8871
gen 8872
mp 8556 8722 8873
intro 8874
mp 8559 8565 8875
intro 8876
mp 8527 1614 8877
intro 8878
gen 8879
mp 8486 8509 8880
intro 8881
dne 8882
intro 8883
intro 8884
intro 8885
gen 8886
gen 8887
gen 8888
gen 8889
mp 630 8473 8890
intro 8891
mp 538 1614 1614
intro 8893
intro 8894
mp 546 1614 8895
intro 8896
dne 8897
mp 538 1614 8898
mp 544 1614 1614
intro 8900
intro 8901
mp 546 1614 8902
intro 8903
dne 8904
+ 590 17
= 8906 8510
imp 8907 89
all 8908
imp 8909 89
= 7754 17
imp 8911 89
all 8912
+ 7202 127
= 1474 8914
imp 8915 89
all 8916
imp 8917 89
* 8 7162
+ 8919 112
= 8906 8920
spec 8916 8 1614
* 18 7197
+ 8923 127
= 2259 8924
* 5 7162
+ 8926 112
subst 3931 590 8927 1614 4040
* 17 7197
+ 8929 127
+ 8930 1
= 8931 8924
* 7197 5
= 1 8933
refl 7754
law 8935
subst 8934 7754 17 1614 8936
subst 4619 17 7754 8937 4627
+ 8930 8933
= 8939 1
* 127 446
* 1 8941
* 5 8941
+ 2512 112
+ 8943 8944
+ 5 8945
+ 4042 8946
+ 8942 8947
+ 1 8948
= 1 8924
= 8924 1
+ 8943 2512
+ 5 8952
+ 4042 8953
+ 8942 8954
+ 1 8955
+ 8956 112
* 446 590
* 5 8958
* 17 8958
+ 8960 2514
+ 17 8961
+ 3680 8962
+ 8959 8963
+ 5 8964
+ 8965 127
= 8966 1
+ 8955 112
+ 1 8968
+ 8964 127
+ 5 8970
= 8971 8
= 8970 1
+ 8954 112
+ 8942 8974
+ 8963 127
+ 8959 8976
+ 8959 1
= 8977 8978
= 8976 1
+ 8953 112
+ 4042 8981
+ 8962 127
+ 3680 8983
+ 3680 1
= 8984 8985
= 8983 1
+ 8952 112
+ 5 8988
+ 8961 127
+ 17 8990
= 8991 25
+ 8961 1
+ 2514 1
+ 8960 8994
= 8993 8995
* 590 597
* 112 8997
+ 8998 5
+ 8999 1
+ 8998 8
= 9000 9001
all 9002
spec 23 8943 1614
spec 9003 2512 9004
spec 8996 112 9005
refl 8989
law 9007
subst 8992 8988 8945 9006 9008
+ 8962 1
+ 17 8993
= 9010 9011
+ 112 8
= 159 9013
all 9014
spec 23 5 1614
spec 9015 8952 9016
spec 9012 112 9017
subst 8987 8989 8946 9009 9018
refl 8982
law 9020
subst 8986 8981 8946 9019 9021
+ 8963 1
+ 3680 9010
= 9023 9024
+ 3682 5
+ 9026 1
+ 3682 8
= 9027 9028
all 9029
spec 23 4042 1614
spec 9030 8953 9031
spec 9025 112 9032
subst 8980 8982 8947 9022 9033
refl 8975
law 9035
subst 8979 8974 8947 9034 9036
+ 8964 1
+ 8959 9023
= 9038 9039
* 17 8997
+ 9041 5
+ 9042 1
+ 9041 8
= 9043 9044
all 9045
spec 23 8942 1614
spec 9046 8954 9047
spec 9040 112 9048
subst 8973 8975 8948 9037 9049
refl 8969
law 9051
subst 8972 8968 8948 9050 9052
+ 8965 1
+ 5 9038
= 9054 9055
spec 23 1 1614
spec 22 8955 9057
spec 9056 112 9058
subst 8967 8969 8949 9053 9059
= 8924 4249
= 8923 1
+ 8941 446
+ 51 9063
* 13 9064
+ 5 17
+ 8958 590
+ 51 9067
* 9066 9068
= 9069 1
+ 8942 4042
+ 1 9071
+ 9072 8953
+ 8959 3680
+ 5 9074
+ 9075 8962
= 9076 1
+ 9071 8953
+ 1 9078
+ 9074 8962
+ 5 9080
= 9081 8
+ 9074 1
+ 8959 8985
= 9083 9084
spec 9046 4042 9047
spec 9085 8953 9086
refl 9079
law 9088
subst 9082 9078 8955 9087 9089
+ 9075 1
+ 5 9083
= 9091 9092
spec 22 9071 9057
spec 9093 8953 9094
subst 9077 9079 8956 9090 9095
* 1 9064
* 5 9064
+ 9097 9098
* 5 9068
* 17 9068
+ 9100 9101
= 9102 1
+ 9072 9098
+ 9075 9101
= 9105 9091
= 9101 1
* 5 51
* 5 9063
+ 9108 9109
* 17 51
* 17 9067
+ 9111 9112
= 9113 1
+ 5 9109
+ 17 9112
= 9116 25
+ 8958 1
* 17 9118
+ 8960 70
= 9119 9120
* 112 8
+ 148 335
= 9122 9123
all 9124
spec 74 5 1614
spec 9125 8941 9126
spec 9121 446 9127
refl 9115
law 9129
subst 9117 9109 8952 9128 9130
+ 1 9112
= 9113 9132
spec 53 5 1614
refl 9110
law 9135
subst 9133 9108 5 9134 9136
subst 9114 9115 8953 9131 9137
* 17 313
+ 9111 70
= 9139 9140
spec 9125 51 9126
spec 9141 9063 9142
subst 9107 9110 8953 9138 9143
refl 9104
law 9145
subst 9106 9098 8953 9144 9146
+ 1 9101
= 9102 9148
= 9100 1
* 1 9063
+ 52 9151
* 5 9067
+ 9108 9153
= 9154 1
+ 1 9151
+ 5 9153
= 9157 8
* 5 9118
+ 8959 59
= 9159 9160
spec 74 1 1614
spec 73 8941 9162
spec 9161 446 9163
refl 9156
law 9165
subst 9158 9151 9071 9164 9166
+ 1 9153
= 9154 9168
spec 53 1 1614
refl 9152
law 9171
subst 9169 52 1 9170 9172
subst 9155 9156 9072 9167 9173
* 5 313
+ 9108 59
= 9175 9176
spec 73 51 9162
spec 9177 9063 9178
subst 9150 9152 9072 9174 9179
refl 9099
law 9181
subst 9149 9097 9072 9180 9182
subst 9103 9104 9073 9147 9183
* 9066 1
+ 59 70
= 9185 9186
spec 80 1 1614
spec 79 5 9188
spec 9187 9064 9189
subst 9070 9099 9073 9184 9190
subst 9070 9073 8956 9096 9191
* 13 7162
* 9066 7197
= 9194 9185
= 7197 1
+ 9063 51
+ 9067 51
= 9198 1
+ 51 446
+ 8941 9200
+ 8958 313
+ 51 9118
= 9202 9203
+ 8997 8
+ 8997 1
+ 5 9206
= 9205 9207
all 9208
spec 34 8941 1614
spec 9209 51 9210
spec 9204 446 9211
+ 446 51
+ 8941 9213
+ 590 51
+ 8958 9215
= 9216 9118
+ 1 590
= 1030 9218
spec 15 446 1614
spec 9219 51 9220
refl 9214
law 9222
subst 9217 9213 9200 9221 9223
+ 9067 1
+ 8958 1030
= 9225 9226
+ 8997 5
+ 9228 1
= 9229 9205
all 9230
spec 23 8941 1614
spec 9231 446 9232
spec 9227 51 9233
subst 9199 9214 9201 9224 9234
subst 9199 9201 9064 9212 9235
s 9063
= 1 9198
+ 9063 0
s 9239
+ 9067 0
s 9241
= 9242 193
add0 9063
law 9244
refl 9240
law 9246
subst 9243 9239 9063 9245 9247
addS 9063 0
law 9249
subst 9199 9240 9237 9248 9250
refl 9197
law 9252
subst 9238 9197 9237 9251 9253
= 7197 193
= 7196 1
+ 51 127
* 9257 446
* 9200 590
= 9259 1
+ 446 8941
spec 9219 8941 9220
+ 8603 8941
* 51 590
+ 9264 8958
+ 1 8958
= 9265 9266
spec 56 446 1614
refl 9263
law 9269
subst 9267 8603 446 9268 9270
* 9200 1
* 446 1
+ 55 9273
= 9272 9274
* 2182 1
+ 55 59
= 9276 9277
all 9278
spec 80 51 1614
spec 9279 127 9280
spec 9275 446 9281
subst 9260 9263 9261 9271 9282
subst 9260 9261 9063 9262 9283
= 7196 2505
= 638 1
+ 127 51
= 1642 4254
spec 15 127 1614
spec 9288 51 9289
= 1 9213
= 9213 1
+ 127 0
s 9293
+ 446 0
s 9295
= 9296 193
add0 127
law 9298
refl 9294
law 9300
subst 9297 9293 127 9299 9301
addS 127 0
law 9303
subst 9292 9294 636 9302 9304
refl 9287
law 9306
subst 9291 9287 636 9305 9307
subst 9286 9287 9257 9290 9308
refl 7161
law 9310
subst 9285 636 9257 9309 9311
subst 9256 9258 9063 9284 9312
refl 7162
law 9314
subst 9255 7161 9063 9313 9315
subst 9196 9237 9197 9254 9316
subst 9196 9197 9064 9236 9317
refl 9193
law 9319
subst 9195 7162 9064 9318 9320
= 8923 7202
spec 8455 1 8456
refl 8919
law 9324
subst 9322 8 13 9323 9325
subst 9062 9193 9065 9321 9326
subst 9062 9065 8956 9192 9327
refl 8920
law 9329
subst 9061 8919 8956 9328 9330
subst 8951 8957 8949 9060 9331
subst 8950 8920 8949 9332 9330
+ 8946 9072
+ 2514 127
+ 8960 9335
+ 17 9336
+ 9337 9075
= 9338 1
+ 4042 8945
+ 8942 9340
+ 1 9341
+ 5 9342
+ 3680 9336
+ 8959 9344
+ 5 9345
+ 17 9346
= 9347 1
+ 5 9341
+ 1 9349
+ 17 9345
+ 5 9351
= 9352 8
= 9351 1
+ 5 9340
+ 8942 9355
+ 17 9344
+ 8959 9357
= 9358 8978
+ 17 8985
+ 3680 25
= 9360 9361
+ 5 113
= 9013 9363
all 9364
spec 34 5 1614
spec 9365 4042 9366
spec 9362 8945 9367
refl 9356
law 9369
subst 9359 9355 8947 9368 9370
+ 17 8978
+ 8959 25
= 9372 9373
spec 9365 8942 9366
spec 9374 9340 9375
subst 9354 9356 8948 9371 9376
refl 9350
law 9378
subst 9353 9349 8948 9377 9379
spec 9365 1 9366
spec 32 9341 9381
subst 9348 9350 8949 9380 9382
+ 8945 9072
+ 5 9384
+ 9336 9075
+ 17 9386
= 9387 25
= 9386 1
+ 4042 8944
+ 8942 9390
+ 1 9391
+ 8943 9392
+ 3680 9335
+ 8959 9394
+ 5 9395
+ 8960 9396
= 9397 1
+ 8943 9391
+ 1 9399
+ 8960 9395
+ 5 9401
= 9402 8
= 9401 1
+ 8943 9390
+ 8942 9405
+ 8960 9394
+ 8959 9407
= 9408 8978
+ 8960 8985
+ 8960 1
+ 3680 9411
= 9410 9412
+ 8998 1
+ 5 9414
= 9001 9415
all 9416
spec 34 8943 1614
spec 9417 4042 9418
spec 9413 8944 9419
refl 9406
law 9421
subst 9409 9405 9340 9420 9422
+ 8960 8978
+ 8959 9411
= 9424 9425
spec 9417 8942 9418
spec 9426 9390 9427
subst 9404 9406 9341 9423 9428
refl 9400
law 9430
subst 9403 9399 9341 9429 9431
+ 8960 8
+ 5 9411
= 9433 9434
spec 9417 1 9418
spec 9435 9391 9436
subst 9398 9400 9342 9432 9437
+ 8944 9072
+ 8943 9439
+ 9335 9075
+ 8960 9441
= 9442 9411
= 9441 1
+ 4042 112
+ 8942 9445
+ 1 9446
+ 2512 9447
+ 3680 127
+ 8959 9449
+ 5 9450
+ 2514 9451
= 9452 1
+ 2512 9446
+ 1 9454
+ 2514 9450
+ 5 9456
= 9457 8
= 9456 1
+ 2512 9445
+ 8942 9460
+ 2514 9449
+ 8959 9462
= 9463 8978
+ 2514 8985
+ 3680 8994
= 9465 9466
* 112 597
+ 9468 8
+ 9468 1
+ 5 9470
= 9469 9471
all 9472
spec 34 2512 1614
spec 9473 4042 9474
spec 9467 112 9475
refl 9461
law 9477
subst 9464 9460 9390 9476 9478
+ 2514 8978
+ 8959 8994
= 9480 9481
spec 9473 8942 9474
spec 9482 9445 9483
subst 9459 9461 9391 9479 9484
refl 9455
law 9486
subst 9458 9454 9391 9485 9487
+ 2514 8
+ 5 8994
= 9489 9490
spec 9473 1 9474
spec 9491 9446 9492
subst 9453 9455 9392 9488 9493
+ 112 9072
+ 2512 9495
+ 127 9075
+ 2514 9497
= 9498 8994
= 9497 1
+ 112 9071
+ 1 9501
+ 127 9074
+ 5 9503
= 9504 8
= 9503 1
+ 112 4042
+ 8942 9507
+ 127 3680
+ 8959 9509
= 9510 8978
= 128 4249
spec 15 112 1614
spec 9512 4042 9513
refl 9508
law 9515
subst 9511 9507 9445 9514 9516
+ 127 8978
+ 8959 128
= 9518 9519
+ 446 8
+ 5 1642
= 9521 9522
all 9523
spec 34 112 1614
spec 9524 8942 9525
spec 9520 4042 9526
subst 9506 9508 9446 9517 9527
refl 9502
law 9529
subst 9505 9501 9446 9528 9530
+ 127 8
+ 5 128
= 9532 9533
spec 9524 1 9525
spec 9534 9071 9535
subst 9500 9502 9447 9531 9536
refl 9496
law 9538
subst 9499 9495 9447 9537 9539
+ 9335 1
+ 2514 128
= 9541 9542
+ 9468 5
+ 9544 1
= 9545 9469
all 9546
spec 23 2512 1614
spec 9547 112 9548
spec 9543 9072 9549
subst 9444 9496 9448 9540 9550
subst 9444 9448 9392 9494 9551
refl 9440
law 9553
subst 9443 9439 9392 9552 9554
+ 9336 1
+ 8960 9541
= 9556 9557
spec 9003 8944 9004
spec 9558 9072 9559
subst 9389 9440 9393 9555 9560
subst 9389 9393 9342 9438 9561
refl 9385
law 9563
subst 9388 9384 9342 9562 9564
+ 9337 1
+ 17 9556
= 9566 9567
spec 9015 8945 9016
spec 9568 9072 9569
subst 9339 9385 9343 9565 9570
subst 9339 9343 8949 9383 9571
+ 8946 7754
+ 9337 8933
= 9574 9566
= 8933 1
* 9064 1
* 9068 5
= 9578 1
* 9063 1
+ 55 9580
* 9067 5
+ 244 9582
= 9583 1
+ 1 9580
+ 5 9582
= 9586 8
= 9582 1
* 8941 1
+ 9589 9273
* 8958 5
+ 9591 3688
= 9592 1
+ 8942 9273
+ 8959 3688
= 9595 8978
spec 2506 1 2507
refl 9594
law 9598
subst 9596 9273 4042 9597 9599
+ 1 3688
= 9592 9601
= 9591 1
* 127 4042
* 446 3680
= 9605 1
* 1 127
* 9607 446
* 2512 1
* 5 9273
= 9609 9610
spec 86 1 1614
spec 85 127 9612
spec 9611 446 9613
* 127 1
* 9615 446
* 2525 590
= 9617 2505
= 9273 4042
spec 66 127 1614
spec 9619 1 9620
refl 9616
law 9622
subst 9618 9615 9607 9621 9623
= 1 9617
* 2525 1
* 446 59
= 9626 9627
* 3688 1
* 590 59
= 9629 9630
all 9631
spec 86 127 1614
spec 9632 1 9633
spec 9628 446 9634
subst 9625 9616 9604 9635 9623
subst 9606 9616 9608 9624 9636
subst 9606 9608 8942 9614 9637
* 127 9273
* 446 3688
= 9640 9273
refl 9639
law 9642
subst 9641 9273 4042 9597 9643
* 8958 1
* 446 2478
= 9645 9646
spec 9632 446 9633
spec 9647 1 9648
subst 9603 9639 9604 9644 9649
subst 9603 9604 8942 9638 9650
refl 9590
law 9652
subst 9602 9589 8942 9651 9653
subst 9593 9594 9071 9600 9654
* 9067 1
+ 9645 2478
= 9656 9657
* 9228 1
* 8997 1
+ 9660 59
= 9659 9661
all 9662
spec 80 8941 1614
spec 9663 446 9664
spec 9658 1 9665
subst 9588 9590 9071 9655 9666
refl 9585
law 9668
subst 9587 9580 9071 9667 9669
+ 1 9582
= 9583 9671
spec 56 1 1614
refl 9581
law 9674
subst 9672 55 1 9673 9675
subst 9584 9585 9072 9670 9676
* 9068 1
+ 55 9656
= 9678 9679
spec 9279 9063 9280
spec 9680 1 9681
subst 9579 9581 9072 9677 9682
= 8933 64
subst 9684 7162 9064 9318 8936
subst 9576 9577 9072 9683 9685
refl 9573
law 9687
subst 9575 7754 9072 9686 9688
+ 1 8933
= 8939 9690
= 8930 1
= 8930 4249
= 8929 1
= 8929 70
refl 8926
law 9696
subst 9695 7162 9064 9318 9697
subst 9694 9098 8953 9144 9698
refl 8927
law 9700
subst 9693 8926 8953 9699 9701
subst 9692 8981 8946 9019 9702
+ 8927 7754
refl 9704
law 9705
subst 9691 8927 8946 9703 9706
subst 8940 9573 9334 9689 9707
subst 8940 9334 8949 9572 9708
subst 8940 8949 8920 9333 9709
subst 8932 7754 17 8938 9710
subst 8925 8927 590 8928 9711
mp 8921 8922 9712
intro 9713
mp 8918 1614 9714
intro 9715
gen 9716
mp 8913 1614 9717
intro 9718
dne 9719
mp 8910 1614 9720
intro 9721
gen 9722
mp 543 8905 9723
intro 9724
dne 9725
mp 557 8899 9726
intro 9727
intro 9728
intro 9729
gen 9730
gen 9731
gen 9732
gen 9733
gen 9734
mp 567 8892 9735
intro 9736
+ 3922 17
* 741 9738
+ 112 9739
= 9740 1
* 5 112
* 1 9742
* 1 2497
* 112 112
* 17 9745
* 1 9746
+ 17 2497
+ 5 9748
+ 9747 9749
+ 9744 9750
+ 9743 9751
+ 64 9752
* 5 9738
+ 9754 112
* 9755 636
+ 9756 17
= 1 9757
= 9757 1
+ 9747 9748
+ 9744 9760
+ 9743 9761
+ 64 9762
+ 9763 5
* 17 127
* 5 9765
* 112 127
* 5 9767
* 127 127
* 112 9769
* 5 9770
+ 112 9767
+ 9771 9772
+ 9768 9773
+ 9766 9774
+ 2495 9775
+ 9776 17
= 9777 1
+ 9762 5
+ 64 9779
+ 9775 17
+ 2495 9781
+ 2495 1
= 9782 9783
= 9781 1
+ 9761 5
+ 9743 9786
+ 9774 17
+ 9766 9788
+ 9766 1
= 9789 9790
= 9788 1
+ 9760 5
+ 9744 9793
+ 9773 17
+ 9768 9795
+ 9768 1
= 9796 9797
= 9795 1
+ 9748 5
+ 9747 9800
+ 9772 17
+ 9771 9802
+ 9771 1
= 9803 9804
= 9802 1
+ 5 2497
+ 17 9807
+ 112 25
+ 17 113
= 9809 9810
all 9534
spec 34 17 1614
spec 9812 5 9813
spec 9811 2497 9814
+ 2497 5
+ 17 9816
+ 9767 17
+ 112 9818
= 9819 113
+ 9767 1
+ 1 9767
= 9821 9822
spec 15 2497 1614
spec 9823 5 9824
refl 9817
law 9826
subst 9820 9816 9807 9825 9827
+ 9772 1
+ 112 9821
= 9829 9830
+ 6669 1
= 9832 9532
all 9833
spec 23 17 1614
spec 9834 2497 9835
spec 9831 5 9836
subst 9806 9817 9808 9828 9837
subst 9806 9808 9749 9815 9838
refl 9801
law 9840
subst 9805 9800 9749 9839 9841
+ 9773 1
+ 9771 9829
= 9843 9844
* 446 446
* 127 9846
* 17 9847
+ 9848 5
+ 9849 1
+ 9848 8
= 9850 9851
all 9852
spec 23 9747 1614
spec 9853 9748 9854
spec 9845 5 9855
subst 9799 9801 9750 9842 9856
refl 9794
law 9858
subst 9798 9793 9750 9857 9859
+ 9774 1
+ 9768 9843
= 9861 9862
* 17 8941
+ 9864 5
+ 9865 1
+ 9864 8
= 9866 9867
all 9868
spec 23 9744 1614
spec 9869 9760 9870
spec 9863 5 9871
subst 9792 9794 9751 9860 9872
refl 9787
law 9874
subst 9791 9786 9751 9873 9875
+ 9775 1
+ 9766 9861
= 9877 9878
* 112 446
* 17 9880
+ 9881 5
+ 9882 1
+ 9881 8
= 9883 9884
all 9885
spec 23 9743 1614
spec 9886 9761 9887
spec 9879 5 9888
subst 9785 9787 9752 9876 9889
refl 9780
law 9891
subst 9784 9779 9752 9890 9892
+ 9776 1
+ 2495 9877
= 9894 9895
+ 9816 1
+ 2497 8
= 9897 9898
all 9899
spec 23 64 1614
spec 9900 9762 9901
spec 9896 5 9902
subst 9778 9780 9753 9893 9903
= 9757 42
= 9756 1
+ 9744 17
+ 64 9907
+ 51 112
* 9908 9909
+ 9768 112
+ 2495 9911
* 9912 9257
= 9913 1
+ 64 9743
+ 9915 9761
+ 2495 9766
+ 9917 1
+ 2495 9790
= 9918 9919
spec 9900 9743 9901
spec 9920 9761 9921
* 64 9909
* 9907 9909
+ 9923 9924
* 2495 9257
* 9911 9257
+ 9926 9927
= 9928 1
+ 9915 9924
+ 9917 9927
= 9931 9918
= 9927 1
+ 9744 9747
+ 9934 9748
+ 9768 9771
+ 9936 1
+ 9768 9804
= 9937 9938
spec 9869 9747 9870
spec 9939 9748 9940
* 9744 9909
* 17 9909
+ 9942 9943
* 9768 9257
* 112 9257
+ 9945 9946
= 9947 1
+ 9934 9943
+ 9936 9946
= 9950 9937
= 9946 1
+ 9111 2497
* 112 51
+ 9954 9767
= 9955 9822
spec 53 17 1614
refl 9953
law 9958
subst 9956 9111 17 9957 9959
* 112 313
+ 9954 335
= 9961 9962
* 127 8
* 127 5
+ 9965 9615
= 9964 9966
all 9967
spec 74 17 1614
spec 9968 51 9969
spec 9963 112 9970
subst 9952 9953 9748 9960 9971
refl 9949
law 9973
subst 9951 9943 9748 9972 9974
+ 1 9946
= 9947 9976
= 9945 1
* 9744 51
* 9744 112
+ 9979 9980
* 9768 51
* 9768 127
+ 9982 9983
= 9984 1
+ 9744 9980
+ 9768 9983
= 9987 9797
= 9983 1
* 2497 112
* 1 9990
* 9767 127
* 5 9992
= 9993 59
* 9767 1
* 112 9615
= 9995 9996
* 9965 1
* 127 59
= 9998 9999
all 10000
spec 86 17 1614
spec 10001 112 10002
spec 9997 112 10003
refl 9991
law 10005
subst 9994 9990 9746 10004 10006
* 9768 1
* 5 9995
= 10008 10009
spec 85 2497 9612
spec 10010 112 10011
subst 9989 9991 9747 10007 10012
refl 9986
law 10014
subst 9988 9980 9747 10013 10015
+ 1 9983
= 9984 10017
spec 53 9744 1614
refl 9981
law 10020
subst 10018 9979 9744 10019 10021
subst 9985 9986 9934 10016 10022
* 9768 313
+ 9982 10008
= 10024 10025
* 9864 8
* 9864 5
* 9864 1
+ 10028 10029
= 10027 10030
all 10031
spec 74 9744 1614
spec 10032 51 10033
spec 10026 112 10034
subst 9978 9981 9934 10023 10035
refl 9944
law 10037
subst 9977 9942 9934 10036 10038
subst 9948 9949 9935 9975 10039
* 9911 1
+ 10008 335
= 10041 10042
* 9865 1
+ 10029 59
= 10044 10045
all 10046
spec 80 9744 1614
spec 10047 17 10048
spec 10043 9909 10049
subst 9933 9944 9935 10040 10050
subst 9933 9935 9761 9941 10051
refl 9930
law 10053
subst 9932 9924 9761 10052 10054
+ 1 9927
= 9928 10056
= 9926 1
* 64 51
* 64 112
+ 10059 10060
* 2495 51
* 2495 127
+ 10062 10063
= 10064 1
+ 64 10060
+ 2495 10063
= 10067 9783
* 2495 1
* 5 70
= 10069 10070
spec 85 5 9612
spec 10071 112 10072
refl 10066
law 10074
subst 10068 10060 9743 10073 10075
+ 1 10063
= 10064 10077
spec 53 64 1614
refl 10061
law 10080
subst 10078 10059 64 10079 10081
subst 10065 10066 9915 10076 10082
* 2495 313
+ 10062 10069
= 10084 10085
* 2497 8
* 2497 5
+ 10088 2561
= 10087 10089
all 10090
spec 74 64 1614
spec 10091 51 10092
spec 10086 112 10093
subst 10058 10061 9915 10083 10094
refl 9925
law 10096
subst 10057 9923 9915 10095 10097
subst 9929 9930 9916 10055 10098
* 9912 1
+ 10069 10041
= 10100 10101
* 9816 1
+ 2561 59
= 10103 10104
all 10105
spec 80 64 1614
spec 10106 9907 10107
spec 10102 9909 10108
subst 9914 9925 9916 10099 10109
subst 9914 9916 9763 9922 10110
* 9908 380
* 9912 636
= 10113 10100
= 636 1
+ 112 51
spec 9512 51 9513
= 1 9287
= 9287 1
+ 112 0
s 10120
= 9294 193
add0 112
law 10123
refl 10121
law 10125
subst 10122 10120 112 10124 10126
addS 112 0
law 10128
subst 10119 10121 380 10127 10129
refl 10116
law 10131
subst 10118 10116 380 10130 10132
subst 10115 10116 9909 10117 10133
refl 10112
law 10135
subst 10114 380 9909 10134 10136
* 1 636
= 9756 10138
= 9755 1
+ 64 9744
+ 10141 17
+ 2495 9768
+ 10143 1
+ 2495 9797
= 10144 10145
spec 9900 9744 9901
spec 10146 17 10147
= 9755 2259
= 9754 1
* 1 9807
* 5 25
+ 2495 59
= 10152 10153
spec 73 5 9162
spec 10154 2497 10155
= 9754 59
= 9738 1
= 9738 42
= 9615 9607
spec 66 112 1614
spec 10160 17 10161
refl 523
law 10163
subst 10159 430 2497 10162 10164
subst 10158 9816 9807 9825 10165
refl 526
law 10167
subst 10157 523 9807 10166 10168
subst 10150 10151 10141 10156 10169
refl 527
law 10171
subst 10149 526 10141 10170 10172
subst 10140 10142 9908 10148 10173
refl 528
law 10175
subst 10139 527 9908 10174 10176
subst 9906 10112 9910 10137 10177
subst 9906 9910 9763 10111 10178
refl 529
law 10180
subst 9905 528 9763 10179 10181
subst 9759 9764 9753 9904 10182
subst 9758 529 9753 10183 10181
+ 9747 9807
+ 9744 10185
+ 9743 10186
+ 64 10187
+ 17 10188
+ 17 9767
+ 9771 10190
+ 9768 10191
+ 9766 10192
+ 2495 10193
+ 112 10194
= 10195 1
+ 17 10187
+ 64 10197
+ 112 10193
+ 2495 10199
= 10200 9783
= 10199 1
+ 17 10186
+ 9743 10203
+ 112 10192
+ 9766 10205
= 10206 9790
= 10205 1
+ 17 10185
+ 9744 10209
+ 112 10191
+ 9768 10211
= 10212 9797
= 10211 1
+ 9747 9808
+ 112 10190
+ 9771 10216
= 10217 9804
refl 10215
law 10219
subst 10218 9808 9749 9815 10220
+ 112 9804
+ 9771 113
= 10222 10223
spec 9812 9747 9813
spec 10224 9807 10225
subst 10214 10215 9750 10221 10226
refl 10210
law 10228
subst 10213 10209 9750 10227 10229
+ 112 9797
+ 9768 113
= 10231 10232
spec 9812 9744 9813
spec 10233 10185 10234
subst 10208 10210 9751 10230 10235
refl 10204
law 10237
subst 10207 10203 9751 10236 10238
+ 112 9790
+ 9766 113
= 10240 10241
spec 9812 9743 9813
spec 10242 10186 10243
subst 10202 10204 9752 10239 10244
refl 10198
law 10246
subst 10201 10197 9752 10245 10247
+ 112 9783
+ 2495 113
= 10249 10250
spec 9812 64 9813
spec 10251 10187 10252
subst 10196 10198 9753 10248 10253
= 9740 113
= 9739 1
+ 1 2529
+ 51 10257
* 10258 9807
* 5 127
+ 5 10260
+ 51 10261
* 10262 10190
= 10263 1
+ 9743 9934
+ 64 10265
+ 9807 10266
+ 9766 9936
+ 2495 10268
+ 10190 10269
= 10270 1
+ 9747 2497
+ 9744 10272
+ 9743 10273
+ 64 10274
+ 5 10275
+ 9771 9767
+ 9768 10277
+ 9766 10278
+ 2495 10279
+ 17 10280
= 10281 1
+ 5 10274
+ 64 10283
+ 17 10279
+ 2495 10285
= 10286 9783
= 10285 1
+ 5 10273
+ 9743 10289
+ 17 10278
+ 9766 10291
= 10292 9790
= 10291 1
+ 5 10272
+ 9744 10295
+ 17 10277
+ 9768 10297
= 10298 9797
+ 17 9804
+ 9771 25
= 10300 10301
spec 9365 9747 9366
spec 10302 2497 10303
refl 10296
law 10305
subst 10299 10295 10185 10304 10306
+ 17 9797
+ 9768 25
= 10308 10309
spec 9365 9744 9366
spec 10310 10272 10311
subst 10294 10296 10186 10307 10312
refl 10290
law 10314
subst 10293 10289 10186 10313 10315
+ 17 9790
+ 9766 25
= 10317 10318
spec 9365 9743 9366
spec 10319 10273 10320
subst 10288 10290 10187 10316 10321
refl 10284
law 10323
subst 10287 10283 10187 10322 10324
+ 17 9783
+ 2495 25
= 10326 10327
spec 9365 64 9366
spec 10328 10274 10329
subst 10282 10284 10188 10325 10330
+ 2497 10266
+ 5 10332
+ 9767 10269
+ 17 10334
= 10335 25
= 10334 1
+ 2497 10265
+ 64 10338
+ 9767 10268
+ 2495 10340
= 10341 9783
= 10340 1
+ 2497 9934
+ 9743 10344
+ 9767 9936
+ 9766 10346
= 10347 9790
= 10346 1
+ 2497 9747
+ 9744 10350
+ 9767 9771
+ 9768 10352
= 10353 9797
spec 9823 9747 9824
refl 10351
law 10356
subst 10354 10350 10272 10355 10357
+ 9767 9797
+ 9768 9821
= 10359 10360
+ 8941 8
+ 8941 1
+ 5 10363
= 10362 10364
all 10365
spec 34 2497 1614
spec 10366 9744 10367
spec 10361 9747 10368
subst 10349 10351 10273 10358 10369
refl 10345
law 10371
subst 10348 10344 10273 10370 10372
+ 9767 9790
+ 9766 9821
= 10374 10375
spec 10366 9743 10367
spec 10376 9934 10377
subst 10343 10345 10274 10373 10378
refl 10339
law 10380
subst 10342 10338 10274 10379 10381
+ 9767 9783
+ 2495 9821
= 10383 10384
spec 10366 64 10367
spec 10385 10265 10386
subst 10337 10339 10275 10382 10387
refl 10333
law 10389
subst 10336 10332 10275 10388 10390
+ 10190 1
+ 17 9821
= 10392 10393
spec 9015 2497 9016
spec 10394 10266 10395
subst 10271 10333 10276 10391 10396
subst 10271 10276 10188 10331 10397
* 51 9807
* 10257 9807
+ 10399 10400
* 51 10190
* 10261 10190
+ 10402 10403
= 10404 1
+ 9807 10400
+ 10190 10403
= 10407 10392
= 10403 1
+ 9743 9747
+ 10141 10410
+ 9766 9771
+ 10143 10412
= 10413 1
+ 9744 10410
+ 64 10415
+ 9768 10412
+ 2495 10417
= 10418 9783
+ 9768 9790
+ 9766 9797
= 10420 10421
+ 9864 1
+ 5 10423
= 9867 10424
all 10425
spec 34 9744 1614
spec 10426 9743 10427
spec 10422 9747 10428
refl 10416
law 10430
subst 10419 10415 10265 10429 10431
spec 10146 10410 10147
subst 10414 10416 10266 10432 10433
* 2529 9807
+ 10151 10435
* 5 10190
* 10260 10190
+ 10437 10438
= 10439 1
+ 10141 10435
+ 10143 10438
= 10442 10144
= 10438 1
* 2529 5
* 2529 2497
+ 10445 10446
* 10260 17
* 10260 9767
+ 10448 10449
= 10450 1
+ 9743 10446
+ 9766 10449
= 10453 9790
= 10449 1
* 112 2497
* 1 10456
* 127 9767
* 5 10458
= 10459 59
= 10458 1
* 430 112
* 3922 127
= 10463 9607
refl 10462
law 10465
subst 10464 430 2497 10162 10466
= 1 10463
* 3922 1
* 127 335
= 10469 10470
all 9628
spec 86 112 1614
spec 10472 17 10473
spec 10471 112 10474
subst 10468 10462 10456 10475 10466
subst 10461 10462 9990 10467 10476
subst 10461 9990 9746 10004 10477
refl 10457
law 10479
subst 10460 10456 9746 10478 10480
* 10260 1
* 5 9615
= 10482 10483
spec 85 112 9612
spec 10484 2497 10485
subst 10455 10457 9747 10481 10486
refl 10452
law 10488
subst 10454 10446 9747 10487 10489
+ 1 10449
= 10450 10491
= 10448 1
* 1 148
* 5 146
= 10495 59
spec 10160 5 10161
refl 10494
law 10498
subst 10496 148 9742 10497 10499
spec 10484 5 10485
subst 10493 10494 9743 10500 10501
refl 10447
law 10503
subst 10492 10445 9743 10502 10504
subst 10451 10452 10410 10490 10505
* 10260 25
+ 10448 10482
= 10507 10508
* 2490 8
* 2490 5
* 2490 1
+ 10511 10512
= 10510 10513
all 10514
spec 74 2529 1614
spec 10515 5 10516
spec 10509 2497 10517
subst 10444 10447 10410 10506 10518
refl 10441
law 10520
subst 10443 10435 10410 10519 10521
+ 1 10438
= 10439 10523
refl 10436
law 10525
subst 10524 10151 10141 10156 10526
subst 10440 10441 10411 10522 10527
* 10261 1
+ 59 10482
= 10529 10530
spec 79 2529 9188
spec 10531 9807 10532
subst 10409 10436 10411 10528 10533
subst 10409 10411 10266 10434 10534
refl 10406
law 10536
subst 10408 10400 10266 10535 10537
+ 1 10403
= 10404 10539
= 10402 1
* 51 2497
+ 244 10542
* 51 9767
+ 4860 10544
= 10545 1
+ 5 10542
+ 17 10544
= 10548 25
spec 56 2497 1614
refl 10547
law 10551
subst 10549 10542 2497 10550 10552
+ 1 10544
= 10545 10554
spec 56 5 1614
refl 10543
law 10557
subst 10555 244 5 10556 10558
subst 10546 10547 9807 10553 10559
* 51 25
+ 4860 55
= 10561 10562
* 51 8
+ 244 55
= 10564 10565
all 10566
spec 74 51 1614
spec 10567 5 10568
spec 10563 2497 10569
subst 10541 10543 9807 10560 10570
refl 10401
law 10572
subst 10540 10399 9807 10571 10573
subst 10405 10406 10267 10538 10574
* 10262 1
+ 55 10529
= 10576 10577
spec 9279 10257 9280
spec 10578 9807 10579
subst 10264 10401 10267 10575 10580
subst 10264 10267 10188 10398 10581
* 10258 523
* 10262 9738
= 10584 10576
refl 10583
law 10586
subst 10585 523 9807 10166 10587
* 1 9738
= 9739 10589
= 741 1
+ 10257 51
+ 10261 51
= 10593 1
+ 51 2529
+ 1 10595
+ 5 313
+ 51 8
= 10597 10598
spec 34 1 1614
spec 33 51 10600
spec 10599 2529 10601
+ 2529 51
+ 1 10603
+ 10260 51
+ 5 10605
= 10606 8
+ 10260 1
+ 1 10260
= 10608 10609
spec 15 2529 1614
spec 10610 51 10611
refl 10604
law 10613
subst 10607 10603 10595 10612 10614
+ 10261 1
+ 5 10608
= 10616 10617
spec 22 2529 9057
spec 10618 51 10619
subst 10594 10604 10596 10615 10620
subst 10594 10596 10258 10602 10621
s 10257
= 1 10593
+ 10257 0
s 10625
+ 10261 0
s 10627
= 10628 193
add0 10257
law 10630
refl 10626
law 10632
subst 10629 10625 10257 10631 10633
addS 10257 0
law 10635
subst 10594 10626 10623 10634 10636
refl 10592
law 10638
subst 10624 10592 10623 10637 10639
= 741 193
= 643 1
* 9909 1
* 9257 5
= 10644 1
+ 55 335
+ 244 9965
= 10647 1
+ 1 335
+ 5 9965
= 10650 8
spec 10160 1 10161
refl 10649
law 10653
subst 10651 335 2529 10652 10654
+ 1 9965
= 10647 10656
refl 10646
law 10658
subst 10657 55 1 9673 10659
subst 10648 10649 10257 10655 10660
* 9257 1
+ 55 9615
= 10662 10663
spec 9279 112 9280
spec 10664 1 10665
subst 10645 10646 10257 10661 10666
= 643 64
refl 385
law 10669
subst 10668 380 9909 10134 10670
subst 10642 10643 10257 10667 10671
refl 522
law 10673
subst 10641 385 10257 10672 10674
subst 10591 10623 10592 10640 10675
subst 10591 10592 10258 10622 10676
refl 524
law 10678
subst 10590 522 10258 10677 10679
subst 10256 10583 10259 10588 10680
subst 10256 10259 10188 10582 10681
refl 525
law 10683
subst 10255 524 10188 10682 10684
subst 9741 10189 9753 10254 10685
subst 9741 9753 529 10184 10686
gen 10687
gen 10688
gen 10689
gen 10690
mp 534 9737 10691
intro 10692
imp 501 8482
all 10694
imp 10695 89
all 10696
imp 10697 89
imp 204 10698
all 10699
spec 10699 1 1614
spec 92 1 1614
mp 92 10701 10702
intro 10703
imp 384 8482
all 10705
imp 10706 89
all 10707
imp 10708 89
imp 234 10709
imp 10699 10710
all 10711
= 7 0
imp 10713 89
all 10714
imp 10715 89
imp 10716 512
all 10717
imp 10718 89
all 10719
imp 10720 89
imp 97 10721
ind 10699
* 6 112
s 10724
* 10725 1
* 264 0
s 10727
= 10726 10728
imp 10729 89
all 10730
imp 10731 89
imp 10716 10732
all 10733
spec 10719 0 1614
spec 181 1 1614
imp 97 186
imp 262 10737
imp 108 4972
imp 1267 10739
all 10740
spec 125 193 1614
spec 10741 0 10742
spec 10738 1 10743
mp 10716 10744 1614
spec 97 1 1614
mp 97 10745 10746
mp 180 10736 10747
intro 10748
dne 10749
intro 10750
gen 10751
mp 10734 10735 10752
intro 10753
intro 10754
mp 10722 10723 10755
spec 7713 5 7714
mp 102 10757 7716
mp 234 10758 1614
mp 204 1614 10759
= 7 636
imp 10761 89
all 10762
imp 10763 89
* 7197 17
s 10765
= 8492 10766
imp 10767 89
all 10768
imp 10769 89
imp 10764 10770
all 10771
imp 10772 89
all 10773
imp 10774 89
* 462 5
= 10776 8691
imp 10777 89
all 10778
imp 10779 89
imp 10780 89
all 10781
= 113 112
imp 10783 89
all 10784
imp 10785 89
* 592 5
= 10787 8702
imp 10788 89
all 10789
imp 10790 89
imp 10791 89
all 10792
imp 10793 89
imp 1471 10794
imp 8639 10795
imp 7195 10796
imp 7188 10797
imp 6749 7245
imp 326 10799
all 10800
* 760 5
s 8727
= 10802 10803
imp 10804 89
all 10805
imp 10806 89
imp 10807 89
all 10808
imp 10809 89
imp 234 10810
imp 7326 10811
imp 10801 10812
imp 7241 10813
all 10814
= 313 597
imp 10816 89
all 10817
imp 10818 89
= 59 765
imp 10820 89
all 10821
imp 10822 89
imp 445 10823
imp 326 10824
all 10825
* 793 5
* 6460 1
s 10828
= 10827 10829
imp 10830 89
all 10831
imp 10832 89
imp 10833 89
all 10834
imp 10835 89
imp 234 10836
imp 457 10837
imp 10826 10838
imp 10819 10839
all 10840
all 10841
spec 478 112 1614
spec 10842 17 10843
spec 10815 17 10844
spec 10798 5 10845
mp 441 10846 1614
mp 453 10847 1614
spec 92 17 1614
mp 10786 10848 10849
mp 815 10850 1614
= 7 638
imp 10852 89
all 10853
imp 10854 89
* 8832 17
s 10856
= 8860 10857
imp 10858 89
all 10859
imp 10860 89
imp 10855 10861
all 10862
imp 10863 89
all 10864
imp 10865 89
= 7 848
imp 10867 89
all 10868
imp 10869 89
* 7466 1
* 7497 17
s 10872
= 10871 10873
imp 10874 89
all 10875
imp 10876 89
imp 10870 10877
all 10878
imp 10879 89
all 10880
imp 10881 89
* 127 10857
+ 10883 17
* 8832 10884
s 10885
= 8860 10886
imp 10887 89
all 10888
imp 10889 89
imp 10855 10890
all 10891
* 17 8691
+ 10893 1
spec 10880 10894 1614
* 793 1
= 10896 5
imp 10897 89
all 10898
imp 10899 89
s 8933
* 8541 10901
* 112 10901
+ 10903 5
* 7197 10904
s 10905
= 1 10886
* 8832 1
s 10908
* 127 10909
+ 10910 1
* 8832 10911
s 10912
* 8834 10909
= 10913 10914
* 7497 1
s 10916
* 5 10917
+ 10918 1
* 7497 10919
s 10920
* 7497 5
s 10922
* 10923 10917
= 10921 10924
all 10925
spec 489 7197 1614
spec 10926 112 10927
spec 10915 5 10928
refl 10906
law 10930
subst 10907 10906 10902 10929 10931
= 1 127
imp 10933 89
* 8834 10857
= 8860 10935
imp 10936 89
all 10937
imp 10938 89
* 7497 446
s 10940
= 10896 10941
imp 10942 89
all 10943
imp 10944 89
* 10941 5
= 10896 10946
imp 10947 89
all 10948
imp 10949 89
imp 10945 10950
= 8784 17
imp 10952 89
all 10953
imp 10954 89
= 8784 69
imp 10956 89
all 10957
imp 10958 89
imp 10955 10959
all 10960
* 193 590
s 10962
spec 346 10963 1614
spec 10961 8541 10964
spec 10951 10901 10965
= 10871 10941
imp 10967 89
all 10968
imp 10969 89
imp 1906 10970
spec 10971 1 1614
spec 210 1 1614
spec 209 127 10973
spec 349 1 1614
spec 348 127 10975
mp 10855 10976 1614
mp 2279 10974 10977
mp 10934 10978 1614
mp 1851 10972 10979
mp 8864 10966 10980
mp 10939 1614 10981
intro 10982
* 7497 112
s 10984
* 10941 10985
= 10871 10986
imp 10987 89
all 10988
imp 10989 89
subst 2300 1 127 1614 2309
* 848 765
s 10992
* 10993 1
= 10994 5
imp 10995 89
all 10996
imp 10997 89
* 10901 8541
= 1 10935
* 8834 1
* 1 8834
= 11001 11002
spec 66 8541 1614
spec 11003 10901 11004
refl 10902
law 11006
subst 11000 10902 10999 11005 11007
* 6430 1
= 11009 10857
imp 11010 89
all 11011
imp 11012 89
= 10994 10985
imp 11014 89
all 11015
imp 11016 89
* 10985 5
= 10994 11018
imp 11019 89
all 11020
imp 11021 89
imp 11017 11022
* 1022 798
s 11024
* 11025 1
= 11026 17
imp 11027 89
all 11028
imp 11029 89
= 11026 69
imp 11031 89
all 11032
imp 11033 89
imp 11030 11034
all 11035
spec 346 6401 1614
spec 11036 10901 11037
spec 11023 8541 11038
* 6401 17
= 11040 10901
spec 11011 17 1614
mp 11041 11042 1614
intro 11043
mp 11013 11039 11044
subst 10998 10999 10902 11008 11045
subst 10990 127 1 10991 11046
mp 10939 1614 11047
intro 11048
mp 10934 10983 11049
intro 11050
dne 11051
subst 10900 10902 10906 10932 11052
intro 11053
gen 11054
mp 10892 10895 11055
intro 11056
mp 10882 1614 11057
intro 11058
gen 11059
mp 10779 1614 11060
intro 11061
dne 11062
mp 10866 1614 11063
intro 11064
gen 11065
mp 10782 10851 11066
intro 11067
dne 11068
mp 10775 1614 11069
intro 11070
gen 11071
mp 10697 10760 11072
intro 11073
dne 11074
intro 11075
intro 11076
gen 11077
mp 10712 10756 11078
mp 10700 10704 11079
intro 11080
intro 11081
gen 11082
gen 11083
mp 521 10693 11084
intro 11085
s 148
* 17 11087
+ 11088 5
* 112 11089
s 11090
= 11091 1
* 17 17
* 5 11093
* 1 11094
* 1 17
+ 11096 2495
+ 11095 11097
+ 51 11098
s 430
* 11100 11087
= 1 11101
= 11101 1
+ 51 2495
+ 51 11096
* 11104 11105
+ 51 2497
+ 51 9742
* 11107 11108
= 11109 1
+ 11095 2495
+ 11105 11111
* 5 9746
+ 11113 2497
+ 11108 11114
= 11115 1
+ 11096 11111
+ 51 11117
+ 9742 11114
+ 51 11119
= 11120 313
+ 11113 1
+ 9742 11122
+ 9742 1
+ 11113 11124
= 11123 11125
+ 9765 8
+ 9765 1
+ 5 11128
= 11127 11129
all 11130
spec 34 11096 1614
spec 11131 11095 11132
spec 11126 2495 11133
refl 11118
law 11135
subst 11121 11117 11098 11134 11136
+ 11108 1
+ 51 11124
= 11138 11139
+ 2182 1
= 11141 10598
all 11142
spec 23 51 1614
spec 11143 11096 11144
spec 11140 11111 11145
subst 11116 11118 11099 11137 11146
* 51 11105
* 2495 11105
+ 11148 11149
* 51 11108
* 2497 11108
+ 11151 11152
= 11153 1
+ 11105 11149
+ 11108 11152
= 11156 11138
= 11152 1
+ 2495 11095
+ 2497 1
+ 1 2497
= 11160 11161
spec 15 2495 1614
spec 11162 11095 11163
* 2495 11096
+ 10062 11165
* 2497 51
* 2497 9742
+ 11167 11168
= 11169 1
+ 2495 11165
+ 2497 11168
= 11172 11160
= 11168 1
* 1 11093
* 5 11175
* 5 9745
* 17 11177
= 11178 1
* 64 11093
spec 10071 11093 10072
* 59 11093
* 69 9745
* 1 9745
= 11183 11184
= 70 11096
spec 66 5 1614
spec 11186 1 11187
refl 11182
law 11189
subst 11185 59 64 11188 11190
= 1 11183
spec 2521 1 2522
spec 84 11093 11193
subst 11192 11182 11176 11194 11190
subst 11179 11182 11180 11191 11195
subst 11179 11180 11095 11181 11196
* 17 11096
* 5 11198
* 112 9742
* 17 11200
= 11201 70
= 11200 1
* 11096 17
* 9742 1
* 5 335
= 11205 11206
spec 85 17 9612
spec 11207 17 11208
* 70 17
* 148 112
= 11211 2529
spec 2552 1 2553
refl 11210
law 11214
subst 11212 70 11096 11213 11215
= 1 11211
spec 10001 1 10002
spec 2520 17 11218
subst 11217 11210 11198 11219 11215
subst 11203 11210 11204 11216 11220
subst 11203 11204 11175 11209 11221
refl 11199
law 11223
subst 11202 11198 11175 11222 11224
spec 2563 11096 2564
subst 11174 11199 11176 11225 11226
subst 11174 11176 11095 11197 11227
refl 11171
law 11229
subst 11173 11165 11095 11228 11230
+ 1 11168
= 11169 11232
spec 53 2495 1614
refl 11166
law 11235
subst 11233 10062 2495 11234 11236
subst 11170 11171 11159 11231 11237
* 2497 313
+ 11167 2561
= 11239 11240
* 9767 8
* 9767 5
+ 11243 9995
= 11242 11244
all 11245
spec 74 2495 1614
spec 11246 51 11247
spec 11241 11096 11248
subst 11158 11166 11159 11238 11249
subst 11158 11159 11111 11164 11250
refl 11155
law 11252
subst 11157 11149 11111 11251 11253
+ 1 11152
= 11153 11255
= 11151 1
* 51 51
* 51 11096
+ 11258 11259
* 51 9742
+ 11258 11261
= 11262 1
+ 51 11259
+ 51 11261
= 11265 313
spec 56 11096 1614
refl 11264
law 11268
subst 11266 11259 11096 11267 11269
+ 1 11261
= 11262 11271
spec 56 51 1614
refl 11260
law 11274
subst 11272 11258 51 11273 11275
subst 11263 11264 11105 11270 11276
* 51 313
+ 11258 55
= 11278 11279
spec 10567 51 10568
spec 11280 11096 11281
subst 11257 11260 11105 11277 11282
refl 11150
law 11284
subst 11256 11148 11105 11283 11285
subst 11154 11155 11112 11254 11286
* 11107 1
+ 55 2561
= 11288 11289
spec 9279 2495 9280
spec 11290 11105 11291
subst 11110 11150 11112 11287 11292
subst 11110 11112 11099 11147 11293
* 11104 480
* 11107 11087
= 11296 11288
= 11087 1
+ 11096 51
+ 1 9742
= 11124 11300
spec 15 11096 1614
spec 11301 51 11302
s 11096
+ 9742 51
= 1 11305
= 11305 1
+ 11096 0
s 11308
+ 9742 0
s 11310
= 11311 193
add0 11096
law 11313
refl 11309
law 11315
subst 11312 11308 11096 11314 11316
addS 11096 0
law 11318
subst 11307 11309 11304 11317 11319
refl 11299
law 11321
subst 11306 11299 11304 11320 11322
= 11087 193
refl 480
law 11325
subst 11324 70 11096 11213 11326
subst 11298 11304 11299 11323 11327
subst 11298 11299 11105 11303 11328
refl 11295
law 11330
subst 11297 480 11105 11329 11331
* 1 11087
= 11101 11333
= 11100 1
+ 2495 51
spec 11162 51 11163
s 2495
+ 2497 51
= 1 11339
= 11339 1
+ 2495 0
s 11342
+ 2497 0
s 11344
= 11345 193
add0 2495
law 11347
refl 11343
law 11349
subst 11346 11342 2495 11348 11350
addS 2495 0
law 11352
subst 11341 11343 11338 11351 11353
refl 11336
law 11355
subst 11340 11336 11338 11354 11356
= 11100 193
refl 485
law 11359
subst 11358 69 2495 2554 11360
subst 11335 11338 11336 11357 11361
subst 11335 11336 11104 11337 11362
refl 486
law 11364
subst 11334 485 11104 11363 11365
subst 11103 11295 11106 11332 11366
subst 11103 11106 11099 11294 11367
subst 11102 486 11099 11368 11365
+ 11098 51
+ 9742 2497
+ 11113 11371
+ 11372 51
= 11373 1
+ 51 11097
+ 11095 11375
+ 11113 313
+ 51 11122
= 11377 11378
* 17 9770
+ 11380 8
+ 11380 1
+ 5 11382
= 11381 11383
all 11384
spec 34 11095 1614
spec 11385 51 11386
spec 11379 11097 11387
+ 11097 51
+ 11095 11389
+ 11371 51
+ 11113 11391
= 11392 11122
= 11391 1
+ 11096 11104
+ 9742 313
= 11396 11139
spec 11131 51 11132
spec 11397 2495 11398
+ 11096 11336
+ 9742 11339
= 11401 11124
refl 11400
law 11403
subst 11402 11336 11104 11337 11404
+ 11371 1
+ 9742 11160
= 11406 11407
+ 9765 5
+ 11409 1
= 11410 11127
all 11411
spec 23 11096 1614
spec 11412 2495 11413
spec 11408 51 11414
subst 11394 11400 11395 11405 11415
subst 11394 11395 11375 11399 11416
refl 11390
law 11418
subst 11393 11389 11375 11417 11419
+ 11372 1
+ 11113 11406
= 11421 11422
+ 11380 5
+ 11424 1
= 11425 11381
all 11426
spec 23 11095 1614
spec 11427 11097 11428
spec 11423 51 11429
subst 11374 11390 11376 11420 11430
subst 11374 11376 11099 11388 11431
s 11098
= 1 11373
+ 11098 0
s 11435
+ 11372 0
s 11437
= 11438 193
add0 11098
law 11440
refl 11436
law 11442
subst 11439 11435 11098 11441 11443
addS 11098 0
law 11445
subst 11374 11436 11433 11444 11446
refl 11370
law 11448
subst 11434 11370 11433 11447 11449
= 11091 193
= 11090 1
* 1 2495
+ 11453 5
+ 1 11454
* 17 11455
* 5 2497
+ 11457 17
+ 5 11458
* 112 11459
= 11460 1
* 17 11454
+ 70 11462
* 112 11458
+ 148 11464
= 11465 1
+ 11096 11462
+ 9742 11464
= 11468 11124
= 11464 1
* 17 11453
+ 11471 69
* 112 11457
+ 11473 430
= 11474 1
+ 11095 69
+ 11113 430
= 11477 11122
refl 11476
law 11479
subst 11478 69 2495 2554 11480
+ 1 430
= 11474 11482
= 11473 1
* 17 2495
* 1 11485
* 5 10456
= 11487 59
= 10456 1
* 2495 17
spec 2563 17 2564
* 69 17
= 10462 2529
refl 11492
law 11494
subst 11493 69 2495 2554 11495
= 1 10462
* 430 1
* 112 70
= 11498 11499
spec 10001 5 10002
spec 11500 17 11501
subst 11497 11492 11485 11502 11495
subst 11489 11492 11490 11496 11503
subst 11489 11490 11094 11491 11504
refl 11486
law 11506
subst 11488 11485 11094 11505 11507
* 11096 2495
spec 11207 2495 11208
* 70 2495
* 148 2497
= 11512 9744
refl 11511
law 11514
subst 11513 70 11096 11213 11515
= 1 11512
spec 2520 2495 11218
subst 11517 11511 11471 11518 11515
subst 11484 11511 11509 11516 11519
subst 11484 11509 11486 11510 11520
subst 11484 11486 11095 11508 11521
refl 11472
law 11523
subst 11483 11471 11095 11522 11524
subst 11475 11476 11111 11481 11525
+ 11457 1
* 112 11527
+ 11473 335
= 11528 11529
spec 9968 11453 9969
spec 11530 5 11531
subst 11470 11472 11111 11526 11532
refl 11467
law 11534
subst 11469 11462 11111 11533 11535
+ 1 11464
= 11465 11537
refl 11463
law 11539
subst 11538 70 11096 11213 11540
subst 11466 11467 11117 11536 11541
spec 9968 1 9969
spec 9124 11454 11543
subst 11461 11463 11117 11542 11544
subst 11461 11117 11098 11134 11545
= 11090 335
= 11089 1
+ 11454 1
+ 11458 5
= 11550 1
+ 11453 13
+ 11457 8
+ 5 11527
= 11553 11554
* 17 9767
+ 11556 8
+ 11556 1
+ 5 11558
= 11557 11559
all 11560
spec 34 11453 1614
spec 11561 1 11562
spec 11555 5 11563
+ 11453 8
+ 11457 18
= 11566 11527
refl 11565
law 11568
subst 11567 8 13 9323 11569
+ 11458 1
+ 11457 25
= 11571 11572
+ 11556 5
+ 11574 1
= 11575 11557
all 11576
spec 23 11453 1614
spec 11577 5 11578
spec 11573 1 11579
subst 11551 11565 11552 11570 11580
subst 11551 11552 11455 11564 11581
= 11089 13
= 11088 1
* 5 11105
* 17 11108
= 11586 1
+ 5 11453
spec 8455 11453 8456
* 5 11096
+ 9108 11590
* 17 9742
+ 9111 11592
= 11593 1
+ 5 11590
+ 17 11592
= 11596 25
= 11592 1
* 64 17
spec 10071 17 10072
* 59 17
* 69 112
= 11602 2529
refl 11601
law 11604
subst 11603 59 64 11188 11605
= 1 11602
spec 84 17 11193
subst 11607 11601 11590 11608 11605
subst 11598 11601 11599 11606 11609
subst 11598 11599 11453 11600 11610
refl 11595
law 11612
subst 11597 11590 11453 11611 11613
+ 1 11592
= 11593 11615
refl 11591
law 11617
subst 11616 9108 5 9134 11618
subst 11594 11595 11588 11614 11619
spec 9141 11096 9142
subst 11587 11591 11588 11620 11621
subst 11587 11588 11454 11589 11622
= 11088 70
refl 481
law 11625
subst 11624 480 11105 11329 11626
subst 11584 11585 11454 11623 11627
refl 482
law 11629
subst 11583 481 11454 11628 11630
subst 11548 11549 11455 11582 11631
refl 483
law 11633
subst 11547 482 11455 11632 11634
subst 11452 11456 11098 11546 11635
refl 484
law 11637
subst 11451 483 11098 11636 11638
subst 11092 11433 11370 11450 11639
subst 11092 11370 11099 11432 11640
subst 11092 11099 486 11369 11641
gen 11642
gen 11643
gen 11644
mp 490 11086 11645
intro 11646
* 5776 5
* 6401 1
s 11649
= 11648 11650
imp 11651 89
all 11652
imp 11653 89
imp 11654 89
all 11655
imp 11656 89
= 58 446
imp 11658 89
all 11659
spec 7194 193 1614
spec 317 1 1614
mp 317 11661 11662
imp 710 186
imp 2132 11664
spec 10741 17 10742
spec 11665 112 11666
+ 193 5
= 11668 17
spec 499 5 1614
+ 6 17
= 11671 1
+ 51 13
+ 168 5
= 1 11674
= 11674 1
+ 51 17
+ 11677 5
= 11678 1
+ 51 18
= 11680 313
refl 10598
law 11682
subst 11681 8 13 9323 11683
+ 11677 1
+ 51 25
= 11685 11686
spec 11143 5 11144
spec 11687 1 11688
subst 11679 10598 11673 11684 11689
= 11674 13
= 168 1
+ 5 51
spec 8455 51 8456
+ 17 51
= 1 11695
= 11695 1
+ 5 0
s 11698
+ 17 0
s 11700
= 11701 193
add0 5
law 11703
refl 11699
law 11705
subst 11702 11698 5 11704 11706
addS 5 0
law 11708
subst 11697 11699 6 11707 11709
refl 11693
law 11711
subst 11696 11693 6 11710 11712
subst 11692 11693 2182 11694 11713
refl 7
law 11715
subst 11691 6 2182 11714 11716
subst 11676 11141 11673 11690 11717
subst 11675 7 11673 11718 11716
+ 313 5
spec 11143 1 11144
spec 11142 5 11721
= 11671 42
= 6 1
+ 1 51
spec 15 1 1614
spec 14 51 11726
= 1 11693
= 11693 1
+ 1 0
s 11730
= 11699 193
add0 1
law 11733
refl 11731
law 11735
subst 11732 11730 1 11734 11736
addS 1 0
law 11738
subst 11729 11731 193 11737 11739
refl 11725
law 11741
subst 11728 11725 193 11740 11742
subst 11724 11725 313 11727 11743
refl 11668
law 11745
subst 11723 193 313 11744 11746
subst 11672 11720 11673 11722 11747
subst 11672 11673 7 11719 11748
subst 11672 7 17 1614 11749
mp 11669 11670 11750
intro 11751
mp 501 11667 11752
mp 1311 11753 1614
mp 1471 11663 11754
* 7348 5
s 11009
= 11756 11757
imp 11758 89
all 11759
imp 11760 89
imp 11761 89
all 11762
imp 11763 89
* 5776 1
* 5775 5775
* 5775 11766
s 11767
= 11765 11768
imp 11769 89
all 11770
= 313 5775
imp 11772 89
all 11773
imp 11774 89
spec 428 458 1614
spec 4726 446 4727
mp 4716 11777 4729
mp 7241 11778 1614
mp 11775 11776 11779
* 638 765
s 11781
* 11782 5
s 10994
= 11783 11784
imp 11785 89
all 11786
imp 11787 89
imp 11788 89
all 11789
imp 11790 89
* 636 17
* 636 7347
* 11792 11793
+ 11794 5
* 7348 11795
= 11796 11757
imp 11797 89
all 11798
imp 11799 89
* 380 5775
* 4220 11801
+ 11802 1
spec 11789 11803 1614
* 5776 11803
* 6401 11802
s 11806
= 11805 11807
spec 11798 11802 1614
= 11796 1
* 5776 11802
+ 11811 11765
* 7348 11794
+ 11813 11756
= 11814 1
+ 11811 11768
* 7347 7347
* 7347 11817
s 11818
+ 11813 11819
= 11820 1
* 591 11802
s 11822
+ 11811 11823
* 6339 11794
s 11825
+ 11813 11826
= 11827 1
+ 5776 591
* 11829 11802
s 11830
+ 7348 6339
* 11832 11794
s 11833
* 1 11794
s 11835
= 11834 11836
= 1 6430
= 6430 1
+ 380 168
* 11840 590
s 11841
+ 636 380
* 11843 597
s 11844
= 11845 1
+ 5775 591
s 11847
= 1 11832
+ 7348 1
+ 7347 1
s 11851
= 11850 11852
spec 11 5775 1614
spec 11853 591 11854
refl 11829
law 11856
subst 11849 11829 11848 11855 11857
= 11845 193
* 11843 1
+ 646 385
= 11860 11861
+ 638 5
* 11863 1
+ 4605 59
= 11864 11865
all 11866
spec 80 380 1614
spec 11867 168 11868
spec 11862 590 11869
refl 11842
law 11871
subst 11859 11841 11847 11870 11872
subst 11846 11848 11829 11858 11873
s 3660
= 6430 11875
+ 380 17
s 11877
= 1 11843
addS 380 17
law 11880
refl 11840
law 11882
subst 11879 11840 11878 11881 11883
= 638 193
+ 636 112
= 1 11886
refl 11877
law 11888
subst 11887 11877 127 1614 11889
refl 636
law 11891
subst 11885 127 11877 11890 11892
subst 9286 11878 11840 11884 11893
refl 6401
law 11895
subst 11876 636 11840 11894 11896
subst 11839 11842 11829 11874 11897
subst 11838 6401 11829 11898 11896
refl 11831
law 11900
subst 11837 11829 6401 11899 11901
+ 11811 11822
s 11903
+ 11813 11825
s 11905
= 11906 193
= 1 11833
* 11832 1
* 7348 1
* 6339 1
+ 11910 11911
= 11909 11912
+ 11782 5
* 11914 1
* 11782 1
+ 11916 59
= 11915 11917
all 11918
spec 80 5776 1614
spec 11919 591 11920
spec 11913 11802 11921
refl 11830
law 11923
subst 11908 11830 11903 11922 11924
refl 11904
law 11926
subst 11907 11903 11830 11925 11927
addS 11811 11822
law 11929
subst 11828 11904 11831 11928 11930
subst 11828 11831 11807 11902 11931
+ 11813 193
= 11820 11933
= 1 11825
= 11825 1
* 168 4220
* 590 11801
* 11937 11938
* 597 11793
* 1 11940
= 11941 11818
* 380 11792
= 1 11943
= 11943 1
* 380 278
* 636 5527
= 11947 646
refl 11946
law 11949
subst 11948 278 590 1614 11950
+ 11457 9742
+ 2495 11952
+ 5 11953
= 1 11947
= 11947 1
+ 5 2495
* 9909 11957
* 9257 9748
= 11959 1
+ 11957 11952
+ 9748 1
+ 17 11160
= 11962 11963
spec 9015 2495 9016
spec 11964 11952 11965
* 51 11957
* 112 11957
+ 11967 11968
* 51 9748
* 127 9748
+ 11970 11971
= 11972 1
+ 11957 11968
+ 9748 11971
= 11975 11962
= 11971 1
+ 9742 11457
+ 1 9765
= 11128 11979
spec 15 9742 1614
spec 11980 11457 11981
* 112 2495
+ 148 11983
* 127 2497
+ 146 11985
= 11986 1
+ 9742 11983
+ 9765 11985
= 11989 11128
= 11985 1
* 5 430
* 17 3922
= 11993 70
refl 11992
law 11995
subst 11994 430 2497 10162 11996
* 9742 17
* 9765 1
* 17 9615
= 11999 12000
spec 2521 112 2522
spec 12001 17 12002
* 148 17
* 146 112
= 12005 2529
refl 12004
law 12007
subst 12006 148 9742 10497 12008
= 1 12005
* 146 1
* 127 70
= 12011 12012
spec 10472 5 10473
spec 12013 17 12014
subst 12010 12004 11983 12015 12008
subst 11991 12004 11998 12009 12016
subst 11991 11998 11992 12003 12017
subst 11991 11992 11457 11997 12018
refl 11988
law 12020
subst 11990 11983 11457 12019 12021
+ 1 11985
= 11986 12023
refl 11984
law 12025
subst 12024 148 9742 10497 12026
subst 11987 11988 11978 12022 12027
* 127 25
+ 146 9615
= 12029 12030
* 446 8
+ 2525 9273
= 12032 12033
all 12034
spec 74 112 1614
spec 12035 5 12036
spec 12031 2495 12037
subst 11977 11984 11978 12028 12038
subst 11977 11978 11952 11982 12039
refl 11974
law 12041
subst 11976 11968 11952 12040 12042
+ 1 11971
= 11972 12044
= 11970 1
* 51 2495
+ 244 12047
+ 4860 10542
= 12049 1
+ 5 12047
+ 17 10542
= 12052 25
spec 56 2495 1614
refl 12051
law 12055
subst 12053 12047 2495 12054 12056
+ 1 10542
= 12049 12058
refl 12048
law 12060
subst 12059 244 5 10556 12061
subst 12050 12051 11957 12057 12062
spec 10563 2495 10569
subst 12046 12048 11957 12063 12064
refl 11969
law 12066
subst 12045 11967 11957 12065 12067
subst 11973 11974 11961 12043 12068
spec 10664 11957 10665
subst 11960 11969 11961 12069 12070
subst 11960 11961 11954 11966 12071
* 9909 278
* 9257 5527
= 12074 10662
= 5527 1
* 11677 5
* 9909 17
= 12078 1
+ 244 69
+ 4860 430
= 12081 1
+ 5 69
+ 17 430
= 12084 25
refl 12083
law 12086
subst 12085 69 2495 2554 12087
= 12081 11482
refl 12080
law 12090
subst 12089 244 5 10556 12091
subst 12082 12083 11957 12088 12092
= 10643 10646
spec 9279 17 9280
spec 12094 5 12095
subst 12079 12080 11957 12093 12096
= 5527 11096
= 380 1
spec 6860 51 6861
= 1 10116
= 10116 1
= 10121 193
add0 17
law 12104
refl 11701
law 12106
subst 12103 11700 17 12105 12107
addS 17 0
law 12109
subst 12102 11701 168 12108 12110
refl 11695
law 12112
subst 12101 11695 168 12111 12113
subst 12099 11695 11677 12100 12114
refl 278
law 12116
subst 12098 168 11677 12115 12117
subst 12076 12077 11957 12097 12118
refl 12073
law 12120
subst 12075 278 11957 12119 12121
* 1 5527
= 11947 12123
subst 12124 380 9909 10134 11950
subst 11956 12073 11958 12122 12125
subst 11956 11958 11954 12072 12126
subst 11955 11946 11954 12127 11950
+ 5 9742
* 11677 12129
+ 17 9765
* 9909 12131
= 12132 1
+ 2495 11457
+ 12129 12134
+ 2497 11556
+ 12131 12136
= 12137 1
+ 9742 12134
+ 5 12139
+ 9765 12136
+ 17 12141
= 12142 25
= 12141 1
+ 2495 11978
+ 9765 11556
+ 2497 12146
= 12147 11160
refl 12145
law 12149
subst 12148 11978 11952 11982 12150
+ 9765 11160
+ 2497 11128
= 12152 12153
+ 9880 8
+ 9880 1
+ 5 12156
= 12155 12157
all 12158
spec 34 9742 1614
spec 12159 2495 12160
spec 12154 11457 12161
subst 12144 12145 11953 12151 12162
refl 12140
law 12164
subst 12143 12139 11953 12163 12165
+ 12131 1
+ 17 11128
= 12167 12168
spec 9015 9742 9016
spec 12169 12134 12170
subst 12138 12140 11954 12166 12171
* 51 12129
* 17 12129
+ 12173 12174
* 51 12131
* 112 12131
+ 12176 12177
= 12178 1
+ 12129 12174
+ 12131 12177
= 12181 12167
= 12177 1
+ 69 11592
* 112 9765
+ 430 12185
= 12186 1
+ 2495 11592
+ 2497 12185
= 12189 11160
= 12185 1
* 2495 112
spec 2563 112 2564
* 430 127
= 12194 9607
refl 11602
law 12196
subst 12195 69 2495 2554 12197
= 1 12194
spec 11500 112 11501
subst 12199 11602 11592 12200 12197
subst 12191 11602 12192 12198 12201
subst 12191 12192 11457 12193 12202
refl 12188
law 12204
subst 12190 11592 11457 12203 12205
+ 1 12185
= 12186 12207
refl 12184
law 12209
subst 12208 69 2495 2554 12210
subst 12187 12188 12134 12206 12211
* 112 25
+ 430 335
= 12213 12214
spec 9968 5 9969
spec 12215 9742 12216
subst 12183 12184 12134 12212 12217
refl 12180
law 12219
subst 12182 12174 12134 12218 12220
+ 1 12177
= 12178 12222
= 12176 1
+ 244 11261
* 51 9765
+ 4860 12226
= 12227 1
+ 5 11261
+ 17 12226
= 12230 25
spec 56 9742 1614
refl 12229
law 12233
subst 12231 11261 9742 12232 12234
+ 1 12226
= 12227 12236
refl 12225
law 12238
subst 12237 244 5 10556 12239
subst 12228 12229 12129 12235 12240
spec 10563 9742 10569
subst 12224 12225 12129 12241 12242
refl 12175
law 12244
subst 12223 12173 12129 12243 12245
subst 12179 12180 12135 12221 12246
spec 12094 12129 12095
subst 12133 12175 12135 12247 12248
subst 12133 12135 11954 12172 12249
* 11677 4220
* 9909 11792
= 12252 10643
= 11792 1
* 9909 5
* 9257 17
= 12256 1
+ 244 148
+ 4860 146
= 12259 1
+ 5 148
+ 17 146
= 12262 25
refl 12261
law 12264
subst 12263 148 9742 10497 12265
+ 1 146
= 12259 12267
refl 12258
law 12269
subst 12268 244 5 10556 12270
subst 12260 12261 12129 12266 12271
spec 10664 5 10665
subst 12257 12258 12129 12272 12273
= 11792 11096
refl 4220
law 12276
subst 12275 380 9909 10134 12277
subst 12254 12255 12129 12274 12278
refl 12251
law 12280
subst 12253 4220 12129 12279 12281
* 1 11792
= 11943 12283
refl 11937
law 12285
subst 12284 168 11677 12115 12286
subst 11945 12251 12130 12282 12287
subst 11945 12130 11954 12250 12288
subst 11945 11954 11946 12128 12289
subst 11945 11946 5775 11951 12290
subst 11944 11937 5775 12291 12286
* 7347 1
= 12293 11818
= 1 11940
= 11940 1
* 590 380
* 12297 5775
* 597 636
* 12299 7347
* 1 7347
= 12300 12301
spec 3674 380 3675
refl 12298
law 12304
subst 12302 12297 5775 12303 12305
= 1 12300
* 12299 1
* 597 646
= 12308 12309
spec 3705 380 3706
spec 12310 5775 12311
subst 12307 12298 11938 12312 12305
subst 12296 12298 11766 12306 12313
refl 11938
law 12315
subst 12295 11938 11766 12314 12316
refl 11767
law 12318
subst 12294 11766 11938 12317 12319
subst 11942 5775 11937 12292 12320
* 11792 1
* 6339 12322
* 11943 2477
= 12323 12324
* 6385 59
* 765 1
* 643 12327
= 12326 12328
all 12329
* 4617 59
* 952 70
= 12331 12332
all 12333
all 12334
spec 436 168 1614
spec 12335 590 12336
spec 12330 4220 12337
spec 12325 11801 12338
subst 11936 11939 11767 12321 12339
refl 11822
law 12341
subst 11935 11822 11767 12340 12342
refl 11816
law 12344
subst 11934 11767 11822 12343 12345
subst 11821 11824 11807 11932 12346
+ 11813 1
= 11814 12348
refl 11812
law 12350
subst 12349 11765 11768 1614 12351
subst 11815 11816 11807 12347 12352
+ 11794 1
* 7348 12354
+ 11813 11910
= 12355 12356
* 11782 8
+ 11783 11916
= 12358 12359
all 12360
spec 74 5776 1614
spec 12361 11802 12362
spec 12357 1 12363
subst 11810 11812 11807 12353 12364
mp 11808 11809 12365
intro 12366
mp 11800 11804 12367
intro 12368
mp 11791 1614 12369
intro 12370
gen 12371
mp 11771 11780 12372
intro 12373
dne 12374
mp 11764 1614 12375
intro 12376
gen 12377
mp 11660 11755 12378
intro 12379
dne 12380
mp 11657 1614 12381
intro 12382
gen 12383
mp 233 1614 12384
intro 12385
dne 12386
intro 12387
intro 12388
intro 12389
intro 12390
gen 12391
gen 12392
gen 12393
gen 12394
mp 479 11647 12395
intro 12396
* 3922 69
= 12398 1
* 112 83
* 112 69
* 127 12401
= 12402 1
* 112 10070
* 146 148
= 1 12405
spec 12013 70 12014
refl 432
law 12408
subst 12406 432 12404 12407 12409
= 12402 9615
= 12401 1
* 17 148
= 1 12413
= 12413 1
= 12413 70
refl 10070
law 12417
subst 12416 70 11096 11213 12418
subst 12415 11590 11453 11611 12419
subst 12414 10070 11453 12420 12418
* 17 64
= 11983 1
* 1 69
= 11992 59
refl 12424
law 12426
subst 12425 69 2495 2554 12427
* 11096 5
spec 11207 5 11208
* 70 5
= 12004 11096
refl 12431
law 12433
subst 12432 70 11096 11213 12434
= 1 12004
spec 2520 5 11218
subst 12436 12431 12422 12437 12434
subst 12423 12431 12429 12435 12438
subst 12423 12429 12424 12430 12439
subst 12423 12424 11453 12428 12440
= 12401 335
refl 83
law 12443
subst 12442 59 64 11188 12444
subst 12412 12422 11453 12441 12445
subst 12412 11453 10070 12421 12446
refl 12400
law 12448
subst 12411 83 10070 12447 12449
subst 12403 12404 432 12410 12450
spec 10471 59 10474
subst 12399 12400 432 12451 12452
gen 12453
gen 12454
gen 12455
gen 12456
mp 437 12397 12457
intro 12458
spec 419 1 1614
mp 326 12460 1614
* 17 11093
s 12462
= 979 12463
imp 12464 89
all 12465
imp 12466 89
s 59
* 6 12468
= 12469 423
spec 12465 12468 1614
s 64
* 193 12472
* 1 1
* 1 12474
s 12475
= 12473 12476
subst 4709 5 193 1614 4711
* 6 5
s 12479
* 6020 12480
= 12481 1
+ 12474 12475
+ 12474 12483
+ 12474 12484
+ 1 12485
+ 1 12486
+ 1 12487
+ 51 12488
+ 51 12489
* 193 193
* 193 12491
s 12492
* 6 6
* 6 12494
s 12495
= 1 12496
= 12496 1
+ 12489 51
+ 421 422
+ 421 12500
+ 421 12501
+ 5 12502
+ 5 12503
+ 5 12504
+ 51 12505
+ 12506 51
= 12507 1
+ 12488 51
+ 51 12509
+ 12505 51
+ 51 12511
= 12512 313
= 12511 1
+ 51 12487
+ 1 12515
spec 10599 12487 10601
+ 12487 51
+ 1 12518
+ 12504 51
+ 5 12520
= 12521 8
= 12520 1
+ 51 12486
+ 1 12524
spec 10599 12486 10601
+ 12486 51
+ 1 12527
+ 12503 51
+ 5 12529
= 12530 8
= 12529 1
+ 51 12485
+ 1 12533
spec 10599 12485 10601
+ 12485 51
+ 1 12536
+ 12502 51
+ 5 12538
= 12539 8
= 12538 1
+ 51 12484
+ 12474 12542
+ 421 313
+ 421 1
+ 51 12545
= 12544 12546
+ 11093 8
+ 11093 1
+ 5 12549
= 12548 12550
all 12551
spec 34 12474 1614
spec 12552 51 12553
spec 12547 12484 12554
+ 12484 51
+ 12474 12556
+ 12501 51
+ 421 12558
= 12559 12545
= 12558 1
+ 51 12483
+ 12474 12562
spec 12547 12483 12554
+ 12483 51
+ 12474 12565
+ 12500 51
+ 421 12567
= 12568 12545
= 12567 1
+ 51 12475
+ 12474 12571
spec 12547 12475 12554
+ 12475 51
+ 12474 12574
+ 422 51
+ 421 12576
= 12577 12545
+ 422 1
+ 1 422
= 12579 12580
spec 15 12475 1614
spec 12581 51 12582
refl 12575
law 12584
subst 12578 12574 12571 12583 12585
+ 12500 1
+ 421 12579
= 12587 12588
+ 11093 5
+ 12590 1
= 12591 12548
all 12592
spec 23 12474 1614
spec 12593 12475 12594
spec 12589 51 12595
subst 12570 12575 12572 12586 12596
subst 12570 12572 12562 12573 12597
refl 12566
law 12599
subst 12569 12565 12562 12598 12600
+ 12501 1
+ 421 12587
= 12602 12603
spec 12593 12483 12594
spec 12604 51 12605
subst 12561 12566 12563 12601 12606
subst 12561 12563 12542 12564 12607
refl 12557
law 12609
subst 12560 12556 12542 12608 12610
+ 12502 1
+ 421 12602
= 12612 12613
spec 12593 12484 12594
spec 12614 51 12615
subst 12541 12557 12543 12611 12616
subst 12541 12543 12533 12555 12617
refl 12537
law 12619
subst 12540 12536 12533 12618 12620
+ 12503 1
+ 5 12612
= 12622 12623
spec 22 12485 9057
spec 12624 51 12625
subst 12532 12537 12534 12621 12626
subst 12532 12534 12524 12535 12627
refl 12528
law 12629
subst 12531 12527 12524 12628 12630
+ 12504 1
+ 5 12622
= 12632 12633
spec 22 12486 9057
spec 12634 51 12635
subst 12523 12528 12525 12631 12636
subst 12523 12525 12515 12526 12637
refl 12519
law 12639
subst 12522 12518 12515 12638 12640
+ 12505 1
+ 5 12632
= 12642 12643
spec 22 12487 9057
spec 12644 51 12645
subst 12514 12519 12516 12641 12646
subst 12514 12516 12489 12517 12647
refl 12510
law 12649
subst 12513 12509 12489 12648 12650
+ 12506 1
+ 51 12642
= 12652 12653
spec 11143 12488 11144
spec 12654 51 12655
subst 12508 12510 12490 12651 12656
s 12489
= 1 12507
+ 12489 0
s 12660
+ 12506 0
s 12662
= 12663 193
add0 12489
law 12665
refl 12661
law 12667
subst 12664 12660 12489 12666 12668
addS 12489 0
law 12670
subst 12508 12661 12658 12669 12671
refl 12499
law 12673
subst 12659 12499 12658 12672 12674
= 12496 193
= 12495 1
+ 1 12474
+ 1 12678
+ 51 12679
* 313 12680
+ 5 421
+ 5 12682
+ 51 12683
* 2182 12684
= 12685 1
+ 1 12484
+ 12680 12687
+ 5 12501
+ 12684 12689
= 12690 1
+ 12679 12687
+ 51 12692
+ 12683 12689
+ 51 12694
= 12695 313
= 12694 1
+ 12678 12687
+ 1 12698
+ 12682 12689
+ 5 12700
= 12701 8
= 12700 1
+ 12474 12687
+ 1 12704
+ 421 12689
+ 5 12706
= 12707 8
+ 421 8
+ 5 12545
= 12709 12710
spec 12552 1 12553
spec 12711 12484 12712
refl 12705
law 12714
subst 12708 12704 12486 12713 12715
+ 12682 1
= 12717 12710
spec 22 12474 9057
spec 12718 12687 12719
subst 12703 12705 12487 12716 12720
refl 12699
law 12722
subst 12702 12698 12487 12721 12723
+ 12683 1
+ 5 12717
= 12725 12726
spec 22 12678 9057
spec 12727 12687 12728
subst 12697 12699 12488 12724 12729
refl 12693
law 12731
subst 12696 12692 12488 12730 12732
+ 12684 1
+ 51 12725
= 12734 12735
spec 11143 12679 11144
spec 12736 12687 12737
subst 12691 12693 12489 12733 12738
* 51 12680
* 1 12680
+ 12740 12741
* 51 12684
* 5 12684
+ 12743 12744
= 12745 1
+ 12680 12741
+ 12684 12744
= 12748 12734
= 12744 1
* 1 12679
+ 52 12751
* 5 12683
+ 9108 12753
= 12754 1
+ 1 12751
+ 5 12753
= 12757 8
= 12753 1
* 1 12678
+ 12474 12760
* 5 12682
+ 421 12762
= 12763 12545
* 5 8
+ 421 59
= 12765 12766
spec 73 1 9162
spec 12767 12474 12768
refl 12761
law 12770
subst 12764 12760 12483 12769 12771
spec 12767 12678 12768
subst 12759 12761 12484 12772 12773
refl 12756
law 12775
subst 12758 12751 12484 12774 12776
+ 1 12753
= 12754 12778
refl 12752
law 12780
subst 12779 52 1 9170 12781
subst 12755 12756 12687 12777 12782
spec 9177 12679 9178
subst 12750 12752 12687 12783 12784
refl 12747
law 12786
subst 12749 12741 12687 12785 12787
+ 1 12744
= 12745 12789
= 12743 1
* 51 12679
+ 11258 12792
* 51 12683
+ 11258 12794
= 12795 1
+ 51 12792
+ 51 12794
= 12798 313
= 12794 1
* 51 12678
+ 55 12801
* 51 12682
+ 244 12803
= 12804 1
+ 1 12801
+ 5 12803
= 12807 8
= 12803 1
* 51 12474
+ 55 12810
* 51 421
+ 244 12812
= 12813 1
+ 1 12810
+ 5 12812
= 12816 8
spec 56 12474 1614
refl 12815
law 12819
subst 12817 12810 12474 12818 12820
+ 1 12812
= 12813 12822
refl 12811
law 12824
subst 12823 55 1 9673 12825
subst 12814 12815 12678 12821 12826
spec 10567 1 10568
spec 10566 12474 12828
subst 12809 12811 12678 12827 12829
refl 12806
law 12831
subst 12808 12801 12678 12830 12832
+ 1 12803
= 12804 12834
refl 12802
law 12836
subst 12835 55 1 9673 12837
subst 12805 12806 12679 12833 12838
spec 10566 12678 12828
subst 12800 12802 12679 12839 12840
refl 12797
law 12842
subst 12799 12792 12679 12841 12843
+ 1 12794
= 12795 12845
refl 12793
law 12847
subst 12846 11258 51 11273 12848
subst 12796 12797 12680 12844 12849
spec 11280 12679 11281
subst 12791 12793 12680 12850 12851
refl 12742
law 12853
subst 12790 12740 12680 12852 12854
subst 12746 12747 12688 12788 12855
spec 9279 1 9280
spec 9278 12680 12857
subst 12686 12742 12688 12856 12858
subst 12686 12688 12489 12739 12859
* 313 12491
* 2182 12494
= 12862 9276
= 12494 1
* 313 313
* 2182 2182
= 12866 1
+ 313 12678
spec 11142 12678 11721
* 1 313
+ 11278 12870
* 51 2182
* 5 2182
+ 12872 12873
= 12874 1
+ 313 12870
+ 2182 12873
= 12877 11141
= 12873 1
+ 52 12474
+ 9108 421
+ 1 421
= 12881 12882
refl 12880
law 12884
subst 12883 52 1 9170 12885
spec 9177 1 9178
subst 12879 12880 12678 12886 12887
refl 12876
law 12889
subst 12878 12870 12678 12888 12890
+ 1 12873
= 12874 12892
= 12872 1
+ 11258 244
= 12895 1
+ 51 55
+ 51 244
= 12898 313
refl 12897
law 12900
subst 12899 55 1 9673 12901
+ 1 244
= 12895 12903
refl 11279
law 12905
subst 12904 11258 51 11273 12906
subst 12896 12897 313 12902 12907
spec 11280 1 11281
subst 12894 11279 313 12908 12909
refl 12871
law 12911
subst 12893 11278 313 12910 12912
subst 12875 12876 12868 12891 12913
spec 9278 313 12857
subst 12867 12871 12868 12914 12915
subst 12867 12868 12680 12869 12916
* 313 193
* 2182 6
= 12919 9276
refl 12918
law 12921
subst 12920 193 313 11744 12922
* 1 6
= 12494 12924
refl 12491
law 12926
subst 12925 193 313 11744 12927
subst 12864 12918 12865 12923 12928
subst 12864 12865 12680 12917 12929
refl 12861
law 12931
subst 12863 12491 12680 12930 12932
* 1 12494
= 12495 12934
refl 12492
law 12936
subst 12935 193 313 11744 12937
subst 12677 12861 12681 12933 12938
subst 12677 12681 12489 12860 12939
refl 12493
law 12941
subst 12676 12492 12489 12940 12942
subst 12498 12658 12499 12675 12943
subst 12498 12499 12490 12657 12944
subst 12497 12493 12490 12945 12942
+ 51 313
+ 51 12678
* 12947 12948
+ 51 2182
+ 51 12682
* 12950 12951
= 12952 1
+ 1 12687
+ 51 12954
+ 12948 12955
+ 5 12689
+ 51 12957
+ 12951 12958
= 12959 1
+ 12678 12955
+ 51 12961
+ 12682 12958
+ 51 12963
= 12964 313
= 12963 1
+ 12474 12955
+ 1 12967
+ 421 12958
+ 5 12969
= 12970 8
= 12969 1
+ 12474 12954
+ 51 12973
+ 421 12957
+ 51 12975
= 12976 313
= 12975 1
spec 12711 12687 12712
subst 12978 12705 12487 12716 12979
refl 12974
law 12981
subst 12977 12973 12487 12980 12982
spec 12547 12954 12554
subst 12972 12974 12515 12983 12984
refl 12968
law 12986
subst 12971 12967 12515 12985 12987
spec 12718 12955 12719
subst 12966 12968 12516 12988 12989
subst 12966 12516 12489 12517 12990
refl 12962
law 12992
subst 12965 12961 12489 12991 12993
+ 12951 1
+ 51 12717
= 12995 12996
spec 11143 12678 11144
spec 12997 12955 12998
subst 12960 12962 12490 12994 12999
* 51 12948
* 313 12948
+ 13001 13002
* 51 12951
* 2182 12951
+ 13004 13005
= 13006 1
+ 12948 13002
+ 12951 13005
= 13009 12995
= 13005 1
+ 1 12483
+ 12948 13012
+ 5 12500
+ 12951 13014
= 13015 1
+ 12678 13012
+ 51 13017
+ 12682 13014
+ 51 13019
= 13020 313
= 13019 1
+ 12474 13012
+ 1 13023
+ 421 13014
+ 5 13025
= 13026 8
spec 12711 12483 12712
refl 13024
law 13029
subst 13027 13023 12687 13028 13030
spec 12718 13012 12719
subst 13022 13024 12954 13031 13032
refl 13018
law 13034
subst 13021 13017 12954 13033 13035
spec 12997 13012 12998
subst 13016 13018 12955 13036 13037
* 1 12948
+ 13001 13039
* 5 12951
+ 13004 13041
= 13042 1
+ 12948 13039
+ 12951 13041
= 13045 12995
= 13041 1
+ 52 12760
+ 9108 12762
= 13049 1
+ 1 12760
+ 5 12762
= 13052 8
refl 13051
law 13054
subst 13053 12760 12483 12769 13055
+ 1 12762
= 13049 13057
refl 13048
law 13059
subst 13058 52 1 9170 13060
subst 13050 13051 13012 13056 13061
spec 9177 12678 9178
subst 13047 13048 13012 13062 13063
refl 13044
law 13065
subst 13046 13039 13012 13064 13066
+ 1 13041
= 13042 13068
= 13004 1
+ 11258 12801
+ 11258 12803
= 13072 1
+ 51 12801
+ 51 12803
= 13075 313
refl 13074
law 13077
subst 13076 12801 12678 12830 13078
= 13072 12834
refl 13071
law 13081
subst 13080 11258 51 11273 13082
subst 13073 13074 12948 13079 13083
spec 11280 12678 11281
subst 13070 13071 12948 13084 13085
refl 13040
law 13087
subst 13069 13001 12948 13086 13088
subst 13043 13044 13013 13067 13089
spec 9278 12948 12857
subst 13011 13040 13013 13090 13091
subst 13011 13013 12955 13038 13092
refl 13008
law 13094
subst 13010 13002 12955 13093 13095
+ 1 13005
= 13006 13097
refl 13003
law 13099
subst 13098 13001 12948 13086 13100
subst 13007 13008 12956 13096 13101
* 12950 1
+ 55 9276
= 13103 13104
spec 9279 313 9280
spec 13105 12948 13106
subst 12953 13003 12956 13102 13107
subst 12953 12956 12490 13000 13108
* 193 1
s 13110
* 12947 13111
* 12950 12480
= 13113 13103
= 12480 1
+ 12678 51
+ 12682 51
= 13117 1
+ 51 12474
+ 1 13119
spec 10599 12474 10601
+ 12474 51
+ 1 13122
+ 421 51
+ 5 13124
= 13125 8
= 12545 12882
spec 15 12474 1614
spec 13127 51 13128
refl 13123
law 13130
subst 13126 13122 13119 13129 13131
spec 12718 51 12719
subst 13118 13123 13120 13132 13133
subst 13118 13120 12948 13121 13134
s 12678
= 1 13117
+ 12678 0
s 13138
+ 12682 0
s 13140
= 13141 193
add0 12678
law 13143
refl 13139
law 13145
subst 13142 13138 12678 13144 13146
addS 12678 0
law 13148
subst 13118 13139 13136 13147 13149
refl 13116
law 13151
subst 13137 13116 13136 13150 13152
= 12480 193
= 12479 1
* 313 1
* 2182 5
= 13157 1
+ 55 12474
+ 244 421
= 13160 12882
refl 13159
law 13162
subst 13161 55 1 9673 13163
spec 9278 1 12857
subst 13158 13159 12678 13164 13165
= 12479 64
refl 13110
law 13168
subst 13167 193 313 11744 13169
subst 13155 13156 12678 13166 13170
refl 13111
law 13172
subst 13154 13110 12678 13171 13173
subst 13115 13136 13116 13153 13174
subst 13115 13116 12948 13135 13175
refl 13112
law 13177
subst 13114 13111 12948 13176 13178
* 1 12480
= 12481 13180
s 193
= 6020 1
+ 313 51
+ 2182 51
= 13185 1
+ 51 11725
+ 51 11693
= 13188 313
refl 13187
law 13190
subst 13189 11725 313 11727 13191
spec 11142 51 11721
subst 13186 13187 12947 13192 13193
s 313
= 1 13185
+ 313 0
s 13197
+ 2182 0
s 13199
= 13200 193
add0 313
law 13202
refl 13198
law 13204
subst 13201 13197 313 13203 13205
addS 313 0
law 13207
subst 13186 13198 13195 13206 13208
refl 13184
law 13210
subst 13196 13184 13195 13209 13211
= 6020 193
refl 13182
law 13214
subst 13213 193 313 11744 13215
subst 13183 13195 13184 13212 13216
subst 13183 13184 12947 13194 13217
* 13182 13111
refl 13219
law 13220
subst 13181 13182 12947 13218 13221
subst 12482 13112 12949 13179 13222
subst 12482 12949 12490 13109 13223
subst 12482 12490 12493 12946 13224
subst 12477 193 5 12478 13225
mp 12470 12471 13226
intro 13227
mp 12467 1614 13228
intro 13229
gen 13230
mp 196 12461 13231
intro 13232
dne 13233
intro 13234
gen 13235
mp 429 12459 13236
intro 13237
spec 198 1 1614
spec 2384 1 2385
mp 326 13240 1614
subst 2300 1 0 1614 2309
mp 2382 13241 13242
intro 13243
mp 192 13239 13244
intro 13245
gen 13246
mp 420 13238 13247
intro 13248
imp 407 89
all 13250
= 7734 17
imp 13252 89
all 13253
imp 13254 89
imp 13255 89
imp 691 13256
imp 13257 89
imp 13258 89
all 13259
imp 13260 89
* 193 5
spec 397 13262 1614
spec 13261 17 13263
imp 699 89
all 13265
imp 13266 89
spec 13265 1 1614
imp 7741 699
* 459 1
+ 13270 5
= 13271 590
imp 13272 89
all 13273
imp 13274 89
imp 13275 89
imp 5492 13276
imp 13277 89
imp 13278 5501
all 13279
= 400 597
imp 13281 89
all 13282
imp 13283 89
imp 13284 89
imp 268 13285
imp 13286 89
= 597 270
imp 13288 89
all 13289
imp 13290 89
imp 13291 89
imp 268 13292
imp 13293 89
imp 13287 13294
all 13295
all 13296
spec 411 112 1614
spec 13297 17 13298
spec 13280 5 13299
spec 13269 1 13300
mp 407 13301 1614
mp 277 13268 13302
intro 13303
mp 13267 1614 13304
intro 13305
gen 13306
mp 13251 13264 13307
intro 13308
dne 13309
gen 13310
gen 13311
gen 13312
mp 418 13249 13313
intro 13314
mp 406 1614 7880
intro 13316
dne 13317
mp 268 1614 13318
mp 404 1614 1614
intro 13320
intro 13321
mp 406 1614 13322
intro 13323
dne 13324
spec 542 1 1614
= 1 7893
subst 13327 400 127 1614 7901
subst 4183 400 270 7902 13328
mp 271 13326 13329
intro 13330
mp 544 1614 13331
intro 13332
gen 13333
mp 403 13325 13334
intro 13335
dne 13336
mp 274 13319 13337
intro 13338
intro 13339
gen 13340
gen 13341
gen 13342
gen 13343
mp 412 13315 13344
intro 13345
= 386 168
imp 13347 89
all 13348
imp 13349 89
imp 13350 89
imp 384 13351
imp 13352 89
imp 13353 89
all 13354
imp 13355 89
imp 396 13356
all 13357
= 7 168
imp 13359 89
all 13360
imp 13361 89
+ 979 5
= 13363 0
imp 13364 89
all 13365
imp 13366 89
imp 13367 89
imp 13362 13368
imp 13369 89
imp 13370 89
all 13371
imp 13372 89
ind 396
+ 58 0
= 13375 0
imp 13376 89
all 13377
imp 13378 89
imp 13379 89
imp 317 13380
imp 13381 89
spec 13371 0 1614
mp 317 1614 11662
* 193 0
+ 13385 0
= 13386 0
spec 13377 0 1614
* 6 0
+ 13389 0
= 13390 1
mul0 193
law 13392
add0 13385
law 13394
subst 13391 13385 0 13393 13395
mp 13387 13388 13396
intro 13397
mp 13379 13384 13398
intro 13399
mp 13382 13383 13400
intro 13401
mp 13373 13374 13402
+ 646 5
= 13404 380
imp 13405 89
all 13406
imp 13407 89
imp 13408 89
imp 10764 13409
imp 13410 89
imp 13411 89
all 13412
imp 13413 89
mp 390 1614 1614
intro 13415
intro 13416
mp 392 1614 13417
intro 13418
dne 13419
+ 4605 5
= 13421 636
imp 13422 89
all 13423
imp 13424 89
imp 13425 89
imp 10855 13426
imp 13427 89
imp 13428 89
all 13429
imp 13430 89
= 6 380
imp 13432 89
= 5715 636
imp 13434 89
all 13435
imp 13436 89
+ 646 168
= 13438 380
imp 13439 89
all 13440
imp 13441 89
imp 13442 89
imp 13437 13443
imp 13444 89
spec 13429 6 1614
imp 11692 89
= 5720 5
imp 13448 89
all 13449
imp 13450 89
imp 13447 13451
imp 4972 13452
spec 210 6 1614
spec 13453 380 13454
mp 7062 13455 1614
mp 13433 13456 1614
mp 13437 1614 13457
+ 385 6
= 13459 168
spec 13440 1 1614
+ 643 168
= 13462 1
s 386
s 7923
= 13465 193
refl 13464
law 13467
subst 13466 386 17 1614 13468
addS 385 5
law 13470
subst 13463 13464 168 13469 13471
mp 13460 13461 13472
intro 13473
mp 13442 13458 13474
intro 13475
mp 13445 13446 13476
intro 13477
mp 13431 1614 13478
intro 13479
+ 646 0
= 13481 380
imp 13482 89
all 13483
imp 13484 89
imp 13485 89
imp 4720 13486
imp 13487 89
spec 13429 0 1614
spec 317 112 1614
mp 4720 1614 13490
* 380 193
+ 13492 0
= 13493 168
spec 13483 193 1614
+ 8353 0
= 13496 1
+ 385 380
= 8198 1
+ 64 1
+ 64 168
= 13500 13501
= 1 636
= 1 168
refl 6
law 13505
subst 13504 6 380 1614 13506
refl 380
law 13508
subst 13503 380 6 13507 13509
+ 58 6
refl 13511
law 13512
subst 13502 6 380 13510 13513
subst 13499 13459 168 13472 13514
mulS 380 1
law 13516
add0 13492
law 13518
subst 13497 13492 13498 13517 13519
subst 13497 13498 168 13515 13520
mp 13494 13495 13521
intro 13522
mp 13485 13491 13523
intro 13524
mp 13488 13489 13525
intro 13526
mp 13431 1614 13527
intro 13528
mp 13433 13480 13529
intro 13530
dne 13531
mp 13431 1614 13532
intro 13533
gen 13534
mp 389 13420 13535
intro 13536
dne 13537
intro 13538
mp 392 1614 8088
intro 13540
dne 13541
mp 384 13539 13542
mp 13414 1614 13543
intro 13544
gen 13545
mp 395 1614 13546
intro 13547
dne 13548
intro 13549
gen 13550
mp 13358 13403 13551
gen 13552
mp 398 13346 13553
intro 13554
= 8 380
imp 13556 89
all 13557
imp 13558 89
imp 13559 365
imp 326 13560
all 13561
imp 13562 369
imp 13563 89
imp 13564 89
imp 326 13565
imp 13566 89
imp 13567 89
all 13568
imp 13569 89
imp 377 13570
all 13571
imp 216 89
all 13573
imp 13574 89
imp 13575 365
imp 326 13576
all 13577
imp 13578 200
imp 13579 89
imp 13580 89
imp 326 13581
imp 13582 89
imp 13583 89
all 13584
imp 13585 89
ind 377
= 59 168
imp 13588 89
all 13589
imp 13590 89
imp 13575 13591
imp 326 13592
all 13593
imp 102 89
imp 13594 13595
imp 13596 89
imp 13597 89
imp 317 13598
imp 13599 89
spec 13584 193 1614
= 313 0
imp 13602 89
all 13603
imp 13604 89
spec 181 0 1614
imp 108 326
imp 322 13607
all 13608
spec 125 51 1614
spec 13609 1 13610
spec 13608 0 13611
mp 326 13612 1614
mp 13575 13613 1614
mp 13605 13606 13614
intro 13615
dne 13616
intro 13617
intro 13618
gen 13619
mp 13594 1614 13620
mp 102 13621 7716
intro 13622
mp 13597 13384 13623
intro 13624
mp 13600 13601 13625
intro 13626
mp 13586 13587 13627
= 8 636
imp 13629 89
all 13630
imp 13631 89
imp 13632 365
imp 326 13633
all 13634
imp 710 89
imp 13635 13636
imp 13637 89
imp 13638 89
imp 326 13639
imp 13640 89
imp 13641 89
all 13642
imp 13643 89
* 5 168
= 313 13645
imp 13646 89
all 13647
imp 13648 89
* 17 380
= 59 13650
imp 13651 89
all 13652
imp 13653 89
imp 13559 13654
imp 326 13655
all 13656
= 113 13645
imp 13658 89
all 13659
imp 13660 89
imp 13661 89
imp 13657 13662
imp 13663 89
imp 13664 89
imp 13649 13665
imp 13666 89
spec 13642 12924 1614
= 313 168
imp 13669 89
all 13670
imp 13671 89
spec 333 1 1614
spec 332 6 13673
mp 326 13674 1614
spec 317 5 1614
mp 13672 13675 13676
mp 13649 1614 13677
imp 13504 89
= 70 112
imp 13680 89
all 13681
imp 13682 89
= 70 148
imp 13684 89
all 13685
imp 13686 89
imp 13683 13687
spec 346 1 1614
spec 345 5 13689
spec 13688 168 13690
imp 445 494
imp 326 13692
spec 13693 1 1614
mp 326 13694 1614
spec 348 17 10975
spec 209 168 10973
mp 13559 13697 1614
mp 13679 13698 1614
mp 384 13696 13699
mp 361 13695 13700
mp 365 13691 13701
mp 13654 1614 13702
intro 13703
= 64 13645
spec 13652 5 1614
= 11096 13650
subst 2300 1 168 1614 2309
* 1 380
= 385 13709
spec 66 168 1614
spec 13710 5 13711
subst 13707 168 1 13708 13712
mp 13705 13706 13713
intro 13714
mp 13654 1614 13715
intro 13716
mp 13679 13704 13717
intro 13718
dne 13719
intro 13720
intro 13721
gen 13722
mp 13657 1614 13723
= 8 13645
imp 13725 89
all 13726
imp 13727 89
spec 6853 1 6854
spec 8588 12924 13729
mp 121 13730 1614
spec 356 1 1614
spec 355 6 13732
mp 13672 13733 13676
mp 13728 13731 13734
mp 13661 13724 13735
intro 13736
mp 13664 13678 13737
intro 13738
mp 13667 13668 13739
intro 13740
intro 13741
mp 121 1614 1614
intro 13743
intro 13744
mp 370 1614 13745
intro 13746
dne 13747
mp 121 13742 13748
intro 13749
mp 368 1614 1614
intro 13751
intro 13752
mp 370 1614 13753
intro 13754
dne 13755
mp 368 13750 13756
intro 13757
mp 371 1614 1614
intro 13759
intro 13760
mp 373 1614 13761
intro 13762
dne 13763
mp 371 13758 13764
intro 13765
mp 373 1614 7023
intro 13767
dne 13768
mp 326 13766 13769
intro 13770
mp 374 13771 1614
mp 13644 1614 13772
intro 13773
gen 13774
mp 376 1614 13775
intro 13776
dne 13777
intro 13778
gen 13779
mp 13572 13628 13780
gen 13781
mp 379 13555 13782
intro 13783
+ 9111 1
= 13785 69
imp 13786 89
all 13787
imp 13788 89
= 25 9111
imp 13790 89
all 13791
imp 13792 89
= 113 9954
imp 13794 89
all 13795
imp 13796 89
+ 9954 1
= 13798 5
imp 13799 89
all 13800
imp 13801 89
imp 13802 121
imp 13797 13803
spec 8589 9108 8590
spec 13804 59 13805
= 5 9108
imp 2299 121
spec 110 5 1614
spec 13808 9108 13809
= 1 9111
refl 9108
law 13812
subst 13811 9108 5 9134 13813
mp 13807 13810 13814
mp 13793 13806 13815
= 13798 148
imp 13817 89
all 13818
imp 13819 89
imp 326 13820
imp 10786 13821
= 147 9965
imp 13823 89
all 13824
imp 13825 89
imp 108 13826
imp 8639 13827
all 13828
= 1642 112
imp 13830 89
all 13831
imp 13832 89
+ 2500 1
= 13834 148
imp 13835 89
all 13836
imp 13837 89
imp 108 13838
imp 13833 13839
all 13840
all 13841
spec 157 5 1614
spec 13842 5 13843
spec 13829 51 13844
spec 13822 1 13845
mp 7054 13846 7056
mp 326 13847 1614
mp 13789 13816 13848
intro 13849
gen 13850
gen 13851
mp 357 13784 13852
intro 13853
+ 11695 1
= 13855 11693
imp 13856 89
all 13857
imp 13858 89
= 9832 18
imp 13860 89
all 13861
imp 13862 89
imp 13863 2137
all 13864
spec 166 5 1614
spec 13865 1 13866
spec 164 51 13867
= 169 11693
imp 13869 89
all 13870
imp 13871 89
= 13855 168
imp 13873 89
all 13874
imp 13875 89
+ 10116 1
= 13877 380
imp 13878 89
all 13879
imp 13880 89
= 13877 5
imp 13882 89
all 13883
imp 13884 89
imp 4972 13885
imp 13881 13886
+ 9287 1
= 13888 17
imp 13889 89
all 13890
imp 13891 89
= 13888 5
imp 13893 89
all 13894
imp 13895 89
imp 108 13896
imp 13892 13897
all 13898
spec 125 11693 1614
spec 13899 6 13900
spec 13887 11725 13901
= 11693 6
imp 11697 13885
spec 110 11693 1614
spec 13904 6 13905
subst 13504 6 2182 11714 13506
subst 11697 2182 6 13907 11694
mp 13903 13906 13908
mp 13876 13902 13909
= 7 11693
imp 13911 89
all 13912
imp 13913 89
= 740 168
imp 13915 89
all 13916
imp 13917 89
imp 186 4972
imp 13918 13919
spec 4985 193 4986
spec 13920 11725 13921
mp 173 13922 1614
= 193 11725
imp 11724 186
spec 110 193 1614
spec 13925 11725 13926
subst 11728 11725 313 11727 11742
subst 11724 313 11725 13928 11744
mp 13924 13927 13929
mp 13914 13923 13930
mp 13872 13910 13931
mp 13859 13868 13932
intro 13933
gen 13934
gen 13935
mp 350 13854 13936
intro 13937
= 9615 430
imp 13939 89
all 13940
imp 13941 89
* 112 64
= 13943 69
spec 13940 64 1614
* 127 2495
= 13946 1
* 335 5
* 9965 17
= 13949 11096
refl 13948
law 13951
subst 13950 335 17 1614 13952
= 1 13949
spec 10472 1 10473
spec 10000 5 13955
subst 13954 13948 13943 13956 13952
subst 13947 13948 69 13953 13957
mp 13944 13945 13958
intro 13959
mp 13942 1614 13960
intro 13961
gen 13962
mp 338 1614 13963
intro 13964
dne 13965
intro 13966
gen 13967
gen 13968
gen 13969
mp 347 13938 13970
intro 13971
+ 11258 1
= 13973 69
imp 13974 89
all 13975
imp 13976 89
= 313 11258
imp 13978 89
all 13979
imp 13980 89
= 13973 5
imp 13982 89
all 13983
imp 13984 89
imp 13985 326
imp 13981 13986
spec 13609 11258 13610
spec 13987 59 13988
= 51 11258
= 51 1
imp 13991 326
spec 110 51 1614
spec 13992 11258 13993
= 1 11258
refl 11258
law 13996
subst 13995 11258 51 11273 13997
mp 13990 13994 13998
mp 13981 13989 13999
= 13973 148
imp 14001 89
all 14002
imp 14003 89
imp 326 14004
imp 571 14005
= 8650 9965
imp 14007 89
all 14008
imp 14009 89
imp 108 14010
imp 441 14011
all 14012
spec 8665 5 8666
spec 14013 51 14014
spec 14006 1 14015
mp 322 14016 1614
mp 326 14017 1614
mp 13977 14000 14018
intro 14019
intro 14020
gen 14021
gen 14022
mp 334 13972 14023
intro 14024
imp 97 317
spec 175 0 1614
spec 14026 1 14027
mp 97 14028 10746
gen 14029
mp 318 14025 14030
intro 14031
= 51 251
imp 14033 89
all 14034
imp 14035 89
imp 14036 89
imp 249 14037
imp 14038 89
= 51 270
imp 14040 89
all 14041
imp 14042 89
imp 14043 89
imp 268 14044
imp 14045 89
= 51 289
imp 14047 89
all 14048
imp 14049 89
imp 14050 89
imp 287 14051
imp 14052 89
imp 14046 14053
imp 262 14054
all 14055
all 14056
imp 14039 89
imp 14057 14058
imp 14059 89
imp 14060 89
imp 14039 14061
imp 14062 89
imp 14063 89
all 14064
imp 14065 89
spec 310 51 1614
s 11258
= 243 14068
imp 14069 89
all 14070
imp 14071 89
* 1 14068
+ 14073 51
= 51 14074
imp 14075 89
all 14076
imp 14077 89
imp 14078 89
imp 14072 14079
imp 14080 89
* 168 51
s 14082
= 7 14083
imp 14084 89
all 14085
imp 14086 89
* 1 14083
+ 14088 5
= 51 14089
imp 14090 89
all 14091
imp 14092 89
imp 14093 89
imp 14087 14094
imp 14095 89
* 281 51
s 14097
= 280 14098
imp 14099 89
all 14100
imp 14101 89
* 1 14098
+ 14103 278
= 51 14104
imp 14105 89
all 14106
imp 14107 89
imp 14108 89
imp 14102 14109
imp 14110 89
imp 14096 14111
imp 262 14112
all 14113
all 14114
imp 14081 89
imp 14115 14116
imp 14117 89
imp 14118 89
imp 14081 14119
imp 14120 89
spec 14064 51 1614
+ 242 0
= 14123 14068
spec 14070 0 1614
= 14123 1
+ 51 51
= 1 14068
= 14068 1
= 1 14127
= 14127 1
+ 51 0
s 14132
= 14133 193
add0 51
law 14135
refl 14133
law 14137
subst 14134 14132 51 14136 14138
addS 51 0
law 14140
subst 14131 14133 242 14139 14141
refl 14127
law 14143
subst 14130 14127 242 14142 14144
= 14068 193
refl 14068
law 14147
subst 14146 11258 51 11273 14148
subst 14129 242 14127 14145 14149
subst 14128 14068 14127 14150 14148
+ 14127 0
add0 14127
law 14153
= 14123 11730
refl 14123
law 14156
subst 14155 242 14127 14145 14157
subst 14126 14152 14127 14154 14158
subst 14126 14127 14068 14151 14159
mp 14124 14125 14160
intro 14161
mp 14072 1614 14162
* 0 14068
+ 14164 51
= 51 14165
spec 14076 0 1614
= 1 14165
= 14165 1
+ 0 51
spec 3 51 1614
= 14165 11725
= 14164 1
* 0 14127
spec 49 14127 1614
= 14164 48
refl 14164
law 14177
subst 14176 14068 14127 14150 14178
subst 14173 14174 0 14175 14179
refl 14165
law 14181
subst 14172 14164 0 14180 14182
subst 14169 14170 51 14171 14183
subst 14168 14165 51 14184 14182
mp 14166 14167 14185
intro 14186
mp 14078 14163 14187
intro 14188
mp 14081 1614 14189
mp 14115 1614 7118
mp 14081 14191 14189
intro 14192
mp 14118 14190 14193
intro 14194
mp 14121 14122 14195
intro 14196
mp 14066 14067 14197
intro 14198
mp 312 14032 14199
intro 14200
mp 186 1614 8434
intro 14202
dne 14203
intro 14204
gen 14205
gen 14206
mp 241 14201 14207
intro 14208
imp 2300 89
spec 209 5 10973
imp 369 361
spec 206 5 1614
spec 14212 1 14213
mp 200 14214 1614
mp 204 14211 14215
spec 13808 1 13809
subst 2300 1 5 1614 2309
mp 104 14217 14218
mp 108 1614 14219
intro 14220
mp 14210 14216 14221
intro 14222
gen 14223
gen 14224
mp 237 14209 14225
intro 14226
imp 117 89
= 221 220
* 112 193
= 220 14230
= 17 112
imp 14231 14232
imp 1311 14233
= 14230 221
imp 14235 2261
imp 2137 14236
all 14237
spec 226 5 1614
spec 14238 17 14239
spec 14234 1 14240
imp 13636 445
spec 206 17 1614
spec 14242 5 14243
mp 14228 14244 1614
mp 457 14241 14245
* 112 6
= 1 14247
refl 220
law 14249
subst 14248 220 221 1614 14250
mp 14229 14246 14251
subst 4709 5 17 14252 4711
mp 37 1614 14253
intro 14254
= 14230 220
imp 14256 2369
imp 132 14257
* 127 193
= 14259 221
= 127 5
imp 14260 14261
imp 1646 14262
all 14263
spec 226 17 1614
spec 14264 5 14265
spec 14258 1 14266
mp 117 14267 1614
mp 222 14268 1614
mp 37 1614 14269
intro 14270
mp 14228 14255 14271
intro 14272
dne 14273
intro 14274
gen 14275
gen 14276
gen 14277
mp 230 14227 14278
intro 14279
= 12924 0
= 127 128
= 1 9293
refl 10120
law 14284
subst 14283 10120 112 10124 14285
subst 14282 0 1 13242 14286
subst 2486 113 17 1614 14287
intro 14288
= 13500 0
= 9783 0
imp 14291 191
spec 218 64 1614
spec 14292 1 14293
+ 2495 5
= 14295 1
= 1 13645
mulS 1 5
law 14298
refl 12924
law 14300
subst 14297 12924 13500 14299 14301
subst 14296 12924 0 1614 14302
mp 14290 14294 14303
mp 191 14289 14304
intro 14305
+ 14247 12924
+ 14247 0
= 14307 14308
+ 1 13645
= 14310 11730
= 13645 0
imp 14311 14312
+ 1 13650
= 14314 13
= 13650 5
imp 14315 14316
all 14317
spec 46 12924 1614
spec 14318 0 14319
spec 14313 14247 14320
* 127 168
+ 14322 13645
= 14323 1
* 113 6
* 6669 168
= 14326 1
* 17 6
* 112 168
= 14329 1
+ 14322 0
= 1 14331
add0 14247
law 14333
refl 14308
law 14335
subst 14332 14308 14247 14334 14336
= 1 14322
refl 14247
law 14339
subst 14338 14247 14328 1614 14340
subst 14330 14247 14308 14337 14341
* 1 168
= 14326 14343
refl 14325
law 14345
subst 14344 113 17 1614 14346
subst 14327 14328 14308 14342 14347
+ 9742 112
+ 64 14349
+ 1 14350
= 1 14326
* 2259 2182
+ 5 127
* 14354 11677
= 14355 1
+ 1 64
+ 14357 14349
+ 11957 1
+ 5 9783
= 14359 14360
spec 22 64 9057
spec 14361 14349 14362
* 1 2182
* 112 2182
+ 14364 14365
* 5 11677
* 127 11677
+ 14367 14368
= 14369 1
+ 14357 14365
+ 11957 14368
= 14372 14359
= 14368 1
+ 112 9742
spec 9512 9742 9513
+ 9954 148
* 127 51
+ 14378 146
= 14379 1
+ 112 148
+ 127 146
= 14382 128
refl 14381
law 14384
subst 14383 148 9742 10497 14385
= 14379 12267
spec 53 112 1614
refl 14377
law 14389
subst 14387 9954 112 14388 14390
subst 14380 14381 14375 14386 14391
* 127 313
+ 14378 9615
= 14393 14394
spec 12035 51 12036
spec 14395 5 14396
subst 14374 14377 14375 14392 14397
subst 14374 14375 14349 14376 14398
refl 14371
law 14400
subst 14373 14365 14349 14399 14401
+ 1 14368
= 14369 14403
= 14367 1
+ 52 64
+ 9108 2495
+ 1 2495
= 14407 14408
refl 14406
law 14410
subst 14409 52 1 9170 14411
spec 9177 5 9178
subst 14405 14406 14357 14412 14413
refl 14366
law 14415
subst 14404 14364 14357 14414 14416
subst 14370 14371 14358 14402 14417
* 14354 1
+ 59 9615
= 14419 14420
spec 79 112 9188
spec 14421 2182 14422
subst 14356 14366 14358 14418 14423
subst 14356 14358 14351 14363 14424
* 2259 6
* 14354 168
= 14427 14419
refl 14426
law 14429
subst 14428 6 2182 11714 14430
spec 9512 1 9513
subst 14344 113 2259 14432 14346
subst 14327 14426 14353 14431 14433
subst 14327 14353 14351 14425 14434
subst 14352 14325 14351 14435 14346
+ 14349 14357
+ 9765 127
+ 14438 11957
= 14439 1
+ 64 112
+ 1 14441
+ 9742 14442
+ 2495 127
+ 5 14444
+ 9765 14445
= 14446 1
+ 9742 14441
+ 1 14448
+ 9765 14444
+ 5 14450
= 14451 8
+ 9765 9783
+ 2495 11128
= 14453 14454
spec 12159 64 12160
spec 14455 112 14456
refl 14449
law 14458
subst 14452 14448 14350 14457 14459
spec 12159 1 12160
spec 11130 14441 14461
subst 14447 14449 14351 14460 14462
+ 112 14357
+ 9742 14464
+ 127 11957
+ 9765 14466
= 14467 11128
= 14466 1
+ 112 64
+ 1 14470
+ 127 2495
+ 5 14472
= 14473 8
spec 9512 64 9513
refl 14471
law 14476
subst 14474 14470 14441 14475 14477
spec 9534 64 9535
subst 14469 14471 14442 14478 14479
refl 14465
law 14481
subst 14468 14464 14442 14480 14482
+ 14438 1
+ 9765 128
= 14484 14485
+ 9880 5
+ 14487 1
= 14488 12155
all 14489
spec 23 9742 1614
spec 14490 112 14491
spec 14486 14357 14492
subst 14440 14465 14443 14483 14493
subst 14440 14443 14351 14463 14494
+ 14349 12924
+ 14438 13645
= 14497 14484
= 13645 1
= 13645 59
subst 14500 6 2182 11714 14301
subst 14499 14364 14357 14414 14501
refl 14496
law 14503
subst 14498 12924 14357 14502 14504
= 14323 14310
= 14322 1
= 14322 9615
subst 14508 6 2182 11714 14340
subst 14507 14365 14349 14399 14509
refl 14307
law 14511
subst 14506 14247 14349 14510 14512
subst 14324 14496 14437 14505 14513
subst 14324 14437 14351 14495 14514
subst 14324 14351 14325 14436 14515
subst 14324 14325 14308 14348 14516
mp 14309 14321 14517
mp 14281 14306 14518
mp 2369 1614 14519
intro 14520
gen 14521
mp 116 1614 14522
intro 14523
dne 14524
intro 14525
intro 14526
gen 14527
gen 14528
gen 14529
mp 227 14280 14530
intro 14531
+ 5 193
= 14533 0
= 193 0
imp 14534 14535
imp 217 14536
all 14537
= 11730 0
= 0 0
imp 14539 14540
ind 217
refl 0
law 14543
intro 14544
mp 14541 14542 14545
= 9 0
nz 8
law 14548
s 18
= 14550 1
+ 17 6
= 1 14552
addS 5 1
law 14554
refl 14533
law 14556
subst 14553 14533 9 14555 14557
subst 14551 14533 0 1614 14558
mp 14547 14549 14559
intro 14560
dne 14561
intro 14562
intro 14563
gen 14564
mp 14538 14546 14565
gen 14566
mp 219 14532 14567
intro 14568
spec 4985 1 4986
spec 10740 5 14570
spec 6001 1 6002
mp 108 14572 1614
mp 187 14573 1614
mp 186 14571 14574
mp 204 14575 1614
mp 7099 7100 14576
intro 14577
dne 14578
intro 14579
intro 14580
gen 14581
gen 14582
mp 215 14569 14583
intro 14584
mp 192 13239 1614
spec 1303 1 1614
+ 636 5
= 14588 1
= 1 133
refl 135
law 14591
subst 14590 135 17 1614 14592
subst 4619 17 135 14593 4627
= 14588 128
+ 51 2259
+ 112 193
+ 127 6
= 1 14598
= 14598 1
+ 112 313
+ 127 2182
= 14602 1
+ 51 113
+ 51 6669
= 14605 313
refl 14604
law 14607
subst 14606 113 2259 14432 14608
+ 127 313
+ 51 128
= 14610 14611
spec 9524 51 9525
spec 14612 1 14613
subst 14603 14604 14596 14609 14614
= 14598 128
refl 14597
law 14617
subst 14616 193 313 11744 14618
subst 14600 14601 14596 14615 14619
subst 14599 14597 14596 14620 14618
+ 9909 1
+ 9257 5
= 14623 1
+ 9257 1
= 14625 14611
spec 11143 112 11144
spec 14626 1 14627
subst 14624 14604 14596 14609 14628
= 14588 13
refl 740
law 14631
subst 14630 380 9909 10134 14632
subst 14589 14622 14596 14629 14633
subst 14589 14596 14597 14621 14634
subst 14595 193 5 12478 14635
subst 14589 135 17 14594 14636
mp 1264 14587 14637
intro 14638
mp 1305 1614 14639
intro 14640
gen 14641
mp 196 14586 14642
intro 14643
dne 14644
mp 1267 1614 14645
intro 14646
= 112 113
= 1 10120
refl 11700
law 14650
subst 14649 11700 17 12105 14651
subst 14648 0 1 13242 14652
subst 1763 25 5 1614 14653
mp 37 1614 14654
intro 14655
dne 14656
mp 1267 1614 14657
intro 14658
mp 192 14647 14659
intro 14660
dne 14661
mp 1267 1614 14662
intro 14663
gen 14664
mp 107 1614 14665
intro 14666
dne 14667
intro 14668
intro 14669
gen 14670
gen 14671
mp 211 14585 14672
intro 14673
= 8 168
imp 14675 89
all 14676
imp 14677 89
imp 238 14678
all 14679
imp 206 14680
all 14681
imp 97 89
imp 14683 13575
all 14684
ind 206
mp 97 1614 10746
intro 14687
dne 14688
intro 14689
gen 14690
mp 14685 14686 14691
= 25 380
imp 14693 89
all 14694
imp 14695 89
spec 175 1 1614
spec 174 17 14697
spec 14242 1 1614
= 637 6
imp 14700 89
all 14701
imp 14702 89
imp 710 14703
spec 175 17 1614
spec 14704 1 14705
mp 121 14706 1614
subst 4982 193 5 12478 14707
mp 1267 1614 14708
intro 14709
mp 369 14699 14710
mp 361 14698 14711
subst 13632 193 5 12478 14712
mp 14696 1614 14713
intro 14714
gen 14715
mp 196 14586 14716
intro 14717
dne 14718
mp 14678 1614 14719
intro 14720
spec 97 6 1614
subst 13559 0 1 13242 14722
mp 14678 1614 14723
intro 14724
mp 192 14721 14725
intro 14726
dne 14727
intro 14728
gen 14729
intro 14730
gen 14731
mp 14682 14692 14732
mp 207 14674 14733
intro 14734
imp 14535 89
= 6 193
imp 14737 89
all 14738
imp 14739 89
imp 14736 14740
imp 198 14741
all 14742
imp 14540 89
= 0 193
imp 14745 89
all 14746
imp 14747 89
imp 14744 14748
ind 198
mp 14540 1614 14544
intro 14751
dne 14752
intro 14753
mp 14749 14750 14754
= 193 193
spec 14738 1 1614
refl 193
law 14758
mp 14756 14757 14759
intro 14760
intro 14761
intro 14762
gen 14763
mp 14743 14755 14764
mp 199 14735 14765
intro 14766
mp 186 14571 1614
spec 110 1 1614
spec 109 5 14769
subst 4709 5 1 1614 4711
mp 2300 14770 14771
mp 204 14768 14772
mp 7099 7100 14773
intro 14774
intro 14775
gen 14776
gen 14777
mp 190 14767 14778
intro 14779
nz 1
law 14781
= 14533 11698
+ 1 6
= 14784 11730
= 6 0
imp 14785 14786
+ 1 168
= 14788 13
= 168 5
imp 14789 14790
all 14791
spec 46 193 1614
spec 14792 0 14793
spec 14787 5 14794
= 14552 1
= 1 11700
refl 11698
law 14798
subst 14797 11698 5 11704 14799
subst 11676 5 11698 14800 1614
+ 17 2182
= 14802 1
+ 17 313
= 14804 11686
spec 9365 51 9366
spec 14805 1 14806
subst 14803 10598 11673 11684 14807
= 14552 25
subst 14809 193 313 11744 14557
subst 14796 10597 11673 14808 14810
subst 14796 11673 7 11719 14811
subst 14796 7 11698 14801 14812
mp 14783 14795 14813
mp 14535 14782 14814
mp 89 1614 14815
intro 14816
gen 14817
mp 179 1614 14818
intro 14819
dne 14820
intro 14821
gen 14822
mp 182 14780 14823
intro 14824
spec 13916 1 1614
+ 380 5
= 14827 193
subst 2268 25 5 1614 2286
subst 4709 5 25 14829 4711
= 14827 1
+ 51 42
s 25
s 135
= 1 14834
= 14834 1
+ 42 51
+ 5 112
+ 14838 51
= 14839 1
+ 1 11677
spec 10599 17 10601
+ 1 11695
+ 5 10116
= 14844 8
refl 14843
law 14846
subst 14845 11695 11677 12100 14847
+ 14838 1
= 14849 9363
spec 22 17 9057
spec 14850 51 14851
subst 14840 14843 14841 14848 14852
subst 14840 14841 14832 14842 14853
s 42
= 1 14839
+ 42 0
s 14857
+ 14838 0
s 14859
= 14860 193
add0 42
law 14862
refl 14858
law 14864
subst 14861 14857 42 14863 14865
addS 42 0
law 14867
subst 14840 14858 14855 14866 14868
refl 14837
law 14870
subst 14856 14837 14855 14869 14871
= 14834 193
spec 6860 1 6861
refl 14833
law 14875
subst 14873 25 42 14874 14876
subst 14836 14855 14837 14872 14877
subst 14836 14837 14832 14854 14878
subst 14835 14833 14832 14879 14876
+ 9909 5
= 14881 1
+ 51 135
= 14883 313
refl 11686
law 14885
subst 14884 25 42 14874 14886
= 14622 14604
spec 11143 17 11144
spec 14888 1 14889
subst 14882 11686 14832 14887 14890
= 14827 13
refl 169
law 14893
subst 14892 168 11677 12115 14894
subst 14831 11685 14832 14891 14895
subst 14831 14832 14833 14880 14896
subst 14828 25 5 14830 14897
mp 170 14826 14898
intro 14899
mp 13918 1614 14900
intro 14901
gen 14902
mp 107 1614 14903
intro 14904
dne 14905
intro 14906
gen 14907
gen 14908
mp 176 14825 14909
intro 14910
spec 130 1 1614
+ 113 5
= 14913 18
= 9832 113
= 6669 112
imp 14915 14916
= 6555 8
= 6554 5
imp 14918 14919
all 14920
spec 40 113 1614
spec 14921 17 14922
spec 14917 5 14923
+ 6669 17
= 14925 1
+ 1 14838
+ 133 5
= 1 14928
= 14928 1
+ 17 127
+ 14931 5
= 14932 1
+ 5 2259
spec 32 112 9381
+ 17 6669
= 14936 25
refl 9363
law 14938
subst 14937 113 2259 14432 14939
+ 14931 1
+ 17 128
= 14941 14942
spec 9015 112 9016
spec 14943 1 14944
subst 14933 9363 14934 14940 14945
subst 14933 14934 14927 14935 14946
= 14928 13
spec 9512 5 9513
refl 159
law 14950
subst 14948 135 14838 14949 14951
subst 14930 14849 14927 14947 14952
subst 14929 159 14927 14953 14951
+ 2259 5
+ 14354 17
= 14956 1
+ 1 135
+ 5 133
= 14959 8
refl 14958
law 14961
subst 14960 135 14838 14949 14962
+ 14354 1
= 14964 9533
spec 22 112 9057
spec 14965 5 14966
subst 14957 14958 14927 14963 14967
= 14925 42
refl 14913
law 14970
subst 14969 113 2259 14432 14971
subst 14926 14955 14927 14968 14972
subst 14926 14927 159 14954 14973
subst 14926 159 18 1614 14974
mp 14914 14924 14975
mp 114 14912 14976
intro 14977
mp 132 1614 14978
intro 14979
gen 14980
mp 162 1614 14981
intro 14982
dne 14983
intro 14984
gen 14985
gen 14986
gen 14987
mp 167 14911 14988
intro 14989
* 446 112
+ 14991 1
= 14992 146
imp 14993 89
all 14994
imp 14995 89
* 590 127
+ 14997 1
= 14998 14991
imp 14999 89
all 15000
imp 15001 89
+ 9742 9615
+ 14991 15003
= 15004 146
spec 15000 15003 1614
+ 9765 64
+ 14997 15007
= 15008 2529
= 1 8906
refl 553
law 15011
subst 15010 553 127 1614 15012
subst 4110 127 553 15013 4274
* 8906 5
+ 9765 15015
+ 14997 15016
* 8906 1
= 15017 15018
= 1 6669
refl 113
law 15021
subst 15020 113 17 1614 15022
subst 4619 17 113 15023 4627
= 15017 1
+ 9742 9880
+ 4042 15026
+ 64 15027
* 553 113
* 8906 6669
= 1 15030
= 15030 1
+ 5 446
* 15033 2259
+ 17 590
* 15035 14354
= 15036 1
+ 64 9742
+ 4042 9880
+ 15038 15039
+ 2495 9765
* 127 590
+ 3680 15042
+ 15041 15043
= 15044 1
+ 9742 15039
+ 64 15046
+ 9765 15043
+ 2495 15048
= 15049 9783
+ 9765 8985
+ 3680 11128
= 15051 15052
spec 12159 4042 12160
spec 15053 9880 15054
refl 15047
law 15056
subst 15050 15046 15027 15055 15057
+ 15041 1
= 15059 14454
spec 9900 9742 9901
spec 15060 15039 15061
subst 15045 15047 15028 15058 15062
* 5 2259
* 446 2259
+ 15064 15065
* 17 14354
* 590 14354
+ 15067 15068
= 15069 1
+ 15038 15065
+ 15041 15068
= 15072 15059
= 15068 1
+ 9273 14991
+ 3688 14997
= 15076 1
+ 4042 14991
+ 3680 14997
= 15079 8985
spec 2506 112 2507
refl 15078
law 15082
subst 15080 14991 9880 15081 15083
+ 1 14997
= 15076 15085
refl 15075
law 15087
subst 15086 9273 4042 9597 15088
subst 15077 15078 15039 15084 15089
* 590 8
+ 3688 2478
= 15091 15092
* 597 8
+ 2539 2477
= 15094 15095
all 15096
spec 74 446 1614
spec 15097 1 15098
spec 15093 112 15099
subst 15074 15075 15039 15090 15100
refl 15071
law 15102
subst 15073 15065 15039 15101 15103
+ 1 15068
= 15069 15105
= 15067 1
+ 59 9742
+ 69 9765
= 15109 11979
refl 15108
law 15111
subst 15110 59 64 11188 15112
spec 9125 1 9126
spec 72 112 15114
subst 15107 15108 15038 15113 15115
refl 15066
law 15117
subst 15106 15064 15038 15116 15118
subst 15070 15071 15040 15104 15119
* 15035 1
+ 70 2478
= 15121 15122
* 135 1
+ 335 59
= 15124 15125
all 15126
spec 80 5 1614
spec 15127 446 15128
spec 15123 2259 15129
subst 15037 15066 15040 15120 15130
subst 15037 15040 15028 15063 15131
* 15033 113
* 15035 6669
= 15134 15121
refl 15133
law 15136
subst 15135 113 2259 14432 15137
* 1 6669
= 15030 15139
spec 9219 5 9220
refl 15029
law 15142
subst 15140 553 15033 15141 15143
subst 15032 15133 15034 15138 15144
subst 15032 15034 15028 15132 15145
subst 15031 15029 15028 15146 15143
+ 4042 9742
+ 64 15148
+ 9880 15149
+ 3680 9765
+ 2495 15151
+ 15042 15152
= 15153 1
+ 9880 15148
+ 64 15155
+ 15042 15151
+ 2495 15157
= 15158 9783
= 15157 1
+ 9880 9742
+ 4042 15161
+ 15042 9765
+ 3680 15163
= 15164 8985
+ 15042 1
+ 1 15042
= 15166 15167
spec 15 9880 1614
spec 15168 9742 15169
refl 15162
law 15171
subst 15165 15161 15026 15170 15172
+ 15042 8985
+ 3680 15166
= 15174 15175
* 446 597
+ 15177 8
+ 15177 1
+ 5 15179
= 15178 15180
all 15181
spec 34 9880 1614
spec 15182 4042 15183
spec 15176 9742 15184
subst 15160 15162 15027 15173 15185
refl 15156
law 15187
subst 15159 15155 15027 15186 15188
+ 15042 9783
+ 2495 15166
= 15190 15191
spec 15182 64 15183
spec 15192 15148 15193
subst 15154 15156 15028 15189 15194
* 553 1
+ 9742 15196
+ 9880 15197
+ 15042 15016
= 15199 15166
= 15016 1
+ 64 4042
+ 9742 15202
+ 2495 3680
+ 9765 15204
= 15205 1
+ 9742 4042
+ 64 15207
+ 9765 3680
+ 2495 15209
= 15210 9783
spec 11980 4042 11981
refl 15208
law 15213
subst 15211 15207 15148 15212 15214
spec 14455 4042 14456
subst 15206 15208 15149 15215 15216
= 15016 11128
= 15015 1
* 15033 1
* 15035 5
= 15221 1
+ 59 9273
+ 69 3688
= 15224 1
+ 64 9273
+ 2495 3688
= 15227 9783
refl 15226
law 15229
subst 15228 9273 4042 9597 15230
= 15224 9601
refl 15223
law 15233
subst 15232 59 64 11188 15234
subst 15225 15226 15202 15231 15235
spec 15123 1 15129
subst 15222 15223 15202 15236 15237
= 15015 64
refl 15196
law 15240
subst 15239 553 15033 15141 15241
subst 15219 15220 15202 15238 15242
refl 15197
law 15244
subst 15218 15196 15202 15243 15245
subst 15201 15203 15149 15217 15246
refl 15198
law 15248
subst 15200 15197 15149 15247 15249
+ 1 15016
= 15017 15251
+ 14991 15197
refl 15253
law 15254
subst 15252 14991 9880 15081 15255
subst 15025 15198 15150 15250 15256
subst 15025 15150 15028 15195 15257
subst 15025 15028 15029 15147 15258
subst 15019 113 17 15024 15259
subst 15009 553 127 15014 15260
mp 15005 15006 15261
intro 15262
mp 15002 1614 15263
intro 15264
gen 15265
mp 116 1614 15266
intro 15267
dne 15268
mp 14996 1614 15269
intro 15270
gen 15271
mp 131 1614 15272
intro 15273
dne 15274
intro 15275
intro 15276
gen 15277
gen 15278
gen 15279
gen 15280
mp 158 14990 15281
intro 15282
+ 1177 1
= 15284 133
imp 15285 89
all 15286
imp 15287 89
+ 590 127
+ 15289 1
= 15290 1177
imp 15291 89
all 15292
imp 15293 89
+ 1177 8
= 15295 133
spec 15292 8 1614
+ 15289 18
= 15298 2259
+ 8906 1
= 15298 15300
= 15298 1
+ 112 446
+ 5 15303
+ 1 15304
+ 553 113
+ 8906 6669
= 1 15307
= 15307 1
+ 15033 2259
+ 15035 14354
= 15311 1
+ 1 15303
+ 5 15313
spec 32 15303 9381
+ 446 2259
+ 5 15316
+ 590 14354
+ 17 15318
= 15319 25
= 15318 1
+ 1 1177
+ 5 15289
= 15323 8
spec 9219 112 9220
refl 15322
law 15326
subst 15324 1177 15303 15325 15327
+ 590 8
+ 5 1030
= 15329 15330
+ 597 8
+ 5 1965
= 15332 15333
all 15334
spec 34 446 1614
spec 15335 1 15336
spec 15331 112 15337
subst 15321 15322 15313 15328 15338
refl 15317
law 15340
subst 15320 15316 15313 15339 15341
+ 15035 1
+ 17 1030
= 15343 15344
spec 9015 446 9016
spec 15345 2259 15346
subst 15312 15317 15314 15342 15347
subst 15312 15314 15305 15315 15348
+ 15033 113
+ 15035 6669
= 15351 15343
refl 15350
law 15353
subst 15352 113 2259 14432 15354
+ 1 6669
= 15307 15356
refl 15306
law 15358
subst 15357 553 15033 15141 15359
subst 15309 15350 15310 15355 15360
subst 15309 15310 15305 15349 15361
subst 15308 15306 15305 15362 15359
+ 15303 13
+ 127 590
+ 15365 9066
= 15366 1
+ 1 15033
+ 112 15368
+ 5 15035
+ 127 15370
= 15371 1
+ 112 15033
+ 1 15373
+ 127 15035
+ 5 15375
= 15376 8
+ 127 25
= 15378 14942
spec 9524 5 9525
spec 15379 446 15380
refl 15374
law 15382
subst 15377 15373 15304 15381 15383
spec 9534 15033 9535
subst 15372 15374 15305 15384 15385
+ 446 13
+ 112 15387
+ 590 9066
+ 127 15389
= 15390 128
= 15389 1
+ 1 553
+ 5 8906
= 15394 8
refl 15393
law 15396
subst 15395 553 15033 15141 15397
spec 15331 5 15337
subst 15392 15393 15368 15398 15399
refl 15388
law 15401
subst 15391 15387 15368 15400 15402
+ 15365 1
+ 127 1030
= 15404 15405
+ 553 1
= 15407 9521
all 15408
spec 23 112 1614
spec 15409 446 15410
spec 15406 13 15411
subst 15367 15388 15369 15403 15412
subst 15367 15369 15305 15386 15413
+ 15303 8
+ 15365 18
= 15416 15404
refl 15415
law 15418
subst 15417 8 13 9323 15419
+ 1 18
= 15298 15421
refl 15295
law 15423
subst 15422 1177 15303 15325 15424
subst 15302 15415 15364 15420 15425
subst 15302 15364 15305 15414 15426
subst 15302 15305 15306 15363 15427
subst 15301 113 17 15024 15428
subst 15299 553 127 15014 15429
mp 15296 15297 15430
intro 15431
mp 15294 1614 15432
intro 15433
gen 15434
mp 116 1614 15435
intro 15436
dne 15437
mp 15288 1614 15438
intro 15439
gen 15440
mp 131 1614 15441
intro 15442
dne 15443
intro 15444
intro 15445
gen 15446
gen 15447
gen 15448
gen 15449
mp 145 15283 15450
intro 15451
= 9532 17
spec 13831 8 1614
+ 446 18
= 15455 1
= 15455 13
= 1 6554
subst 15458 6669 112 1614 6676
refl 112
law 15460
subst 10933 112 6669 15459 15461
+ 1 14354
+ 6554 5
= 1 15464
= 15464 1
+ 6857 5
= 15467 1
+ 5 4249
spec 32 127 9381
+ 17 553
= 15471 25
spec 9288 1 9289
refl 9533
law 15474
subst 15472 128 4249 15473 15475
+ 6857 1
+ 17 1642
= 15477 15478
spec 9015 127 9016
spec 15479 1 15480
subst 15468 9533 15469 15476 15481
subst 15468 15469 15463 15470 15482
= 15464 13
spec 9288 5 9289
refl 9832
law 15486
subst 15484 6669 14354 15485 15487
subst 15466 14964 15463 15483 15488
subst 15465 9832 15463 15489 15487
+ 127 13
+ 446 9066
= 15492 1
+ 5 6554
= 15494 8
refl 15356
law 15496
subst 15495 6669 14354 15485 15497
all 15331
spec 34 127 1614
spec 15499 1 15500
spec 9523 5 15501
subst 15493 15356 15463 15498 15502
= 15455 1642
refl 9532
law 15505
subst 15504 8 13 9323 15506
subst 15456 15491 15463 15503 15507
subst 15456 15463 9832 15490 15508
subst 15457 6669 112 15462 15509
subst 15456 113 17 15024 15510
mp 15453 15454 15511
intro 15512
mp 13833 1614 15513
intro 15514
gen 15515
mp 116 1614 15516
intro 15517
dne 15518
mp 2137 1614 15519
intro 15520
gen 15521
mp 116 1614 15522
intro 15523
dne 15524
intro 15525
intro 15526
gen 15527
gen 15528
gen 15529
mp 126 15452 15530
intro 15531
= 11698 1
spec 106 0 1614
= 11700 1
subst 15535 5 1 1614 11704
mp 15533 15534 15536
intro 15537
intro 15538
gen 15539
gen 15540
mp 111 15532 15541
intro 15542
= 11725 193
spec 100 51 1614
= 1 6
subst 15546 193 313 11744 14759
subst 11729 313 193 15547 11727
mp 15544 15545 15548
intro 15549
gen 15550
mp 103 15543 15551
intro 15552
spec 95 1 1614
spec 3 1 1614
mp 3 15554 15555
intro 15556
gen 15557
mp 98 15553 15558
intro 15559
= 11730 1
spec 90 0 1614
mp 15561 15562 11734
intro 15563
gen 15564
mp 93 15560 15565
intro 15566
* 69 193
* 17 221
= 15568 15569
imp 84 15570
all 15571
* 59 0
* 1 0
* 5 15574
= 15573 15575
ind 84
* 69 0
= 15578 1
* 5 0
* 17 0
= 15581 70
= 1 15580
mul0 1
law 15584
refl 15574
law 15586
subst 15583 15574 0 15585 15587
refl 15580
law 15589
subst 15582 0 15574 15588 15590
= 1 15581
mul0 5
law 15593
subst 15592 15580 0 15594 15590
subst 2382 15580 15575 15591 15595
mul0 59
law 15597
subst 15579 0 15575 15596 15598
mp 15576 15577 15599
* 430 6
= 15601 1
+ 82 69
* 430 5
+ 15604 430
= 15605 1
+ 83 69
+ 12401 430
= 15608 1
+ 59 5
* 17 15610
+ 69 17
* 112 15612
= 15613 335
= 1 14328
mulS 5 1
law 15616
refl 221
law 15618
subst 15615 221 15610 15617 15619
refl 15611
law 15621
subst 15614 15610 221 15620 15622
= 1 15613
+ 69 1
* 112 15625
+ 12401 335
= 15626 15627
spec 9968 59 9969
spec 15628 5 15629
subst 15624 15611 15607 15630 15622
subst 15609 15611 15569 15623 15631
= 15605 11482
refl 15603
law 15634
subst 15633 82 83 1614 15635
subst 15606 15607 15569 15632 15636
mulS 69 1
law 15638
subst 15602 15603 15569 15637 15639
intro 15640
gen 15641
mp 15572 15600 15642
gen 15643
gen 15644
mp 87 15567 15645
intro 15646
* 1573 5
= 15648 1
* 1 18
* 5 1573
= 15651 1
+ 11096 64
+ 9742 2495
= 15654 1
+ 70 64
+ 148 2495
+ 148 1
= 15657 15658
spec 66 1 1614
spec 65 5 15660
refl 15656
law 15662
subst 15659 64 59 15661 15663
= 15654 14408
spec 65 17 15660
refl 15653
law 15667
subst 15665 11096 70 15666 15668
subst 15655 15656 77 15664 15669
* 5 113
+ 9742 59
= 15671 15672
spec 73 17 9162
spec 15673 5 15674
subst 15652 15653 77 15670 15675
* 1573 1
* 1 1573
= 15677 15678
spec 66 18 1614
spec 15679 1 15680
subst 15649 15650 77 15676 15681
gen 15682
gen 15683
gen 15684
mp 81 15647 15685
intro 15686
* 17 14533
+ 69 220
= 15688 15689
imp 72 15690
all 15691
* 5 11730
+ 59 15580
= 15693 15694
ind 72
* 17 11698
= 15697 1
= 69 1
+ 59 0
+ 69 0
= 15701 15625
refl 15700
law 15703
subst 15702 0 15580 15595 15704
= 1 15701
add0 59
law 15707
subst 15706 15700 59 15708 15704
subst 15699 15700 15694 15705 15709
= 15697 70
refl 15693
law 15712
subst 15711 11730 1 11734 15713
subst 15698 59 15694 15710 15714
mp 15695 15696 15715
* 112 14552
= 15717 1
* 17 9
* 112 14550
= 15720 1
+ 68 17
* 112 18
+ 15723 112
= 15724 1
+ 71 17
+ 430 148
+ 15727 112
= 15728 1
+ 70 17
+ 69 15730
+ 148 112
+ 430 15732
+ 430 1
= 15733 15734
mulS 17 1
law 15736
subst 14248 220 15730 15737 14250
refl 15731
law 15739
subst 15735 15730 220 15738 15740
+ 15727 1
+ 430 15658
= 15742 15743
+ 3922 5
+ 15745 1
+ 3922 8
= 15746 15747
all 15748
spec 23 69 1614
spec 15749 70 15750
spec 15744 17 15751
subst 15729 15731 15689 15741 15752
= 15724 2259
refl 15722
law 15755
subst 15754 68 71 1614 15756
subst 15725 15726 15689 15753 15757
mulS 17 8
law 15759
subst 15721 15722 15689 15758 15760
= 15717 335
refl 15688
law 15763
subst 15762 14533 9 14555 15764
subst 15718 15719 15689 15761 15765
intro 15766
gen 15767
mp 15692 15716 15768
gen 15769
gen 15770
mp 75 15687 15771
intro 15772
= 221 13262
imp 65 15774
all 15775
= 15574 48
ind 65
= 15580 1
* 0 5
= 1 15780
spec 49 1 1614
refl 48
law 15783
subst 15781 48 0 15782 15784
subst 15779 0 48 15785 15585
mp 15777 15778 15786
= 14328 1
= 15612 1
+ 64 5
= 1 6017
spec 62 1 1614
spec 61 5 15792
refl 13262
law 15794
subst 15791 13262 15790 15793 15795
= 15612 42
refl 15610
law 15798
subst 15797 59 64 1614 15799
subst 15789 15790 13262 15796 15800
subst 15788 15610 13262 15801 15617
intro 15802
gen 15803
mp 15776 15787 15804
gen 15805
mp 67 15773 15806
intro 15807
* 6 193
+ 221 193
= 15809 15810
imp 61 15811
all 15812
+ 15574 0
= 13385 15814
ind 61
= 13389 1
+ 15580 0
= 1 15818
add0 15574
law 15820
refl 15814
law 15822
subst 15819 15814 15574 15821 15823
subst 2382 15574 15814 15824 15588
subst 15817 0 15814 15825 13393
mp 15815 15816 15826
* 168 6
= 15828 1
+ 278 168
= 15830 1
+ 60 6
+ 69 5
+ 15833 168
= 15834 1
+ 60 5
s 15836
+ 15833 17
s 15838
= 15839 1
+ 15610 1
s 15841
+ 15612 5
s 15843
= 15844 1
+ 15610 193
+ 15612 6
= 15847 14784
refl 15846
law 15849
subst 15848 15610 221 15620 15850
= 1 15847
addS 15610 1
law 15853
subst 15852 15846 15842 15854 15850
subst 15845 15846 15810 15851 15855
= 15839 193
+ 15833 1
+ 15625 5
= 15858 15859
+ 523 1
+ 15734 5
= 15861 15862
all 15863
spec 29 59 1614
spec 15864 1 15865
spec 15860 5 15866
refl 15837
law 15868
subst 15857 15836 15841 15867 15869
subst 15840 15842 15810 15856 15870
addS 60 5
law 15872
subst 15835 15837 15810 15871 15873
= 15830 14788
subst 15875 58 60 1614 13513
subst 15831 15832 15810 15874 15876
mulS 6 1
law 15878
subst 15829 13511 15810 15877 15879
intro 15880
gen 15881
mp 15813 15827 15882
gen 15883
mp 63 15808 15884
intro 15885
* 51 193
= 15887 193
imp 56 15888
all 15889
* 51 0
= 15891 0
ind 56
mul0 51
law 15894
mp 15892 15893 15895
* 51 6
= 15897 1
+ 55 51
+ 244 51
= 15900 1
+ 55 0
s 15902
+ 244 0
s 15904
= 15905 1
s 55
= 245 193
refl 15907
law 15909
subst 15908 55 1 1614 15910
= 15905 193
add0 55
law 15913
refl 15903
law 15915
subst 15912 15902 55 15914 15916
subst 15906 15907 193 15911 15917
addS 55 0
law 15919
subst 15901 15903 193 15918 15920
mulS 51 1
law 15922
subst 15898 15899 193 15921 15923
intro 15924
gen 15925
mp 15890 15896 15926
mp 57 15886 15927
intro 15928
= 9108 1
+ 15574 1
+ 15580 5
= 15932 1
= 15932 13
refl 15931
law 15935
subst 15934 15574 0 15585 15936
subst 15933 2 1 15555 15937
mulS 1 0
law 15939
subst 15930 15931 1 15938 15940
gen 15941
mp 54 15929 15942
intro 15943
* 0 193
= 15945 0
imp 49 15946
all 15947
* 0 0
= 15949 0
ind 49
mul0 0
law 15952
mp 15950 15951 15953
* 0 6
= 15955 1
+ 48 0
+ 15780 0
= 15958 1
add0 48
law 15960
subst 15959 48 0 1614 15961
mulS 0 1
law 15963
subst 15956 15957 0 15962 15964
intro 15965
gen 15966
mp 15948 15954 15967
mp 50 15944 15968
intro 15969
= 113 25
imp 15971 2369
= 128 8
imp 15973 14261
all 15974
spec 40 17 1614
spec 15975 5 15976
spec 15972 1 15977
= 135 1
= 14838 1
spec 14 5 11726
subst 15980 13 8 15981 1614
subst 15979 42 8 15982 14874
mp 36 15978 15983
intro 15984
gen 15985
gen 15986
gen 15987
mp 47 15970 15988
intro 15989
+ 17 193
= 15991 14533
imp 15992 37
imp 38 15993
all 15994
= 11698 11730
imp 15996 104
ind 38
subst 15535 11730 1 11734 1614
subst 2299 11698 1 15999 14800
intro 16000
mp 15997 15998 16001
= 14833 9
inj 25 8
law 16004
+ 112 6
= 16006 1
subst 16007 14533 9 14555 1614
= 1 16006
addS 17 1
law 16010
refl 15991
law 16012
subst 16009 15991 14833 16011 16013
subst 14836 15991 9 16008 16014
mp 16003 16005 16015
mp 36 1614 16016
intro 16017
intro 16018
gen 16019
mp 15995 16002 16020
gen 16021
gen 16022
mp 41 15990 16023
intro 16024
+ 112 18
= 16026 1
+ 1573 5
= 16028 1
+ 9066 1
+ 17 112
+ 16031 1
= 16032 9810
spec 9015 17 9016
spec 16033 1 16034
= 16028 13
spec 6860 5 6861
refl 19
law 16038
subst 16036 18 9066 16037 16039
subst 16029 16030 31 16035 16040
= 1 16028
+ 1573 1
= 16043 9809
spec 9834 5 9835
spec 16044 1 16045
subst 16042 19 20 16046 16039
subst 16027 19 31 16041 16047
gen 16048
gen 16049
gen 16050
mp 35 16025 16051
intro 16052
+ 17 13
+ 135 17
= 1 16055
spec 9834 1 9835
spec 9014 5 16057
refl 26
law 16059
subst 16056 26 16054 16058 16060
= 16026 113
refl 20
law 16063
subst 16062 8 13 9323 16064
subst 16027 16054 26 16061 16065
subst 16029 20 26 16066 16046
gen 16067
gen 16068
gen 16069
mp 30 16053 16070
intro 16071
+ 18 193
+ 17 14533
= 16073 16074
imp 21 16075
all 16076
+ 8 0
+ 5 11730
= 16078 16079
ind 21
+ 18 0
= 16082 1
= 1 11698
refl 11730
law 16085
subst 16084 11730 1 11734 16086
refl 8
law 16088
subst 2258 1 11730 16087 16089
add0 8
law 16091
subst 16083 8 16079 16090 16092
mp 16080 16081 16093
+ 1573 6
= 16095 1
s 19
s 16028
= 16098 1
s 20
s 16026
= 16101 1
+ 17 9
+ 112 14550
= 16104 113
refl 16103
law 16106
subst 16105 9 14533 14558 16107
= 1 16104
addS 17 8
law 16110
subst 16109 16103 16100 16111 16107
subst 16102 16103 16074 16108 16112
= 16098 193
refl 16097
law 16115
subst 16114 19 20 1614 16116
subst 16099 16100 16074 16113 16117
addS 18 1
law 16119
subst 16096 16097 16074 16118 16120
intro 16121
gen 16122
mp 16077 16094 16123
gen 16124
gen 16125
mp 24 16072 16126
intro 16127
= 14533 11668
imp 14 16129
all 16130
= 11730 2
ind 14
+ 0 5
= 1 16134
refl 2
law 16136
subst 16135 2 1 15555 16137
subst 15533 1 2 16138 11734
mp 16132 16133 16139
s 13
= 1 11671
spec 11 1 1614
spec 10 5 16143
subst 16142 11668 16141 16144 11746
= 14550 193
refl 9
law 16147
subst 16146 8 13 1614 16148
subst 14551 16141 11668 16145 16149
subst 14796 9 11668 16150 14555
intro 16151
gen 16152
mp 16131 16140 16153
gen 16154
mp 16 16128 16155
intro 16156
+ 6 193
s 14533
= 16158 16159
imp 10 16160
all 16161
+ 193 0
= 16163 11731
ind 10
+ 6 0
= 16166 1
subst 14737 1 11730 16087 14759
add0 193
law 16169
subst 16167 193 11731 16168 16170
mp 16164 16165 16171
+ 168 6
= 16173 1
s 7
s 11674
= 16176 1
s 9
s 14550
= 16179 193
refl 16178
law 16181
subst 16180 9 14533 14558 16182
= 16176 193
refl 16175
law 16185
subst 16184 7 9 1614 16186
subst 16177 16178 16159 16183 16187
addS 6 1
law 16189
subst 16174 16175 16159 16188 16190
intro 16191
gen 16192
mp 16162 16172 16193
gen 16194
mp 12 16157 16195
intro 16196
+ 0 193
= 16198 193
imp 3 16199
all 16200
+ 0 0
= 16202 0
ind 3
add0 0
law 16205
mp 16203 16204 16206
+ 0 6
= 16208 1
s 2
s 16134
= 16211 193
refl 16210
law 16213
subst 16212 2 1 1614 16214
addS 0 1
law 16216
subst 16209 16210 193 16215 16217
intro 16218
gen 16219
mp 16201 16207 16220
mp 4 16197 16221"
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
noncomputable def part6 := take Peanis.Theory.pa part5.rest 4
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 5
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 5 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (n0 + n1)) → False)) → False) → (((Nat.succ 0) + n4) = (n0 + n1))) → ((((∀ n5 : Nat, ((((n0 + n1) + n5) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n5 : Nat, (((n1 + n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n1 + n5) = n4) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n4) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n4) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n4) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n2) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, ((((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (n0 + n1)) → False)) → False) → (((Nat.succ 0) + n4) = (n0 + n1))) → ((((∀ n5 : Nat, ((((n0 + n1) + n5) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n1) → False)) → False) → (n3 = 0)) → ((((∀ n5 : Nat, (((n1 + n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n1 + n5) = n4) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n4) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n4) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n4) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n3) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → (n2 = n3))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, ((((∃ n5 : Nat, (((Nat.succ 0) + n5) = (n0 + n1))) → (((Nat.succ 0) + n4) = (n0 + n1))) ∧ ((∃ n5 : Nat, (((n0 + n1) + n5) = (Nat.succ 0))) → (n4 = 0))) ∧ (((∃ n5 : Nat, (((Nat.succ n4) + n5) = n1)) → (n2 = 0)) ∧ ((∃ n5 : Nat, ((n1 + n5) = n4)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n1 + n5) = n4) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n4)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n4) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n4) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n2) = n6))))))))))))) → ((∃ n4 : Nat, ((((∃ n5 : Nat, (((Nat.succ 0) + n5) = (n0 + n1))) → (((Nat.succ 0) + n4) = (n0 + n1))) ∧ ((∃ n5 : Nat, (((n0 + n1) + n5) = (Nat.succ 0))) → (n4 = 0))) ∧ (((∃ n5 : Nat, (((Nat.succ n4) + n5) = n1)) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((n1 + n5) = n4)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n1 + n5) = n4) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n4)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n4) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n4) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n3) = n6))))))))))))) → (n2 = n3))))))) :=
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
