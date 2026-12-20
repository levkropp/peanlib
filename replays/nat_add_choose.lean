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
  peanis_table% "v n7
v n6
+ 0 1
s 2
v n0
+ 3 4
= 5 1
bot
imp 6 7
all 8
imp 9 7
v n4
z
= 11 12
imp 10 13
+ 1 4
= 15 2
imp 16 7
all 17
imp 18 7
v n9
v n3
+ 20 21
v n10
+ 23 20
= 22 24
s 12
s 26
+ 27 4
v n1
* 26 29
s 30
= 28 31
imp 32 7
all 33
imp 34 7
v n2
* 4 31
+ 37 26
= 36 38
imp 39 7
all 40
imp 41 7
imp 42 7
imp 35 43
imp 44 7
s 36
+ 46 4
v n15
v n14
+ 48 49
= 47 50
imp 51 7
all 52
imp 53 7
s 29
+ 55 4
* 46 21
s 57
= 56 58
imp 59 7
all 60
imp 61 7
* 4 58
+ 63 29
= 11 64
imp 65 7
all 66
imp 67 7
imp 68 7
imp 62 69
imp 70 7
* 46 29
s 72
+ 73 4
s 46
* 75 21
s 76
= 74 77
imp 78 7
all 79
imp 80 7
* 4 77
+ 82 72
= 11 83
imp 84 7
all 85
imp 86 7
imp 87 7
imp 81 88
imp 89 7
imp 71 90
imp 54 91
all 92
all 93
v n5
s 95
+ 96 4
v n13
v n12
+ 98 99
s 100
* 101 29
s 102
= 97 103
imp 104 7
all 105
imp 106 7
* 4 103
+ 108 95
= 36 109
imp 110 7
all 111
imp 112 7
imp 113 7
imp 107 114
imp 115 7
imp 116 7
imp 94 117
imp 118 7
imp 119 7
imp 45 120
imp 121 7
imp 122 7
all 123
imp 124 7
imp 125 7
all 126
imp 127 7
= 47 49
imp 129 7
all 130
imp 131 7
imp 132 91
all 133
all 134
s 11
+ 136 4
s 99
* 138 29
s 139
= 137 140
imp 141 7
all 142
imp 143 7
* 4 140
+ 145 11
= 36 146
imp 147 7
all 148
imp 149 7
imp 150 7
imp 144 151
imp 152 7
imp 153 7
imp 135 154
imp 155 7
imp 156 7
imp 45 157
imp 158 7
imp 159 7
all 160
imp 161 7
imp 162 7
all 163
imp 164 7
v n8
= 47 166
imp 167 7
all 168
imp 169 7
imp 170 91
all 171
all 172
s 21
+ 174 4
s 1
* 176 29
s 177
= 175 178
imp 179 7
all 180
imp 181 7
* 4 178
+ 183 21
= 36 184
imp 185 7
all 186
imp 187 7
imp 188 7
imp 182 189
imp 190 7
imp 191 7
imp 173 192
imp 193 7
imp 194 7
imp 45 195
imp 196 7
imp 197 7
all 198
imp 199 7
imp 200 7
all 201
imp 202 7
* 29 4
* 204 166
= 205 36
imp 206 7
imp 203 207
imp 208 7
imp 209 7
imp 165 210
imp 211 7
imp 212 7
imp 128 213
imp 214 7
imp 215 7
imp 25 216
imp 217 7
imp 218 7
all 219
imp 220 7
imp 221 7
all 222
imp 223 7
imp 224 7
all 225
imp 226 7
imp 227 7
all 228
imp 229 7
imp 19 230
imp 231 7
imp 14 232
imp 233 7
v n11
+ 235 23
= 47 236
imp 237 7
all 238
imp 239 7
imp 240 91
all 241
all 242
+ 176 4
+ 20 166
s 245
* 246 29
s 247
= 244 248
imp 249 7
all 250
imp 251 7
* 4 248
+ 253 1
= 36 254
imp 255 7
all 256
imp 257 7
imp 258 7
imp 252 259
imp 260 7
imp 261 7
imp 243 262
imp 263 7
imp 264 7
imp 45 265
imp 266 7
imp 267 7
all 268
imp 269 7
imp 270 7
all 271
imp 272 7
= 47 235
imp 274 7
all 275
imp 276 7
imp 277 91
all 278
all 279
s 20
* 281 29
s 282
= 97 283
imp 284 7
all 285
imp 286 7
* 4 283
+ 288 95
= 36 289
imp 290 7
all 291
imp 292 7
imp 293 7
imp 287 294
imp 295 7
imp 296 7
imp 280 297
imp 298 7
imp 299 7
imp 45 300
imp 301 7
imp 302 7
all 303
imp 304 7
imp 305 7
all 306
imp 307 7
= 47 23
imp 309 7
all 310
imp 311 7
imp 312 91
all 313
all 314
s 166
* 316 29
s 317
= 137 318
imp 319 7
all 320
imp 321 7
* 4 318
+ 323 11
= 36 324
imp 325 7
all 326
imp 327 7
imp 328 7
imp 322 329
imp 330 7
imp 331 7
imp 315 332
imp 333 7
imp 334 7
imp 45 335
imp 336 7
imp 337 7
all 338
imp 339 7
imp 340 7
all 341
imp 342 7
* 36 29
= 344 12
= 4 12
imp 345 346
+ 26 4
* 21 36
= 348 349
imp 350 7
all 351
imp 352 7
* 11 21
= 56 354
imp 355 7
all 356
imp 357 7
* 349 29
+ 359 4
= 360 11
imp 361 7
imp 358 362
imp 363 7
imp 364 7
all 365
imp 366 7
imp 353 367
imp 368 7
imp 347 369
imp 370 7
= 11 4
imp 371 372
imp 343 373
imp 308 374
imp 273 375
imp 234 376
all 377
all 378
all 379
all 380
all 381
all 382
all 383"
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
* 51 1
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
= 8 5
bot
imp 85 86
all 87
imp 88 86
all 89
= 2 5
imp 91 86
all 92
imp 93 86
all 94
= 8 6
imp 96 86
all 97
imp 98 86
all 99
= 5 1
= 25 5
imp 102 86
all 103
imp 104 86
imp 101 105
all 106
all 107
v n3
+ 109 1
= 110 17
imp 111 86
all 112
imp 113 86
= 110 5
imp 115 86
all 116
imp 117 86
imp 105 118
imp 114 119
all 120
all 121
all 122
v n4
+ 124 1
= 125 109
imp 126 86
all 127
imp 128 86
+ 124 17
+ 130 1
+ 109 5
= 131 132
imp 133 86
all 134
imp 135 86
imp 105 136
imp 129 137
all 138
all 139
all 140
all 141
* 124 17
+ 143 1
* 109 5
= 144 145
imp 146 86
all 147
imp 148 86
imp 105 149
imp 129 150
all 151
all 152
all 153
all 154
s 17
+ 156 1
= 157 6
imp 158 86
all 159
imp 160 86
imp 105 161
all 162
all 163
= 7 5
imp 165 86
all 166
imp 167 86
imp 168 86
all 169
= 157 5
imp 171 86
all 172
imp 173 86
imp 101 86
imp 174 175
all 176
all 177
= 1 0
imp 179 86
s 1
= 5 181
imp 182 86
all 183
imp 184 86
imp 180 185
all 186
imp 105 86
= 8 17
imp 189 86
all 190
imp 191 86
imp 188 192
all 193
all 194
imp 175 174
imp 105 196
all 197
all 198
imp 192 101
imp 105 200
all 201
all 202
+ 51 1
= 204 5
imp 205 86
all 206
imp 207 86
imp 208 185
all 209
= 7 17
imp 211 86
all 212
imp 213 86
imp 188 214
all 215
all 216
s 124
+ 218 1
v n5
s 220
= 219 221
imp 222 86
all 223
imp 224 86
* 218 5
+ 226 109
= 227 220
* 218 1
+ 229 17
= 230 220
imp 231 192
imp 228 232
imp 225 233
all 234
all 235
all 236
all 237
all 238
all 239
s 109
+ 241 1
= 242 220
imp 243 86
all 244
imp 245 86
* 124 109
+ 247 17
= 248 220
imp 249 86
imp 246 250
imp 251 86
= 7 220
imp 253 86
all 254
imp 255 86
* 124 5
+ 257 1
= 258 220
imp 259 86
imp 256 260
imp 261 86
= 109 5
= 17 1
imp 264 86
imp 263 265
imp 266 86
imp 262 267
imp 252 268
all 269
all 270
all 271
all 272
all 273
all 274
= 17 0
= 5 0
imp 276 277
= 204 109
imp 279 86
all 280
imp 281 86
= 7 124
imp 283 86
all 284
imp 285 86
* 109 17
+ 287 1
= 288 124
imp 289 86
imp 286 290
imp 291 86
imp 292 86
all 293
imp 294 86
imp 282 295
imp 296 86
imp 278 297
imp 298 86
imp 276 179
+ 145 1
= 301 124
imp 302 86
imp 286 303
imp 304 86
imp 305 86
all 306
imp 307 86
imp 282 308
imp 309 86
imp 300 310
imp 311 86
imp 312 101
imp 299 313
all 314
all 315
all 316
all 317
= 7 109
imp 319 86
all 320
imp 321 86
+ 66 1
= 323 109
imp 324 86
imp 322 325
imp 326 86
imp 327 299
all 328
all 329
all 330
all 331
= 204 247
imp 333 86
all 334
imp 335 86
* 287 5
= 337 124
= 287 0
imp 339 179
* 220 124
= 7 341
imp 342 86
all 343
imp 344 86
* 247 5
+ 346 1
= 347 220
imp 348 86
imp 345 349
imp 350 86
imp 351 86
all 352
imp 353 86
imp 336 354
imp 355 86
imp 340 356
imp 357 86
imp 358 101
imp 338 359
imp 336 360
all 361
all 362
all 363
all 364
all 365
= 204 17
imp 367 86
all 368
imp 369 86
= 204 66
imp 371 86
all 372
imp 373 86
imp 208 374
imp 370 375
all 376
all 377
= 157 241
imp 379 86
all 380
imp 381 86
* 241 1
+ 383 17
= 384 124
imp 385 86
all 386
imp 387 86
imp 388 86
imp 382 389
imp 390 86
= 7 241
imp 392 86
all 393
imp 394 86
+ 383 5
= 396 124
imp 397 86
all 398
imp 399 86
imp 400 86
imp 395 401
imp 402 86
imp 403 101
imp 391 404
all 405
all 406
all 407
all 408
* 156 109
s 410
= 7 411
imp 412 86
all 413
imp 414 86
* 1 411
+ 416 5
= 124 417
imp 418 86
all 419
imp 420 86
imp 421 86
imp 415 422
imp 423 86
* 411 1
+ 425 5
= 426 124
imp 427 86
all 428
imp 429 86
imp 430 86
imp 415 431
imp 432 86
imp 424 433
all 434
all 435
all 436
all 437
* 241 124
s 439
= 157 440
imp 441 86
all 442
imp 443 86
* 1 440
+ 445 17
= 220 446
imp 447 86
all 448
imp 449 86
imp 450 86
imp 444 451
imp 452 86
= 7 440
imp 454 86
all 455
imp 456 86
+ 445 5
= 220 458
imp 459 86
all 460
imp 461 86
imp 462 86
imp 457 463
imp 464 86
imp 465 101
imp 453 466
all 467
all 468
all 469
all 470
all 471
s 51
+ 473 1
* 51 5
s 475
= 474 476
imp 477 86
all 478
imp 479 86
* 1 476
+ 481 51
= 17 482
imp 483 86
all 484
imp 485 86
imp 486 86
imp 480 487
imp 488 86
= 157 0
imp 490 86
all 491
imp 492 86
* 156 5
s 494
+ 495 1
s 156
* 497 109
s 498
= 496 499
imp 500 86
all 501
imp 502 86
* 1 499
+ 504 494
= 124 505
imp 506 86
all 507
imp 508 86
imp 509 86
imp 503 510
imp 511 86
imp 424 512
imp 493 513
all 514
all 515
= 242 476
imp 517 86
all 518
imp 519 86
+ 481 109
= 17 521
imp 522 86
all 523
imp 524 86
imp 525 86
imp 520 526
imp 527 86
imp 528 86
imp 516 529
imp 530 86
imp 531 86
imp 489 532
imp 533 86
imp 534 86
all 535
imp 536 86
imp 537 86
all 538
imp 539 86
= 1 51
imp 540 541
all 542
= 204 6
imp 544 86
all 545
imp 546 86
all 547
= 396 17
imp 549 86
all 550
imp 551 86
imp 552 86
imp 395 553
imp 554 86
imp 555 86
all 556
imp 557 86
all 558
all 559
imp 433 424
all 561
all 562
all 563
all 564
imp 424 86
all 566
imp 567 86
all 568
all 569
all 570
v n6
s 572
= 157 573
imp 574 86
all 575
imp 576 86
imp 577 513
all 578
all 579
s 218
* 581 5
s 582
= 242 583
imp 584 86
all 585
imp 586 86
* 1 583
+ 588 109
= 17 589
imp 590 86
all 591
imp 592 86
imp 593 86
imp 587 594
imp 595 86
imp 596 86
imp 580 597
imp 598 86
imp 599 86
imp 489 600
imp 601 86
imp 602 86
all 603
imp 604 86
imp 605 86
all 606
imp 607 86
v n7
= 157 609
imp 610 86
all 611
imp 612 86
imp 613 513
all 614
all 615
* 221 5
s 617
= 242 618
imp 619 86
all 620
imp 621 86
* 1 618
+ 623 109
= 17 624
imp 625 86
all 626
imp 627 86
imp 628 86
imp 622 629
imp 630 86
imp 631 86
imp 616 632
imp 633 86
imp 634 86
imp 489 635
imp 636 86
imp 637 86
all 638
imp 639 86
imp 640 86
all 641
imp 642 86
* 156 1
= 5 644
imp 645 86
imp 643 646
imp 647 86
imp 648 86
all 649
imp 650 86
imp 608 651
all 652
all 653
= 157 572
imp 655 86
all 656
imp 657 86
imp 658 513
all 659
all 660
s 226
= 242 662
imp 663 86
all 664
imp 665 86
* 1 662
+ 667 109
= 17 668
imp 669 86
all 670
imp 671 86
imp 672 86
imp 666 673
imp 674 86
imp 675 86
imp 661 676
imp 677 86
imp 678 86
imp 489 679
imp 680 86
imp 681 86
all 682
imp 683 86
imp 684 86
all 685
imp 686 86
imp 687 208
all 688
all 689
= 219 618
imp 691 86
all 692
imp 693 86
+ 623 124
= 17 695
imp 696 86
all 697
imp 698 86
imp 699 86
imp 694 700
imp 701 86
imp 702 86
imp 616 703
imp 704 86
imp 705 86
imp 489 706
imp 707 86
imp 708 86
all 709
imp 710 86
imp 711 86
all 712
imp 713 86
imp 643 101
imp 714 715
all 716
all 717
all 718
s 609
+ 720 1
= 721 572
imp 722 86
all 723
imp 724 86
= 124 0
imp 725 726
+ 572 1
= 728 609
imp 729 86
all 730
imp 731 86
v n9
+ 733 109
v n10
= 734 735
v n15
= 157 737
imp 738 86
all 739
imp 740 86
imp 741 513
all 742
all 743
+ 221 1
v n13
s 746
* 747 5
s 748
= 745 749
imp 750 86
all 751
imp 752 86
* 1 749
+ 754 220
= 17 755
imp 756 86
all 757
imp 758 86
imp 759 86
imp 753 760
imp 761 86
imp 762 86
imp 744 763
imp 764 86
imp 765 86
imp 489 766
imp 767 86
imp 768 86
all 769
imp 770 86
imp 771 86
all 772
imp 773 86
v n14
= 157 775
imp 776 86
all 777
imp 778 86
imp 779 513
all 780
all 781
v n12
s 783
* 784 5
s 785
= 219 786
imp 787 86
all 788
imp 789 86
* 1 786
+ 791 124
= 17 792
imp 793 86
all 794
imp 795 86
imp 796 86
imp 790 797
imp 798 86
imp 799 86
imp 782 800
imp 801 86
imp 802 86
imp 489 803
imp 804 86
imp 805 86
all 806
imp 807 86
imp 808 86
all 809
imp 810 86
v n8
= 157 812
imp 813 86
all 814
imp 815 86
imp 816 513
all 817
all 818
* 573 5
s 820
= 242 821
imp 822 86
all 823
imp 824 86
* 1 821
+ 826 109
= 17 827
imp 828 86
all 829
imp 830 86
imp 831 86
imp 825 832
imp 833 86
imp 834 86
imp 819 835
imp 836 86
imp 837 86
imp 489 838
imp 839 86
imp 840 86
all 841
imp 842 86
imp 843 86
all 844
imp 845 86
* 56 812
= 847 17
imp 848 86
imp 846 849
imp 850 86
imp 851 86
imp 811 852
imp 853 86
imp 854 86
imp 774 855
imp 856 86
imp 857 86
imp 736 858
imp 859 86
imp 860 86
all 861
imp 862 86
imp 863 86
all 864
imp 865 86
imp 866 86
all 867
imp 868 86
imp 869 86
all 870
imp 871 86
imp 732 872
imp 873 86
imp 727 874
imp 875 86
+ 220 109
= 877 572
v n11
= 157 879
imp 880 86
all 881
imp 882 86
imp 883 513
all 884
all 885
s 733
* 887 5
s 888
= 745 889
imp 890 86
all 891
imp 892 86
* 1 889
+ 894 220
= 17 895
imp 896 86
all 897
imp 898 86
imp 899 86
imp 893 900
imp 901 86
imp 902 86
imp 886 903
imp 904 86
imp 905 86
imp 489 906
imp 907 86
imp 908 86
all 909
imp 910 86
imp 911 86
all 912
imp 913 86
= 157 735
imp 915 86
all 916
imp 917 86
imp 918 513
all 919
all 920
s 812
* 922 5
s 923
= 219 924
imp 925 86
all 926
imp 927 86
* 1 924
+ 929 124
= 17 930
imp 931 86
all 932
imp 933 86
imp 934 86
imp 928 935
imp 936 86
imp 937 86
imp 921 938
imp 939 86
imp 940 86
imp 489 941
imp 942 86
imp 943 86
all 944
imp 945 86
imp 946 86
all 947
imp 948 86
* 56 124
= 950 17
imp 846 951
imp 949 952
imp 914 953
imp 878 954
imp 876 955
all 956
all 957
all 958
all 959
all 960
all 961
all 962
= 66 0
imp 964 179
= 204 287
imp 966 86
all 967
imp 968 86
= 7 247
imp 970 86
all 971
imp 972 86
+ 337 1
= 974 124
imp 975 86
imp 973 976
imp 977 86
imp 978 86
all 979
imp 980 86
imp 969 981
imp 982 86
imp 965 983
imp 984 86
* 66 124
= 986 109
* 287 220
= 988 124
= 220 1
imp 358 990
imp 989 991
imp 336 992
= 204 341
imp 994 86
all 995
imp 996 86
= 346 220
= 247 0
imp 999 179
* 572 220
= 7 1001
imp 1002 86
all 1003
imp 1004 86
* 341 5
+ 1006 1
= 1007 572
imp 1008 86
imp 1005 1009
imp 1010 86
imp 1011 86
all 1012
imp 1013 86
imp 997 1014
imp 1015 86
imp 1000 1016
imp 1017 86
imp 1018 101
imp 998 1019
imp 997 1020
all 1021
* 572 109
= 204 1023
imp 1024 86
all 1025
imp 1026 86
* 220 17
* 1028 5
= 1029 572
= 1028 0
imp 1031 179
* 609 124
= 7 1033
imp 1034 86
all 1035
imp 1036 86
* 1023 5
+ 1038 1
= 1039 609
imp 1040 86
imp 1037 1041
imp 1042 86
imp 1043 86
all 1044
imp 1045 86
imp 1027 1046
imp 1047 86
imp 1032 1048
imp 1049 86
imp 1050 101
imp 1030 1051
imp 1027 1052
all 1053
all 1054
= 337 609
= 347 812
imp 1057 86
imp 345 1058
imp 1059 86
imp 1060 86
all 1061
imp 1062 86
imp 336 1063
imp 1064 86
imp 340 1065
imp 1066 86
imp 1067 101
imp 1056 1068
imp 336 1069
all 1070
all 1071
all 1072
hyp
spec 365 109 1074
spec 1073 17 1075
spec 1055 5 1076
spec 1022 124 1077
spec 993 1 1078
= 204 124
imp 1080 86
all 1081
imp 1082 86
= 204 257
imp 1084 86
all 1085
imp 1086 86
imp 208 1087
imp 1083 1088
spec 377 17 1074
spec 1089 5 1090
= 157 783
imp 1092 86
all 1093
imp 1094 86
imp 1095 513
all 1096
all 1097
s 735
* 1099 5
s 1100
= 242 1101
imp 1102 86
all 1103
imp 1104 86
* 1 1101
+ 1106 109
= 17 1107
imp 1108 86
all 1109
imp 1110 86
imp 1111 86
imp 1105 1112
imp 1113 86
imp 1114 86
imp 1098 1115
imp 1116 86
imp 1117 86
imp 489 1118
imp 1119 86
imp 1120 86
all 1121
imp 1122 86
imp 1123 86
all 1124
imp 1125 86
imp 1126 208
spec 689 572 1074
spec 1127 17 1128
mp 914 1129 1074
mp 282 1091 1130
= 242 889
imp 1132 86
all 1133
imp 1134 86
+ 894 109
= 17 1136
imp 1137 86
all 1138
imp 1139 86
imp 1140 86
imp 1135 1141
imp 1142 86
imp 1143 86
imp 886 1144
imp 1145 86
imp 1146 86
imp 489 1147
imp 1148 86
imp 1149 86
all 1150
imp 1151 86
imp 1152 86
all 1153
imp 1154 86
imp 1155 208
spec 689 220 1074
spec 1156 5 1157
mp 949 1158 1074
mp 370 1131 1159
mp 969 1079 1160
= 988 1
* 5 17
* 1163 124
+ 879 735
= 157 1165
imp 1166 86
all 1167
imp 1168 86
imp 1169 513
all 1170
all 1171
+ 573 1
+ 733 812
s 1174
* 1175 5
s 1176
= 1173 1177
imp 1178 86
all 1179
imp 1180 86
* 1 1177
+ 1182 572
= 17 1183
imp 1184 86
all 1185
imp 1186 86
imp 1187 86
imp 1181 1188
imp 1189 86
imp 1190 86
imp 1172 1191
imp 1192 86
imp 1193 86
imp 489 1194
imp 1195 86
imp 1196 86
all 1197
imp 1198 86
imp 1199 86
all 1200
imp 1201 86
+ 220 572
+ 572 220
= 1203 1204
+ 609 572
s 1206
+ 1207 1
= 1208 572
imp 1209 86
all 1210
imp 1211 86
imp 1212 726
= 728 1206
imp 1214 86
all 1215
imp 1216 86
+ 735 733
= 734 1218
+ 737 775
= 157 1220
imp 1221 86
all 1222
imp 1223 86
imp 1224 513
all 1225
all 1226
+ 746 783
s 1228
* 1229 5
s 1230
= 745 1231
imp 1232 86
all 1233
imp 1234 86
* 1 1231
+ 1236 220
= 17 1237
imp 1238 86
all 1239
imp 1240 86
imp 1241 86
imp 1235 1242
imp 1243 86
imp 1244 86
imp 1227 1245
imp 1246 86
imp 1247 86
imp 489 1248
imp 1249 86
imp 1250 86
all 1251
imp 1252 86
imp 1253 86
all 1254
imp 1255 86
imp 1256 855
imp 1257 86
imp 1258 86
imp 1219 1259
imp 1260 86
imp 1261 86
all 1262
imp 1263 86
imp 1264 86
all 1265
imp 1266 86
imp 1267 86
all 1268
imp 1269 86
imp 1270 86
all 1271
imp 1272 86
imp 1217 1273
imp 1274 86
imp 1213 1275
imp 1276 86
+ 812 609
s 1278
+ 1279 1
= 1280 609
imp 1281 86
all 1282
imp 1283 86
= 220 0
imp 1284 1285
+ 609 1
= 1287 1278
imp 1288 86
all 1289
imp 1290 86
+ 735 109
= 1292 1165
v n16
+ 1294 737
= 157 1295
imp 1296 86
all 1297
imp 1298 86
imp 1299 513
all 1300
all 1301
+ 775 746
s 1303
* 1304 5
s 1305
= 745 1306
imp 1307 86
all 1308
imp 1309 86
* 1 1306
+ 1311 220
= 17 1312
imp 1313 86
all 1314
imp 1315 86
imp 1316 86
imp 1310 1317
imp 1318 86
imp 1319 86
imp 1302 1320
imp 1321 86
imp 1322 86
imp 489 1323
imp 1324 86
imp 1325 86
all 1326
imp 1327 86
imp 1328 86
all 1329
imp 1330 86
= 219 749
imp 1332 86
all 1333
imp 1334 86
+ 754 124
= 17 1336
imp 1337 86
all 1338
imp 1339 86
imp 1340 86
imp 1335 1341
imp 1342 86
imp 1343 86
imp 744 1344
imp 1345 86
imp 1346 86
imp 489 1347
imp 1348 86
imp 1349 86
all 1350
imp 1351 86
imp 1352 86
all 1353
imp 1354 86
* 56 733
= 1356 17
imp 1357 86
imp 846 1358
imp 1359 86
imp 1360 86
imp 1355 1361
imp 1362 86
imp 1363 86
imp 1331 1364
imp 1365 86
imp 1366 86
imp 1293 1367
imp 1368 86
imp 1369 86
all 1370
imp 1371 86
imp 1372 86
all 1373
imp 1374 86
imp 1375 86
all 1376
imp 1377 86
imp 1378 86
all 1379
imp 1380 86
imp 1291 1381
imp 1382 86
imp 1286 1383
imp 1384 86
+ 572 609
= 1386 1206
+ 783 879
= 157 1388
imp 1389 86
all 1390
imp 1391 86
imp 1392 513
all 1393
all 1394
s 1218
* 1396 5
s 1397
= 721 1398
imp 1399 86
all 1400
imp 1401 86
* 1 1398
+ 1403 609
= 17 1404
imp 1405 86
all 1406
imp 1407 86
imp 1408 86
imp 1402 1409
imp 1410 86
imp 1411 86
imp 1395 1412
imp 1413 86
imp 1414 86
imp 489 1415
imp 1416 86
imp 1417 86
all 1418
imp 1419 86
imp 1420 86
all 1421
imp 1422 86
* 67 220
= 1424 124
imp 1126 1425
imp 914 1426
imp 1423 1427
imp 1387 1428
imp 1385 1429
+ 1175 1
= 1431 812
imp 1432 86
all 1433
imp 1434 86
= 572 0
imp 1435 1436
+ 812 1
= 1438 1174
imp 1439 86
all 1440
imp 1441 86
+ 879 109
= 1443 1388
v n17
+ 1445 1294
= 157 1446
imp 1447 86
all 1448
imp 1449 86
imp 1450 513
all 1451
all 1452
s 1220
* 1454 5
s 1455
= 745 1456
imp 1457 86
all 1458
imp 1459 86
* 1 1456
+ 1461 220
= 17 1462
imp 1463 86
all 1464
imp 1465 86
imp 1466 86
imp 1460 1467
imp 1468 86
imp 1469 86
imp 1453 1470
imp 1471 86
imp 1472 86
imp 489 1473
imp 1474 86
imp 1475 86
all 1476
imp 1477 86
imp 1478 86
all 1479
imp 1480 86
= 157 1294
imp 1482 86
all 1483
imp 1484 86
imp 1485 513
all 1486
all 1487
s 775
* 1489 5
s 1490
= 219 1491
imp 1492 86
all 1493
imp 1494 86
* 1 1491
+ 1496 124
= 17 1497
imp 1498 86
all 1499
imp 1500 86
imp 1501 86
imp 1495 1502
imp 1503 86
imp 1504 86
imp 1488 1505
imp 1506 86
imp 1507 86
imp 489 1508
imp 1509 86
imp 1510 86
all 1511
imp 1512 86
imp 1513 86
all 1514
imp 1515 86
* 56 735
= 1517 17
imp 1518 86
imp 846 1519
imp 1520 86
imp 1521 86
imp 1516 1522
imp 1523 86
imp 1524 86
imp 1481 1525
imp 1526 86
imp 1527 86
imp 1444 1528
imp 1529 86
imp 1530 86
all 1531
imp 1532 86
imp 1533 86
all 1534
imp 1535 86
imp 1536 86
all 1537
imp 1538 86
imp 1539 86
all 1540
imp 1541 86
imp 1442 1542
imp 1543 86
imp 1437 1544
imp 1545 86
+ 609 812
= 1547 1278
= 157 1228
imp 1549 86
all 1550
imp 1551 86
imp 1552 513
all 1553
all 1554
+ 922 1
s 1165
* 1557 5
s 1558
= 1556 1559
imp 1560 86
all 1561
imp 1562 86
* 1 1559
+ 1564 812
= 17 1565
imp 1566 86
all 1567
imp 1568 86
imp 1569 86
imp 1563 1570
imp 1571 86
imp 1572 86
imp 1555 1573
imp 1574 86
imp 1575 86
imp 489 1576
imp 1577 86
imp 1578 86
all 1579
imp 1580 86
imp 1581 86
all 1582
imp 1583 86
= 219 1101
imp 1585 86
all 1586
imp 1587 86
+ 1106 124
= 17 1589
imp 1590 86
all 1591
imp 1592 86
imp 1593 86
imp 1588 1594
imp 1595 86
imp 1596 86
imp 1098 1597
imp 1598 86
imp 1599 86
imp 489 1600
imp 1601 86
imp 1602 86
all 1603
imp 1604 86
imp 1605 86
all 1606
imp 1607 86
= 157 746
imp 1609 86
all 1610
imp 1611 86
imp 1612 513
all 1613
all 1614
s 879
* 1616 5
s 1617
= 242 1618
imp 1619 86
all 1620
imp 1621 86
* 1 1618
+ 1623 109
= 17 1624
imp 1625 86
all 1626
imp 1627 86
imp 1628 86
imp 1622 1629
imp 1630 86
imp 1631 86
imp 1615 1632
imp 1633 86
imp 1634 86
imp 489 1635
imp 1636 86
imp 1637 86
all 1638
imp 1639 86
imp 1640 86
all 1641
imp 1642 86
* 56 572
= 1644 220
imp 1643 1645
imp 1608 1646
imp 1584 1647
imp 1548 1648
imp 1546 1649
all 1650
+ 1396 1
= 1652 733
imp 1653 86
all 1654
imp 1655 86
= 609 0
imp 1656 1657
+ 733 1
= 1659 1218
imp 1660 86
all 1661
imp 1662 86
+ 783 109
= 1664 1228
v n18
+ 1666 1445
= 157 1667
imp 1668 86
all 1669
imp 1670 86
imp 1671 513
all 1672
all 1673
s 1295
* 1675 5
s 1676
= 745 1677
imp 1678 86
all 1679
imp 1680 86
* 1 1677
+ 1682 220
= 17 1683
imp 1684 86
all 1685
imp 1686 86
imp 1687 86
imp 1681 1688
imp 1689 86
imp 1690 86
imp 1674 1691
imp 1692 86
imp 1693 86
imp 489 1694
imp 1695 86
imp 1696 86
all 1697
imp 1698 86
imp 1699 86
all 1700
imp 1701 86
= 157 1445
imp 1703 86
all 1704
imp 1705 86
imp 1706 513
all 1707
all 1708
s 737
* 1710 5
s 1711
= 219 1712
imp 1713 86
all 1714
imp 1715 86
* 1 1712
+ 1717 124
= 17 1718
imp 1719 86
all 1720
imp 1721 86
imp 1722 86
imp 1716 1723
imp 1724 86
imp 1725 86
imp 1709 1726
imp 1727 86
imp 1728 86
imp 489 1729
imp 1730 86
imp 1731 86
all 1732
imp 1733 86
imp 1734 86
all 1735
imp 1736 86
* 56 879
= 1738 17
imp 1739 86
imp 846 1740
imp 1741 86
imp 1742 86
imp 1737 1743
imp 1744 86
imp 1745 86
imp 1702 1746
imp 1747 86
imp 1748 86
imp 1665 1749
imp 1750 86
imp 1751 86
all 1752
imp 1753 86
imp 1754 86
all 1755
imp 1756 86
imp 1757 86
all 1758
imp 1759 86
imp 1760 86
all 1761
imp 1762 86
imp 1663 1763
imp 1764 86
imp 1658 1765
imp 1766 86
+ 812 733
= 1768 1174
= 157 1303
imp 1770 86
all 1771
imp 1772 86
imp 1773 513
all 1774
all 1775
s 1388
* 1777 5
s 1778
= 745 1779
imp 1780 86
all 1781
imp 1782 86
* 1 1779
+ 1784 220
= 17 1785
imp 1786 86
all 1787
imp 1788 86
imp 1789 86
imp 1783 1790
imp 1791 86
imp 1792 86
imp 1776 1793
imp 1794 86
imp 1795 86
imp 489 1796
imp 1797 86
imp 1798 86
all 1799
imp 1800 86
imp 1801 86
all 1802
imp 1803 86
= 219 1618
imp 1805 86
all 1806
imp 1807 86
+ 1623 124
= 17 1809
imp 1810 86
all 1811
imp 1812 86
imp 1813 86
imp 1808 1814
imp 1815 86
imp 1816 86
imp 1615 1817
imp 1818 86
imp 1819 86
imp 489 1820
imp 1821 86
imp 1822 86
all 1823
imp 1824 86
imp 1825 86
all 1826
imp 1827 86
= 242 786
imp 1829 86
all 1830
imp 1831 86
+ 791 109
= 17 1833
imp 1834 86
all 1835
imp 1836 86
imp 1837 86
imp 1832 1838
imp 1839 86
imp 1840 86
imp 782 1841
imp 1842 86
imp 1843 86
imp 489 1844
imp 1845 86
imp 1846 86
all 1847
imp 1848 86
imp 1849 86
all 1850
imp 1851 86
* 56 609
= 1853 17
imp 1852 1854
imp 1828 1855
imp 1804 1856
imp 1769 1857
imp 1767 1858
all 1859
all 1860
+ 1557 1
= 1862 735
imp 1863 86
all 1864
imp 1865 86
= 812 0
imp 1866 1867
+ 735 1
= 1869 1165
imp 1870 86
all 1871
imp 1872 86
+ 746 109
= 1874 1303
v n19
+ 1876 1666
= 157 1877
imp 1878 86
all 1879
imp 1880 86
imp 1881 513
all 1882
all 1883
s 1446
* 1885 5
s 1886
= 745 1887
imp 1888 86
all 1889
imp 1890 86
* 1 1887
+ 1892 220
= 17 1893
imp 1894 86
all 1895
imp 1896 86
imp 1897 86
imp 1891 1898
imp 1899 86
imp 1900 86
imp 1884 1901
imp 1902 86
imp 1903 86
imp 489 1904
imp 1905 86
imp 1906 86
all 1907
imp 1908 86
imp 1909 86
all 1910
imp 1911 86
= 157 1666
imp 1913 86
all 1914
imp 1915 86
imp 1916 513
all 1917
all 1918
s 1294
* 1920 5
s 1921
= 219 1922
imp 1923 86
all 1924
imp 1925 86
* 1 1922
+ 1927 124
= 17 1928
imp 1929 86
all 1930
imp 1931 86
imp 1932 86
imp 1926 1933
imp 1934 86
imp 1935 86
imp 1919 1936
imp 1937 86
imp 1938 86
imp 489 1939
imp 1940 86
imp 1941 86
all 1942
imp 1943 86
imp 1944 86
all 1945
imp 1946 86
* 56 783
= 1948 17
imp 1949 86
imp 846 1950
imp 1951 86
imp 1952 86
imp 1947 1953
imp 1954 86
imp 1955 86
imp 1912 1956
imp 1957 86
imp 1958 86
imp 1875 1959
imp 1960 86
imp 1961 86
all 1962
imp 1963 86
imp 1964 86
all 1965
imp 1966 86
imp 1967 86
all 1968
imp 1969 86
imp 1970 86
all 1971
imp 1972 86
imp 1873 1973
imp 1974 86
imp 1868 1975
imp 1976 86
imp 846 848
imp 811 1978
imp 1256 1979
imp 1219 1980
imp 1977 1981
all 1982
all 1983
all 1984
+ 1777 1
= 1986 879
imp 1987 86
all 1988
imp 1989 86
imp 1990 726
+ 879 1
= 1992 1388
imp 1993 86
all 1994
imp 1995 86
+ 775 109
= 1997 1220
v n20
+ 1999 1876
= 157 2000
imp 2001 86
all 2002
imp 2003 86
imp 2004 513
all 2005
all 2006
s 1667
* 2008 5
s 2009
= 745 2010
imp 2011 86
all 2012
imp 2013 86
* 1 2010
+ 2015 220
= 17 2016
imp 2017 86
all 2018
imp 2019 86
imp 2020 86
imp 2014 2021
imp 2022 86
imp 2023 86
imp 2007 2024
imp 2025 86
imp 2026 86
imp 489 2027
imp 2028 86
imp 2029 86
all 2030
imp 2031 86
imp 2032 86
all 2033
imp 2034 86
= 157 1876
imp 2036 86
all 2037
imp 2038 86
imp 2039 513
all 2040
all 2041
s 1445
* 2043 5
s 2044
= 219 2045
imp 2046 86
all 2047
imp 2048 86
* 1 2045
+ 2050 124
= 17 2051
imp 2052 86
all 2053
imp 2054 86
imp 2055 86
imp 2049 2056
imp 2057 86
imp 2058 86
imp 2042 2059
imp 2060 86
imp 2061 86
imp 489 2062
imp 2063 86
imp 2064 86
all 2065
imp 2066 86
imp 2067 86
all 2068
imp 2069 86
imp 2070 852
imp 2071 86
imp 2072 86
imp 2035 2073
imp 2074 86
imp 2075 86
imp 1998 2076
imp 2077 86
imp 2078 86
all 2079
imp 2080 86
imp 2081 86
all 2082
imp 2083 86
imp 2084 86
all 2085
imp 2086 86
imp 2087 86
all 2088
imp 2089 86
imp 1996 2090
imp 2091 86
imp 1991 2092
imp 2093 86
imp 1355 952
imp 1331 2095
imp 1293 2096
imp 2094 2097
all 2098
all 2099
all 2100
all 2101
+ 1229 1
= 2103 572
imp 2104 86
all 2105
imp 2106 86
imp 2107 726
= 728 1228
imp 2109 86
all 2110
imp 2111 86
= 734 1295
v n21
+ 2114 1999
= 157 2115
imp 2116 86
all 2117
imp 2118 86
imp 2119 513
all 2120
all 2121
s 1877
* 2123 5
s 2124
= 745 2125
imp 2126 86
all 2127
imp 2128 86
* 1 2125
+ 2130 220
= 17 2131
imp 2132 86
all 2133
imp 2134 86
imp 2135 86
imp 2129 2136
imp 2137 86
imp 2138 86
imp 2122 2139
imp 2140 86
imp 2141 86
imp 489 2142
imp 2143 86
imp 2144 86
all 2145
imp 2146 86
imp 2147 86
all 2148
imp 2149 86
imp 2150 855
imp 2151 86
imp 2152 86
imp 2113 2153
imp 2154 86
imp 2155 86
all 2156
imp 2157 86
imp 2158 86
all 2159
imp 2160 86
imp 2161 86
all 2162
imp 2163 86
imp 2164 86
all 2165
imp 2166 86
imp 2112 2167
imp 2168 86
imp 2108 2169
imp 2170 86
= 877 1388
imp 1481 953
imp 2172 2173
imp 2171 2174
all 2175
all 2176
all 2177
all 2178
all 2179
spec 962 1204 1074
spec 2180 220 2181
spec 2102 124 2182
spec 1985 572 2183
spec 1861 109 2184
spec 1651 5 2185
spec 1430 17 2186
mp 1277 2187 1074
= 1 1206
+ 1 609
= 1287 2190
spec 15 572 1074
spec 2191 220 2192
refl 1204
law 2194
subst 2189 1204 1203 2193 2195
mp 1205 2188 2196
mp 1202 2197 1074
mp 949 2198 1074
mp 914 2199 1074
* 17 124
* 5 2201
* 17 109
* 2203 220
= 1 2204
* 2203 1
* 109 1
* 17 2207
= 2206 2208
* 145 1
* 109 56
= 2210 2211
all 2212
spec 83 5 1074
spec 2213 17 2214
spec 2209 124 2215
refl 1164
law 2217
subst 2205 1164 2202 2216 2218
* 1 220
= 988 2220
* 1 109
= 2207 2222
spec 63 17 1074
spec 2223 5 2224
refl 986
law 2226
subst 2221 66 1163 2225 2227
subst 1162 1164 2202 2216 2228
subst 1162 2202 1164 2219 2229
subst 1162 1164 109 2200 2230
mp 987 1161 2231
mp 985 2232 1074
intro 2233
intro 2234
intro 2235
intro 2236
intro 2237
gen 2238
gen 2239
gen 2240
gen 2241
gen 2242
gen 2243
gen 2244
intro 2245
mp 873 1074 1074
intro 2247
intro 2248
mp 875 1074 2249
intro 2250
dne 2251
spec 730 109 1074
mp 878 2253 1074
intro 2254
mp 732 2252 2255
* 66 220
= 2257 109
* 287 572
= 2259 124
* 247 609
= 2261 220
* 341 812
= 2263 572
* 1001 733
= 2265 1
= 1 609
+ 887 1
= 2268 749
imp 2269 86
all 2270
imp 2271 86
+ 754 733
= 17 2273
imp 2274 86
all 2275
imp 2276 86
imp 2277 86
imp 2272 2278
imp 2279 86
imp 2280 86
imp 744 2281
imp 2282 86
imp 2283 86
imp 489 2284
imp 2285 86
imp 2286 86
all 2287
imp 2288 86
imp 2289 86
all 2290
imp 2291 86
+ 1099 1
= 2293 1491
imp 2294 86
all 2295
imp 2296 86
+ 1496 735
= 17 2298
imp 2299 86
all 2300
imp 2301 86
imp 2302 86
imp 2297 2303
imp 2304 86
imp 2305 86
imp 1488 2306
imp 2307 86
imp 2308 86
imp 489 2309
imp 2310 86
imp 2311 86
all 2312
imp 2313 86
imp 2314 86
all 2315
imp 2316 86
= 242 1491
imp 2318 86
all 2319
imp 2320 86
+ 1496 109
= 17 2322
imp 2323 86
all 2324
imp 2325 86
imp 2326 86
imp 2321 2327
imp 2328 86
imp 2329 86
imp 1488 2330
imp 2331 86
imp 2332 86
imp 489 2333
imp 2334 86
imp 2335 86
all 2336
imp 2337 86
imp 2338 86
all 2339
imp 2340 86
= 609 1
imp 2341 2342
imp 2317 2343
= 242 1712
imp 2345 86
all 2346
imp 2347 86
+ 1717 109
= 17 2349
imp 2350 86
all 2351
imp 2352 86
imp 2353 86
imp 2348 2354
imp 2355 86
imp 2356 86
imp 1709 2357
imp 2358 86
imp 2359 86
imp 489 2360
imp 2361 86
imp 2362 86
all 2363
imp 2364 86
imp 2365 86
all 2366
imp 2367 86
imp 2368 101
imp 1737 2369
all 2370
spec 718 735 1074
spec 2371 572 2372
spec 2344 17 2373
mp 2292 2374 1074
mp 774 2375 1074
refl 572
law 2377
subst 2267 572 17 2376 2378
* 2220 733
= 2380 109
= 1 572
= 1556 786
imp 2383 86
all 2384
imp 2385 86
+ 791 812
= 17 2387
imp 2388 86
all 2389
imp 2390 86
imp 2391 86
imp 2386 2392
imp 2393 86
imp 2394 86
imp 782 2395
imp 2396 86
imp 2397 86
imp 489 2398
imp 2399 86
imp 2400 86
all 2401
imp 2402 86
imp 2403 86
all 2404
imp 2405 86
= 242 749
imp 2407 86
all 2408
imp 2409 86
+ 754 109
= 17 2411
imp 2412 86
all 2413
imp 2414 86
imp 2415 86
imp 2410 2416
imp 2417 86
imp 2418 86
imp 744 2419
imp 2420 86
imp 2421 86
imp 489 2422
imp 2423 86
imp 2424 86
all 2425
imp 2426 86
imp 2427 86
all 2428
imp 2429 86
= 572 1
imp 2430 2431
imp 2292 2432
imp 2341 101
imp 1516 2434
all 2435
spec 718 733 1074
spec 2436 220 2437
spec 2433 5 2438
mp 2406 2439 1074
mp 811 2440 1074
refl 220
law 2442
subst 2382 220 5 2441 2443
* 67 733
= 2445 109
= 1 220
= 721 1101
imp 2448 86
all 2449
imp 2450 86
+ 1106 609
= 17 2452
imp 2453 86
all 2454
imp 2455 86
imp 2456 86
imp 2451 2457
imp 2458 86
imp 2459 86
imp 1098 2460
imp 2461 86
imp 2462 86
imp 489 2463
imp 2464 86
imp 2465 86
all 2466
imp 2467 86
imp 2468 86
all 2469
imp 2470 86
= 1556 1618
imp 2472 86
all 2473
imp 2474 86
+ 1623 812
= 17 2476
imp 2477 86
all 2478
imp 2479 86
imp 2480 86
imp 2475 2481
imp 2482 86
imp 2483 86
imp 1615 2484
imp 2485 86
imp 2486 86
imp 489 2487
imp 2488 86
imp 2489 86
all 2490
imp 2491 86
imp 2492 86
all 2493
imp 2494 86
imp 1643 990
imp 2495 2496
imp 1852 101
imp 811 2498
all 2499
spec 718 609 1074
spec 2500 124 2501
spec 2497 1 2502
mp 2471 2503 1074
= 157 220
imp 2505 86
all 2506
imp 2507 86
imp 2508 513
all 2509
all 2510
* 241 5
s 2512
= 219 2513
imp 2514 86
all 2515
imp 2516 86
* 1 2513
+ 2518 124
= 17 2519
imp 2520 86
all 2521
imp 2522 86
imp 2523 86
imp 2517 2524
imp 2525 86
imp 2526 86
imp 2511 2527
imp 2528 86
imp 2529 86
imp 489 2530
imp 2531 86
imp 2532 86
all 2533
imp 2534 86
imp 2535 86
all 2536
imp 2537 86
+ 733 609
= 734 2539
+ 1 124
+ 1 812
= 2541 2542
= 124 812
imp 2543 2544
+ 1 220
= 2546 13
= 220 5
imp 2547 2548
all 2549
spec 46 109 1074
spec 2550 609 2551
spec 2545 733 2552
+ 735 124
= 2554 1
+ 735 812
= 1 2556
refl 2539
law 2558
subst 2557 2539 735 1074 2559
subst 2555 735 2539 2560 1074
mp 2540 2553 2561
subst 2538 109 609 2562 1074
mp 1126 2504 2563
refl 124
law 2565
subst 2447 124 1 2564 2566
subst 2446 1 124 2567 1074
subst 2381 5 220 2444 2568
subst 2266 17 572 2379 2569
intro 2570
mp 848 1074 1074
intro 2572
intro 2573
mp 850 1074 2574
intro 2575
dne 2576
mp 848 2571 2577
intro 2578
mp 846 1074 1074
intro 2580
intro 2581
mp 850 1074 2582
intro 2583
dne 2584
mp 846 2579 2585
intro 2586
mp 851 1074 1074
intro 2588
intro 2589
mp 853 1074 2590
intro 2591
dne 2592
mp 851 2587 2593
intro 2594
mp 811 1074 1074
intro 2596
intro 2597
mp 853 1074 2598
intro 2599
dne 2600
mp 811 2595 2601
intro 2602
mp 854 1074 1074
intro 2604
intro 2605
mp 856 1074 2606
intro 2607
dne 2608
mp 854 2603 2609
intro 2610
mp 774 1074 1074
intro 2612
intro 2613
mp 856 1074 2614
intro 2615
dne 2616
mp 774 2611 2617
intro 2618
mp 857 1074 1074
intro 2620
intro 2621
mp 859 1074 2622
intro 2623
dne 2624
mp 857 2619 2625
intro 2626
mp 736 1074 1074
intro 2628
intro 2629
mp 859 1074 2630
intro 2631
dne 2632
mp 736 2627 2633
intro 2634
mp 860 2635 1074
mp 2264 1074 2636
intro 2637
gen 2638
mp 862 1074 2639
intro 2640
dne 2641
mp 2262 1074 2642
intro 2643
gen 2644
mp 865 1074 2645
intro 2646
dne 2647
mp 2260 1074 2648
intro 2649
gen 2650
mp 868 1074 2651
intro 2652
dne 2653
mp 2258 1074 2654
intro 2655
gen 2656
mp 871 2256 2657
intro 2658
dne 2659
intro 2660
intro 2661
intro 2662
intro 2663
intro 2664
gen 2665
gen 2666
gen 2667
gen 2668
gen 2669
gen 2670
gen 2671
mp 963 2246 2672
intro 2673
= 157 720
imp 2675 86
all 2676
imp 2677 86
imp 2678 513
all 2679
all 2680
s 221
* 2682 5
s 2683
= 219 2684
imp 2685 86
all 2686
imp 2687 86
* 1 2684
+ 2689 124
= 17 2690
imp 2691 86
all 2692
imp 2693 86
imp 2694 86
imp 2688 2695
imp 2696 86
imp 2697 86
imp 2681 2698
imp 2699 86
imp 2700 86
imp 489 2701
imp 2702 86
imp 2703 86
all 2704
imp 2705 86
imp 2706 86
all 2707
imp 2708 86
= 242 2684
imp 2710 86
all 2711
imp 2712 86
+ 2689 109
= 17 2714
imp 2715 86
all 2716
imp 2717 86
imp 2718 86
imp 2713 2719
imp 2720 86
imp 2721 86
imp 2681 2722
imp 2723 86
imp 2724 86
imp 489 2725
imp 2726 86
imp 2727 86
all 2728
imp 2729 86
imp 2730 86
all 2731
imp 2732 86
imp 2733 101
imp 2709 2734
all 2735
all 2736
imp 718 2737
all 2738
= 219 476
imp 2740 86
all 2741
imp 2742 86
+ 481 124
= 17 2744
imp 2745 86
all 2746
imp 2747 86
imp 2748 86
imp 2743 2749
imp 2750 86
imp 2751 86
imp 516 2752
imp 2753 86
imp 2754 86
imp 489 2755
imp 2756 86
imp 2757 86
all 2758
imp 2759 86
imp 2760 86
all 2761
imp 2762 86
imp 540 101
imp 2763 2764
all 2765
all 2766
ind 718
= 1 5
spec 542 1 1074
mp 540 2770 1074
refl 1
law 2772
subst 2769 1 51 2771 2773
spec 542 5 1074
mp 2763 2775 1074
subst 264 51 1 2774 2776
intro 2777
intro 2778
gen 2779
gen 2780
mp 2767 2768 2781
= 17 383
imp 2783 86
imp 846 2784
imp 2785 86
imp 2786 86
all 2787
= 157 922
imp 2789 86
all 2790
imp 2791 86
imp 2792 513
all 2793
all 2794
s 573
* 2796 5
s 2797
= 242 2798
imp 2799 86
all 2800
imp 2801 86
* 1 2798
+ 2803 109
= 17 2804
imp 2805 86
all 2806
imp 2807 86
imp 2808 86
imp 2802 2809
imp 2810 86
imp 2811 86
imp 2795 2812
imp 2813 86
imp 2814 86
imp 489 2815
imp 2816 86
imp 2817 86
all 2818
imp 2819 86
imp 2820 86
all 2821
imp 2822 86
= 157 733
imp 2824 86
all 2825
imp 2826 86
imp 2827 513
all 2828
all 2829
* 720 5
s 2831
= 242 2832
imp 2833 86
all 2834
imp 2835 86
* 1 2832
+ 2837 109
= 17 2838
imp 2839 86
all 2840
imp 2841 86
imp 2842 86
imp 2836 2843
imp 2844 86
imp 2845 86
imp 2830 2846
imp 2847 86
imp 2848 86
imp 489 2849
imp 2850 86
imp 2851 86
all 2852
imp 2853 86
imp 2854 86
all 2855
imp 2856 86
= 5 229
imp 2858 86
imp 2857 2859
imp 2860 86
imp 2861 86
all 2862
imp 2863 86
imp 2823 2864
spec 653 17 1074
spec 2865 5 2866
mp 2709 2867 1074
= 17 229
imp 2869 86
imp 2857 2870
imp 2871 86
imp 2872 86
all 2873
= 219 2798
imp 2875 86
all 2876
imp 2877 86
+ 2803 124
= 17 2879
imp 2880 86
all 2881
imp 2882 86
imp 2883 86
imp 2878 2884
imp 2885 86
imp 2886 86
imp 2795 2887
imp 2888 86
imp 2889 86
imp 489 2890
imp 2891 86
imp 2892 86
all 2893
imp 2894 86
imp 2895 86
all 2896
imp 2897 86
= 157 887
imp 2899 86
all 2900
imp 2901 86
imp 2902 513
all 2903
all 2904
s 720
* 2906 5
s 2907
= 242 2908
imp 2909 86
all 2910
imp 2911 86
* 1 2908
+ 2913 109
= 17 2914
imp 2915 86
all 2916
imp 2917 86
imp 2918 86
imp 2912 2919
imp 2920 86
imp 2921 86
imp 2905 2922
imp 2923 86
imp 2924 86
imp 489 2925
imp 2926 86
imp 2927 86
all 2928
imp 2929 86
imp 2930 86
all 2931
imp 2932 86
= 242 924
imp 2934 86
all 2935
imp 2936 86
+ 929 109
= 17 2938
imp 2939 86
all 2940
imp 2941 86
imp 2942 86
imp 2937 2943
imp 2944 86
imp 2945 86
imp 921 2946
imp 2947 86
imp 2948 86
imp 489 2949
imp 2950 86
imp 2951 86
all 2952
imp 2953 86
imp 2954 86
all 2955
imp 2956 86
* 221 1
= 5 2958
imp 2959 86
imp 2957 2960
imp 2961 86
imp 2962 86
all 2963
imp 2964 86
imp 2933 2965
spec 653 109 1074
spec 2966 5 2967
mp 2898 2968 1074
= 109 17
= 124 1
* 221 17
= 2972 1
= 1 109
mp 2869 1074 1074
intro 2975
intro 2976
mp 2871 1074 2977
intro 2978
dne 2979
refl 17
law 2981
subst 2974 17 229 2980 2982
= 2972 2958
= 219 2832
imp 2985 86
all 2986
imp 2987 86
+ 2837 124
= 17 2989
imp 2990 86
all 2991
imp 2992 86
imp 2993 86
imp 2988 2994
imp 2995 86
imp 2996 86
imp 2830 2997
imp 2998 86
imp 2999 86
imp 489 3000
imp 3001 86
imp 3002 86
all 3003
imp 3004 86
imp 3005 86
all 3006
imp 3007 86
= 745 924
imp 3009 86
all 3010
imp 3011 86
+ 929 220
= 17 3013
imp 3014 86
all 3015
imp 3016 86
imp 3017 86
imp 3012 3018
imp 3019 86
imp 3020 86
imp 921 3021
imp 3022 86
imp 3023 86
imp 489 3024
imp 3025 86
imp 3026 86
all 3027
imp 3028 86
imp 3029 86
all 3030
imp 3031 86
imp 2957 264
imp 3032 3033
= 219 889
imp 3035 86
all 3036
imp 3037 86
+ 894 124
= 17 3039
imp 3040 86
all 3041
imp 3042 86
imp 3043 86
imp 3038 3044
imp 3045 86
imp 3046 86
imp 886 3047
imp 3048 86
imp 3049 86
imp 489 3050
imp 3051 86
imp 3052 86
all 3053
imp 3054 86
imp 3055 86
all 3056
imp 3057 86
imp 1155 101
imp 3058 3059
all 3060
spec 3061 5 1074
spec 3034 1 3062
= 109 226
imp 3064 86
imp 3008 3065
mp 3008 1074 1074
intro 3067
intro 3068
mp 3066 1074 3069
intro 3070
dne 3071
mp 3008 3063 3072
mp 2857 1074 1074
intro 3074
intro 3075
mp 2871 1074 3076
intro 3077
dne 3078
mp 2857 3073 3079
refl 226
law 3081
subst 2984 5 1 3080 3082
subst 2973 229 17 2983 3083
mp 3064 1074 1074
intro 3085
intro 3086
mp 3066 1074 3087
intro 3088
dne 3089
subst 2971 226 17 3084 3090
mp 2970 1074 3091
intro 3092
gen 3093
mp 2874 2969 3094
intro 3095
dne 3096
mp 37 1074 3097
intro 3098
gen 3099
mp 2788 2868 3100
intro 3101
dne 3102
intro 3103
intro 3104
gen 3105
gen 3106
intro 3107
gen 3108
mp 2739 2782 3109
mp 719 2674 3110
intro 3111
imp 608 208
all 3113
imp 689 3114
all 3115
imp 540 208
all 3117
ind 689
spec 547 0 1074
subst 208 51 1 2774 3120
intro 3121
gen 3122
mp 3118 3119 3123
= 5 383
imp 3125 86
imp 846 3126
imp 3127 86
imp 3128 86
all 3129
imp 3130 86
imp 2733 3131
spec 653 5 1074
spec 3132 1 3133
mp 608 3134 1074
= 1 17
refl 5
law 3137
subst 3136 5 644 1074 3138
= 204 241
imp 3140 86
all 3141
imp 3142 86
= 204 218
imp 3144 86
all 3145
imp 3146 86
= 204 226
imp 3148 86
all 3149
imp 3150 86
imp 208 3151
imp 3147 3152
spec 377 156 1074
spec 3153 1 3154
spec 547 17 1074
mp 3143 3155 3156
imp 846 208
spec 3158 1 1074
mp 643 3159 1074
mp 208 3157 3160
subst 208 644 5 3139 3161
intro 3162
mp 645 1074 1074
intro 3164
intro 3165
mp 647 1074 3166
intro 3167
dne 3168
mp 645 3163 3169
intro 3170
mp 643 1074 1074
intro 3172
intro 3173
mp 647 1074 3174
intro 3175
dne 3176
mp 643 3171 3177
intro 3178
mp 648 3179 1074
mp 370 1074 3180
intro 3181
gen 3182
mp 650 3135 3183
intro 3184
dne 3185
intro 3186
gen 3187
intro 3188
gen 3189
mp 3116 3124 3190
mp 690 3112 3191
intro 3192
imp 2788 86
= 109 229
imp 3195 86
imp 2857 3196
imp 3197 86
imp 3198 86
all 3199
imp 3200 86
s 2972
= 7 3202
imp 3203 86
all 3204
imp 3205 86
* 1 3202
+ 3207 5
= 109 3208
imp 3209 86
all 3210
imp 3211 86
imp 3212 86
imp 3206 3213
imp 3214 86
imp 3215 86
all 3216
= 220 417
imp 3218 86
all 3219
imp 3220 86
imp 3221 86
imp 415 3222
imp 3223 86
imp 3224 86
all 3225
imp 3226 86
all 3227
spec 570 5 1074
spec 3228 1 3229
spec 568 109 3230
= 124 2958
imp 3232 86
imp 2957 3233
imp 3234 86
imp 3235 86
all 3236
imp 3237 86
spec 3236 1 1074
= 124 482
imp 3240 86
all 3241
imp 3242 86
imp 3243 86
imp 480 3244
imp 3245 86
= 572 417
imp 3247 86
all 3248
imp 3249 86
imp 3250 86
imp 415 3251
imp 3252 86
= 572 505
imp 3254 86
all 3255
imp 3256 86
imp 3257 86
imp 503 3258
imp 3259 86
imp 3253 3260
imp 816 3261
all 3262
all 3263
= 157 821
imp 3265 86
all 3266
imp 3267 86
+ 826 17
= 124 3269
imp 3270 86
all 3271
imp 3272 86
imp 3273 86
imp 3268 3274
imp 3275 86
imp 3276 86
imp 3264 3277
imp 3278 86
imp 3279 86
imp 3246 3280
imp 3281 86
imp 3282 86
all 3283
imp 3284 86
spec 2855 17 1074
* 51 17
s 3287
= 474 3288
imp 3289 86
all 3290
imp 3291 86
* 1 3288
+ 3293 51
= 109 3294
imp 3295 86
all 3296
imp 3297 86
imp 3298 86
imp 3292 3299
imp 3300 86
* 156 124
s 3302
= 7 3303
imp 3304 86
all 3305
imp 3306 86
* 1 3303
+ 3308 5
= 220 3309
imp 3310 86
all 3311
imp 3312 86
imp 3313 86
imp 3307 3314
imp 3315 86
* 497 124
s 3317
= 496 3318
imp 3319 86
all 3320
imp 3321 86
* 1 3318
+ 3323 494
= 220 3324
imp 3325 86
all 3326
imp 3327 86
imp 3328 86
imp 3322 3329
imp 3330 86
imp 3316 3331
imp 613 3332
all 3333
all 3334
imp 3335 3216
imp 3336 86
imp 3337 86
imp 3301 3338
imp 3339 86
spec 3283 5 1074
mp 3301 1074 1074
= 242 922
imp 3343 86
all 3344
imp 3345 86
* 241 220
s 3347
= 7 3348
imp 3349 86
all 3350
imp 3351 86
* 1 3348
+ 3353 5
= 572 3354
imp 3355 86
all 3356
imp 3357 86
imp 3358 86
imp 3352 3359
imp 3360 86
+ 2513 1
s 241
* 3363 220
s 3364
= 3362 3365
imp 3366 86
all 3367
imp 3368 86
* 1 3365
+ 3370 2512
= 572 3371
imp 3372 86
all 3373
imp 3374 86
imp 3375 86
imp 3369 3376
imp 3377 86
imp 3361 3378
imp 3346 3379
* 156 572
s 3381
= 7 3382
imp 3383 86
all 3384
imp 3385 86
* 1 3382
+ 3387 5
= 609 3388
imp 3389 86
all 3390
imp 3391 86
imp 3392 86
imp 3386 3393
imp 3394 86
* 497 572
s 3396
= 496 3397
imp 3398 86
all 3399
imp 3400 86
* 1 3397
+ 3402 494
= 609 3403
imp 3404 86
all 3405
imp 3406 86
imp 3407 86
imp 3401 3408
imp 3409 86
imp 3395 3410
imp 2902 3411
all 3412
spec 3413 5 1074
spec 3380 1 3414
= 1287 720
imp 3416 86
all 3417
imp 3418 86
= 242 812
imp 3420 86
all 3421
imp 3422 86
= 1438 5
imp 3424 86
all 3425
imp 3426 86
= 242 5
imp 3428 86
all 3429
imp 3430 86
imp 3427 3431
imp 3423 3432
= 219 17
imp 3434 86
all 3435
imp 3436 86
= 219 5
imp 3438 86
all 3439
imp 3440 86
imp 105 3441
imp 3437 3442
all 3443
spec 122 6 1074
spec 3444 572 3445
spec 3433 573 3446
mp 613 3447 1074
spec 99 572 1074
mp 3419 3448 3449
mp 2678 3415 3450
mp 3316 3451 1074
intro 3452
intro 3453
gen 3454
gen 3455
mp 3335 1074 3456
mp 3215 3457 1074
intro 3458
mp 3337 3342 3459
intro 3460
mp 3340 3341 3461
intro 3462
mp 3285 3286 3463
intro 3464
mp 2857 1074 3465
+ 618 1
* 2682 17
s 3468
= 3467 3469
imp 3470 86
all 3471
imp 3472 86
* 1 3469
+ 3474 617
= 109 3475
imp 3476 86
all 3477
imp 3478 86
imp 3479 86
imp 3473 3480
imp 3481 86
= 219 3469
imp 3483 86
all 3484
imp 3485 86
+ 3474 124
= 109 3487
imp 3488 86
all 3489
imp 3490 86
imp 3491 86
imp 3486 3492
imp 3493 86
* 2796 109
s 3495
= 745 3496
imp 3497 86
all 3498
imp 3499 86
* 1 3496
+ 3501 220
= 124 3502
imp 3503 86
all 3504
imp 3505 86
imp 3506 86
imp 3500 3507
imp 3508 86
= 7 3496
imp 3510 86
all 3511
imp 3512 86
+ 3501 5
= 124 3514
imp 3515 86
all 3516
imp 3517 86
imp 3518 86
imp 3513 3519
imp 3520 86
imp 3521 2971
imp 3509 3522
* 2906 124
s 3524
= 157 3525
imp 3526 86
all 3527
imp 3528 86
* 1 3525
+ 3530 17
= 220 3531
imp 3532 86
all 3533
imp 3534 86
imp 3535 86
imp 3529 3536
imp 3537 86
= 7 3525
imp 3539 86
all 3540
imp 3541 86
+ 3530 5
= 220 3543
imp 3544 86
all 3545
imp 3546 86
imp 3547 86
imp 3542 3548
imp 3549 86
imp 3550 101
imp 3538 3551
all 3552
= 157 3348
imp 3554 86
all 3555
imp 3556 86
+ 3353 17
= 572 3558
imp 3559 86
all 3560
imp 3561 86
imp 3562 86
imp 3557 3563
imp 3564 86
imp 3361 101
imp 3565 3566
all 3567
all 3568
= 609 446
imp 3570 86
all 3571
imp 3572 86
imp 3573 86
imp 444 3574
imp 3575 86
= 609 458
imp 3577 86
all 3578
imp 3579 86
imp 3580 86
imp 457 3581
imp 3582 86
imp 3583 101
imp 3576 3584
all 3585
all 3586
all 3587
spec 471 17 1074
spec 3588 5 3589
spec 3569 218 3590
spec 3553 109 3591
spec 3523 229 3592
mp 3494 3593 1074
= 745 221
imp 3595 86
all 3596
imp 3597 86
= 1173 573
imp 3599 86
all 3600
imp 3601 86
* 573 109
s 3603
= 7 3604
imp 3605 86
all 3606
imp 3607 86
* 1 3604
+ 3609 5
= 124 3610
imp 3611 86
all 3612
imp 3613 86
imp 3614 86
imp 3608 3615
imp 3616 86
+ 821 1
= 3618 3496
imp 3619 86
all 3620
imp 3621 86
+ 3501 820
= 124 3623
imp 3624 86
all 3625
imp 3626 86
imp 3627 86
imp 3622 3628
imp 3629 86
imp 3617 3630
imp 3602 3631
imp 2678 3332
all 3633
spec 3634 124 1074
spec 3632 1 3635
spec 89 218 1074
mp 3598 3636 3637
mp 3215 3638 1074
mp 3482 3594 3639
mp 3195 3466 3640
intro 3641
mp 3198 3239 3642
intro 3643
mp 3238 1074 3644
intro 3645
gen 3646
mp 3217 3231 3647
intro 3648
dne 3649
intro 3650
mp 596 1074 1074
intro 3652
intro 3653
mp 598 1074 3654
intro 3655
dne 3656
mp 596 3651 3657
intro 3658
mp 580 1074 1074
intro 3660
intro 3661
mp 598 1074 3662
intro 3663
dne 3664
mp 580 3659 3665
intro 3666
mp 599 1074 1074
intro 3668
intro 3669
mp 601 1074 3670
intro 3671
dne 3672
mp 599 3667 3673
intro 3674
mp 489 1074 1074
intro 3676
intro 3677
mp 601 1074 3678
intro 3679
dne 3680
mp 489 3675 3681
intro 3682
mp 602 3683 1074
mp 3201 1074 3684
intro 3685
gen 3686
mp 604 1074 3687
intro 3688
dne 3689
mp 3194 1074 3690
intro 3691
gen 3692
mp 607 1074 3693
intro 3694
dne 3695
intro 3696
gen 3697
gen 3698
mp 654 3193 3699
intro 3700
imp 433 86
all 3702
* 440 1
+ 3704 5
= 3705 17
imp 3706 86
all 3707
imp 3708 86
imp 3709 86
imp 457 3710
imp 3711 86
imp 3712 86
all 3713
imp 3714 86
* 181 5
spec 559 3716 1074
spec 3715 17 3717
imp 465 86
all 3719
imp 3720 86
spec 3719 1 1074
= 3705 220
imp 3723 86
all 3724
imp 3725 86
imp 3726 86
imp 457 3727
imp 3728 86
imp 3729 465
* 156 220
s 3731
= 7 3732
imp 3733 86
all 3734
imp 3735 86
* 3732 1
+ 3737 5
= 3738 572
imp 3739 86
all 3740
imp 3741 86
imp 3742 86
imp 3736 3743
imp 3744 86
* 1 3732
+ 3746 5
= 572 3747
imp 3748 86
all 3749
imp 3750 86
imp 3751 86
imp 3736 3752
imp 3753 86
imp 3745 3754
all 3755
= 426 609
imp 3757 86
all 3758
imp 3759 86
imp 3760 86
imp 415 3761
imp 3762 86
= 609 417
imp 3764 86
all 3765
imp 3766 86
imp 3767 86
imp 415 3768
imp 3769 86
imp 3763 3770
all 3771
all 3772
spec 564 109 1074
spec 3773 17 3774
spec 3756 5 3775
spec 3730 1 3776
mp 433 3777 1074
mp 424 3722 3778
intro 3779
mp 3721 1074 3780
intro 3781
gen 3782
mp 3703 3718 3783
intro 3784
dne 3785
gen 3786
gen 3787
gen 3788
mp 571 3701 3789
intro 3790
mp 415 1074 1074
intro 3792
intro 3793
mp 432 1074 3794
intro 3795
dne 3796
mp 415 1074 3797
mp 430 1074 1074
intro 3799
intro 3800
mp 432 1074 3801
intro 3802
dne 3803
spec 448 1 1074
* 440 5
+ 3806 17
= 3807 42
= 3704 445
spec 63 411 1074
spec 3809 1 3810
refl 426
law 3812
subst 3808 425 416 3811 3813
= 1 3807
subst 3815 426 124 1074 3813
subst 990 426 417 3814 3816
mp 418 3805 3817
intro 3818
mp 450 1074 3819
intro 3820
gen 3821
mp 429 3804 3822
intro 3823
dne 3824
mp 421 3798 3825
intro 3826
intro 3827
gen 3828
gen 3829
gen 3830
gen 3831
mp 565 3791 3832
intro 3833
= 396 156
imp 3835 86
all 3836
imp 3837 86
imp 3838 86
imp 395 3839
imp 3840 86
imp 3841 86
all 3842
imp 3843 86
imp 558 3844
all 3845
= 7 156
imp 3847 86
all 3848
imp 3849 86
+ 644 5
= 3851 0
imp 3852 86
all 3853
imp 3854 86
imp 3855 86
imp 3850 3856
imp 3857 86
imp 3858 86
all 3859
imp 3860 86
ind 558
+ 55 0
= 3863 0
imp 3864 86
all 3865
imp 3866 86
imp 3867 86
imp 547 3868
imp 3869 86
spec 3859 0 1074
spec 547 1 1074
mp 547 1074 3872
* 181 0
+ 3874 0
= 3875 0
spec 3865 0 1074
* 6 0
+ 3878 0
= 3879 1
mul0 181
law 3881
add0 3874
law 3883
subst 3880 3874 0 3882 3884
mp 3876 3877 3885
intro 3886
mp 3867 3873 3887
intro 3888
mp 3870 3871 3889
intro 3890
mp 3861 3862 3891
= 7 218
imp 3893 86
all 3894
imp 3895 86
+ 229 5
= 3897 241
imp 3898 86
all 3899
imp 3900 86
imp 3901 86
imp 3896 3902
imp 3903 86
imp 3904 86
all 3905
imp 3906 86
mp 552 1074 1074
intro 3908
intro 3909
mp 554 1074 3910
intro 3911
dne 3912
= 7 221
imp 3914 86
all 3915
imp 3916 86
+ 2958 5
= 3918 218
imp 3919 86
all 3920
imp 3921 86
imp 3922 86
imp 3917 3923
imp 3924 86
imp 3925 86
all 3926
imp 3927 86
= 6 241
imp 3929 86
+ 497 1
= 3931 218
imp 3932 86
all 3933
imp 3934 86
+ 229 156
= 3936 241
imp 3937 86
all 3938
imp 3939 86
imp 3940 86
imp 3935 3941
imp 3942 86
spec 3926 6 1074
= 157 218
imp 3945 86
all 3946
imp 3947 86
= 156 1
imp 3949 86
+ 3363 1
= 3951 5
imp 3952 86
all 3953
imp 3954 86
imp 3950 3955
imp 3431 3956
spec 198 6 1074
spec 3957 241 3958
mp 3948 3959 1074
mp 3930 3960 1074
mp 3935 1074 3961
+ 383 6
= 3963 156
spec 3938 1 1074
+ 226 156
= 3966 1
s 396
+ 226 17
s 3969
= 3970 181
refl 3968
law 3972
subst 3971 396 17 1074 3973
addS 383 5
law 3975
subst 3967 3968 156 3974 3976
mp 3964 3965 3977
intro 3978
mp 3940 3962 3979
intro 3980
mp 3943 3944 3981
intro 3982
mp 3928 1074 3983
intro 3984
+ 229 0
= 3986 241
imp 3987 86
all 3988
imp 3989 86
imp 3990 86
imp 3147 3991
imp 3992 86
spec 3926 0 1074
spec 547 109 1074
mp 3147 1074 3995
* 241 181
+ 3997 0
= 3998 156
spec 3988 181 1074
* 218 6
+ 4001 0
= 4002 1
+ 383 241
+ 226 218
= 4005 1
+ 61 1
+ 61 156
= 4007 4008
= 1 218
= 1 156
refl 6
law 4012
subst 4011 6 241 1074 4013
refl 241
law 4015
subst 4010 241 6 4014 4016
+ 55 6
refl 4018
law 4019
subst 4009 6 241 4017 4020
subst 4006 3963 156 3977 4021
mulS 241 1
law 4023
add0 3997
law 4025
subst 4003 3997 4004 4024 4026
subst 4003 4004 156 4022 4027
mp 3999 4000 4028
intro 4029
mp 3990 3996 4030
intro 4031
mp 3993 3994 4032
intro 4033
mp 3928 1074 4034
intro 4035
mp 3930 3985 4036
intro 4037
dne 4038
mp 3928 1074 4039
intro 4040
gen 4041
mp 551 3913 4042
intro 4043
dne 4044
intro 4045
mp 395 1074 1074
intro 4047
intro 4048
mp 554 1074 4049
intro 4050
dne 4051
mp 395 4046 4052
mp 3907 1074 4053
intro 4054
gen 4055
mp 557 1074 4056
intro 4057
dne 4058
intro 4059
gen 4060
mp 3846 3892 4061
gen 4062
mp 560 3834 4063
intro 4064
imp 94 547
spec 163 0 1074
spec 4066 1 4067
spec 94 1 1074
mp 94 4068 4069
gen 4070
mp 548 4065 4071
intro 4072
= 5 51
= 17 51
= 219 3288
imp 4076 86
all 4077
imp 4078 86
+ 3293 124
= 109 4080
imp 4081 86
all 4082
imp 4083 86
imp 4084 86
imp 4079 4085
imp 4086 86
= 7 3288
imp 4088 86
all 4089
imp 4090 86
+ 3293 5
= 109 4092
imp 4093 86
all 4094
imp 4095 86
imp 4096 86
imp 4091 4097
imp 4098 86
= 109 1
imp 4099 4100
imp 4087 4101
* 51 109
s 4103
= 157 4104
imp 4105 86
all 4106
imp 4107 86
* 1 4104
+ 4109 17
= 124 4110
imp 4111 86
all 4112
imp 4113 86
imp 4114 86
imp 4108 4115
imp 4116 86
= 7 4104
imp 4118 86
all 4119
imp 4120 86
+ 4109 5
= 124 4122
imp 4123 86
all 4124
imp 4125 86
imp 4126 86
imp 4121 4127
imp 4128 86
imp 4129 101
imp 4117 4130
all 4131
= 572 446
imp 4133 86
all 4134
imp 4135 86
imp 4136 86
imp 444 4137
imp 4138 86
= 572 458
imp 4140 86
all 4141
imp 4142 86
imp 4143 86
imp 457 4144
imp 4145 86
imp 4146 101
imp 4139 4147
all 4148
all 4149
all 4150
spec 471 5 1074
spec 4151 1 4152
spec 469 0 4153
spec 4132 17 4154
spec 4102 51 4155
mp 528 4156 1074
mp 489 4157 1074
intro 4158
mp 528 1074 1074
intro 4160
intro 4161
mp 530 1074 4162
intro 4163
dne 4164
mp 528 4159 4165
intro 4166
mp 516 1074 1074
intro 4168
intro 4169
mp 530 1074 4170
intro 4171
dne 4172
mp 516 4167 4173
intro 4174
mp 531 1074 1074
intro 4176
intro 4177
mp 533 1074 4178
intro 4179
dne 4180
mp 531 4175 4181
intro 4182
mp 533 1074 3678
intro 4184
dne 4185
mp 489 4183 4186
intro 4187
mp 534 4188 1074
mp 4075 1074 4189
intro 4190
gen 4191
mp 536 1074 4192
intro 4193
dne 4194
mp 4074 1074 4195
intro 4196
gen 4197
mp 539 1074 4198
intro 4199
dne 4200
intro 4201
gen 4202
mp 543 4073 4203
intro 4204
+ 3704 17
= 4206 220
imp 4207 86
all 4208
imp 4209 86
imp 4210 86
imp 444 4211
imp 4212 86
* 218 220
s 4214
= 242 4215
imp 4216 86
all 4217
imp 4218 86
* 4215 1
+ 4220 109
= 4221 572
imp 4222 86
all 4223
imp 4224 86
imp 4225 86
imp 4219 4226
imp 4227 86
= 7 4215
imp 4229 86
all 4230
imp 4231 86
+ 4220 5
= 4233 572
imp 4234 86
all 4235
imp 4236 86
imp 4237 86
imp 4232 4238
imp 4239 86
imp 4240 264
imp 4228 4241
* 221 572
s 4243
= 157 4244
imp 4245 86
all 4246
imp 4247 86
* 4244 1
+ 4249 17
= 4250 609
imp 4251 86
all 4252
imp 4253 86
imp 4254 86
imp 4248 4255
imp 4256 86
= 7 4244
imp 4258 86
all 4259
imp 4260 86
+ 4249 5
= 4262 609
imp 4263 86
all 4264
imp 4265 86
imp 4266 86
imp 4261 4267
imp 4268 86
imp 4269 101
imp 4257 4270
all 4271
= 384 812
imp 4273 86
all 4274
imp 4275 86
imp 4276 86
imp 382 4277
imp 4278 86
= 396 812
imp 4280 86
all 4281
imp 4282 86
imp 4283 86
imp 395 4284
imp 4285 86
imp 4286 101
imp 4279 4287
all 4288
all 4289
spec 408 124 1074
spec 4290 410 4291
spec 4272 5 4292
spec 4242 1 4293
* 1 4215
+ 4295 5
= 572 4296
imp 4297 86
all 4298
imp 4299 86
imp 4300 86
imp 4232 4301
imp 4302 86
imp 4303 4240
* 3382 1
+ 4305 5
= 4306 609
imp 4307 86
all 4308
imp 4309 86
imp 4310 86
imp 3386 4311
imp 4312 86
imp 3395 4313
all 4314
= 812 417
imp 4316 86
all 4317
imp 4318 86
imp 4319 86
imp 415 4320
imp 4321 86
= 426 812
imp 4323 86
all 4324
imp 4325 86
imp 4326 86
imp 415 4327
imp 4328 86
imp 4322 4329
all 4330
all 4331
spec 437 124 1074
spec 4332 109 4333
spec 4315 17 4334
spec 4304 5 4335
mp 453 4336 1074
mp 4213 4294 4337
spec 4304 1 4335
mp 465 4339 1074
mp 3729 4338 4340
intro 4341
intro 4342
gen 4343
gen 4344
gen 4345
gen 4346
gen 4347
mp 472 4205 4348
intro 4349
mp 423 1074 3794
intro 4351
dne 4352
mp 415 1074 4353
mp 421 1074 1074
intro 4355
intro 4356
mp 423 1074 4357
intro 4358
dne 4359
spec 4208 1 1074
= 3807 1
subst 2447 124 417 1074 2566
subst 4362 417 124 4363 3814
mp 427 4361 4364
intro 4365
mp 4210 1074 4366
intro 4367
gen 4368
mp 420 4360 4369
intro 4370
dne 4371
mp 430 4354 4372
intro 4373
intro 4374
gen 4375
gen 4376
gen 4377
gen 4378
mp 438 4350 4379
intro 4380
imp 231 86
all 4382
= 227 3969
+ 1 109
= 2541 4385
= 124 109
imp 4386 4387
spec 2550 17 2551
spec 4388 226 4389
+ 2972 124
= 4391 1
+ 2958 109
+ 2972 109
= 4393 4394
= 8 109
imp 4396 86
all 4397
imp 4398 86
imp 4399 264
imp 118 4400
spec 202 5 1074
spec 4401 1 4402
= 242 221
imp 4404 86
all 4405
imp 4406 86
= 219 573
imp 4408 86
all 4409
imp 4410 86
+ 617 109
= 4412 572
+ 2958 124
= 4414 572
imp 4415 192
imp 4413 4416
imp 4411 4417
= 745 720
imp 4419 86
all 4420
imp 4421 86
+ 820 124
= 4423 609
* 573 1
+ 4425 220
= 4426 609
imp 4427 192
imp 4424 4428
imp 4422 4429
all 4430
= 1173 922
imp 4432 86
all 4433
imp 4434 86
+ 2831 220
= 4436 812
* 720 1
+ 4438 17
= 4439 812
imp 4440 192
imp 4437 4441
imp 4435 4442
all 4443
all 4444
= 219 887
imp 4446 86
all 4447
imp 4448 86
+ 923 109
= 4450 733
* 922 1
+ 4452 17
= 4453 733
imp 4454 192
imp 4451 4455
imp 4449 4456
all 4457
all 4458
all 4459
= 227 735
= 230 735
imp 4462 192
imp 4461 4463
imp 225 4464
all 4465
all 4466
all 4467
all 4468
spec 239 220 1074
spec 4469 124 4470
spec 4460 17 4471
spec 4445 109 4472
spec 4431 1 4473
spec 4418 5 4474
mp 4407 4475 1074
mp 231 4476 1074
mp 228 4477 1074
mp 105 4403 4478
= 745 573
imp 4480 86
all 4481
imp 4482 86
= 4391 572
= 4393 572
imp 4485 4399
imp 4484 4486
imp 4483 4487
= 1173 720
imp 4489 86
all 4490
imp 4491 86
+ 820 220
= 4493 609
+ 4425 124
= 4495 609
imp 4496 192
imp 4494 4497
imp 4492 4498
all 4499
= 721 922
imp 4501 86
all 4502
imp 4503 86
+ 2831 572
= 4505 812
imp 4506 4441
imp 4504 4507
all 4508
all 4509
spec 4460 109 4471
spec 4510 17 4511
spec 4500 5 4512
spec 4488 1 4513
mp 225 4514 1074
mp 228 4515 1074
mp 231 4516 1074
mp 192 4479 4517
subst 3136 5 1 4518 3138
subst 2769 1 5 4519 2773
refl 3969
law 4521
subst 4395 5 1 4520 4522
= 1 4412
refl 230
law 4525
subst 4524 230 220 1074 4526
subst 2431 230 3969 4523 4527
subst 4392 220 3969 4528 1074
mp 4384 4390 4529
mp 2970 1074 4530
intro 4531
gen 4532
mp 4383 1074 4533
intro 4534
dne 4535
mp 37 1074 4536
intro 4537
gen 4538
mp 387 1074 4539
intro 4540
dne 4541
intro 4542
mp 400 1074 1074
intro 4544
intro 4545
mp 402 1074 4546
intro 4547
dne 4548
mp 400 4543 4549
intro 4550
mp 402 1074 4049
intro 4552
dne 4553
mp 395 4551 4554
intro 4555
mp 403 4556 1074
intro 4557
mp 388 1074 1074
intro 4559
intro 4560
mp 390 1074 4561
intro 4562
dne 4563
mp 388 4558 4564
intro 4565
mp 382 1074 1074
intro 4567
intro 4568
mp 390 1074 4569
intro 4570
dne 4571
mp 382 4566 4572
intro 4573
mp 391 4574 1074
intro 4575
intro 4576
gen 4577
gen 4578
gen 4579
gen 4580
mp 409 4381 4581
intro 4582
* 51 51
+ 4584 1
= 4585 66
imp 4586 86
all 4587
imp 4588 86
= 204 4584
imp 4590 86
all 4591
imp 4592 86
= 4585 5
imp 4594 86
all 4595
imp 4596 86
imp 4597 208
imp 4593 4598
imp 105 208
imp 370 4600
all 4601
spec 122 51 1074
spec 4602 4584 4603
spec 4599 56 4604
= 51 4584
= 51 1
imp 4607 208
spec 107 51 1074
spec 4608 4584 4609
= 1 4584
spec 53 51 1074
refl 4584
law 4613
subst 4611 4584 51 4612 4614
mp 4606 4610 4615
mp 4593 4605 4616
= 4585 145
imp 4618 86
all 4619
imp 4620 86
imp 208 4621
imp 282 4622
+ 3287 1
= 4624 257
imp 4625 86
all 4626
imp 4627 86
imp 105 4628
imp 1083 4629
all 4630
= 4624 145
imp 4632 86
all 4633
imp 4634 86
imp 105 4635
imp 282 4636
all 4637
all 4638
spec 154 51 1074
spec 4639 5 4640
spec 4631 51 4641
spec 4623 1 4642
mp 370 4643 1074
mp 208 4644 1074
mp 4589 4617 4645
intro 4646
intro 4647
gen 4648
gen 4649
mp 378 4583 4650
intro 4651
imp 339 277
* 247 17
+ 4654 1
= 4655 220
imp 4656 86
imp 345 4657
imp 4658 86
imp 4659 86
all 4660
imp 4661 86
imp 336 4662
imp 4663 86
imp 4653 4664
imp 4665 86
imp 999 276
* 341 109
+ 4668 1
= 4669 572
imp 4670 86
imp 1005 4671
imp 4672 86
imp 4673 86
all 4674
imp 4675 86
imp 997 4676
imp 4677 86
imp 4667 4678
imp 4679 86
imp 1018 264
imp 4680 4681
= 341 0
imp 4683 277
= 204 1001
imp 4685 86
all 4686
imp 4687 86
* 609 572
= 7 4689
imp 4690 86
all 4691
imp 4692 86
* 1001 17
+ 4694 1
= 4695 609
imp 4696 86
imp 4693 4697
imp 4698 86
imp 4699 86
all 4700
imp 4701 86
imp 4688 4702
imp 4703 86
imp 4684 4704
imp 4705 86
imp 4683 179
* 1001 5
+ 4708 1
= 4709 609
imp 4710 86
imp 4693 4711
imp 4712 86
imp 4713 86
all 4714
imp 4715 86
imp 4688 4716
imp 4717 86
imp 4707 4718
imp 4719 86
imp 4720 101
imp 4706 4721
all 4722
= 288 812
imp 4724 86
imp 286 4725
imp 4726 86
imp 4727 86
all 4728
imp 4729 86
imp 282 4730
imp 4731 86
imp 278 4732
imp 4733 86
= 301 812
imp 4735 86
imp 286 4736
imp 4737 86
imp 4738 86
all 4739
imp 4740 86
imp 282 4741
imp 4742 86
imp 300 4743
imp 4744 86
imp 4745 101
imp 4734 4746
all 4747
all 4748
spec 317 124 1074
spec 4749 287 4750
spec 4723 5 4751
spec 4682 1 4752
+ 337 0
= 4754 124
imp 4755 86
imp 336 4756
imp 4757 86
imp 4659 4680
imp 1011 4706
all 4760
= 323 609
imp 4762 86
imp 322 4763
imp 4764 86
imp 4765 4734
all 4766
all 4767
spec 331 124 1074
spec 4768 287 4769
spec 4761 5 4770
spec 4759 0 4771
mp 336 1074 1074
+ 4654 0
= 4774 1
* 5 2203
= 1 4654
= 4654 1
* 2203 5
* 109 124
* 4780 17
= 4781 1
* 5 109
* 17 4783
* 109 2201
= 4785 1
* 1163 109
spec 2209 109 2215
* 66 109
* 287 124
* 1 124
= 4790 4791
refl 4789
law 4793
subst 4792 66 1163 2225 4794
= 1 4790
* 287 1
* 109 67
= 4797 4798
* 257 1
* 124 56
= 4800 4801
all 4802
spec 83 17 1074
spec 4803 5 4804
spec 4799 109 4805
subst 4796 4789 4784 4806 4794
subst 4786 4789 4787 4795 4807
subst 4786 4787 4776 4788 4808
* 17 145
* 109 143
= 4811 2207
* 124 1
= 4813 4791
spec 63 109 1074
spec 4814 5 4815
refl 4810
law 4817
subst 4812 145 4783 4816 4818
* 4780 1
* 109 4813
= 4820 4821
spec 4803 109 4804
spec 4822 5 4823
subst 4782 4810 4784 4819 4824
subst 4782 4784 4776 4809 4825
* 1 17
= 4654 4827
spec 4814 17 4815
refl 337
law 4830
subst 4828 287 2203 4829 4831
subst 4778 4779 4776 4826 4832
subst 4777 337 4776 4833 4831
+ 4776 0
add0 4776
law 4836
+ 1 0
= 4774 4838
refl 4754
law 4840
subst 4839 337 4776 4833 4841
subst 4775 4835 4776 4837 4842
subst 4775 4776 337 4834 4843
subst 4775 337 124 1074 4844
mp 4755 4773 4845
intro 4846
mp 4758 4772 4847
mp 4666 4753 4848
mp 358 4849 1074
intro 4850
intro 4851
intro 4852
gen 4853
gen 4854
gen 4855
gen 4856
gen 4857
mp 366 4652 4858
intro 4859
= 0 17
= 0 1
imp 4862 86
imp 208 4863
spec 177 0 1074
spec 4864 17 4865
= 204 156
imp 4867 86
all 4868
imp 4869 86
imp 174 208
imp 4870 4871
spec 4602 181 4603
spec 4872 17 4873
mp 547 4874 4070
mp 322 1074 1074
intro 4876
intro 4877
mp 326 1074 4878
intro 4879
dne 4880
mp 322 4875 4881
mp 282 4866 4882
subst 2974 17 0 1074 2982
mp 4861 4883 4884
intro 4885
dne 4886
intro 4887
mp 278 1074 4888
spec 293 1 1074
mp 327 4890 1074
intro 4891
intro 4892
mp 296 4889 4893
intro 4894
intro 4895
gen 4896
gen 4897
gen 4898
gen 4899
mp 332 4860 4900
intro 4901
imp 276 86
mp 296 1074 1074
intro 4904
intro 4905
mp 298 1074 4906
intro 4907
dne 4908
imp 4861 86
= 2 109
imp 4911 86
all 4912
imp 4913 86
imp 4863 208
imp 94 4915
spec 198 0 1074
spec 4916 17 4917
spec 94 17 1074
mp 4914 4918 4919
refl 0
law 4921
subst 179 0 17 1074 4922
mp 276 1074 4923
intro 4924
mp 4910 4920 4925
mp 282 4909 4926
= 144 220
imp 4928 86
imp 256 4929
imp 4930 86
imp 4931 86
all 4932
= 109 0
imp 4934 277
imp 4933 86
imp 1083 4936
imp 4937 86
imp 4935 4938
mp 4937 1074 1074
intro 4940
intro 4941
mp 4939 1074 4942
intro 4943
dne 4944
= 0 109
imp 4946 86
= 2 124
imp 4948 86
all 4949
imp 4950 86
spec 4916 109 4917
spec 94 109 1074
mp 4951 4952 4953
subst 179 0 109 1074 4922
mp 4934 1074 4955
intro 4956
mp 4947 4954 4957
mp 1083 4945 4958
imp 2970 175
+ 247 5
= 4961 220
imp 4962 86
imp 2508 4963
imp 4964 86
= 242 572
imp 4966 86
all 4967
imp 4968 86
+ 341 17
= 4970 572
imp 4971 86
imp 4969 4972
imp 4973 86
= 7 572
imp 4975 86
all 4976
imp 4977 86
* 220 109
+ 4979 1
= 4980 572
imp 4981 86
imp 4978 4982
imp 4983 86
imp 4387 265
imp 4985 86
imp 4984 4986
imp 4974 4987
= 219 609
imp 4989 86
all 4990
imp 4991 86
+ 1001 109
= 4993 609
imp 4994 86
imp 4992 4995
imp 4996 86
= 7 609
imp 4998 86
all 4999
imp 5000 86
* 572 5
+ 5002 1
= 5003 609
imp 5004 86
imp 5001 5005
imp 5006 86
imp 4100 86
imp 2548 5008
imp 5009 86
imp 5007 5010
imp 4997 5011
all 5012
+ 4689 17
= 5014 812
imp 5015 86
imp 3423 5016
imp 5017 86
= 7 812
imp 5019 86
all 5020
imp 5021 86
* 609 5
+ 5023 1
= 5024 812
imp 5025 86
imp 5022 5026
imp 5027 86
= 572 5
imp 5029 265
imp 5030 86
imp 5028 5031
imp 5018 5032
all 5033
all 5034
= 242 733
imp 5036 86
all 5037
imp 5038 86
* 812 109
+ 5040 17
= 5041 733
imp 5042 86
imp 5039 5043
imp 5044 86
= 7 733
imp 5046 86
all 5047
imp 5048 86
* 812 5
+ 5050 1
= 5051 733
imp 5052 86
imp 5049 5053
imp 5054 86
imp 5055 267
imp 5045 5056
all 5057
all 5058
all 5059
= 248 735
imp 5061 86
imp 246 5062
imp 5063 86
= 258 735
imp 5065 86
imp 256 5066
imp 5067 86
imp 5068 267
imp 5064 5069
all 5070
all 5071
all 5072
all 5073
spec 274 220 1074
spec 5074 124 5075
spec 5060 109 5076
spec 5035 5 5077
spec 5013 17 5078
spec 4988 1 5079
mp 4965 5080 1074
mp 4931 5081 1074
mp 2970 1074 1074
intro 5083
intro 5084
mp 4960 5082 5085
intro 5086
dne 5087
intro 5088
mp 4928 1074 1074
intro 5090
intro 5091
mp 4930 1074 5092
intro 5093
dne 5094
mp 4928 5089 5095
intro 5096
mp 256 1074 1074
intro 5098
intro 5099
mp 4930 1074 5100
intro 5101
dne 5102
mp 256 5097 5103
intro 5104
mp 4931 5105 1074
mp 2970 1074 5106
intro 5107
gen 5108
mp 4933 4959 5109
intro 5110
dne 5111
intro 5112
mp 289 1074 1074
intro 5114
intro 5115
mp 291 1074 5116
intro 5117
dne 5118
mp 289 5113 5119
intro 5120
mp 286 1074 1074
intro 5122
intro 5123
mp 291 1074 5124
intro 5125
dne 5126
mp 286 5121 5127
intro 5128
mp 292 5129 1074
mp 37 1074 5130
intro 5131
gen 5132
mp 294 4927 5133
intro 5134
dne 5135
mp 101 1074 5136
intro 5137
mp 300 1074 1074
intro 5139
intro 5140
mp 311 1074 5141
intro 5142
dne 5143
mp 276 5144 1074
subst 2769 1 0 5145 2773
mp 278 1074 1074
intro 5147
intro 5148
mp 298 1074 5149
intro 5150
dne 5151
mp 276 5152 1074
subst 264 0 1 5146 5153
mp 101 1074 5154
intro 5155
mp 4903 5138 5156
intro 5157
dne 5158
intro 5159
intro 5160
gen 5161
gen 5162
gen 5163
gen 5164
mp 318 4902 5165
intro 5166
= 220 181
imp 5168 86
all 5169
= 204 220
imp 5171 86
all 5172
imp 5173 86
spec 209 124 1074
imp 3441 208
imp 3147 5176
spec 4602 156 4603
spec 5177 124 5178
spec 4066 17 4067
mp 4914 5180 4919
mp 3143 5179 5181
mp 246 1074 1074
intro 5183
intro 5184
mp 251 1074 5185
intro 5186
dne 5187
mp 246 5182 5188
mp 5174 5175 5189
= 124 17
imp 263 86
imp 5191 5192
imp 5193 86
= 219 6
imp 5195 86
all 5196
imp 5197 86
* 181 124
+ 5199 109
= 5200 572
imp 5201 86
imp 5198 5202
imp 5203 86
* 181 17
+ 5205 5
= 5206 572
imp 5207 86
imp 161 5208
imp 5209 86
= 110 220
imp 5211 86
all 5212
imp 5213 86
+ 220 1
= 5215 109
imp 5216 86
all 5217
imp 5218 86
= 728 5
imp 5220 86
all 5221
imp 5222 86
= 8 572
imp 5224 86
all 5225
imp 5226 86
imp 5227 990
imp 5223 5228
spec 202 124 1074
spec 5229 17 5230
= 242 156
imp 5232 86
all 5233
imp 5234 86
* 6 109
+ 5236 17
= 5237 609
+ 55 124
= 5239 609
= 8 124
imp 5241 86
all 5242
imp 5243 86
imp 5240 5244
imp 5238 5245
imp 5235 5246
= 219 241
imp 5248 86
all 5249
imp 5250 86
+ 494 109
= 5252 812
+ 644 220
= 5254 812
imp 5255 192
imp 5253 5256
imp 5251 5257
all 5258
= 745 218
imp 5260 86
all 5261
imp 5262 86
+ 2512 124
= 5264 733
= 384 733
imp 5266 192
imp 5265 5267
imp 5263 5268
all 5269
all 5270
= 227 879
= 230 879
imp 5273 192
imp 5272 5274
imp 225 5275
all 5276
all 5277
all 5278
all 5279
spec 239 572 1074
spec 5280 1 5281
spec 4468 5 5282
spec 5271 109 5283
spec 5259 17 5284
spec 5247 124 5285
mp 161 5286 1074
mp 5207 5287 1074
mp 5201 5288 1074
mp 5219 5231 5289
= 745 156
imp 5291 86
all 5292
imp 5293 86
* 6 220
+ 5295 124
= 5296 609
+ 55 17
= 5298 609
imp 5299 5227
imp 5297 5300
imp 5294 5301
= 1173 241
imp 5303 86
all 5304
imp 5305 86
+ 494 220
= 5307 812
+ 644 109
= 5309 812
imp 5310 192
imp 5308 5311
imp 5306 5312
all 5313
= 721 218
imp 5315 86
all 5316
imp 5317 86
+ 2512 572
= 5319 733
imp 5320 5267
imp 5318 5321
all 5322
all 5323
spec 4468 109 5282
spec 5324 5 5325
spec 5314 124 5326
spec 5302 17 5327
mp 5198 5328 1074
mp 5201 5329 1074
mp 5207 5330 1074
mp 5214 5290 5331
mp 5191 1074 5332
+ 5199 5
= 5200 5334
= 2541 42
imp 5336 5191
spec 2550 5 2551
spec 5337 5199 5338
= 5296 1
= 5237 5298
subst 2447 124 17 5332 2566
refl 5206
law 5343
subst 5341 17 124 5342 5344
= 1 5237
subst 5346 5206 572 1074 5344
subst 2342 5206 5334 5345 5347
subst 5340 572 5334 5348 1074
mp 5335 5339 5349
mp 263 5333 5350
intro 5351
intro 5352
mp 5207 1074 1074
intro 5354
intro 5355
mp 5209 1074 5356
intro 5357
dne 5358
mp 5207 5353 5359
intro 5360
mp 161 1074 1074
intro 5362
intro 5363
mp 5209 1074 5364
intro 5365
dne 5366
mp 161 5361 5367
intro 5368
+ 2222 17
= 5370 609
imp 5371 86
imp 3431 5372
imp 5373 86
subst 5374 220 181 1074 1074
mp 5210 5369 5375
intro 5376
mp 5201 1074 1074
intro 5378
intro 5379
mp 5203 1074 5380
intro 5381
dne 5382
mp 5201 5377 5383
intro 5384
mp 5198 1074 1074
intro 5386
intro 5387
mp 5203 1074 5388
intro 5389
dne 5390
mp 5198 5385 5391
intro 5392
= 745 5
imp 5394 86
all 5395
imp 5396 86
+ 2220 124
= 5398 609
imp 5399 86
imp 5397 5400
imp 5401 86
subst 5402 220 181 1074 1074
mp 5204 5393 5403
mp 5194 1074 5404
intro 5405
gen 5406
mp 5170 5190 5407
intro 5408
dne 5409
intro 5410
intro 5411
gen 5412
gen 5413
gen 5414
gen 5415
gen 5416
gen 5417
mp 275 5167 5418
intro 5419
s 4391
+ 5421 1
= 5422 4391
imp 5423 86
all 5424
imp 5425 86
spec 169 227 1074
+ 4412 1
= 5428 4391
imp 5429 86
all 5430
imp 5431 86
= 5422 4412
imp 5433 86
all 5434
imp 5435 86
+ 3603 220
s 5437
+ 5438 1
* 573 17
+ 5440 124
= 5439 5441
imp 5442 86
all 5443
imp 5444 86
+ 5441 1
= 5446 5
imp 5447 86
all 5448
imp 5449 86
= 5439 5
imp 5451 86
all 5452
imp 5453 86
imp 5450 5454
imp 5445 5455
* 720 124
+ 5457 572
s 5458
+ 5459 1
= 5460 17
imp 5461 86
all 5462
imp 5463 86
= 5460 5
imp 5465 86
all 5466
imp 5467 86
imp 105 5468
imp 5464 5469
all 5470
s 227
spec 122 5472 1074
spec 5471 230 5473
spec 5456 227 5474
+ 2972 221
+ 5476 1
= 5477 4412
imp 5478 86
all 5479
imp 5480 86
= 5422 5476
imp 5482 86
all 5483
imp 5484 86
+ 3603 573
= 5439 5486
imp 5487 86
all 5488
imp 5489 86
+ 5486 1
= 5491 5
imp 5492 86
all 5493
imp 5494 86
imp 5495 5454
imp 5490 5496
spec 5471 4005 5473
spec 5497 230 5498
+ 2972 218
+ 5500 1
= 5501 5476
imp 5502 86
all 5503
imp 5504 86
= 5422 5500
imp 5506 86
all 5507
imp 5508 86
+ 3603 221
= 5439 5510
imp 5511 86
all 5512
imp 5513 86
+ 5510 1
= 5515 5
imp 5516 86
all 5517
imp 5518 86
imp 5519 5454
imp 5514 5520
+ 226 241
spec 5471 5522 5473
spec 5521 4005 5523
= 5472 5522
= 5421 1
imp 5526 5454
spec 107 5472 1074
spec 5527 5522 5528
= 1 5500
addS 226 109
law 5531
refl 5522
law 5533
subst 5530 5522 5472 5532 5534
mp 5525 5529 5535
mp 5509 5524 5536
+ 2972 1
= 5538 2972
imp 5539 86
all 5540
imp 5541 86
+ 3603 1
= 5543 3603
imp 5544 86
all 5545
imp 5546 86
+ 3603 5
= 5515 5548
imp 5549 86
all 5550
imp 5551 86
imp 5397 5552
imp 5547 5553
+ 5457 1
= 5555 5457
imp 5556 86
all 5557
imp 5558 86
+ 5457 17
+ 5560 1
+ 5457 5
= 5561 5562
imp 5563 86
all 5564
imp 5565 86
imp 105 5566
imp 5559 5567
all 5568
* 922 220
+ 5570 1
= 5571 109
imp 5572 86
all 5573
imp 5574 86
+ 5570 17
+ 5576 1
= 5577 132
imp 5578 86
all 5579
imp 5580 86
imp 105 5581
imp 5575 5582
all 5583
all 5584
spec 141 226 1074
spec 5585 226 5586
spec 5569 241 5587
spec 5554 218 5588
spec 89 226 1074
mp 5542 5589 5590
mp 225 5591 1074
mp 5505 5537 5592
mp 5485 5499 5593
+ 617 1
= 5595 4412
imp 5596 86
all 5597
imp 5598 86
= 5477 617
imp 5600 86
all 5601
imp 5602 86
= 5491 5440
imp 5604 86
all 5605
imp 5606 86
+ 5440 1
= 5608 5
imp 5609 86
all 5610
imp 5611 86
imp 5612 5495
imp 5607 5613
+ 5457 720
+ 5615 1
= 5616 17
imp 5617 86
all 5618
imp 5619 86
= 5616 5
imp 5621 86
all 5622
imp 5623 86
imp 105 5624
imp 5620 5625
all 5626
spec 122 4005 1074
spec 5627 229 5628
spec 5614 230 5629
* 221 156
+ 5631 1
= 5632 617
imp 5633 86
all 5634
imp 5635 86
= 5477 5631
imp 5637 86
all 5638
imp 5639 86
* 573 241
= 5491 5641
imp 5642 86
all 5643
imp 5644 86
+ 5641 1
= 5646 5
imp 5647 86
all 5648
imp 5649 86
imp 5650 5495
imp 5645 5651
spec 5627 4001 5628
spec 5652 229 5653
= 4005 4001
= 5476 1
imp 5656 5495
spec 107 4005 1074
spec 5657 4001 5658
= 1 5631
mulS 218 5
law 5661
refl 4001
law 5663
subst 5660 4001 4005 5662 5664
mp 5655 5659 5665
mp 5640 5654 5666
= 5646 820
imp 5668 86
all 5669
imp 5670 86
imp 3431 5671
imp 3602 5672
= 721 720
imp 5674 86
all 5675
imp 5676 86
* 720 17
+ 5678 1
= 5679 2831
imp 5680 86
all 5681
imp 5682 86
imp 105 5683
imp 5677 5684
all 5685
= 1556 109
imp 5687 86
all 5688
imp 5689 86
* 922 17
+ 5691 1
= 5692 145
imp 5693 86
all 5694
imp 5695 86
imp 105 5696
imp 5690 5697
all 5698
all 5699
spec 154 218 1074
spec 5700 218 5701
spec 5686 6 5702
spec 5673 1 5703
mp 3598 5704 3637
mp 174 5705 1074
mp 5636 5667 5706
mp 5603 5630 5707
= 230 230
spec 5597 17 1074
mp 5709 5710 4526
intro 5711
mp 5599 5708 5712
mp 5481 5594 5713
mp 5436 5475 5714
= 230 227
= 4412 1
imp 5717 5450
spec 107 230 1074
spec 5718 227 5719
= 1 4391
refl 227
law 5722
subst 5721 227 220 1074 5723
subst 5717 220 227 5724 1074
mp 5716 5720 5725
mp 5432 5715 5726
mp 5426 5427 5727
intro 5728
imp 192 86
spec 216 1 1074
spec 215 5 5731
mp 5730 5732 1074
mp 174 5729 5733
intro 5734
dne 5735
intro 5736
intro 5737
intro 5738
gen 5739
gen 5740
gen 5741
gen 5742
gen 5743
gen 5744
mp 240 5420 5745
intro 5746
imp 2769 86
spec 198 1 1074
spec 197 5 5749
imp 118 86
imp 5751 4399
spec 194 5 1074
spec 5752 1 5753
mp 188 5754 1074
mp 192 5750 5755
imp 264 118
spec 107 5 1074
spec 5757 1 5758
subst 2769 1 5 1074 2773
mp 101 5759 5760
mp 105 1074 5761
intro 5762
mp 5748 5756 5763
intro 5764
gen 5765
gen 5766
mp 217 5747 5767
intro 5768
spec 186 1 1074
spec 4864 1 4865
mp 208 5771 1074
subst 2769 1 0 1074 2773
mp 4862 5772 5773
intro 5774
mp 180 5770 5775
intro 5776
gen 5777
mp 210 5769 5778
intro 5779
= 157 17
imp 5781 86
all 5782
imp 5783 86
spec 169 5 1074
= 242 17
imp 5786 86
all 5787
imp 5788 86
imp 105 3431
imp 5789 5790
spec 3444 1 3445
spec 5791 5 5792
imp 265 3431
imp 118 5794
spec 198 5 1074
spec 5795 1 5796
mp 105 5797 1074
mp 175 5798 1074
mp 174 5793 5799
mp 192 5800 1074
mp 5784 5785 5801
intro 5802
dne 5803
intro 5804
intro 5805
gen 5806
gen 5807
mp 203 5780 5808
intro 5809
mp 180 5770 1074
= 219 109
imp 5812 86
all 5813
imp 5814 86
spec 5813 1 1074
+ 218 5
= 5817 1
= 1 130
refl 132
law 5820
subst 5819 132 17 1074 5821
subst 2974 17 132 5822 2982
= 5817 125
subst 3136 5 181 1074 3138
+ 51 4385
+ 109 181
+ 124 6
= 1 5828
= 5828 1
+ 109 204
+ 51 5
+ 124 5832
= 5833 1
+ 51 110
+ 124 5
+ 51 5836
= 5837 204
= 125 2541
spec 15 109 1074
spec 5839 1 5840
refl 5835
law 5842
subst 5838 110 4385 5841 5843
+ 124 204
+ 51 125
= 5845 5846
+ 220 8
+ 5 5215
= 5848 5849
all 5850
spec 34 109 1074
spec 5851 51 5852
spec 5847 1 5853
subst 5834 5835 5826 5844 5854
= 5828 125
= 6 1
+ 1 51
spec 15 1 1074
spec 14 51 5859
+ 5 51
= 1 5861
= 5861 1
s 4838
+ 5 0
s 5865
= 5866 181
add0 1
law 5868
refl 5864
law 5870
subst 5867 4838 1 5869 5871
addS 1 0
law 5873
subst 5863 5864 181 5872 5874
refl 5858
law 5876
subst 5862 5858 181 5875 5877
subst 5857 5858 204 5860 5878
refl 5827
law 5880
subst 5856 181 204 5879 5881
subst 5830 5831 5826 5855 5882
subst 5829 5827 5826 5883 5881
+ 51 109
+ 5885 1
+ 51 124
+ 5887 5
= 5888 1
+ 5887 1
= 5890 5846
+ 5832 1
+ 51 8
= 5892 5893
all 5894
spec 23 51 1074
spec 5895 109 5896
spec 5891 1 5897
subst 5889 5835 5826 5844 5898
= 5817 13
= 218 1
+ 109 51
spec 5839 51 5840
+ 124 51
= 1 5904
= 5904 1
+ 109 0
s 5907
+ 124 0
s 5909
= 5910 181
add0 109
law 5912
refl 5908
law 5914
subst 5911 5907 109 5913 5915
addS 109 0
law 5917
subst 5906 5908 241 5916 5918
refl 5902
law 5920
subst 5905 5902 241 5919 5921
subst 5901 5902 5885 5903 5922
refl 242
law 5924
subst 5900 241 5885 5923 5925
subst 5818 5886 5826 5899 5926
subst 5818 5826 5827 5884 5927
subst 5824 181 5 5825 5928
subst 5818 132 17 5823 5929
mp 5786 5816 5930
intro 5931
mp 5815 1074 5932
intro 5933
gen 5934
mp 184 5811 5935
intro 5936
dne 5937
mp 5789 1074 5938
intro 5939
= 109 110
= 1 5907
+ 17 0
add0 17
law 5944
refl 5943
law 5946
subst 5942 5943 17 5945 5947
subst 5941 0 1 5773 5948
subst 4100 25 5 1074 5949
mp 37 1074 5950
intro 5951
dne 5952
mp 5789 1074 5953
intro 5954
mp 180 5940 5955
intro 5956
dne 5957
mp 5789 1074 5958
intro 5959
gen 5960
mp 104 1074 5961
intro 5962
dne 5963
intro 5964
intro 5965
gen 5966
gen 5967
mp 199 5810 5968
intro 5969
imp 174 86
= 8 156
imp 5972 86
all 5973
imp 5974 86
imp 5971 5975
all 5976
imp 194 5977
all 5978
imp 94 86
= 8 0
imp 5981 86
all 5982
imp 5983 86
imp 5980 5984
all 5985
ind 194
mp 94 1074 4069
intro 5988
dne 5989
intro 5990
gen 5991
mp 5986 5987 5992
= 25 241
imp 5994 86
all 5995
imp 5996 86
= 8 218
imp 5998 86
all 5999
imp 6000 86
spec 163 1 1074
spec 162 17 6002
= 125 5
imp 6004 86
all 6005
imp 6006 86
imp 6007 86
imp 6008 5244
spec 6009 1 1074
imp 6007 5198
spec 163 17 1074
spec 6011 1 6012
mp 118 6013 1074
subst 3441 181 5 5825 6014
mp 5789 1074 6015
intro 6016
mp 5751 6010 6017
mp 4399 6003 6018
subst 6001 181 5 5825 6019
mp 5997 1074 6020
intro 6021
gen 6022
mp 184 5811 6023
intro 6024
dne 6025
mp 5975 1074 6026
intro 6027
= 8 241
imp 6029 86
all 6030
imp 6031 86
spec 94 6 1074
subst 6032 0 1 5773 6033
mp 5975 1074 6034
intro 6035
mp 180 6028 6036
intro 6037
dne 6038
intro 6039
gen 6040
intro 6041
gen 6042
mp 5979 5993 6043
mp 195 5970 6044
intro 6045
= 181 0
imp 6047 86
= 6 181
imp 6049 86
all 6050
imp 6051 86
imp 6048 6052
imp 186 6053
all 6054
= 0 0
imp 6056 86
= 0 181
imp 6058 86
all 6059
imp 6060 86
imp 6057 6061
ind 186
mp 6056 1074 4922
intro 6064
dne 6065
intro 6066
mp 6062 6063 6067
= 181 181
spec 6050 1 1074
refl 181
law 6071
mp 6069 6070 6072
intro 6073
intro 6074
intro 6075
gen 6076
mp 6055 6068 6077
mp 187 6046 6078
intro 6079
mp 174 5793 1074
spec 107 1 1074
spec 106 5 6082
subst 3136 5 1 1074 3138
mp 2769 6083 6084
mp 192 6081 6085
mp 5784 5785 6086
intro 6087
intro 6088
gen 6089
gen 6090
mp 178 6080 6091
intro 6092
nz 1
law 6094
+ 5 181
= 6096 5865
+ 1 6
= 6098 4838
= 6 0
imp 6099 6100
+ 1 156
= 6102 13
= 156 5
imp 6103 6104
all 6105
spec 46 181 1074
spec 6106 0 6107
spec 6101 5 6108
+ 17 6
= 6110 1
+ 156 5
= 6112 1
= 1 5943
add0 5
law 6115
refl 5865
law 6117
subst 6114 5865 5 6116 6118
subst 6113 5 5865 6119 1074
+ 51 13
= 1 6112
+ 51 17
+ 6123 5
= 6124 1
+ 51 18
= 6126 204
= 25 42
spec 15 5 1074
spec 6128 1 6129
refl 5893
law 6131
subst 6127 8 13 6130 6132
+ 6123 1
+ 51 25
= 6134 6135
spec 5895 5 5896
spec 6136 1 6137
subst 6125 5893 6121 6133 6138
= 6112 13
spec 6128 51 6129
+ 17 51
= 1 6142
= 6142 1
s 5943
= 6145 181
refl 5866
law 6147
subst 6146 5865 5 6116 6148
addS 5 0
law 6150
subst 6144 5866 6 6149 6151
refl 5861
law 6153
subst 6143 5861 6 6152 6154
subst 3949 5861 5832 6141 6155
refl 7
law 6157
subst 6140 6 5832 6156 6158
subst 6113 5892 6121 6139 6159
subst 6122 7 6121 6160 6158
+ 5 204
+ 17 5832
= 6163 1
+ 17 204
= 6165 6135
+ 109 8
+ 5 110
= 6167 6168
all 6169
spec 34 5 1074
spec 6170 51 6171
spec 6166 1 6172
subst 6164 5893 6121 6133 6173
= 6110 25
refl 6096
law 6176
subst 6175 181 204 5879 6177
subst 6111 6162 6121 6174 6178
subst 6111 6121 7 6161 6179
subst 6111 7 5865 6120 6180
mp 6097 6109 6181
mp 6047 6095 6182
mp 86 1074 6183
intro 6184
gen 6185
mp 167 1074 6186
intro 6187
dne 6188
intro 6189
gen 6190
mp 170 6093 6191
intro 6192
spec 5233 1 1074
+ 241 5
= 6195 181
= 1 132
refl 25
law 6198
subst 6197 25 5 1074 6199
subst 3136 5 25 6200 3138
= 6195 1
+ 51 42
s 25
s 132
= 1 6205
= 6205 1
+ 42 51
+ 5 109
+ 6209 51
= 6210 1
+ 1 6123
= 6162 5893
spec 34 1 1074
spec 33 51 6214
spec 6213 17 6215
+ 1 6142
+ 5 5902
= 6218 8
= 110 4385
spec 15 17 1074
spec 6220 51 6221
refl 6217
law 6223
subst 6219 6142 6123 6222 6224
+ 6209 1
= 6226 6168
spec 23 1 1074
spec 22 17 6228
spec 6227 51 6229
subst 6211 6217 6212 6225 6230
subst 6211 6212 6203 6216 6231
s 42
= 1 6210
+ 42 0
s 6235
+ 6209 0
s 6237
= 6238 181
add0 42
law 6240
refl 6236
law 6242
subst 6239 6235 42 6241 6243
addS 42 0
law 6245
subst 6211 6236 6233 6244 6246
refl 6208
law 6248
subst 6234 6208 6233 6247 6249
= 6205 181
spec 6220 1 6221
refl 6204
law 6253
subst 6251 25 42 6252 6254
subst 6207 6233 6208 6250 6255
subst 6207 6208 6203 6232 6256
subst 6206 6204 6203 6257 6254
+ 5885 5
= 6259 1
+ 51 132
= 6261 204
refl 6135
law 6263
subst 6262 25 42 6252 6264
= 5886 5835
spec 5895 17 5896
spec 6266 1 6267
subst 6260 6135 6203 6265 6268
= 6195 13
= 241 1
= 1 5902
= 5902 1
= 5908 181
refl 6145
law 6275
subst 6274 5943 17 5945 6276
addS 17 0
law 6278
subst 6273 6145 156 6277 6279
refl 6142
law 6281
subst 6272 6142 156 6280 6282
subst 6271 6142 6123 6222 6283
refl 157
law 6285
subst 6270 156 6123 6284 6286
subst 6202 6134 6203 6269 6287
subst 6202 6203 6204 6258 6288
subst 6196 25 5 6201 6289
mp 158 6194 6290
intro 6291
mp 5235 1074 6292
intro 6293
gen 6294
mp 104 1074 6295
intro 6296
dne 6297
intro 6298
gen 6299
gen 6300
mp 164 6193 6301
intro 6302
= 4980 143
imp 6304 86
all 6305
imp 6306 86
* 572 124
+ 6308 1
= 6309 4979
imp 6310 86
all 6311
imp 6312 86
+ 4783 4813
+ 4979 6314
= 6315 143
spec 6311 6314 1074
+ 2201 61
+ 6308 6318
= 6319 2222
+ 220 5
+ 572 17
= 1 6322
refl 6321
law 6324
subst 6323 6321 124 1074 6325
subst 2447 124 6321 6326 2566
* 6322 5
+ 2201 6328
+ 6308 6329
* 6322 1
= 6330 6331
= 1 5836
refl 110
law 6334
subst 6333 110 17 1074 6335
subst 2974 17 110 6336 2982
= 6330 1
* 109 220
+ 4783 6339
+ 2220 6340
+ 61 6341
* 6321 110
* 6322 5836
= 1 6344
= 6344 1
+ 5 220
* 6347 4385
+ 17 572
+ 5 124
* 6349 6350
= 6351 1
+ 61 4783
+ 2220 6339
+ 6353 6354
+ 1163 2201
* 5 572
* 124 572
+ 6357 6358
+ 6356 6359
= 6360 1
+ 4783 6354
+ 61 6362
+ 2201 6359
+ 1163 6364
+ 1163 1
= 6365 6366
+ 6357 1
+ 2201 6368
+ 2201 1
+ 6357 6370
= 6369 6371
+ 6339 8
+ 6339 1
+ 5 6374
= 6373 6375
all 6376
spec 34 4783 1074
spec 6377 2220 6378
spec 6372 6339 6379
refl 6363
law 6381
subst 6367 6362 6341 6380 6382
+ 6356 1
+ 1163 6370
= 6384 6385
+ 2203 5
+ 6387 1
+ 2203 8
= 6388 6389
all 6390
spec 23 61 1074
spec 6391 4783 6392
spec 6386 6354 6393
subst 6361 6363 6342 6383 6394
* 5 4385
* 220 4385
+ 6396 6397
* 17 6350
* 572 6350
+ 6399 6400
= 6401 1
+ 6353 6397
+ 6356 6400
= 6404 6384
= 6400 1
* 220 1
+ 6407 4979
+ 5002 6308
= 6409 1
+ 2220 4979
+ 6357 6308
= 6412 6368
* 572 1
* 1 572
= 6414 6415
spec 63 220 1074
spec 6416 109 6417
refl 6411
law 6419
subst 6413 4979 6339 6418 6420
+ 1 6308
= 6409 6422
spec 6416 1 6417
refl 6408
law 6425
subst 6423 6407 2220 6424 6426
subst 6410 6411 6354 6421 6427
* 572 8
+ 5002 6414
= 6429 6430
* 609 8
* 609 1
+ 5023 6433
= 6432 6434
all 6435
spec 71 220 1074
spec 6436 1 6437
spec 6431 109 6438
subst 6406 6408 6354 6428 6439
refl 6403
law 6441
subst 6405 6397 6354 6440 6442
+ 1 6400
= 6401 6444
= 6399 1
+ 56 4783
+ 66 2201
+ 1 2201
= 6448 6449
= 67 4827
spec 63 5 1074
spec 6451 1 6452
refl 6447
law 6454
subst 6450 56 61 6453 6455
* 109 8
+ 145 2207
= 6457 6458
all 6459
spec 71 5 1074
spec 6460 1 6461
spec 69 109 6462
subst 6446 6447 6353 6456 6463
refl 6398
law 6465
subst 6445 6396 6353 6464 6466
subst 6402 6403 6355 6443 6467
* 6349 1
+ 67 6414
= 6469 6470
* 132 1
+ 2207 56
= 6472 6473
all 6474
spec 77 5 1074
spec 6475 220 6476
spec 6471 4385 6477
subst 6352 6398 6355 6468 6478
subst 6352 6355 6342 6395 6479
* 6347 110
* 6349 5836
= 6482 6469
refl 6481
law 6484
subst 6483 110 4385 5841 6485
* 1 5836
= 6344 6487
+ 1 572
= 728 6489
spec 15 220 1074
spec 6490 5 6491
refl 6343
law 6493
subst 6488 6321 6347 6492 6494
subst 6346 6481 6348 6486 6495
subst 6346 6348 6342 6480 6496
subst 6345 6343 6342 6497 6494
+ 2220 4783
+ 61 6499
+ 6339 6500
+ 6357 2201
+ 1163 6502
+ 6358 6503
= 6504 1
+ 6339 6499
+ 61 6506
+ 6358 6502
+ 1163 6508
= 6509 6366
= 6508 1
+ 6339 4783
+ 2220 6512
+ 6358 2201
+ 6357 6514
= 6515 6368
+ 6358 1
+ 1 6358
= 6517 6518
spec 15 6339 1074
spec 6519 4783 6520
refl 6513
law 6522
subst 6516 6512 6340 6521 6523
+ 6358 6368
+ 6357 6517
= 6525 6526
* 220 609
+ 6528 8
+ 6528 1
+ 5 6530
= 6529 6531
all 6532
spec 34 6339 1074
spec 6533 2220 6534
spec 6527 4783 6535
subst 6511 6513 6341 6524 6536
refl 6507
law 6538
subst 6510 6506 6341 6537 6539
+ 6358 6366
+ 1163 6517
= 6541 6542
spec 6533 61 6534
spec 6543 6499 6544
subst 6505 6507 6342 6540 6545
* 6321 1
+ 4783 6547
+ 6339 6548
+ 6358 6329
= 6550 6517
= 6329 1
+ 61 2220
+ 4783 6553
+ 1163 6357
+ 2201 6555
= 6556 1
+ 4783 2220
+ 61 6558
+ 2201 6357
+ 1163 6560
= 6561 6366
= 6370 6449
spec 15 4783 1074
spec 6563 2220 6564
refl 6559
law 6566
subst 6562 6558 6499 6565 6567
+ 2201 6366
= 6569 6385
spec 6377 61 6378
spec 6570 2220 6571
subst 6557 6559 6500 6568 6572
= 6329 6370
= 6328 1
* 6347 1
* 6349 5
= 6577 1
+ 56 6407
+ 66 5002
= 6580 1
+ 61 6407
+ 1163 5002
= 6583 6366
refl 6582
law 6585
subst 6584 6407 2220 6424 6586
+ 1 5002
= 6580 6588
refl 6579
law 6590
subst 6589 56 61 6453 6591
subst 6581 6582 6553 6587 6592
spec 6471 1 6477
subst 6578 6579 6553 6593 6594
= 6328 61
refl 6547
law 6597
subst 6596 6321 6347 6492 6598
subst 6575 6576 6553 6595 6599
refl 6548
law 6601
subst 6574 6547 6553 6600 6602
subst 6552 6554 6500 6573 6603
refl 6549
law 6605
subst 6551 6548 6500 6604 6606
+ 1 6329
= 6330 6608
+ 4979 6548
refl 6610
law 6611
subst 6609 4979 6339 6418 6612
subst 6338 6549 6501 6607 6613
subst 6338 6501 6342 6546 6614
subst 6338 6342 6343 6498 6615
subst 6332 110 17 6337 6616
subst 6320 6321 124 6327 6617
mp 6316 6317 6618
intro 6619
mp 6313 1074 6620
intro 6621
gen 6622
mp 113 1074 6623
intro 6624
dne 6625
mp 6307 1074 6626
intro 6627
gen 6628
mp 128 1074 6629
intro 6630
dne 6631
intro 6632
intro 6633
gen 6634
gen 6635
gen 6636
gen 6637
mp 155 6303 6638
intro 6639
+ 877 1
= 6641 130
imp 6642 86
all 6643
imp 6644 86
+ 572 124
+ 6646 1
= 6647 877
imp 6648 86
all 6649
imp 6650 86
+ 877 8
= 6652 130
spec 6649 8 1074
+ 6646 18
= 6655 4385
+ 6322 1
= 6655 6657
= 6655 1
+ 109 220
+ 5 6660
+ 1 6661
+ 6321 110
+ 6322 5836
= 1 6664
= 6664 1
+ 6347 4385
+ 6349 6350
= 6668 1
+ 1 6660
+ 5 6670
spec 6170 1 6171
spec 32 6660 6672
+ 220 4385
+ 5 6674
+ 572 6350
+ 17 6676
= 6677 25
= 6676 1
+ 1 877
+ 5 6646
= 6681 8
spec 6490 109 6491
refl 6680
law 6684
subst 6682 877 6660 6683 6685
+ 572 8
+ 5 728
= 6687 6688
+ 609 8
+ 5 1287
= 6690 6691
all 6692
spec 34 220 1074
spec 6693 1 6694
spec 6689 109 6695
subst 6679 6680 6670 6686 6696
refl 6675
law 6698
subst 6678 6674 6670 6697 6699
+ 6349 1
+ 17 728
= 6701 6702
+ 132 1
= 6704 6167
all 6705
spec 23 5 1074
spec 6706 220 6707
spec 6703 4385 6708
subst 6669 6675 6671 6700 6709
subst 6669 6671 6662 6673 6710
+ 6347 110
+ 6349 5836
= 6713 6701
refl 6712
law 6715
subst 6714 110 4385 5841 6716
+ 1 5836
= 6664 6718
refl 6663
law 6720
subst 6719 6321 6347 6492 6721
subst 6666 6712 6667 6717 6722
subst 6666 6667 6662 6711 6723
subst 6665 6663 6662 6724 6721
+ 6660 13
+ 124 572
+ 5 17
+ 6727 6728
= 6729 1
+ 1 6347
+ 109 6731
+ 5 6349
+ 124 6733
= 6734 1
+ 109 6347
+ 1 6736
+ 124 6349
+ 5 6738
= 6739 8
+ 124 25
+ 17 125
= 6741 6742
spec 5851 5 5852
spec 6743 220 6744
refl 6737
law 6746
subst 6740 6736 6661 6745 6747
+ 124 8
+ 5 125
= 6749 6750
spec 5851 1 5852
spec 6751 6347 6752
subst 6735 6737 6662 6748 6753
+ 220 13
+ 109 6755
+ 572 6728
+ 124 6757
= 6758 125
= 6757 1
+ 1 6321
+ 5 6322
= 6762 8
refl 6761
law 6764
subst 6763 6321 6347 6492 6765
spec 6689 5 6695
subst 6760 6761 6731 6766 6767
refl 6756
law 6769
subst 6759 6755 6731 6768 6770
+ 6727 1
+ 124 728
= 6772 6773
+ 6321 1
= 6775 5848
all 6776
spec 23 109 1074
spec 6777 220 6778
spec 6774 13 6779
subst 6730 6756 6732 6771 6780
subst 6730 6732 6662 6754 6781
+ 6660 8
+ 6727 18
= 6784 6772
refl 6783
law 6786
subst 6785 8 13 6130 6787
+ 1 18
= 6655 6789
refl 6652
law 6791
subst 6790 877 6660 6683 6792
subst 6659 6783 6726 6788 6793
subst 6659 6726 6662 6782 6794
subst 6659 6662 6663 6725 6795
subst 6658 110 17 6337 6796
subst 6656 6321 124 6327 6797
mp 6653 6654 6798
intro 6799
mp 6651 1074 6800
intro 6801
gen 6802
mp 113 1074 6803
intro 6804
dne 6805
mp 6645 1074 6806
intro 6807
gen 6808
mp 128 1074 6809
intro 6810
dne 6811
intro 6812
intro 6813
gen 6814
gen 6815
gen 6816
gen 6817
mp 142 6640 6818
intro 6819
= 125 17
imp 6821 86
all 6822
imp 6823 86
= 6749 17
spec 5217 8 1074
+ 220 18
= 6827 1
= 6827 13
= 1 124
+ 220 17
= 1 6831
refl 5836
law 6833
subst 6832 5836 109 1074 6834
refl 109
law 6836
subst 6830 109 5836 6835 6837
+ 1 6350
+ 5836 1
+ 6831 5
= 1 6841
= 6841 1
+ 6350 1
+ 17 220
+ 6845 5
= 6846 1
+ 5 2541
spec 32 124 6672
+ 17 6321
= 6850 25
= 5215 2546
spec 15 124 1074
spec 6852 1 6853
refl 6750
law 6855
subst 6851 125 2541 6854 6856
+ 6845 1
+ 17 5215
= 6858 6859
spec 6706 124 6707
spec 6860 1 6861
subst 6847 6750 6848 6857 6862
subst 6847 6848 6839 6849 6863
= 6841 13
spec 6852 5 6853
refl 6840
law 6867
subst 6865 5836 6350 6866 6868
subst 6843 6844 6839 6864 6869
subst 6842 6840 6839 6870 6868
+ 124 13
+ 220 6728
= 6873 1
+ 5 6831
= 6875 8
refl 6718
law 6877
subst 6876 5836 6350 6866 6878
all 6689
spec 34 124 1074
spec 6880 1 6881
spec 5850 5 6882
subst 6874 6718 6839 6879 6883
= 6827 5215
refl 6749
law 6886
subst 6885 8 13 6130 6887
subst 6828 6872 6839 6884 6888
subst 6828 6839 6840 6871 6889
subst 6829 5836 109 6838 6890
subst 6828 110 17 6337 6891
mp 6825 6826 6892
intro 6893
mp 5219 1074 6894
intro 6895
gen 6896
mp 113 1074 6897
intro 6898
dne 6899
mp 6824 1074 6900
intro 6901
gen 6902
mp 113 1074 6903
intro 6904
dne 6905
intro 6906
intro 6907
gen 6908
gen 6909
gen 6910
mp 123 6820 6911
intro 6912
= 5865 1
spec 103 0 1074
= 5943 1
subst 6916 5 1 1074 6116
mp 6914 6915 6917
intro 6918
intro 6919
gen 6920
gen 6921
mp 108 6913 6922
intro 6923
= 5858 181
spec 97 51 1074
= 1 6
subst 6927 181 204 5879 6072
subst 5863 204 181 6928 5860
mp 6925 6926 6929
intro 6930
gen 6931
mp 100 6924 6932
intro 6933
spec 92 1 1074
spec 3 1 1074
mp 3 6935 6936
intro 6937
gen 6938
mp 95 6934 6939
intro 6940
= 4838 1
spec 87 0 1074
mp 6942 6943 5869
intro 6944
gen 6945
mp 90 6941 6946
intro 6947
* 66 181
* 5 181
* 17 6950
= 6949 6951
imp 81 6952
all 6953
* 56 0
* 1 0
* 5 6956
= 6955 6957
ind 81
* 66 0
= 6960 1
* 5 0
* 17 0
= 6963 67
= 1 6962
mul0 1
law 6966
refl 6956
law 6968
subst 6965 6956 0 6967 6969
refl 6962
law 6971
subst 6964 0 6956 6970 6972
= 1 6963
mul0 5
law 6975
subst 6974 6962 0 6976 6972
subst 4862 6962 6957 6973 6977
mul0 56
law 6979
subst 6961 0 6957 6978 6980
mp 6958 6959 6981
* 287 6
= 6983 1
+ 79 66
+ 337 287
= 6986 1
+ 80 66
* 109 66
+ 6989 287
= 6990 1
+ 56 5
* 17 6992
+ 66 17
* 109 6994
= 6995 2207
* 17 6
= 1 6997
mulS 5 1
law 6999
refl 6950
law 7001
subst 6998 6950 6992 7000 7002
refl 6993
law 7004
subst 6996 6992 6950 7003 7005
= 1 6995
* 109 323
+ 6989 2207
= 7008 7009
* 124 8
+ 257 4813
= 7011 7012
all 7013
spec 71 17 1074
spec 7014 56 7015
spec 7010 5 7016
subst 7007 6993 6988 7017 7005
subst 6991 6993 6951 7006 7018
+ 1 287
= 6986 7020
refl 6985
law 7022
subst 7021 79 80 1074 7023
subst 6987 6988 6951 7019 7024
mulS 66 1
law 7026
subst 6984 6985 6951 7025 7027
intro 7028
gen 7029
mp 6954 6982 7030
gen 7031
gen 7032
mp 84 6948 7033
intro 7034
+ 109 17
* 7036 5
= 7037 1
* 1 18
* 5 7036
= 7040 1
+ 4827 61
+ 4783 1163
= 7043 1
+ 67 61
+ 145 1163
= 7046 301
spec 63 1 1074
spec 62 5 7048
refl 7045
law 7050
subst 7047 61 56 7049 7051
+ 1 1163
= 7043 7053
spec 62 17 7048
refl 7042
law 7056
subst 7054 4827 67 7055 7057
subst 7044 7045 74 7052 7058
* 5 110
+ 4783 56
= 7060 7061
spec 71 1 1074
spec 70 17 7063
spec 7062 5 7064
subst 7041 7042 74 7059 7065
* 7036 1
* 1 7036
= 7067 7068
spec 63 18 1074
spec 7069 1 7070
subst 7038 7039 74 7066 7071
gen 7072
gen 7073
gen 7074
mp 78 7035 7075
intro 7076
* 17 6096
* 17 181
+ 66 7079
= 7078 7080
imp 69 7081
all 7082
* 5 4838
+ 56 6962
= 7084 7085
ind 69
* 17 5865
= 7088 1
= 66 1
+ 56 0
+ 66 0
= 7092 323
refl 7091
law 7094
subst 7093 0 6962 6977 7095
= 1 7092
add0 56
law 7098
subst 7097 7091 56 7099 7095
subst 7090 7091 7085 7096 7100
= 7088 67
refl 7084
law 7103
subst 7102 4838 1 5869 7104
subst 7089 56 7085 7101 7105
mp 7086 7087 7106
* 109 6110
= 7108 1
* 17 9
s 18
* 109 7111
= 7112 1
+ 65 17
* 109 18
+ 7115 109
= 7116 1
+ 68 17
+ 287 145
+ 7119 109
= 7120 1
+ 67 17
+ 66 7122
+ 145 109
+ 287 7124
= 7125 288
* 109 6
= 1 7127
mulS 17 1
law 7129
refl 7079
law 7131
subst 7128 7079 7122 7130 7132
refl 7123
law 7134
subst 7126 7122 7079 7133 7135
+ 7119 1
+ 287 301
= 7137 7138
+ 4961 1
+ 247 8
= 7140 7141
all 7142
spec 23 66 1074
spec 7143 67 7144
spec 7139 17 7145
subst 7121 7123 7080 7136 7146
= 7116 4385
refl 7114
law 7149
subst 7148 65 68 1074 7150
subst 7117 7118 7080 7147 7151
mulS 17 8
law 7153
subst 7113 7114 7080 7152 7154
= 7108 2207
addS 5 1
law 7157
refl 7078
law 7159
subst 7156 6096 9 7158 7160
subst 7109 7110 7080 7155 7161
intro 7162
gen 7163
mp 7083 7107 7164
gen 7165
gen 7166
mp 72 7077 7167
intro 7168
= 6950 3716
imp 62 7170
all 7171
= 6956 48
ind 62
= 6962 1
* 0 5
= 1 7176
spec 49 1 1074
refl 48
law 7179
subst 7177 48 0 7178 7180
subst 7175 0 48 7181 6967
mp 7173 7174 7182
= 6997 1
= 6994 1
+ 61 5
* 6 17
= 1 7187
spec 59 1 1074
spec 58 5 7189
refl 3716
law 7191
subst 7188 3716 7186 7190 7192
= 6994 42
refl 6992
law 7195
subst 7194 56 61 1074 7196
subst 7185 7186 3716 7193 7197
subst 7184 6992 3716 7198 7000
intro 7199
gen 7200
mp 7172 7183 7201
gen 7202
mp 64 7169 7203
intro 7204
* 6 181
+ 6950 181
= 7206 7207
imp 58 7208
all 7209
+ 6956 0
= 3874 7211
ind 58
= 3878 1
+ 6962 0
= 1 7215
add0 6956
law 7217
refl 7211
law 7219
subst 7216 7211 6956 7218 7220
subst 4862 6956 7211 7221 6970
subst 7214 0 7211 7222 3882
mp 7212 7213 7223
* 156 6
= 7225 1
+ 494 156
= 7227 1
+ 57 6
+ 66 5
+ 7230 156
= 7231 1
+ 57 5
s 7233
+ 7230 17
s 7235
= 7236 1
+ 6992 1
s 7238
+ 6994 5
s 7240
= 7241 1
+ 6992 181
+ 6994 6
= 7244 6098
refl 7243
law 7246
subst 7245 6992 6950 7003 7247
= 1 7244
addS 6992 1
law 7250
subst 7249 7243 7239 7251 7247
subst 7242 7243 7207 7248 7252
= 7236 181
+ 7230 1
+ 323 5
= 7255 7256
+ 287 5
+ 7258 1
+ 288 5
= 7259 7260
all 7261
spec 29 56 1074
spec 7262 1 7263
spec 7257 5 7264
refl 7234
law 7266
subst 7254 7233 7238 7265 7267
subst 7237 7239 7207 7253 7268
addS 57 5
law 7270
subst 7232 7234 7207 7269 7271
= 7227 6102
subst 7273 55 57 1074 4020
subst 7228 7229 7207 7272 7274
mulS 6 1
law 7276
subst 7226 4018 7207 7275 7277
intro 7278
gen 7279
mp 7210 7224 7280
gen 7281
mp 60 7205 7282
intro 7283
* 51 181
= 7285 181
imp 53 7286
all 7287
* 51 0
= 7289 0
ind 53
mul0 51
law 7292
mp 7290 7291 7293
* 51 6
= 7295 1
+ 52 51
+ 475 51
= 7298 1
+ 52 0
s 7300
+ 475 0
s 7302
= 7303 1
s 52
= 476 181
refl 7305
law 7307
subst 7306 52 1 1074 7308
= 7303 181
add0 52
law 7311
refl 7301
law 7313
subst 7310 7300 52 7312 7314
subst 7304 7305 181 7309 7315
addS 52 0
law 7317
subst 7299 7301 181 7316 7318
mulS 51 1
law 7320
subst 7296 7297 181 7319 7321
intro 7322
gen 7323
mp 7288 7294 7324
mp 54 7284 7325
intro 7326
* 0 181
= 7328 0
imp 49 7329
all 7330
* 0 0
= 7332 0
ind 49
mul0 0
law 7335
mp 7333 7334 7336
* 0 6
= 7338 1
+ 48 0
+ 7176 0
= 7341 1
add0 48
law 7343
subst 7342 48 0 1074 7344
mulS 0 1
law 7346
subst 7339 7340 0 7345 7347
intro 7348
gen 7349
mp 7331 7337 7350
mp 50 7327 7351
intro 7352
= 110 25
imp 7354 2970
= 125 8
= 124 5
imp 7356 7357
all 7358
spec 40 17 1074
spec 7359 5 7360
spec 7355 1 7361
= 132 1
= 6209 1
spec 14 5 5859
subst 7364 13 8 7365 1074
subst 7363 42 8 7366 6252
mp 36 7362 7367
intro 7368
gen 7369
gen 7370
gen 7371
mp 47 7353 7372
intro 7373
+ 17 181
= 7375 6096
imp 7376 37
imp 38 7377
all 7378
= 5865 4838
imp 7380 101
ind 38
subst 6916 4838 1 5869 1074
subst 264 5865 1 7383 6119
intro 7384
mp 7381 7382 7385
= 6204 9
inj 25 8
law 7388
+ 109 6
= 7390 1
subst 7391 6096 9 7158 1074
= 1 7390
addS 17 1
law 7394
refl 7375
law 7396
subst 7393 7375 6204 7395 7397
subst 6207 7375 9 7392 7398
mp 7387 7389 7399
mp 36 1074 7400
intro 7401
intro 7402
gen 7403
mp 7379 7386 7404
gen 7405
gen 7406
mp 41 7374 7407
intro 7408
+ 109 18
= 7410 1
+ 7036 5
= 7412 1
+ 6728 1
+ 17 109
+ 7415 1
+ 17 110
= 7416 7417
spec 6706 17 6707
spec 7418 1 7419
= 7412 13
spec 6220 5 6221
refl 19
law 7423
subst 7421 18 6728 7422 7424
subst 7413 7414 31 7420 7425
= 1 7412
+ 7036 1
+ 109 25
= 7428 7429
= 6840 6749
all 7431
spec 23 17 1074
spec 7432 5 7433
spec 7430 1 7434
subst 7427 19 20 7435 7424
subst 7411 19 31 7426 7436
gen 7437
gen 7438
gen 7439
mp 35 7409 7440
intro 7441
+ 17 13
+ 132 17
= 1 7444
spec 7432 1 7433
spec 6705 5 7446
refl 26
law 7448
subst 7445 26 7443 7447 7449
= 7410 110
refl 20
law 7452
subst 7451 8 13 6130 7453
subst 7411 7443 26 7450 7454
subst 7413 20 26 7455 7435
gen 7456
gen 7457
gen 7458
mp 30 7442 7459
intro 7460
+ 18 181
+ 17 6096
= 7462 7463
imp 21 7464
all 7465
+ 8 0
+ 5 4838
= 7467 7468
ind 21
+ 18 0
= 7471 1
= 18 25
= 1 5865
refl 4838
law 7475
subst 7474 4838 1 5869 7476
refl 8
law 7478
subst 7473 1 4838 7477 7479
add0 8
law 7481
subst 7472 8 7468 7480 7482
mp 7469 7470 7483
+ 7036 6
= 7485 1
s 19
s 7412
= 7488 1
s 20
s 7410
= 7491 1
+ 17 9
+ 109 7111
= 7494 110
= 1 6110
subst 7496 6096 9 7158 6177
refl 7493
law 7498
subst 7495 9 6096 7497 7499
= 1 7494
addS 17 8
law 7502
subst 7501 7493 7490 7503 7499
subst 7492 7493 7463 7500 7504
= 7488 181
refl 7487
law 7507
subst 7506 19 20 1074 7508
subst 7489 7490 7463 7505 7509
addS 18 1
law 7511
subst 7486 7487 7463 7510 7512
intro 7513
gen 7514
mp 7466 7484 7515
gen 7516
gen 7517
mp 24 7461 7518
intro 7519
+ 181 5
= 6096 7521
imp 14 7522
all 7523
= 4838 2
ind 14
+ 0 5
= 1 7527
refl 2
law 7529
subst 7528 2 1 6936 7530
subst 6914 1 2 7531 5869
mp 7525 7526 7532
= 7111 1
s 13
+ 6 17
= 1 7536
spec 11 1 1074
spec 10 5 7538
refl 7521
law 7540
subst 7537 7521 7535 7539 7541
= 7111 181
refl 9
law 7544
subst 7543 8 13 1074 7545
subst 7534 7535 7521 7542 7546
subst 6111 9 7521 7547 7158
intro 7548
gen 7549
mp 7524 7533 7550
gen 7551
mp 16 7520 7552
intro 7553
+ 6 181
s 6096
= 7555 7556
imp 10 7557
all 7558
+ 181 0
= 7560 5864
ind 10
+ 6 0
= 7563 1
subst 6049 1 4838 7477 6072
add0 181
law 7566
subst 7564 181 5864 7565 7567
mp 7561 7562 7568
+ 156 6
= 7570 1
s 7
s 6112
= 7573 1
s 9
s 7111
= 7576 181
refl 7575
law 7578
subst 7577 9 6096 7497 7579
= 7573 181
refl 7572
law 7582
subst 7581 7 9 1074 7583
subst 7574 7575 7556 7580 7584
addS 6 1
law 7586
subst 7571 7572 7556 7585 7587
intro 7588
gen 7589
mp 7559 7569 7590
gen 7591
mp 12 7554 7592
intro 7593
+ 0 181
= 7595 181
imp 3 7596
all 7597
+ 0 0
= 7599 0
ind 3
add0 0
law 7602
mp 7600 7601 7603
+ 0 6
= 7605 1
s 2
s 7527
= 7608 181
refl 7607
law 7610
subst 7609 2 1 1074 7611
addS 0 1
law 7613
subst 7606 7607 181 7612 7614
intro 7615
gen 7616
mp 7598 7604 7617
mp 4 7594 7618"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 5
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 5 result3 bodyOk))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((((∀ n7 : Nat, ((((Nat.succ (n0 + n1)) + n7) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n7 : Nat, (((n1 + n7) = (n0 + n1)) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n1 + n7) = (n0 + n1)) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (n0 + n1)) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ (n0 + n1)) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ (n0 + n1)) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n2) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (n0 + n1)) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ (n0 + n1)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (n0 + n1)) * n8))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((n4 * n5) = 0) → (n6 = 0)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (n4 * n5)) → False)) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (n4 * n5)) → False)) → False) → (((((n4 * n5) * n6) + n7) = n3) → False)) → False) → False)) → False)) → False)) → False) → (n2 = n6))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((∃ n7 : Nat, (((Nat.succ (n0 + n1)) + n7) = n1)) → (n2 = 0)) ∧ ((∃ n7 : Nat, ((n1 + n7) = (n0 + n1))) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n1 + n7) = (n0 + n1)) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = (n0 + n1))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ (n0 + n1)) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ (n0 + n1)) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n2) = n8))))))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = (n0 + n1))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ (n0 + n1)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (n0 + n1)) * n8))) + n3)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)))))))) → (((((n4 * n5) = 0) → (n6 = 0)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = (n4 * n5))) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (n4 * n5))) ∧ ((((n4 * n5) * n6) + n7) = n3))))) → (n2 = n6))))))))))))) :=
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
