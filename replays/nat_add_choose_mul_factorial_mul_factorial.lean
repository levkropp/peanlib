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
  peanis_table% "v n6
v n5
+ 0 1
s 2
v n0
+ 3 4
= 5 1
bot
imp 6 7
all 8
imp 9 7
v n3
z
= 11 12
imp 10 13
+ 1 4
= 15 2
imp 16 7
all 17
imp 18 7
v n8
+ 20 11
v n9
+ 22 20
= 21 23
s 12
s 25
+ 26 4
v n1
* 25 28
s 29
= 27 30
imp 31 7
all 32
imp 33 7
v n2
* 4 30
+ 36 25
= 35 37
imp 38 7
all 39
imp 40 7
imp 41 7
imp 34 42
imp 43 7
s 35
+ 45 4
v n14
v n13
+ 47 48
= 46 49
imp 50 7
all 51
imp 52 7
s 28
+ 54 4
* 45 11
s 56
= 55 57
imp 58 7
all 59
imp 60 7
v n4
* 4 57
+ 63 28
= 62 64
imp 65 7
all 66
imp 67 7
imp 68 7
imp 61 69
imp 70 7
* 45 28
s 72
+ 73 4
s 45
* 75 11
s 76
= 74 77
imp 78 7
all 79
imp 80 7
* 4 77
+ 82 72
= 62 83
imp 84 7
all 85
imp 86 7
imp 87 7
imp 81 88
imp 89 7
imp 71 90
imp 53 91
all 92
all 93
s 1
+ 95 4
v n12
v n11
+ 97 98
s 99
* 100 28
s 101
= 96 102
imp 103 7
all 104
imp 105 7
* 4 102
+ 107 1
= 35 108
imp 109 7
all 110
imp 111 7
imp 112 7
imp 106 113
imp 114 7
imp 115 7
imp 94 116
imp 117 7
imp 118 7
imp 44 119
imp 120 7
imp 121 7
all 122
imp 123 7
imp 124 7
all 125
imp 126 7
= 46 48
imp 128 7
all 129
imp 130 7
imp 131 91
all 132
all 133
s 62
+ 135 4
s 98
* 137 28
s 138
= 136 139
imp 140 7
all 141
imp 142 7
* 4 139
+ 144 62
= 35 145
imp 146 7
all 147
imp 148 7
imp 149 7
imp 143 150
imp 151 7
imp 152 7
imp 134 153
imp 154 7
imp 155 7
imp 44 156
imp 157 7
imp 158 7
all 159
imp 160 7
imp 161 7
all 162
imp 163 7
= 46 20
imp 165 7
all 166
imp 167 7
imp 168 91
all 169
all 170
s 11
+ 172 4
s 0
* 174 28
s 175
= 173 176
imp 177 7
all 178
imp 179 7
* 4 176
+ 181 11
= 35 182
imp 183 7
all 184
imp 185 7
imp 186 7
imp 180 187
imp 188 7
imp 189 7
imp 171 190
imp 191 7
imp 192 7
imp 44 193
imp 194 7
imp 195 7
all 196
imp 197 7
imp 198 7
all 199
imp 200 7
* 28 4
v n7
* 202 203
= 204 35
imp 205 7
imp 201 206
imp 207 7
imp 208 7
imp 164 209
imp 210 7
imp 211 7
imp 127 212
imp 213 7
imp 214 7
imp 24 215
imp 216 7
imp 217 7
all 218
imp 219 7
imp 220 7
all 221
imp 222 7
imp 223 7
all 224
imp 225 7
imp 226 7
all 227
imp 228 7
imp 19 229
imp 230 7
imp 14 231
imp 232 7
v n10
= 46 234
imp 235 7
all 236
imp 237 7
imp 238 91
all 239
all 240
s 20
* 242 28
s 243
= 96 244
imp 245 7
all 246
imp 247 7
* 4 244
+ 249 1
= 35 250
imp 251 7
all 252
imp 253 7
imp 254 7
imp 248 255
imp 256 7
imp 257 7
imp 241 258
imp 259 7
imp 260 7
imp 44 261
imp 262 7
imp 263 7
all 264
imp 265 7
imp 266 7
all 267
imp 268 7
= 46 22
imp 270 7
all 271
imp 272 7
imp 273 91
all 274
all 275
s 203
* 277 28
s 278
= 136 279
imp 280 7
all 281
imp 282 7
* 4 279
+ 284 62
= 35 285
imp 286 7
all 287
imp 288 7
imp 289 7
imp 283 290
imp 291 7
imp 292 7
imp 276 293
imp 294 7
imp 295 7
imp 44 296
imp 297 7
imp 298 7
all 299
imp 300 7
imp 301 7
all 302
imp 303 7
+ 234 22
= 46 305
imp 306 7
all 307
imp 308 7
imp 309 91
all 310
all 311
+ 20 203
s 313
* 314 28
s 315
= 173 316
imp 317 7
all 318
imp 319 7
* 4 316
+ 321 11
= 35 322
imp 323 7
all 324
imp 325 7
imp 326 7
imp 320 327
imp 328 7
imp 329 7
imp 312 330
imp 331 7
imp 332 7
imp 44 333
imp 334 7
imp 335 7
all 336
imp 337 7
imp 338 7
all 339
imp 340 7
* 11 35
* 342 28
= 343 4
imp 341 344
imp 304 345
imp 269 346
imp 233 347
all 348
all 349
all 350
all 351
all 352
all 353"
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
* 62 1
* 17 52
= 75 76
all 77
all 78
all 79
= 8 5
bot
imp 81 82
all 83
imp 84 82
all 85
= 2 5
imp 87 82
all 88
imp 89 82
all 90
= 8 6
imp 92 82
all 93
imp 94 82
all 95
= 5 1
= 25 5
imp 98 82
all 99
imp 100 82
imp 97 101
all 102
all 103
v n3
+ 105 1
= 106 17
imp 107 82
all 108
imp 109 82
= 106 5
imp 111 82
all 112
imp 113 82
imp 101 114
imp 110 115
all 116
all 117
all 118
v n4
+ 120 1
= 121 105
imp 122 82
all 123
imp 124 82
+ 120 17
+ 126 1
+ 105 5
= 127 128
imp 129 82
all 130
imp 131 82
imp 101 132
imp 125 133
all 134
all 135
all 136
all 137
* 120 17
+ 139 1
* 105 5
= 140 141
imp 142 82
all 143
imp 144 82
imp 101 145
imp 125 146
all 147
all 148
all 149
all 150
s 17
+ 152 1
= 153 6
imp 154 82
all 155
imp 156 82
imp 101 157
all 158
all 159
= 7 5
imp 161 82
all 162
imp 163 82
imp 164 82
all 165
= 1 0
imp 167 82
s 1
= 5 169
imp 170 82
all 171
imp 172 82
imp 168 173
all 174
imp 101 82
= 8 17
imp 177 82
all 178
imp 179 82
imp 176 180
all 181
all 182
imp 97 82
= 153 5
imp 185 82
all 186
imp 187 82
imp 184 188
imp 101 189
all 190
all 191
imp 180 97
imp 101 193
all 194
all 195
= 7 17
imp 197 82
all 198
imp 199 82
imp 176 200
all 201
all 202
s 120
+ 204 1
v n5
s 206
= 205 207
imp 208 82
all 209
imp 210 82
* 204 5
+ 212 105
= 213 206
* 204 1
+ 215 17
= 216 206
imp 217 180
imp 214 218
imp 211 219
all 220
all 221
all 222
all 223
all 224
all 225
s 105
= 153 227
imp 228 82
all 229
imp 230 82
* 227 1
+ 232 17
= 233 120
imp 234 82
all 235
imp 236 82
imp 237 82
imp 231 238
imp 239 82
= 7 227
imp 241 82
all 242
imp 243 82
+ 232 5
= 245 120
imp 246 82
all 247
imp 248 82
imp 249 82
imp 244 250
imp 251 82
imp 252 97
imp 240 253
all 254
all 255
all 256
all 257
* 152 105
s 259
= 7 260
imp 261 82
all 262
imp 263 82
* 1 260
+ 265 5
= 120 266
imp 267 82
all 268
imp 269 82
imp 270 82
imp 264 271
imp 272 82
* 260 1
+ 274 5
= 275 120
imp 276 82
all 277
imp 278 82
imp 279 82
imp 264 280
imp 281 82
imp 273 282
all 283
all 284
all 285
all 286
* 227 120
s 288
= 153 289
imp 290 82
all 291
imp 292 82
* 1 289
+ 294 17
= 206 295
imp 296 82
all 297
imp 298 82
imp 299 82
imp 293 300
imp 301 82
= 7 289
imp 303 82
all 304
imp 305 82
+ 294 5
= 206 307
imp 308 82
all 309
imp 310 82
imp 311 82
imp 306 312
imp 313 82
imp 314 97
imp 302 315
all 316
all 317
all 318
all 319
all 320
s 0
s 322
+ 323 1
* 322 5
s 325
= 324 326
imp 327 82
all 328
imp 329 82
* 1 326
+ 331 322
= 17 332
imp 333 82
all 334
imp 335 82
imp 336 82
imp 330 337
imp 338 82
= 153 0
imp 340 82
all 341
imp 342 82
* 152 5
s 344
+ 345 1
s 152
* 347 105
s 348
= 346 349
imp 350 82
all 351
imp 352 82
* 1 349
+ 354 344
= 120 355
imp 356 82
all 357
imp 358 82
imp 359 82
imp 353 360
imp 361 82
imp 273 362
imp 343 363
all 364
all 365
+ 227 1
= 367 326
imp 368 82
all 369
imp 370 82
+ 331 105
= 17 372
imp 373 82
all 374
imp 375 82
imp 376 82
imp 371 377
imp 378 82
imp 379 82
imp 366 380
imp 381 82
imp 382 82
imp 339 383
imp 384 82
imp 385 82
all 386
imp 387 82
imp 388 82
all 389
imp 390 82
= 1 322
imp 391 392
all 393
+ 322 1
= 395 6
imp 396 82
all 397
imp 398 82
all 399
= 245 17
imp 401 82
all 402
imp 403 82
imp 404 82
imp 244 405
imp 406 82
imp 407 82
all 408
imp 409 82
all 410
all 411
imp 282 273
all 413
all 414
all 415
all 416
imp 273 82
all 418
imp 419 82
all 420
all 421
all 422
v n6
s 424
= 153 425
imp 426 82
all 427
imp 428 82
imp 429 363
all 430
all 431
s 204
* 433 5
s 434
= 367 435
imp 436 82
all 437
imp 438 82
* 1 435
+ 440 105
= 17 441
imp 442 82
all 443
imp 444 82
imp 445 82
imp 439 446
imp 447 82
imp 448 82
imp 432 449
imp 450 82
imp 451 82
imp 339 452
imp 453 82
imp 454 82
all 455
imp 456 82
imp 457 82
all 458
imp 459 82
v n7
= 153 461
imp 462 82
all 463
imp 464 82
imp 465 363
all 466
all 467
* 207 5
s 469
= 367 470
imp 471 82
all 472
imp 473 82
* 1 470
+ 475 105
= 17 476
imp 477 82
all 478
imp 479 82
imp 480 82
imp 474 481
imp 482 82
imp 483 82
imp 468 484
imp 485 82
imp 486 82
imp 339 487
imp 488 82
imp 489 82
all 490
imp 491 82
imp 492 82
all 493
imp 494 82
* 152 1
= 5 496
imp 497 82
imp 495 498
imp 499 82
imp 500 82
all 501
imp 502 82
imp 460 503
all 504
all 505
= 205 470
imp 507 82
all 508
imp 509 82
+ 475 120
= 17 511
imp 512 82
all 513
imp 514 82
imp 515 82
imp 510 516
imp 517 82
imp 518 82
imp 468 519
imp 520 82
imp 521 82
imp 339 522
imp 523 82
imp 524 82
all 525
imp 526 82
imp 527 82
all 528
imp 529 82
imp 495 97
imp 530 531
all 532
all 533
all 534
s 461
+ 536 1
= 537 424
imp 538 82
all 539
imp 540 82
= 120 0
imp 541 542
+ 424 1
= 544 461
imp 545 82
all 546
imp 547 82
v n9
+ 549 105
v n10
= 550 551
v n15
= 153 553
imp 554 82
all 555
imp 556 82
imp 557 363
all 558
all 559
+ 207 1
v n13
s 562
* 563 5
s 564
= 561 565
imp 566 82
all 567
imp 568 82
* 1 565
+ 570 206
= 17 571
imp 572 82
all 573
imp 574 82
imp 575 82
imp 569 576
imp 577 82
imp 578 82
imp 560 579
imp 580 82
imp 581 82
imp 339 582
imp 583 82
imp 584 82
all 585
imp 586 82
imp 587 82
all 588
imp 589 82
v n14
= 153 591
imp 592 82
all 593
imp 594 82
imp 595 363
all 596
all 597
v n12
s 599
* 600 5
s 601
= 205 602
imp 603 82
all 604
imp 605 82
* 1 602
+ 607 120
= 17 608
imp 609 82
all 610
imp 611 82
imp 612 82
imp 606 613
imp 614 82
imp 615 82
imp 598 616
imp 617 82
imp 618 82
imp 339 619
imp 620 82
imp 621 82
all 622
imp 623 82
imp 624 82
all 625
imp 626 82
v n8
= 153 628
imp 629 82
all 630
imp 631 82
imp 632 363
all 633
all 634
* 425 5
s 636
= 367 637
imp 638 82
all 639
imp 640 82
* 1 637
+ 642 105
= 17 643
imp 644 82
all 645
imp 646 82
imp 647 82
imp 641 648
imp 649 82
imp 650 82
imp 635 651
imp 652 82
imp 653 82
imp 339 654
imp 655 82
imp 656 82
all 657
imp 658 82
imp 659 82
all 660
imp 661 82
* 52 628
= 663 17
imp 664 82
imp 662 665
imp 666 82
imp 667 82
imp 627 668
imp 669 82
imp 670 82
imp 590 671
imp 672 82
imp 673 82
imp 552 674
imp 675 82
imp 676 82
all 677
imp 678 82
imp 679 82
all 680
imp 681 82
imp 682 82
all 683
imp 684 82
imp 685 82
all 686
imp 687 82
imp 548 688
imp 689 82
imp 543 690
imp 691 82
+ 206 105
= 693 424
v n11
= 153 695
imp 696 82
all 697
imp 698 82
imp 699 363
all 700
all 701
s 549
* 703 5
s 704
= 561 705
imp 706 82
all 707
imp 708 82
* 1 705
+ 710 206
= 17 711
imp 712 82
all 713
imp 714 82
imp 715 82
imp 709 716
imp 717 82
imp 718 82
imp 702 719
imp 720 82
imp 721 82
imp 339 722
imp 723 82
imp 724 82
all 725
imp 726 82
imp 727 82
all 728
imp 729 82
= 153 551
imp 731 82
all 732
imp 733 82
imp 734 363
all 735
all 736
s 628
* 738 5
s 739
= 205 740
imp 741 82
all 742
imp 743 82
* 1 740
+ 745 120
= 17 746
imp 747 82
all 748
imp 749 82
imp 750 82
imp 744 751
imp 752 82
imp 753 82
imp 737 754
imp 755 82
imp 756 82
imp 339 757
imp 758 82
imp 759 82
all 760
imp 761 82
imp 762 82
all 763
imp 764 82
* 52 120
= 766 17
imp 662 767
imp 765 768
imp 730 769
imp 694 770
imp 692 771
all 772
all 773
all 774
all 775
all 776
all 777
all 778
* 120 105
* 780 17
= 781 1
* 62 105
* 105 17
* 784 120
= 785 1
* 5 17
* 787 105
= 561 740
imp 789 82
all 790
imp 791 82
+ 745 206
= 17 793
imp 794 82
all 795
imp 796 82
imp 797 82
imp 792 798
imp 799 82
imp 800 82
imp 737 801
imp 802 82
imp 803 82
imp 339 804
imp 805 82
imp 806 82
all 807
imp 808 82
imp 809 82
all 810
imp 811 82
= 153 549
imp 813 82
all 814
imp 815 82
imp 816 363
all 817
all 818
* 536 5
s 820
= 205 821
imp 822 82
all 823
imp 824 82
* 1 821
+ 826 120
= 17 827
imp 828 82
all 829
imp 830 82
imp 831 82
imp 825 832
imp 833 82
imp 834 82
imp 819 835
imp 836 82
imp 837 82
imp 339 838
imp 839 82
imp 840 82
all 841
imp 842 82
imp 843 82
all 844
imp 845 82
+ 551 549
= 153 847
imp 848 82
all 849
imp 850 82
imp 851 363
all 852
all 853
+ 628 461
s 855
* 856 5
s 857
= 367 858
imp 859 82
all 860
imp 861 82
* 1 858
+ 863 105
= 17 864
imp 865 82
all 866
imp 867 82
imp 868 82
imp 862 869
imp 870 82
imp 871 82
imp 854 872
imp 873 82
imp 874 82
imp 339 875
imp 876 82
imp 877 82
all 878
imp 879 82
imp 880 82
all 881
imp 882 82
+ 120 206
+ 206 120
= 884 885
+ 424 206
s 887
+ 888 1
= 889 206
imp 890 82
all 891
imp 892 82
= 105 0
imp 893 894
+ 206 1
= 896 887
imp 897 82
all 898
imp 899 82
+ 628 105
+ 549 628
= 901 902
+ 591 562
= 153 904
imp 905 82
all 906
imp 907 82
imp 908 363
all 909
all 910
+ 599 695
s 912
* 913 5
s 914
= 561 915
imp 916 82
all 917
imp 918 82
* 1 915
+ 920 206
= 17 921
imp 922 82
all 923
imp 924 82
imp 925 82
imp 919 926
imp 927 82
imp 928 82
imp 911 929
imp 930 82
imp 931 82
imp 339 932
imp 933 82
imp 934 82
all 935
imp 936 82
imp 937 82
all 938
imp 939 82
= 153 562
imp 941 82
all 942
imp 943 82
imp 944 363
all 945
all 946
s 695
* 948 5
s 949
= 205 950
imp 951 82
all 952
imp 953 82
* 1 950
+ 955 120
= 17 956
imp 957 82
all 958
imp 959 82
imp 960 82
imp 954 961
imp 962 82
imp 963 82
imp 947 964
imp 965 82
imp 966 82
imp 339 967
imp 968 82
imp 969 82
all 970
imp 971 82
imp 972 82
all 973
imp 974 82
* 52 461
= 976 17
imp 977 82
imp 662 978
imp 979 82
imp 980 82
imp 975 981
imp 982 82
imp 983 82
imp 940 984
imp 985 82
imp 986 82
imp 903 987
imp 988 82
imp 989 82
all 990
imp 991 82
imp 992 82
all 993
imp 994 82
imp 995 82
all 996
imp 997 82
imp 998 82
all 999
imp 1000 82
imp 900 1001
imp 1002 82
imp 895 1003
imp 1004 82
+ 461 424
s 1006
+ 1007 1
= 1008 424
imp 1009 82
all 1010
imp 1011 82
imp 1012 542
= 544 1006
imp 1014 82
all 1015
imp 1016 82
= 550 847
+ 553 591
= 153 1019
imp 1020 82
all 1021
imp 1022 82
imp 1023 363
all 1024
all 1025
+ 562 599
s 1027
* 1028 5
s 1029
= 561 1030
imp 1031 82
all 1032
imp 1033 82
* 1 1030
+ 1035 206
= 17 1036
imp 1037 82
all 1038
imp 1039 82
imp 1040 82
imp 1034 1041
imp 1042 82
imp 1043 82
imp 1026 1044
imp 1045 82
imp 1046 82
imp 339 1047
imp 1048 82
imp 1049 82
all 1050
imp 1051 82
imp 1052 82
all 1053
imp 1054 82
imp 1055 671
imp 1056 82
imp 1057 82
imp 1018 1058
imp 1059 82
imp 1060 82
all 1061
imp 1062 82
imp 1063 82
all 1064
imp 1065 82
imp 1066 82
all 1067
imp 1068 82
imp 1069 82
all 1070
imp 1071 82
imp 1017 1072
imp 1073 82
imp 1013 1074
imp 1075 82
+ 206 424
= 1077 887
+ 695 551
= 153 1079
imp 1080 82
all 1081
imp 1082 82
imp 1083 363
all 1084
all 1085
s 902
* 1087 5
s 1088
= 205 1089
imp 1090 82
all 1091
imp 1092 82
* 1 1089
+ 1094 120
= 17 1095
imp 1096 82
all 1097
imp 1098 82
imp 1099 82
imp 1093 1100
imp 1101 82
imp 1102 82
imp 1086 1103
imp 1104 82
imp 1105 82
imp 339 1106
imp 1107 82
imp 1108 82
all 1109
imp 1110 82
imp 1111 82
all 1112
imp 1113 82
= 367 705
imp 1115 82
all 1116
imp 1117 82
+ 710 105
= 17 1119
imp 1120 82
all 1121
imp 1122 82
imp 1123 82
imp 1118 1124
imp 1125 82
imp 1126 82
imp 702 1127
imp 1128 82
imp 1129 82
imp 339 1130
imp 1131 82
imp 1132 82
all 1133
imp 1134 82
imp 1135 82
all 1136
imp 1137 82
* 63 120
= 1139 5
imp 1138 1140
imp 812 1141
imp 1114 1142
imp 1078 1143
imp 1076 1144
+ 856 1
= 1146 461
imp 1147 82
all 1148
imp 1149 82
= 206 0
imp 1150 1151
+ 461 1
= 1153 855
imp 1154 82
all 1155
imp 1156 82
+ 551 105
= 1158 1079
v n16
+ 1160 553
= 153 1161
imp 1162 82
all 1163
imp 1164 82
imp 1165 363
all 1166
all 1167
s 904
* 1169 5
s 1170
= 561 1171
imp 1172 82
all 1173
imp 1174 82
* 1 1171
+ 1176 206
= 17 1177
imp 1178 82
all 1179
imp 1180 82
imp 1181 82
imp 1175 1182
imp 1183 82
imp 1184 82
imp 1168 1185
imp 1186 82
imp 1187 82
imp 339 1188
imp 1189 82
imp 1190 82
all 1191
imp 1192 82
imp 1193 82
all 1194
imp 1195 82
= 205 565
imp 1197 82
all 1198
imp 1199 82
+ 570 120
= 17 1201
imp 1202 82
all 1203
imp 1204 82
imp 1205 82
imp 1200 1206
imp 1207 82
imp 1208 82
imp 560 1209
imp 1210 82
imp 1211 82
imp 339 1212
imp 1213 82
imp 1214 82
all 1215
imp 1216 82
imp 1217 82
all 1218
imp 1219 82
* 52 549
= 1221 17
imp 1222 82
imp 662 1223
imp 1224 82
imp 1225 82
imp 1220 1226
imp 1227 82
imp 1228 82
imp 1196 1229
imp 1230 82
imp 1231 82
imp 1159 1232
imp 1233 82
imp 1234 82
all 1235
imp 1236 82
imp 1237 82
all 1238
imp 1239 82
imp 1240 82
all 1241
imp 1242 82
imp 1243 82
all 1244
imp 1245 82
imp 1157 1246
imp 1247 82
imp 1152 1248
imp 1249 82
+ 424 461
= 1251 1006
= 153 912
imp 1253 82
all 1254
imp 1255 82
imp 1256 363
all 1257
all 1258
s 847
* 1260 5
s 1261
= 561 1262
imp 1263 82
all 1264
imp 1265 82
* 1 1262
+ 1267 206
= 17 1268
imp 1269 82
all 1270
imp 1271 82
imp 1272 82
imp 1266 1273
imp 1274 82
imp 1275 82
imp 1259 1276
imp 1277 82
imp 1278 82
imp 339 1279
imp 1280 82
imp 1281 82
all 1282
imp 1283 82
imp 1284 82
all 1285
imp 1286 82
= 205 705
imp 1288 82
all 1289
imp 1290 82
+ 710 120
= 17 1292
imp 1293 82
all 1294
imp 1295 82
imp 1296 82
imp 1291 1297
imp 1298 82
imp 1299 82
imp 702 1300
imp 1301 82
imp 1302 82
imp 339 1303
imp 1304 82
imp 1305 82
all 1306
imp 1307 82
imp 1308 82
all 1309
imp 1310 82
= 153 599
imp 1312 82
all 1313
imp 1314 82
imp 1315 363
all 1316
all 1317
s 551
* 1319 5
s 1320
= 367 1321
imp 1322 82
all 1323
imp 1324 82
* 1 1321
+ 1326 105
= 17 1327
imp 1328 82
all 1329
imp 1330 82
imp 1331 82
imp 1325 1332
imp 1333 82
imp 1334 82
imp 1318 1335
imp 1336 82
imp 1337 82
imp 339 1338
imp 1339 82
imp 1340 82
all 1341
imp 1342 82
imp 1343 82
all 1344
imp 1345 82
* 52 206
= 1347 17
imp 1346 1348
imp 1311 1349
imp 1287 1350
imp 1252 1351
imp 1250 1352
all 1353
+ 1087 1
= 1355 628
imp 1356 82
all 1357
imp 1358 82
= 424 0
imp 1359 1360
+ 628 1
= 1362 902
imp 1363 82
all 1364
imp 1365 82
+ 695 105
= 1367 912
v n17
+ 1369 1160
= 153 1370
imp 1371 82
all 1372
imp 1373 82
imp 1374 363
all 1375
all 1376
s 1019
* 1378 5
s 1379
= 561 1380
imp 1381 82
all 1382
imp 1383 82
* 1 1380
+ 1385 206
= 17 1386
imp 1387 82
all 1388
imp 1389 82
imp 1390 82
imp 1384 1391
imp 1392 82
imp 1393 82
imp 1377 1394
imp 1395 82
imp 1396 82
imp 339 1397
imp 1398 82
imp 1399 82
all 1400
imp 1401 82
imp 1402 82
all 1403
imp 1404 82
= 153 1160
imp 1406 82
all 1407
imp 1408 82
imp 1409 363
all 1410
all 1411
s 591
* 1413 5
s 1414
= 205 1415
imp 1416 82
all 1417
imp 1418 82
* 1 1415
+ 1420 120
= 17 1421
imp 1422 82
all 1423
imp 1424 82
imp 1425 82
imp 1419 1426
imp 1427 82
imp 1428 82
imp 1412 1429
imp 1430 82
imp 1431 82
imp 339 1432
imp 1433 82
imp 1434 82
all 1435
imp 1436 82
imp 1437 82
all 1438
imp 1439 82
* 52 551
= 1441 17
imp 1442 82
imp 662 1443
imp 1444 82
imp 1445 82
imp 1440 1446
imp 1447 82
imp 1448 82
imp 1405 1449
imp 1450 82
imp 1451 82
imp 1368 1452
imp 1453 82
imp 1454 82
all 1455
imp 1456 82
imp 1457 82
all 1458
imp 1459 82
imp 1460 82
all 1461
imp 1462 82
imp 1463 82
all 1464
imp 1465 82
imp 1366 1466
imp 1467 82
imp 1361 1468
imp 1469 82
+ 461 628
= 1471 855
= 153 1027
imp 1473 82
all 1474
imp 1475 82
imp 1476 363
all 1477
all 1478
s 1079
* 1480 5
s 1481
= 561 1482
imp 1483 82
all 1484
imp 1485 82
* 1 1482
+ 1487 206
= 17 1488
imp 1489 82
all 1490
imp 1491 82
imp 1492 82
imp 1486 1493
imp 1494 82
imp 1495 82
imp 1479 1496
imp 1497 82
imp 1498 82
imp 339 1499
imp 1500 82
imp 1501 82
all 1502
imp 1503 82
imp 1504 82
all 1505
imp 1506 82
= 205 1321
imp 1508 82
all 1509
imp 1510 82
+ 1326 120
= 17 1512
imp 1513 82
all 1514
imp 1515 82
imp 1516 82
imp 1511 1517
imp 1518 82
imp 1519 82
imp 1318 1520
imp 1521 82
imp 1522 82
imp 339 1523
imp 1524 82
imp 1525 82
all 1526
imp 1527 82
imp 1528 82
all 1529
imp 1530 82
= 367 950
imp 1532 82
all 1533
imp 1534 82
+ 955 105
= 17 1536
imp 1537 82
all 1538
imp 1539 82
imp 1540 82
imp 1535 1541
imp 1542 82
imp 1543 82
imp 947 1544
imp 1545 82
imp 1546 82
imp 339 1547
imp 1548 82
imp 1549 82
all 1550
imp 1551 82
imp 1552 82
all 1553
imp 1554 82
* 52 424
= 1556 17
imp 1555 1557
imp 1531 1558
imp 1507 1559
imp 1472 1560
imp 1470 1561
all 1562
all 1563
+ 1260 1
= 1565 549
imp 1566 82
all 1567
imp 1568 82
= 461 0
imp 1569 1570
+ 549 1
= 1572 847
imp 1573 82
all 1574
imp 1575 82
+ 599 105
= 1577 1027
v n18
+ 1579 1369
= 153 1580
imp 1581 82
all 1582
imp 1583 82
imp 1584 363
all 1585
all 1586
s 1161
* 1588 5
s 1589
= 561 1590
imp 1591 82
all 1592
imp 1593 82
* 1 1590
+ 1595 206
= 17 1596
imp 1597 82
all 1598
imp 1599 82
imp 1600 82
imp 1594 1601
imp 1602 82
imp 1603 82
imp 1587 1604
imp 1605 82
imp 1606 82
imp 339 1607
imp 1608 82
imp 1609 82
all 1610
imp 1611 82
imp 1612 82
all 1613
imp 1614 82
= 153 1369
imp 1616 82
all 1617
imp 1618 82
imp 1619 363
all 1620
all 1621
s 553
* 1623 5
s 1624
= 205 1625
imp 1626 82
all 1627
imp 1628 82
* 1 1625
+ 1630 120
= 17 1631
imp 1632 82
all 1633
imp 1634 82
imp 1635 82
imp 1629 1636
imp 1637 82
imp 1638 82
imp 1622 1639
imp 1640 82
imp 1641 82
imp 339 1642
imp 1643 82
imp 1644 82
all 1645
imp 1646 82
imp 1647 82
all 1648
imp 1649 82
* 52 695
= 1651 17
imp 1652 82
imp 662 1653
imp 1654 82
imp 1655 82
imp 1650 1656
imp 1657 82
imp 1658 82
imp 1615 1659
imp 1660 82
imp 1661 82
imp 1578 1662
imp 1663 82
imp 1664 82
all 1665
imp 1666 82
imp 1667 82
all 1668
imp 1669 82
imp 1670 82
all 1671
imp 1672 82
imp 1673 82
all 1674
imp 1675 82
imp 1576 1676
imp 1677 82
imp 1571 1678
imp 1679 82
imp 662 977
imp 975 1681
imp 940 1682
imp 903 1683
imp 1680 1684
all 1685
all 1686
all 1687
+ 1480 1
= 1689 551
imp 1690 82
all 1691
imp 1692 82
imp 1693 542
+ 551 1
= 1695 1079
imp 1696 82
all 1697
imp 1698 82
+ 562 105
= 1700 904
v n19
+ 1702 1579
= 153 1703
imp 1704 82
all 1705
imp 1706 82
imp 1707 363
all 1708
all 1709
s 1370
* 1711 5
s 1712
= 561 1713
imp 1714 82
all 1715
imp 1716 82
* 1 1713
+ 1718 206
= 17 1719
imp 1720 82
all 1721
imp 1722 82
imp 1723 82
imp 1717 1724
imp 1725 82
imp 1726 82
imp 1710 1727
imp 1728 82
imp 1729 82
imp 339 1730
imp 1731 82
imp 1732 82
all 1733
imp 1734 82
imp 1735 82
all 1736
imp 1737 82
= 153 1579
imp 1739 82
all 1740
imp 1741 82
imp 1742 363
all 1743
all 1744
s 1160
* 1746 5
s 1747
= 205 1748
imp 1749 82
all 1750
imp 1751 82
* 1 1748
+ 1753 120
= 17 1754
imp 1755 82
all 1756
imp 1757 82
imp 1758 82
imp 1752 1759
imp 1760 82
imp 1761 82
imp 1745 1762
imp 1763 82
imp 1764 82
imp 339 1765
imp 1766 82
imp 1767 82
all 1768
imp 1769 82
imp 1770 82
all 1771
imp 1772 82
imp 1773 668
imp 1774 82
imp 1775 82
imp 1738 1776
imp 1777 82
imp 1778 82
imp 1701 1779
imp 1780 82
imp 1781 82
all 1782
imp 1783 82
imp 1784 82
all 1785
imp 1786 82
imp 1787 82
all 1788
imp 1789 82
imp 1790 82
all 1791
imp 1792 82
imp 1699 1793
imp 1794 82
imp 1694 1795
imp 1796 82
imp 627 768
imp 1055 1798
imp 1018 1799
imp 1797 1800
all 1801
all 1802
all 1803
all 1804
+ 913 1
= 1806 424
imp 1807 82
all 1808
imp 1809 82
imp 1810 542
= 544 912
imp 1812 82
all 1813
imp 1814 82
= 550 1019
v n20
+ 1817 1702
= 153 1818
imp 1819 82
all 1820
imp 1821 82
imp 1822 363
all 1823
all 1824
s 1580
* 1826 5
s 1827
= 561 1828
imp 1829 82
all 1830
imp 1831 82
* 1 1828
+ 1833 206
= 17 1834
imp 1835 82
all 1836
imp 1837 82
imp 1838 82
imp 1832 1839
imp 1840 82
imp 1841 82
imp 1825 1842
imp 1843 82
imp 1844 82
imp 339 1845
imp 1846 82
imp 1847 82
all 1848
imp 1849 82
imp 1850 82
all 1851
imp 1852 82
imp 1853 671
imp 1854 82
imp 1855 82
imp 1816 1856
imp 1857 82
imp 1858 82
all 1859
imp 1860 82
imp 1861 82
all 1862
imp 1863 82
imp 1864 82
all 1865
imp 1866 82
imp 1867 82
all 1868
imp 1869 82
imp 1815 1870
imp 1871 82
imp 1811 1872
imp 1873 82
= 693 1079
imp 1196 769
imp 1875 1876
imp 1874 1877
all 1878
all 1879
all 1880
all 1881
all 1882
hyp
spec 778 885 1884
spec 1883 120 1885
spec 1805 105 1886
spec 1688 206 1887
spec 1564 1 1888
spec 1354 5 1889
spec 1145 17 1890
mp 1005 1891 1884
= 1 887
+ 1 424
= 544 1894
spec 15 206 1884
spec 1895 120 1896
refl 885
law 1898
subst 1893 885 884 1897 1899
mp 886 1892 1900
mp 883 1901 1884
mp 846 1902 1884
mp 812 1903 1884
* 17 105
* 5 1905
* 1905 120
= 1 1907
* 1905 1
* 105 1
* 17 1910
= 1909 1911
* 141 1
* 105 52
= 1913 1914
all 1915
spec 79 5 1884
spec 1916 17 1917
spec 1912 105 1918
refl 788
law 1920
subst 1908 788 1906 1919 1921
* 1 120
= 785 1923
* 1 105
= 1910 1925
spec 59 17 1884
spec 1926 5 1927
refl 783
law 1929
subst 1924 62 787 1928 1930
subst 786 788 1906 1919 1931
subst 786 1906 788 1922 1932
subst 786 788 1 1904 1933
= 1 785
subst 1935 783 1906 1932 1930
* 1905 5
* 105 120
* 1938 17
= 1939 1
* 5 105
* 17 1941
* 17 120
* 105 1943
= 1944 1
* 784 1
* 105 63
= 1946 1947
* 120 5
* 1949 1
* 120 52
= 1950 1951
all 1952
spec 79 17 1884
spec 1953 5 1954
spec 1948 105 1955
subst 1935 783 1942 1956 1930
subst 1945 783 788 1931 1957
subst 1945 788 1906 1919 1958
* 17 141
* 105 139
= 1961 1910
* 120 1
= 1963 1923
spec 59 105 1884
spec 1964 5 1965
refl 1960
law 1967
subst 1962 141 1941 1966 1968
* 1938 1
* 105 1963
= 1970 1971
spec 1953 105 1954
spec 1972 5 1973
subst 1940 1960 1942 1969 1974
subst 1940 1942 1906 1959 1975
* 1 17
= 781 1977
spec 1964 17 1965
* 784 5
refl 1980
law 1981
subst 1978 784 1905 1979 1982
subst 782 1937 1906 1976 1983
subst 782 1906 783 1936 1984
subst 782 783 1 1934 1985
intro 1986
intro 1987
intro 1988
intro 1989
gen 1990
gen 1991
gen 1992
gen 1993
gen 1994
gen 1995
intro 1996
mp 689 1884 1884
intro 1998
intro 1999
mp 691 1884 2000
intro 2001
dne 2002
spec 546 105 1884
mp 694 2004 1884
intro 2005
mp 548 2003 2006
* 62 206
= 2008 105
* 784 424
= 2010 120
* 780 461
= 2012 206
* 206 120
* 2014 628
= 2015 424
* 424 206
* 2017 549
= 2018 1
= 1 461
+ 703 1
= 2021 565
imp 2022 82
all 2023
imp 2024 82
+ 570 549
= 17 2026
imp 2027 82
all 2028
imp 2029 82
imp 2030 82
imp 2025 2031
imp 2032 82
imp 2033 82
imp 560 2034
imp 2035 82
imp 2036 82
imp 339 2037
imp 2038 82
imp 2039 82
all 2040
imp 2041 82
imp 2042 82
all 2043
imp 2044 82
+ 1319 1
= 2046 1415
imp 2047 82
all 2048
imp 2049 82
+ 1420 551
= 17 2051
imp 2052 82
all 2053
imp 2054 82
imp 2055 82
imp 2050 2056
imp 2057 82
imp 2058 82
imp 1412 2059
imp 2060 82
imp 2061 82
imp 339 2062
imp 2063 82
imp 2064 82
all 2065
imp 2066 82
imp 2067 82
all 2068
imp 2069 82
= 367 1415
imp 2071 82
all 2072
imp 2073 82
+ 1420 105
= 17 2075
imp 2076 82
all 2077
imp 2078 82
imp 2079 82
imp 2074 2080
imp 2081 82
imp 2082 82
imp 1412 2083
imp 2084 82
imp 2085 82
imp 339 2086
imp 2087 82
imp 2088 82
all 2089
imp 2090 82
imp 2091 82
all 2092
imp 2093 82
= 461 1
imp 2094 2095
imp 2070 2096
= 367 1625
imp 2098 82
all 2099
imp 2100 82
+ 1630 105
= 17 2102
imp 2103 82
all 2104
imp 2105 82
imp 2106 82
imp 2101 2107
imp 2108 82
imp 2109 82
imp 1622 2110
imp 2111 82
imp 2112 82
imp 339 2113
imp 2114 82
imp 2115 82
all 2116
imp 2117 82
imp 2118 82
all 2119
imp 2120 82
imp 2121 97
imp 1650 2122
all 2123
spec 534 551 1884
spec 2124 424 2125
spec 2097 17 2126
mp 2045 2127 1884
mp 590 2128 1884
refl 424
law 2130
subst 2020 424 17 2129 2131
* 1 206
* 2133 549
= 2134 105
= 1 424
+ 738 1
= 2137 602
imp 2138 82
all 2139
imp 2140 82
+ 607 628
= 17 2142
imp 2143 82
all 2144
imp 2145 82
imp 2146 82
imp 2141 2147
imp 2148 82
imp 2149 82
imp 598 2150
imp 2151 82
imp 2152 82
imp 339 2153
imp 2154 82
imp 2155 82
all 2156
imp 2157 82
imp 2158 82
all 2159
imp 2160 82
= 367 565
imp 2162 82
all 2163
imp 2164 82
+ 570 105
= 17 2166
imp 2167 82
all 2168
imp 2169 82
imp 2170 82
imp 2165 2171
imp 2172 82
imp 2173 82
imp 560 2174
imp 2175 82
imp 2176 82
imp 339 2177
imp 2178 82
imp 2179 82
all 2180
imp 2181 82
imp 2182 82
all 2183
imp 2184 82
= 424 1
imp 2185 2186
imp 2045 2187
imp 2094 97
imp 1440 2189
all 2190
spec 534 549 1884
spec 2191 206 2192
spec 2188 5 2193
mp 2161 2194 1884
mp 627 2195 1884
refl 206
law 2197
subst 2136 206 5 2196 2198
* 63 549
= 2200 105
= 1 206
= 537 1321
imp 2203 82
all 2204
imp 2205 82
+ 1326 461
= 17 2207
imp 2208 82
all 2209
imp 2210 82
imp 2211 82
imp 2206 2212
imp 2213 82
imp 2214 82
imp 1318 2215
imp 2216 82
imp 2217 82
imp 339 2218
imp 2219 82
imp 2220 82
all 2221
imp 2222 82
imp 2223 82
all 2224
imp 2225 82
= 2137 950
imp 2227 82
all 2228
imp 2229 82
+ 955 628
= 17 2231
imp 2232 82
all 2233
imp 2234 82
imp 2235 82
imp 2230 2236
imp 2237 82
imp 2238 82
imp 947 2239
imp 2240 82
imp 2241 82
imp 339 2242
imp 2243 82
imp 2244 82
all 2245
imp 2246 82
imp 2247 82
all 2248
imp 2249 82
= 206 1
imp 1555 2251
imp 2250 2252
= 367 602
imp 2254 82
all 2255
imp 2256 82
+ 607 105
= 17 2258
imp 2259 82
all 2260
imp 2261 82
imp 2262 82
imp 2257 2263
imp 2264 82
imp 2265 82
imp 598 2266
imp 2267 82
imp 2268 82
imp 339 2269
imp 2270 82
imp 2271 82
all 2272
imp 2273 82
imp 2274 82
all 2275
imp 2276 82
imp 2277 97
imp 627 2278
all 2279
spec 534 461 1884
spec 2280 120 2281
spec 2253 1 2282
mp 2226 2283 1884
= 153 206
imp 2285 82
all 2286
imp 2287 82
imp 2288 363
all 2289
all 2290
* 227 5
s 2292
= 205 2293
imp 2294 82
all 2295
imp 2296 82
* 1 2293
+ 2298 120
= 17 2299
imp 2300 82
all 2301
imp 2302 82
imp 2303 82
imp 2297 2304
imp 2305 82
imp 2306 82
imp 2291 2307
imp 2308 82
imp 2309 82
imp 339 2310
imp 2311 82
imp 2312 82
all 2313
imp 2314 82
imp 2315 82
all 2316
imp 2317 82
+ 549 461
= 550 2319
+ 1 120
+ 1 628
= 2321 2322
= 120 628
imp 2323 2324
+ 1 206
= 2326 13
= 206 5
imp 2327 2328
all 2329
spec 46 105 1884
spec 2330 461 2331
spec 2325 549 2332
+ 551 120
= 2334 1
+ 551 628
= 1 2336
refl 2319
law 2338
subst 2337 2319 551 1884 2339
subst 2335 551 2319 2340 1884
mp 2320 2333 2341
subst 2318 105 461 2342 1884
mp 1346 2284 2343
refl 120
law 2345
subst 2202 120 1 2344 2346
subst 2201 1 120 2347 1884
subst 2135 5 206 2199 2348
subst 2019 17 424 2132 2349
intro 2350
mp 664 1884 1884
intro 2352
intro 2353
mp 666 1884 2354
intro 2355
dne 2356
mp 664 2351 2357
intro 2358
mp 662 1884 1884
intro 2360
intro 2361
mp 666 1884 2362
intro 2363
dne 2364
mp 662 2359 2365
intro 2366
mp 667 1884 1884
intro 2368
intro 2369
mp 669 1884 2370
intro 2371
dne 2372
mp 667 2367 2373
intro 2374
mp 627 1884 1884
intro 2376
intro 2377
mp 669 1884 2378
intro 2379
dne 2380
mp 627 2375 2381
intro 2382
mp 670 1884 1884
intro 2384
intro 2385
mp 672 1884 2386
intro 2387
dne 2388
mp 670 2383 2389
intro 2390
mp 590 1884 1884
intro 2392
intro 2393
mp 672 1884 2394
intro 2395
dne 2396
mp 590 2391 2397
intro 2398
mp 673 1884 1884
intro 2400
intro 2401
mp 675 1884 2402
intro 2403
dne 2404
mp 673 2399 2405
intro 2406
mp 552 1884 1884
intro 2408
intro 2409
mp 675 1884 2410
intro 2411
dne 2412
mp 552 2407 2413
intro 2414
mp 676 2415 1884
mp 2016 1884 2416
intro 2417
gen 2418
mp 678 1884 2419
intro 2420
dne 2421
mp 2013 1884 2422
intro 2423
gen 2424
mp 681 1884 2425
intro 2426
dne 2427
mp 2011 1884 2428
intro 2429
gen 2430
mp 684 1884 2431
intro 2432
dne 2433
mp 2009 1884 2434
intro 2435
gen 2436
mp 687 2007 2437
intro 2438
dne 2439
intro 2440
intro 2441
intro 2442
intro 2443
intro 2444
gen 2445
gen 2446
gen 2447
gen 2448
gen 2449
gen 2450
gen 2451
mp 779 1997 2452
intro 2453
= 153 536
imp 2455 82
all 2456
imp 2457 82
imp 2458 363
all 2459
all 2460
s 207
* 2462 5
s 2463
= 205 2464
imp 2465 82
all 2466
imp 2467 82
* 1 2464
+ 2469 120
= 17 2470
imp 2471 82
all 2472
imp 2473 82
imp 2474 82
imp 2468 2475
imp 2476 82
imp 2477 82
imp 2461 2478
imp 2479 82
imp 2480 82
imp 339 2481
imp 2482 82
imp 2483 82
all 2484
imp 2485 82
imp 2486 82
all 2487
imp 2488 82
= 367 2464
imp 2490 82
all 2491
imp 2492 82
+ 2469 105
= 17 2494
imp 2495 82
all 2496
imp 2497 82
imp 2498 82
imp 2493 2499
imp 2500 82
imp 2501 82
imp 2461 2502
imp 2503 82
imp 2504 82
imp 339 2505
imp 2506 82
imp 2507 82
all 2508
imp 2509 82
imp 2510 82
all 2511
imp 2512 82
imp 2513 97
imp 2489 2514
all 2515
all 2516
imp 534 2517
all 2518
= 205 326
imp 2520 82
all 2521
imp 2522 82
+ 331 120
= 17 2524
imp 2525 82
all 2526
imp 2527 82
imp 2528 82
imp 2523 2529
imp 2530 82
imp 2531 82
imp 366 2532
imp 2533 82
imp 2534 82
imp 339 2535
imp 2536 82
imp 2537 82
all 2538
imp 2539 82
imp 2540 82
all 2541
imp 2542 82
imp 391 97
imp 2543 2544
all 2545
all 2546
ind 534
= 17 1
= 1 5
spec 393 1 1884
mp 391 2551 1884
refl 1
law 2553
subst 2550 1 322 2552 2554
spec 393 5 1884
mp 2543 2556 1884
subst 2549 322 1 2555 2557
intro 2558
intro 2559
gen 2560
gen 2561
mp 2547 2548 2562
= 17 232
imp 2564 82
imp 662 2565
imp 2566 82
imp 2567 82
all 2568
= 153 738
imp 2570 82
all 2571
imp 2572 82
imp 2573 363
all 2574
all 2575
s 425
* 2577 5
s 2578
= 367 2579
imp 2580 82
all 2581
imp 2582 82
* 1 2579
+ 2584 105
= 17 2585
imp 2586 82
all 2587
imp 2588 82
imp 2589 82
imp 2583 2590
imp 2591 82
imp 2592 82
imp 2576 2593
imp 2594 82
imp 2595 82
imp 339 2596
imp 2597 82
imp 2598 82
all 2599
imp 2600 82
imp 2601 82
all 2602
imp 2603 82
= 367 821
imp 2605 82
all 2606
imp 2607 82
+ 826 105
= 17 2609
imp 2610 82
all 2611
imp 2612 82
imp 2613 82
imp 2608 2614
imp 2615 82
imp 2616 82
imp 819 2617
imp 2618 82
imp 2619 82
imp 339 2620
imp 2621 82
imp 2622 82
all 2623
imp 2624 82
imp 2625 82
all 2626
imp 2627 82
= 5 215
imp 2629 82
imp 2628 2630
imp 2631 82
imp 2632 82
all 2633
imp 2634 82
imp 2604 2635
spec 505 17 1884
spec 2636 5 2637
mp 2489 2638 1884
= 17 215
imp 2640 82
imp 2628 2641
imp 2642 82
imp 2643 82
all 2644
= 205 2579
imp 2646 82
all 2647
imp 2648 82
+ 2584 120
= 17 2650
imp 2651 82
all 2652
imp 2653 82
imp 2654 82
imp 2649 2655
imp 2656 82
imp 2657 82
imp 2576 2658
imp 2659 82
imp 2660 82
imp 339 2661
imp 2662 82
imp 2663 82
all 2664
imp 2665 82
imp 2666 82
all 2667
imp 2668 82
= 153 703
imp 2670 82
all 2671
imp 2672 82
imp 2673 363
all 2674
all 2675
s 536
* 2677 5
s 2678
= 367 2679
imp 2680 82
all 2681
imp 2682 82
* 1 2679
+ 2684 105
= 17 2685
imp 2686 82
all 2687
imp 2688 82
imp 2689 82
imp 2683 2690
imp 2691 82
imp 2692 82
imp 2676 2693
imp 2694 82
imp 2695 82
imp 339 2696
imp 2697 82
imp 2698 82
all 2699
imp 2700 82
imp 2701 82
all 2702
imp 2703 82
= 367 740
imp 2705 82
all 2706
imp 2707 82
+ 745 105
= 17 2709
imp 2710 82
all 2711
imp 2712 82
imp 2713 82
imp 2708 2714
imp 2715 82
imp 2716 82
imp 737 2717
imp 2718 82
imp 2719 82
imp 339 2720
imp 2721 82
imp 2722 82
all 2723
imp 2724 82
imp 2725 82
all 2726
imp 2727 82
* 207 1
= 5 2729
imp 2730 82
imp 2728 2731
imp 2732 82
imp 2733 82
all 2734
imp 2735 82
imp 2704 2736
spec 505 105 1884
spec 2737 5 2738
mp 2669 2739 1884
= 105 17
= 120 1
* 207 17
= 2743 1
= 1 105
mp 2640 1884 1884
intro 2746
intro 2747
mp 2642 1884 2748
intro 2749
dne 2750
refl 17
law 2752
subst 2745 17 215 2751 2753
= 2743 2729
imp 2728 2549
imp 812 2756
imp 1138 97
imp 1311 2758
all 2759
spec 2760 5 1884
spec 2757 1 2761
= 105 212
imp 2763 82
imp 846 2764
mp 846 1884 1884
intro 2766
intro 2767
mp 2765 1884 2768
intro 2769
dne 2770
mp 846 2762 2771
mp 2628 1884 1884
intro 2773
intro 2774
mp 2642 1884 2775
intro 2776
dne 2777
mp 2628 2772 2778
refl 212
law 2780
subst 2755 5 1 2779 2781
subst 2744 215 17 2754 2782
mp 2763 1884 1884
intro 2784
intro 2785
mp 2765 1884 2786
intro 2787
dne 2788
subst 2742 212 17 2783 2789
mp 2741 1884 2790
intro 2791
gen 2792
mp 2645 2740 2793
intro 2794
dne 2795
mp 37 1884 2796
intro 2797
gen 2798
mp 2569 2639 2799
intro 2800
dne 2801
intro 2802
intro 2803
gen 2804
gen 2805
intro 2806
gen 2807
mp 2519 2563 2808
mp 535 2454 2809
intro 2810
imp 2569 82
= 105 215
imp 2813 82
imp 2628 2814
imp 2815 82
imp 2816 82
all 2817
imp 2818 82
s 2743
= 7 2820
imp 2821 82
all 2822
imp 2823 82
* 1 2820
+ 2825 5
= 105 2826
imp 2827 82
all 2828
imp 2829 82
imp 2830 82
imp 2824 2831
imp 2832 82
imp 2833 82
all 2834
= 206 266
imp 2836 82
all 2837
imp 2838 82
imp 2839 82
imp 264 2840
imp 2841 82
imp 2842 82
all 2843
imp 2844 82
all 2845
spec 422 5 1884
spec 2846 1 2847
spec 420 105 2848
= 120 2729
imp 2850 82
imp 2728 2851
imp 2852 82
imp 2853 82
all 2854
imp 2855 82
spec 2854 1 1884
= 120 332
imp 2858 82
all 2859
imp 2860 82
imp 2861 82
imp 330 2862
imp 2863 82
= 424 266
imp 2865 82
all 2866
imp 2867 82
imp 2868 82
imp 264 2869
imp 2870 82
= 424 355
imp 2872 82
all 2873
imp 2874 82
imp 2875 82
imp 353 2876
imp 2877 82
imp 2871 2878
imp 632 2879
all 2880
all 2881
= 153 637
imp 2883 82
all 2884
imp 2885 82
+ 642 17
= 120 2887
imp 2888 82
all 2889
imp 2890 82
imp 2891 82
imp 2886 2892
imp 2893 82
imp 2894 82
imp 2882 2895
imp 2896 82
imp 2897 82
imp 2864 2898
imp 2899 82
imp 2900 82
all 2901
imp 2902 82
spec 2626 17 1884
* 322 17
s 2905
= 324 2906
imp 2907 82
all 2908
imp 2909 82
* 1 2906
+ 2911 322
= 105 2912
imp 2913 82
all 2914
imp 2915 82
imp 2916 82
imp 2910 2917
imp 2918 82
* 152 120
s 2920
= 7 2921
imp 2922 82
all 2923
imp 2924 82
* 1 2921
+ 2926 5
= 206 2927
imp 2928 82
all 2929
imp 2930 82
imp 2931 82
imp 2925 2932
imp 2933 82
* 347 120
s 2935
= 346 2936
imp 2937 82
all 2938
imp 2939 82
* 1 2936
+ 2941 344
= 206 2942
imp 2943 82
all 2944
imp 2945 82
imp 2946 82
imp 2940 2947
imp 2948 82
imp 2934 2949
imp 465 2950
all 2951
all 2952
imp 2953 2834
imp 2954 82
imp 2955 82
imp 2919 2956
imp 2957 82
spec 2901 5 1884
mp 2919 1884 1884
= 367 738
imp 2961 82
all 2962
imp 2963 82
* 227 206
s 2965
= 7 2966
imp 2967 82
all 2968
imp 2969 82
* 1 2966
+ 2971 5
= 424 2972
imp 2973 82
all 2974
imp 2975 82
imp 2976 82
imp 2970 2977
imp 2978 82
+ 2293 1
s 227
* 2981 206
s 2982
= 2980 2983
imp 2984 82
all 2985
imp 2986 82
* 1 2983
+ 2988 2292
= 424 2989
imp 2990 82
all 2991
imp 2992 82
imp 2993 82
imp 2987 2994
imp 2995 82
imp 2979 2996
imp 2964 2997
* 152 424
s 2999
= 7 3000
imp 3001 82
all 3002
imp 3003 82
* 1 3000
+ 3005 5
= 461 3006
imp 3007 82
all 3008
imp 3009 82
imp 3010 82
imp 3004 3011
imp 3012 82
* 347 424
s 3014
= 346 3015
imp 3016 82
all 3017
imp 3018 82
* 1 3015
+ 3020 344
= 461 3021
imp 3022 82
all 3023
imp 3024 82
imp 3025 82
imp 3019 3026
imp 3027 82
imp 3013 3028
imp 2673 3029
all 3030
spec 3031 5 1884
spec 2998 1 3032
= 1153 536
imp 3034 82
all 3035
imp 3036 82
= 367 628
imp 3038 82
all 3039
imp 3040 82
= 1362 5
imp 3042 82
all 3043
imp 3044 82
= 367 5
imp 3046 82
all 3047
imp 3048 82
imp 3045 3049
imp 3041 3050
= 205 17
imp 3052 82
all 3053
imp 3054 82
= 205 5
imp 3056 82
all 3057
imp 3058 82
imp 101 3059
imp 3055 3060
all 3061
spec 118 6 1884
spec 3062 424 3063
spec 3051 425 3064
mp 465 3065 1884
spec 95 424 1884
mp 3037 3066 3067
mp 2458 3033 3068
mp 2934 3069 1884
intro 3070
intro 3071
gen 3072
gen 3073
mp 2953 1884 3074
mp 2833 3075 1884
intro 3076
mp 2955 2960 3077
intro 3078
mp 2958 2959 3079
intro 3080
mp 2903 2904 3081
intro 3082
mp 2628 1884 3083
+ 470 1
* 2462 17
s 3086
= 3085 3087
imp 3088 82
all 3089
imp 3090 82
* 1 3087
+ 3092 469
= 105 3093
imp 3094 82
all 3095
imp 3096 82
imp 3097 82
imp 3091 3098
imp 3099 82
= 205 3087
imp 3101 82
all 3102
imp 3103 82
+ 3092 120
= 105 3105
imp 3106 82
all 3107
imp 3108 82
imp 3109 82
imp 3104 3110
imp 3111 82
* 2577 105
s 3113
= 561 3114
imp 3115 82
all 3116
imp 3117 82
* 1 3114
+ 3119 206
= 120 3120
imp 3121 82
all 3122
imp 3123 82
imp 3124 82
imp 3118 3125
imp 3126 82
= 7 3114
imp 3128 82
all 3129
imp 3130 82
+ 3119 5
= 120 3132
imp 3133 82
all 3134
imp 3135 82
imp 3136 82
imp 3131 3137
imp 3138 82
imp 3139 2742
imp 3127 3140
* 2677 120
s 3142
= 153 3143
imp 3144 82
all 3145
imp 3146 82
* 1 3143
+ 3148 17
= 206 3149
imp 3150 82
all 3151
imp 3152 82
imp 3153 82
imp 3147 3154
imp 3155 82
= 7 3143
imp 3157 82
all 3158
imp 3159 82
+ 3148 5
= 206 3161
imp 3162 82
all 3163
imp 3164 82
imp 3165 82
imp 3160 3166
imp 3167 82
imp 3168 97
imp 3156 3169
all 3170
= 153 2966
imp 3172 82
all 3173
imp 3174 82
+ 2971 17
= 424 3176
imp 3177 82
all 3178
imp 3179 82
imp 3180 82
imp 3175 3181
imp 3182 82
imp 2979 97
imp 3183 3184
all 3185
all 3186
= 461 295
imp 3188 82
all 3189
imp 3190 82
imp 3191 82
imp 293 3192
imp 3193 82
= 461 307
imp 3195 82
all 3196
imp 3197 82
imp 3198 82
imp 306 3199
imp 3200 82
imp 3201 97
imp 3194 3202
all 3203
all 3204
all 3205
spec 320 17 1884
spec 3206 5 3207
spec 3187 204 3208
spec 3171 105 3209
spec 3141 215 3210
mp 3112 3211 1884
= 561 207
imp 3213 82
all 3214
imp 3215 82
+ 425 1
= 3217 425
imp 3218 82
all 3219
imp 3220 82
* 425 105
s 3222
= 7 3223
imp 3224 82
all 3225
imp 3226 82
* 1 3223
+ 3228 5
= 120 3229
imp 3230 82
all 3231
imp 3232 82
imp 3233 82
imp 3227 3234
imp 3235 82
+ 637 1
= 3237 3114
imp 3238 82
all 3239
imp 3240 82
+ 3119 636
= 120 3242
imp 3243 82
all 3244
imp 3245 82
imp 3246 82
imp 3241 3247
imp 3248 82
imp 3236 3249
imp 3221 3250
imp 2458 2950
all 3252
spec 3253 120 1884
spec 3251 1 3254
spec 85 204 1884
mp 3216 3255 3256
mp 2833 3257 1884
mp 3100 3212 3258
mp 2813 3084 3259
intro 3260
mp 2816 2857 3261
intro 3262
mp 2856 1884 3263
intro 3264
gen 3265
mp 2835 2849 3266
intro 3267
dne 3268
intro 3269
mp 448 1884 1884
intro 3271
intro 3272
mp 450 1884 3273
intro 3274
dne 3275
mp 448 3270 3276
intro 3277
mp 432 1884 1884
intro 3279
intro 3280
mp 450 1884 3281
intro 3282
dne 3283
mp 432 3278 3284
intro 3285
mp 451 1884 1884
intro 3287
intro 3288
mp 453 1884 3289
intro 3290
dne 3291
mp 451 3286 3292
intro 3293
mp 339 1884 1884
intro 3295
intro 3296
mp 453 1884 3297
intro 3298
dne 3299
mp 339 3294 3300
intro 3301
mp 454 3302 1884
mp 2819 1884 3303
intro 3304
gen 3305
mp 456 1884 3306
intro 3307
dne 3308
mp 2812 1884 3309
intro 3310
gen 3311
mp 459 1884 3312
intro 3313
dne 3314
intro 3315
gen 3316
gen 3317
mp 506 2811 3318
intro 3319
imp 282 82
all 3321
* 289 1
+ 3323 5
= 3324 17
imp 3325 82
all 3326
imp 3327 82
imp 3328 82
imp 306 3329
imp 3330 82
imp 3331 82
all 3332
imp 3333 82
* 169 5
spec 411 3335 1884
spec 3334 17 3336
imp 314 82
all 3338
imp 3339 82
spec 3338 1 1884
= 3324 206
imp 3342 82
all 3343
imp 3344 82
imp 3345 82
imp 306 3346
imp 3347 82
imp 3348 314
* 152 206
s 3350
= 7 3351
imp 3352 82
all 3353
imp 3354 82
* 3351 1
+ 3356 5
= 3357 424
imp 3358 82
all 3359
imp 3360 82
imp 3361 82
imp 3355 3362
imp 3363 82
* 1 3351
+ 3365 5
= 424 3366
imp 3367 82
all 3368
imp 3369 82
imp 3370 82
imp 3355 3371
imp 3372 82
imp 3364 3373
all 3374
= 275 461
imp 3376 82
all 3377
imp 3378 82
imp 3379 82
imp 264 3380
imp 3381 82
= 461 266
imp 3383 82
all 3384
imp 3385 82
imp 3386 82
imp 264 3387
imp 3388 82
imp 3382 3389
all 3390
all 3391
spec 416 105 1884
spec 3392 17 3393
spec 3375 5 3394
spec 3349 1 3395
mp 282 3396 1884
mp 273 3341 3397
intro 3398
mp 3340 1884 3399
intro 3400
gen 3401
mp 3322 3337 3402
intro 3403
dne 3404
gen 3405
gen 3406
gen 3407
mp 423 3320 3408
intro 3409
mp 264 1884 1884
intro 3411
intro 3412
mp 281 1884 3413
intro 3414
dne 3415
mp 264 1884 3416
mp 279 1884 1884
intro 3418
intro 3419
mp 281 1884 3420
intro 3421
dne 3422
spec 297 1 1884
* 289 5
+ 3425 17
= 3426 42
= 3323 294
spec 59 260 1884
spec 3428 1 3429
refl 275
law 3431
subst 3427 274 265 3430 3432
= 1 3426
subst 3434 275 120 1884 3432
subst 2251 275 266 3433 3435
mp 267 3424 3436
intro 3437
mp 299 1884 3438
intro 3439
gen 3440
mp 278 3423 3441
intro 3442
dne 3443
mp 270 3417 3444
intro 3445
intro 3446
gen 3447
gen 3448
gen 3449
gen 3450
mp 417 3410 3451
intro 3452
= 245 152
imp 3454 82
all 3455
imp 3456 82
imp 3457 82
imp 244 3458
imp 3459 82
imp 3460 82
all 3461
imp 3462 82
imp 410 3463
all 3464
= 7 152
imp 3466 82
all 3467
imp 3468 82
+ 496 5
= 3470 0
imp 3471 82
all 3472
imp 3473 82
imp 3474 82
imp 3469 3475
imp 3476 82
imp 3477 82
all 3478
imp 3479 82
ind 410
+ 51 0
= 3482 0
imp 3483 82
all 3484
imp 3485 82
imp 3486 82
imp 399 3487
imp 3488 82
spec 3478 0 1884
spec 399 1 1884
mp 399 1884 3491
* 169 0
+ 3493 0
= 3494 0
spec 3484 0 1884
* 6 0
+ 3497 0
= 3498 1
mul0 169
law 3500
add0 3493
law 3502
subst 3499 3493 0 3501 3503
mp 3495 3496 3504
intro 3505
mp 3486 3492 3506
intro 3507
mp 3489 3490 3508
intro 3509
mp 3480 3481 3510
= 7 204
imp 3512 82
all 3513
imp 3514 82
+ 215 5
= 3516 227
imp 3517 82
all 3518
imp 3519 82
imp 3520 82
imp 3515 3521
imp 3522 82
imp 3523 82
all 3524
imp 3525 82
mp 404 1884 1884
intro 3527
intro 3528
mp 406 1884 3529
intro 3530
dne 3531
= 7 207
imp 3533 82
all 3534
imp 3535 82
+ 2729 5
= 3537 204
imp 3538 82
all 3539
imp 3540 82
imp 3541 82
imp 3536 3542
imp 3543 82
imp 3544 82
all 3545
imp 3546 82
= 6 227
imp 3548 82
+ 347 1
= 3550 204
imp 3551 82
all 3552
imp 3553 82
+ 215 152
= 3555 227
imp 3556 82
all 3557
imp 3558 82
imp 3559 82
imp 3554 3560
imp 3561 82
spec 3545 6 1884
= 153 204
imp 3564 82
all 3565
imp 3566 82
= 152 1
imp 3568 82
+ 2981 1
= 3570 5
imp 3571 82
all 3572
imp 3573 82
imp 3569 3574
imp 3049 3575
spec 191 6 1884
spec 3576 227 3577
mp 3567 3578 1884
mp 3549 3579 1884
mp 3554 1884 3580
+ 232 6
= 3582 152
spec 3557 1 1884
+ 212 152
= 3585 1
s 245
+ 212 17
s 3588
= 3589 169
refl 3587
law 3591
subst 3590 245 17 1884 3592
addS 232 5
law 3594
subst 3586 3587 152 3593 3595
mp 3583 3584 3596
intro 3597
mp 3559 3581 3598
intro 3599
mp 3562 3563 3600
intro 3601
mp 3547 1884 3602
intro 3603
= 395 204
imp 3605 82
all 3606
imp 3607 82
+ 215 0
= 3609 227
imp 3610 82
all 3611
imp 3612 82
imp 3613 82
imp 3608 3614
imp 3615 82
spec 3545 0 1884
spec 399 105 1884
mp 3608 1884 3618
* 227 169
+ 3620 0
= 3621 152
spec 3611 169 1884
* 204 6
+ 3624 0
= 3625 1
+ 232 227
+ 212 204
= 3628 1
+ 57 1
+ 57 152
= 3630 3631
= 1 204
= 1 152
refl 6
law 3635
subst 3634 6 227 1884 3636
refl 227
law 3638
subst 3633 227 6 3637 3639
+ 51 6
refl 3641
law 3642
subst 3632 6 227 3640 3643
subst 3629 3582 152 3596 3644
mulS 227 1
law 3646
add0 3620
law 3648
subst 3626 3620 3627 3647 3649
subst 3626 3627 152 3645 3650
mp 3622 3623 3651
intro 3652
mp 3613 3619 3653
intro 3654
mp 3616 3617 3655
intro 3656
mp 3547 1884 3657
intro 3658
mp 3549 3604 3659
intro 3660
dne 3661
mp 3547 1884 3662
intro 3663
gen 3664
mp 403 3532 3665
intro 3666
dne 3667
intro 3668
mp 244 1884 1884
intro 3670
intro 3671
mp 406 1884 3672
intro 3673
dne 3674
mp 244 3669 3675
mp 3526 1884 3676
intro 3677
gen 3678
mp 409 1884 3679
intro 3680
dne 3681
intro 3682
gen 3683
mp 3465 3511 3684
gen 3685
mp 412 3453 3686
intro 3687
imp 90 399
spec 159 0 1884
spec 3689 1 3690
spec 90 1 1884
mp 90 3691 3692
gen 3693
mp 400 3688 3694
intro 3695
= 5 322
= 17 322
= 205 2906
imp 3699 82
all 3700
imp 3701 82
+ 2911 120
= 105 3703
imp 3704 82
all 3705
imp 3706 82
imp 3707 82
imp 3702 3708
imp 3709 82
= 7 2906
imp 3711 82
all 3712
imp 3713 82
+ 2911 5
= 105 3715
imp 3716 82
all 3717
imp 3718 82
imp 3719 82
imp 3714 3720
imp 3721 82
= 105 1
imp 3722 3723
imp 3710 3724
* 322 105
s 3726
= 153 3727
imp 3728 82
all 3729
imp 3730 82
* 1 3727
+ 3732 17
= 120 3733
imp 3734 82
all 3735
imp 3736 82
imp 3737 82
imp 3731 3738
imp 3739 82
= 7 3727
imp 3741 82
all 3742
imp 3743 82
+ 3732 5
= 120 3745
imp 3746 82
all 3747
imp 3748 82
imp 3749 82
imp 3744 3750
imp 3751 82
imp 3752 97
imp 3740 3753
all 3754
= 424 295
imp 3756 82
all 3757
imp 3758 82
imp 3759 82
imp 293 3760
imp 3761 82
= 424 307
imp 3763 82
all 3764
imp 3765 82
imp 3766 82
imp 306 3767
imp 3768 82
imp 3769 97
imp 3762 3770
all 3771
all 3772
all 3773
spec 320 5 1884
spec 3774 1 3775
spec 318 0 3776
spec 3755 17 3777
spec 3725 322 3778
mp 379 3779 1884
mp 339 3780 1884
intro 3781
mp 379 1884 1884
intro 3783
intro 3784
mp 381 1884 3785
intro 3786
dne 3787
mp 379 3782 3788
intro 3789
mp 366 1884 1884
intro 3791
intro 3792
mp 381 1884 3793
intro 3794
dne 3795
mp 366 3790 3796
intro 3797
mp 382 1884 1884
intro 3799
intro 3800
mp 384 1884 3801
intro 3802
dne 3803
mp 382 3798 3804
intro 3805
mp 384 1884 3297
intro 3807
dne 3808
mp 339 3806 3809
intro 3810
mp 385 3811 1884
mp 3698 1884 3812
intro 3813
gen 3814
mp 387 1884 3815
intro 3816
dne 3817
mp 3697 1884 3818
intro 3819
gen 3820
mp 390 1884 3821
intro 3822
dne 3823
intro 3824
gen 3825
mp 394 3696 3826
intro 3827
+ 3323 17
= 3829 206
imp 3830 82
all 3831
imp 3832 82
imp 3833 82
imp 293 3834
imp 3835 82
* 204 206
s 3837
= 367 3838
imp 3839 82
all 3840
imp 3841 82
* 3838 1
+ 3843 105
= 3844 424
imp 3845 82
all 3846
imp 3847 82
imp 3848 82
imp 3842 3849
imp 3850 82
= 7 3838
imp 3852 82
all 3853
imp 3854 82
+ 3843 5
= 3856 424
imp 3857 82
all 3858
imp 3859 82
imp 3860 82
imp 3855 3861
imp 3862 82
imp 3863 2549
imp 3851 3864
* 207 424
s 3866
= 153 3867
imp 3868 82
all 3869
imp 3870 82
* 3867 1
+ 3872 17
= 3873 461
imp 3874 82
all 3875
imp 3876 82
imp 3877 82
imp 3871 3878
imp 3879 82
= 7 3867
imp 3881 82
all 3882
imp 3883 82
+ 3872 5
= 3885 461
imp 3886 82
all 3887
imp 3888 82
imp 3889 82
imp 3884 3890
imp 3891 82
imp 3892 97
imp 3880 3893
all 3894
= 233 628
imp 3896 82
all 3897
imp 3898 82
imp 3899 82
imp 231 3900
imp 3901 82
= 245 628
imp 3903 82
all 3904
imp 3905 82
imp 3906 82
imp 244 3907
imp 3908 82
imp 3909 97
imp 3902 3910
all 3911
all 3912
spec 257 120 1884
spec 3913 259 3914
spec 3895 5 3915
spec 3865 1 3916
* 1 3838
+ 3918 5
= 424 3919
imp 3920 82
all 3921
imp 3922 82
imp 3923 82
imp 3855 3924
imp 3925 82
imp 3926 3863
* 3000 1
+ 3928 5
= 3929 461
imp 3930 82
all 3931
imp 3932 82
imp 3933 82
imp 3004 3934
imp 3935 82
imp 3013 3936
all 3937
= 628 266
imp 3939 82
all 3940
imp 3941 82
imp 3942 82
imp 264 3943
imp 3944 82
= 275 628
imp 3946 82
all 3947
imp 3948 82
imp 3949 82
imp 264 3950
imp 3951 82
imp 3945 3952
all 3953
all 3954
spec 286 120 1884
spec 3955 105 3956
spec 3938 17 3957
spec 3927 5 3958
mp 302 3959 1884
mp 3836 3917 3960
spec 3927 1 3958
mp 314 3962 1884
mp 3348 3961 3963
intro 3964
intro 3965
gen 3966
gen 3967
gen 3968
gen 3969
gen 3970
mp 321 3828 3971
intro 3972
mp 272 1884 3413
intro 3974
dne 3975
mp 264 1884 3976
mp 270 1884 1884
intro 3978
intro 3979
mp 272 1884 3980
intro 3981
dne 3982
spec 3831 1 1884
= 3426 1
subst 2202 120 266 1884 2346
subst 3985 266 120 3986 3433
mp 276 3984 3987
intro 3988
mp 3833 1884 3989
intro 3990
gen 3991
mp 269 3983 3992
intro 3993
dne 3994
mp 279 3977 3995
intro 3996
intro 3997
gen 3998
gen 3999
gen 4000
gen 4001
mp 287 3973 4002
intro 4003
imp 217 82
all 4005
= 213 3588
+ 1 105
= 2321 4008
= 120 105
imp 4009 4010
spec 2330 17 2331
spec 4011 212 4012
+ 2743 120
= 4014 1
+ 2729 105
+ 2743 105
= 4016 4017
= 1 17
= 8 105
imp 4020 82
all 4021
imp 4022 82
imp 4023 2549
imp 114 4024
spec 195 5 1884
spec 4025 1 4026
= 367 207
imp 4028 82
all 4029
imp 4030 82
= 205 425
imp 4032 82
all 4033
imp 4034 82
+ 469 105
= 4036 424
+ 2729 120
= 4038 424
imp 4039 180
imp 4037 4040
imp 4035 4041
= 561 536
imp 4043 82
all 4044
imp 4045 82
+ 636 120
= 4047 461
* 425 1
+ 4049 206
= 4050 461
imp 4051 180
imp 4048 4052
imp 4046 4053
all 4054
= 3217 738
imp 4056 82
all 4057
imp 4058 82
+ 820 206
= 4060 628
* 536 1
+ 4062 17
= 4063 628
imp 4064 180
imp 4061 4065
imp 4059 4066
all 4067
all 4068
= 205 703
imp 4070 82
all 4071
imp 4072 82
+ 739 105
= 4074 549
* 738 1
+ 4076 17
= 4077 549
imp 4078 180
imp 4075 4079
imp 4073 4080
all 4081
all 4082
all 4083
= 213 551
= 216 551
imp 4086 180
imp 4085 4087
imp 211 4088
all 4089
all 4090
all 4091
all 4092
spec 225 206 1884
spec 4093 120 4094
spec 4084 17 4095
spec 4069 105 4096
spec 4055 1 4097
spec 4042 5 4098
mp 4031 4099 1884
mp 217 4100 1884
mp 214 4101 1884
mp 101 4027 4102
= 561 425
imp 4104 82
all 4105
imp 4106 82
= 4014 424
= 4016 424
imp 4109 4023
imp 4108 4110
imp 4107 4111
= 3217 536
imp 4113 82
all 4114
imp 4115 82
+ 636 206
= 4117 461
+ 4049 120
= 4119 461
imp 4120 180
imp 4118 4121
imp 4116 4122
all 4123
= 537 738
imp 4125 82
all 4126
imp 4127 82
+ 820 424
= 4129 628
imp 4130 4065
imp 4128 4131
all 4132
all 4133
spec 4084 105 4095
spec 4134 17 4135
spec 4124 5 4136
spec 4112 1 4137
mp 211 4138 1884
mp 214 4139 1884
mp 217 4140 1884
mp 180 4103 4141
refl 5
law 4143
subst 4019 5 1 4142 4144
subst 2550 1 5 4145 2554
refl 3588
law 4147
subst 4018 5 1 4146 4148
= 1 4036
refl 216
law 4151
subst 4150 216 206 1884 4152
subst 2186 216 3588 4149 4153
subst 4015 206 3588 4154 1884
mp 4007 4013 4155
mp 2741 1884 4156
intro 4157
gen 4158
mp 4006 1884 4159
intro 4160
dne 4161
mp 37 1884 4162
intro 4163
gen 4164
mp 236 1884 4165
intro 4166
dne 4167
intro 4168
mp 249 1884 1884
intro 4170
intro 4171
mp 251 1884 4172
intro 4173
dne 4174
mp 249 4169 4175
intro 4176
mp 251 1884 3672
intro 4178
dne 4179
mp 244 4177 4180
intro 4181
mp 252 4182 1884
intro 4183
mp 237 1884 1884
intro 4185
intro 4186
mp 239 1884 4187
intro 4188
dne 4189
mp 237 4184 4190
intro 4191
mp 231 1884 1884
intro 4193
intro 4194
mp 239 1884 4195
intro 4196
dne 4197
mp 231 4192 4198
intro 4199
mp 240 4200 1884
intro 4201
intro 4202
gen 4203
gen 4204
gen 4205
gen 4206
mp 258 4004 4207
intro 4208
s 4014
+ 4210 1
= 4211 4014
imp 4212 82
all 4213
imp 4214 82
spec 165 213 1884
+ 4036 1
= 4217 4014
imp 4218 82
all 4219
imp 4220 82
= 4211 4036
imp 4222 82
all 4223
imp 4224 82
+ 3222 206
s 4226
+ 4227 1
* 425 17
+ 4229 120
= 4228 4230
imp 4231 82
all 4232
imp 4233 82
+ 4230 1
= 4235 5
imp 4236 82
all 4237
imp 4238 82
= 4228 5
imp 4240 82
all 4241
imp 4242 82
imp 4239 4243
imp 4234 4244
* 536 120
+ 4246 424
s 4247
+ 4248 1
= 4249 17
imp 4250 82
all 4251
imp 4252 82
= 4249 5
imp 4254 82
all 4255
imp 4256 82
imp 101 4257
imp 4253 4258
all 4259
s 213
spec 118 4261 1884
spec 4260 216 4262
spec 4245 213 4263
+ 2743 207
+ 4265 1
= 4266 4036
imp 4267 82
all 4268
imp 4269 82
= 4211 4265
imp 4271 82
all 4272
imp 4273 82
+ 3222 425
= 4228 4275
imp 4276 82
all 4277
imp 4278 82
+ 4275 1
= 4280 5
imp 4281 82
all 4282
imp 4283 82
imp 4284 4243
imp 4279 4285
spec 4260 3628 4262
spec 4286 216 4287
+ 2743 204
+ 4289 1
= 4290 4265
imp 4291 82
all 4292
imp 4293 82
= 4211 4289
imp 4295 82
all 4296
imp 4297 82
+ 3222 207
= 4228 4299
imp 4300 82
all 4301
imp 4302 82
+ 4299 1
= 4304 5
imp 4305 82
all 4306
imp 4307 82
imp 4308 4243
imp 4303 4309
+ 212 227
spec 4260 4311 4262
spec 4310 3628 4312
= 4261 4311
= 4210 1
imp 4315 4243
spec 103 4261 1884
spec 4316 4311 4317
= 1 4289
addS 212 105
law 4320
refl 4311
law 4322
subst 4319 4311 4261 4321 4323
mp 4314 4318 4324
mp 4298 4313 4325
+ 2743 1
= 4327 2743
imp 4328 82
all 4329
imp 4330 82
+ 3222 1
= 4332 3222
imp 4333 82
all 4334
imp 4335 82
= 561 5
imp 4337 82
all 4338
imp 4339 82
+ 3222 5
= 4304 4341
imp 4342 82
all 4343
imp 4344 82
imp 4340 4345
imp 4336 4346
+ 4246 1
= 4348 4246
imp 4349 82
all 4350
imp 4351 82
+ 4246 17
+ 4353 1
+ 4246 5
= 4354 4355
imp 4356 82
all 4357
imp 4358 82
imp 101 4359
imp 4352 4360
all 4361
* 738 206
+ 4363 1
= 4364 105
imp 4365 82
all 4366
imp 4367 82
+ 4363 17
+ 4369 1
= 4370 128
imp 4371 82
all 4372
imp 4373 82
imp 101 4374
imp 4368 4375
all 4376
all 4377
spec 137 212 1884
spec 4378 212 4379
spec 4362 227 4380
spec 4347 204 4381
spec 85 212 1884
mp 4331 4382 4383
mp 211 4384 1884
mp 4294 4326 4385
mp 4274 4288 4386
+ 469 1
= 4388 4036
imp 4389 82
all 4390
imp 4391 82
= 4266 469
imp 4393 82
all 4394
imp 4395 82
= 4280 4229
imp 4397 82
all 4398
imp 4399 82
+ 4229 1
= 4401 5
imp 4402 82
all 4403
imp 4404 82
imp 4405 4284
imp 4400 4406
+ 4246 536
+ 4408 1
= 4409 17
imp 4410 82
all 4411
imp 4412 82
= 4409 5
imp 4414 82
all 4415
imp 4416 82
imp 101 4417
imp 4413 4418
all 4419
spec 118 3628 1884
spec 4420 215 4421
spec 4407 216 4422
* 207 152
+ 4424 1
= 4425 469
imp 4426 82
all 4427
imp 4428 82
= 4266 4424
imp 4430 82
all 4431
imp 4432 82
* 425 227
= 4280 4434
imp 4435 82
all 4436
imp 4437 82
+ 4434 1
= 4439 5
imp 4440 82
all 4441
imp 4442 82
imp 4443 4284
imp 4438 4444
spec 4420 3624 4421
spec 4445 215 4446
= 3628 3624
= 4265 1
imp 4449 4284
spec 103 3628 1884
spec 4450 3624 4451
= 1 4424
mulS 204 5
law 4454
refl 3624
law 4456
subst 4453 3624 3628 4455 4457
mp 4448 4452 4458
mp 4433 4447 4459
= 4439 636
imp 4461 82
all 4462
imp 4463 82
imp 3049 4464
imp 3221 4465
= 537 536
imp 4467 82
all 4468
imp 4469 82
* 536 17
+ 4471 1
= 4472 820
imp 4473 82
all 4474
imp 4475 82
imp 101 4476
imp 4470 4477
all 4478
= 2137 105
imp 4480 82
all 4481
imp 4482 82
* 738 17
+ 4484 1
= 4485 141
imp 4486 82
all 4487
imp 4488 82
imp 101 4489
imp 4483 4490
all 4491
all 4492
spec 150 204 1884
spec 4493 204 4494
spec 4479 6 4495
spec 4466 1 4496
mp 3216 4497 3256
mp 188 4498 1884
mp 4429 4460 4499
mp 4396 4423 4500
= 216 216
spec 4390 17 1884
mp 4502 4503 4152
intro 4504
mp 4392 4501 4505
mp 4270 4387 4506
mp 4225 4264 4507
= 216 213
= 4036 1
imp 4510 4239
spec 103 216 1884
spec 4511 213 4512
= 1 4014
refl 213
law 4515
subst 4514 213 206 1884 4516
subst 4510 206 213 4517 1884
mp 4509 4513 4518
mp 4221 4508 4519
mp 4215 4216 4520
intro 4521
imp 180 82
spec 202 1 1884
spec 201 5 4524
mp 4523 4525 1884
mp 188 4522 4526
intro 4527
dne 4528
intro 4529
intro 4530
intro 4531
gen 4532
gen 4533
gen 4534
gen 4535
gen 4536
gen 4537
mp 226 4209 4538
intro 4539
imp 2550 82
spec 191 1 1884
spec 190 5 4542
imp 114 82
imp 4544 4023
spec 182 5 1884
spec 4545 1 4546
mp 176 4547 1884
mp 180 4543 4548
imp 2549 114
spec 103 5 1884
spec 4550 1 4551
subst 2550 1 5 1884 2554
mp 97 4552 4553
mp 101 1884 4554
intro 4555
mp 4541 4549 4556
intro 4557
gen 4558
gen 4559
mp 203 4540 4560
intro 4561
= 153 17
imp 4563 82
all 4564
imp 4565 82
spec 165 5 1884
= 367 17
imp 4568 82
all 4569
imp 4570 82
imp 101 3049
imp 4571 4572
spec 3062 1 3063
spec 4573 5 4574
imp 2549 82
imp 4576 3049
imp 114 4577
spec 191 5 1884
spec 4578 1 4579
mp 101 4580 1884
mp 184 4581 1884
mp 188 4575 4582
mp 180 4583 1884
mp 4566 4567 4584
intro 4585
dne 4586
intro 4587
intro 4588
gen 4589
gen 4590
mp 196 4562 4591
intro 4592
spec 174 1 1884
mp 168 4594 1884
= 205 105
imp 4596 82
all 4597
imp 4598 82
spec 4597 1 1884
+ 204 5
= 4601 1
= 1 126
refl 128
law 4604
subst 4603 128 17 1884 4605
subst 2745 17 128 4606 2753
= 4601 121
subst 4019 5 169 1884 4144
+ 322 4008
+ 105 169
+ 120 6
= 1 4612
= 4612 1
+ 105 395
+ 322 5
+ 120 4616
= 4617 1
+ 322 106
+ 120 5
+ 322 4620
= 4621 395
= 121 2321
spec 15 105 1884
spec 4623 1 4624
refl 4619
law 4626
subst 4622 106 4008 4625 4627
+ 120 395
+ 322 121
= 4629 4630
+ 206 8
+ 5 896
= 4632 4633
all 4634
spec 34 105 1884
spec 4635 322 4636
spec 4631 1 4637
subst 4618 4619 4610 4628 4638
= 4612 121
= 6 1
+ 1 322
spec 15 1 1884
spec 14 322 4643
+ 5 322
= 1 4645
= 4645 1
+ 1 0
s 4648
+ 5 0
s 4650
= 4651 169
add0 1
law 4653
refl 4649
law 4655
subst 4652 4648 1 4654 4656
addS 1 0
law 4658
subst 4647 4649 169 4657 4659
refl 4642
law 4661
subst 4646 4642 169 4660 4662
subst 4641 4642 395 4644 4663
refl 4611
law 4665
subst 4640 169 395 4664 4666
subst 4614 4615 4610 4639 4667
subst 4613 4611 4610 4668 4666
+ 322 105
+ 4670 1
+ 322 120
+ 4672 5
= 4673 1
+ 4672 1
= 4675 4630
+ 4616 1
+ 322 8
= 4677 4678
all 4679
spec 23 322 1884
spec 4680 105 4681
spec 4676 1 4682
subst 4674 4619 4610 4628 4683
= 4601 13
= 204 1
+ 105 322
spec 4623 322 4624
+ 120 322
= 1 4689
= 4689 1
+ 105 0
s 4692
+ 120 0
s 4694
= 4695 169
add0 105
law 4697
refl 4693
law 4699
subst 4696 4692 105 4698 4700
addS 105 0
law 4702
subst 4691 4693 227 4701 4703
refl 4687
law 4705
subst 4690 4687 227 4704 4706
subst 4686 4687 4670 4688 4707
refl 367
law 4709
subst 4685 227 4670 4708 4710
subst 4602 4671 4610 4684 4711
subst 4602 4610 4611 4669 4712
subst 4608 169 5 4609 4713
subst 4602 128 17 4607 4714
mp 4568 4600 4715
intro 4716
mp 4599 1884 4717
intro 4718
gen 4719
mp 172 4595 4720
intro 4721
dne 4722
mp 4571 1884 4723
intro 4724
= 105 106
subst 2550 1 0 1884 2554
= 1 4692
+ 17 0
add0 17
law 4730
refl 4729
law 4732
subst 4728 4729 17 4731 4733
subst 4726 0 1 4727 4734
subst 3723 25 5 1884 4735
mp 37 1884 4736
intro 4737
dne 4738
mp 4571 1884 4739
intro 4740
mp 168 4725 4741
intro 4742
dne 4743
mp 4571 1884 4744
intro 4745
gen 4746
mp 100 1884 4747
intro 4748
dne 4749
intro 4750
intro 4751
gen 4752
gen 4753
mp 192 4593 4754
intro 4755
imp 188 82
= 8 152
imp 4758 82
all 4759
imp 4760 82
imp 4757 4761
all 4762
imp 182 4763
all 4764
imp 90 82
= 8 0
imp 4767 82
all 4768
imp 4769 82
imp 4766 4770
all 4771
ind 182
mp 90 1884 3692
intro 4774
dne 4775
intro 4776
gen 4777
mp 4772 4773 4778
= 25 227
imp 4780 82
all 4781
imp 4782 82
= 8 204
imp 4784 82
all 4785
imp 4786 82
spec 159 1 1884
spec 158 17 4788
= 121 5
imp 4790 82
all 4791
imp 4792 82
imp 4793 82
= 8 120
imp 4795 82
all 4796
imp 4797 82
imp 4794 4798
spec 4799 1 1884
= 205 6
imp 4801 82
all 4802
imp 4803 82
imp 4793 4804
spec 159 17 1884
spec 4805 1 4806
mp 114 4807 1884
subst 3059 169 5 4609 4808
mp 4571 1884 4809
intro 4810
mp 4544 4800 4811
mp 4023 4789 4812
subst 4787 169 5 4609 4813
mp 4783 1884 4814
intro 4815
gen 4816
mp 172 4595 4817
intro 4818
dne 4819
mp 4761 1884 4820
intro 4821
= 8 227
imp 4823 82
all 4824
imp 4825 82
spec 90 6 1884
subst 4826 0 1 4727 4827
mp 4761 1884 4828
intro 4829
mp 168 4822 4830
intro 4831
dne 4832
intro 4833
gen 4834
intro 4835
gen 4836
mp 4765 4779 4837
mp 183 4756 4838
intro 4839
= 169 0
imp 4841 82
= 6 169
imp 4843 82
all 4844
imp 4845 82
imp 4842 4846
imp 174 4847
all 4848
= 0 0
imp 4850 82
= 0 169
imp 4852 82
all 4853
imp 4854 82
imp 4851 4855
ind 174
refl 0
law 4858
mp 4850 1884 4859
intro 4860
dne 4861
intro 4862
mp 4856 4857 4863
= 169 169
spec 4844 1 1884
refl 169
law 4867
mp 4865 4866 4868
intro 4869
intro 4870
intro 4871
gen 4872
mp 4849 4864 4873
mp 175 4840 4874
intro 4875
nz 1
law 4877
+ 5 169
= 4879 4650
+ 1 6
= 4881 4648
= 6 0
imp 4882 4883
+ 1 152
= 4885 13
= 152 5
imp 4886 4887
all 4888
spec 46 169 1884
spec 4889 0 4890
spec 4884 5 4891
+ 17 6
= 4893 1
+ 152 5
= 4895 1
= 1 4729
add0 5
law 4898
refl 4650
law 4900
subst 4897 4650 5 4899 4901
subst 4896 5 4650 4902 1884
+ 322 13
= 1 4895
+ 322 17
+ 4906 5
= 4907 1
+ 322 18
= 4909 395
= 25 42
spec 15 5 1884
spec 4911 1 4912
refl 4678
law 4914
subst 4910 8 13 4913 4915
+ 4906 1
+ 322 25
= 4917 4918
spec 4680 5 4681
spec 4919 1 4920
subst 4908 4678 4904 4916 4921
= 4895 13
spec 4911 322 4912
+ 17 322
= 1 4925
= 4925 1
s 4729
= 4928 169
refl 4651
law 4930
subst 4929 4650 5 4899 4931
addS 5 0
law 4933
subst 4927 4651 6 4932 4934
refl 4645
law 4936
subst 4926 4645 6 4935 4937
subst 3568 4645 4616 4924 4938
refl 7
law 4940
subst 4923 6 4616 4939 4941
subst 4896 4677 4904 4922 4942
subst 4905 7 4904 4943 4941
+ 5 395
+ 17 4616
= 4946 1
+ 17 395
= 4948 4918
+ 105 8
+ 5 106
= 4950 4951
all 4952
spec 34 5 1884
spec 4953 322 4954
spec 4949 1 4955
subst 4947 4678 4904 4916 4956
= 4893 25
refl 4879
law 4959
subst 4958 169 395 4664 4960
subst 4894 4945 4904 4957 4961
subst 4894 4904 7 4944 4962
subst 4894 7 4650 4903 4963
mp 4880 4892 4964
mp 4841 4878 4965
mp 82 1884 4966
intro 4967
gen 4968
mp 163 1884 4969
intro 4970
dne 4971
intro 4972
gen 4973
mp 166 4876 4974
intro 4975
= 367 152
imp 4977 82
all 4978
imp 4979 82
spec 4978 1 1884
+ 227 5
= 4982 169
= 1 128
refl 25
law 4985
subst 4984 25 5 1884 4986
subst 4019 5 25 4987 4144
= 4982 1
+ 322 42
s 25
s 128
= 1 4992
= 4992 1
+ 42 322
+ 5 105
+ 4996 322
= 4997 1
+ 1 4906
= 4945 4678
spec 34 1 1884
spec 33 322 5001
spec 5000 17 5002
+ 1 4925
+ 5 4687
= 5005 8
= 106 4008
spec 15 17 1884
spec 5007 322 5008
refl 5004
law 5010
subst 5006 4925 4906 5009 5011
+ 4996 1
= 5013 4951
spec 23 1 1884
spec 22 17 5015
spec 5014 322 5016
subst 4998 5004 4999 5012 5017
subst 4998 4999 4990 5003 5018
s 42
= 1 4997
+ 42 0
s 5022
+ 4996 0
s 5024
= 5025 169
add0 42
law 5027
refl 5023
law 5029
subst 5026 5022 42 5028 5030
addS 42 0
law 5032
subst 4998 5023 5020 5031 5033
refl 4995
law 5035
subst 5021 4995 5020 5034 5036
= 4992 169
spec 5007 1 5008
refl 4991
law 5040
subst 5038 25 42 5039 5041
subst 4994 5020 4995 5037 5042
subst 4994 4995 4990 5019 5043
subst 4993 4991 4990 5044 5041
+ 4670 5
= 5046 1
+ 322 128
= 5048 395
refl 4918
law 5050
subst 5049 25 42 5039 5051
= 4671 4619
spec 4680 17 4681
spec 5053 1 5054
subst 5047 4918 4990 5052 5055
= 4982 13
= 227 1
= 1 4687
= 4687 1
= 4693 169
refl 4928
law 5062
subst 5061 4729 17 4731 5063
addS 17 0
law 5065
subst 5060 4928 152 5064 5066
refl 4925
law 5068
subst 5059 4925 152 5067 5069
subst 5058 4925 4906 5009 5070
refl 153
law 5072
subst 5057 152 4906 5071 5073
subst 4989 4917 4990 5056 5074
subst 4989 4990 4991 5045 5075
subst 4983 25 5 4988 5076
mp 154 4981 5077
intro 5078
mp 4980 1884 5079
intro 5080
gen 5081
mp 100 1884 5082
intro 5083
dne 5084
intro 5085
gen 5086
gen 5087
mp 160 4976 5088
intro 5089
* 206 105
+ 5091 1
= 5092 139
imp 5093 82
all 5094
imp 5095 82
* 424 120
+ 5097 1
= 5098 5091
imp 5099 82
all 5100
imp 5101 82
+ 1941 1963
+ 5091 5103
= 5104 139
spec 5100 5103 1884
+ 1943 57
+ 5097 5107
= 5108 1925
+ 206 5
+ 424 17
= 1 5111
refl 5110
law 5113
subst 5112 5110 120 1884 5114
subst 2202 120 5110 5115 2346
* 5111 5
+ 1943 5117
+ 5097 5118
* 5111 1
= 5119 5120
= 1 4620
refl 106
law 5123
subst 5122 106 17 1884 5124
subst 2745 17 106 5125 2753
= 5119 1
* 105 206
+ 1941 5128
+ 2133 5129
+ 57 5130
* 5110 106
* 5111 4620
= 1 5133
= 5133 1
+ 5 206
* 5136 4008
+ 17 424
+ 5 120
* 5138 5139
= 5140 1
+ 57 1941
+ 2133 5128
+ 5142 5143
+ 787 1943
* 5 424
* 120 424
+ 5146 5147
+ 5145 5148
= 5149 1
+ 1941 5143
+ 57 5151
+ 1943 5148
+ 787 5153
+ 787 1
= 5154 5155
+ 5146 1
+ 1943 5157
+ 1943 1
+ 5146 5159
= 5158 5160
+ 5128 8
+ 5128 1
+ 5 5163
= 5162 5164
all 5165
spec 34 1941 1884
spec 5166 2133 5167
spec 5161 5128 5168
refl 5152
law 5170
subst 5156 5151 5130 5169 5171
+ 5145 1
+ 787 5159
= 5173 5174
+ 1905 5
+ 5176 1
+ 1905 8
= 5177 5178
all 5179
spec 23 57 1884
spec 5180 1941 5181
spec 5175 5143 5182
subst 5150 5152 5131 5172 5183
* 5 4008
* 206 4008
+ 5185 5186
* 17 5139
* 424 5139
+ 5188 5189
= 5190 1
+ 5142 5186
+ 5145 5189
= 5193 5173
= 5189 1
* 206 1
+ 5196 5091
* 424 5
+ 5198 5097
= 5199 1
+ 2133 5091
+ 5146 5097
= 5202 5157
* 424 1
* 1 424
= 5204 5205
spec 59 206 1884
spec 5206 105 5207
refl 5201
law 5209
subst 5203 5091 5128 5208 5210
+ 1 5097
= 5199 5212
spec 5206 1 5207
refl 5197
law 5215
subst 5213 5196 2133 5214 5216
subst 5200 5201 5143 5211 5217
* 424 8
+ 5198 5204
= 5219 5220
* 461 8
* 461 5
* 461 1
+ 5223 5224
= 5222 5225
all 5226
spec 67 206 1884
spec 5227 1 5228
spec 5221 105 5229
subst 5195 5197 5143 5218 5230
refl 5192
law 5232
subst 5194 5186 5143 5231 5233
+ 1 5189
= 5190 5235
= 5188 1
+ 52 1941
+ 62 1943
+ 1 1943
= 5239 5240
= 63 1977
spec 59 5 1884
spec 5242 1 5243
refl 5238
law 5245
subst 5241 52 57 5244 5246
* 105 8
+ 141 1910
= 5248 5249
all 5250
spec 67 5 1884
spec 5251 1 5252
spec 65 105 5253
subst 5237 5238 5142 5247 5254
refl 5187
law 5256
subst 5236 5185 5142 5255 5257
subst 5191 5192 5144 5234 5258
* 5138 1
+ 63 5204
= 5260 5261
* 128 1
+ 1910 52
= 5263 5264
all 5265
spec 73 5 1884
spec 5266 206 5267
spec 5262 4008 5268
subst 5141 5187 5144 5259 5269
subst 5141 5144 5131 5184 5270
* 5136 106
* 5138 4620
= 5273 5260
refl 5272
law 5275
subst 5274 106 4008 4625 5276
* 1 4620
= 5133 5278
spec 1895 5 1896
refl 5132
law 5281
subst 5279 5110 5136 5280 5282
subst 5135 5272 5137 5277 5283
subst 5135 5137 5131 5271 5284
subst 5134 5132 5131 5285 5282
+ 2133 1941
+ 57 5287
+ 5128 5288
+ 5146 1943
+ 787 5290
+ 5147 5291
= 5292 1
+ 5128 5287
+ 57 5294
+ 5147 5290
+ 787 5296
= 5297 5155
= 5296 1
+ 5128 1941
+ 2133 5300
+ 5147 1943
+ 5146 5302
= 5303 5157
+ 5147 1
+ 1 5147
= 5305 5306
spec 15 5128 1884
spec 5307 1941 5308
refl 5301
law 5310
subst 5304 5300 5129 5309 5311
+ 5147 5157
+ 5146 5305
= 5313 5314
* 206 461
+ 5316 8
+ 5316 1
+ 5 5318
= 5317 5319
all 5320
spec 34 5128 1884
spec 5321 2133 5322
spec 5315 1941 5323
subst 5299 5301 5130 5312 5324
refl 5295
law 5326
subst 5298 5294 5130 5325 5327
+ 5147 5155
+ 787 5305
= 5329 5330
spec 5321 57 5322
spec 5331 5287 5332
subst 5293 5295 5131 5328 5333
* 5110 1
+ 1941 5335
+ 5128 5336
+ 5147 5118
= 5338 5305
= 5118 1
+ 57 2133
+ 1941 5341
+ 787 5146
+ 1943 5343
= 5344 1
+ 1941 2133
+ 57 5346
+ 1943 5146
+ 787 5348
= 5349 5155
= 5159 5240
spec 15 1941 1884
spec 5351 2133 5352
refl 5347
law 5354
subst 5350 5346 5287 5353 5355
+ 1943 5155
= 5357 5174
spec 5166 57 5167
spec 5358 2133 5359
subst 5345 5347 5288 5356 5360
= 5118 5159
= 5117 1
* 5136 1
* 5138 5
= 5365 1
+ 52 5196
+ 62 5198
= 5368 1
+ 57 5196
+ 787 5198
= 5371 5155
refl 5370
law 5373
subst 5372 5196 2133 5214 5374
+ 1 5198
= 5368 5376
refl 5367
law 5378
subst 5377 52 57 5244 5379
subst 5369 5370 5341 5375 5380
spec 5262 1 5268
subst 5366 5367 5341 5381 5382
= 5117 57
refl 5335
law 5385
subst 5384 5110 5136 5280 5386
subst 5363 5364 5341 5383 5387
refl 5336
law 5389
subst 5362 5335 5341 5388 5390
subst 5340 5342 5288 5361 5391
refl 5337
law 5393
subst 5339 5336 5288 5392 5394
+ 1 5118
= 5119 5396
+ 5091 5336
refl 5398
law 5399
subst 5397 5091 5128 5208 5400
subst 5127 5337 5289 5395 5401
subst 5127 5289 5131 5334 5402
subst 5127 5131 5132 5286 5403
subst 5121 106 17 5126 5404
subst 5109 5110 120 5116 5405
mp 5105 5106 5406
intro 5407
mp 5102 1884 5408
intro 5409
gen 5410
mp 109 1884 5411
intro 5412
dne 5413
mp 5096 1884 5414
intro 5415
gen 5416
mp 124 1884 5417
intro 5418
dne 5419
intro 5420
intro 5421
gen 5422
gen 5423
gen 5424
gen 5425
mp 151 5090 5426
intro 5427
+ 693 1
= 5429 126
imp 5430 82
all 5431
imp 5432 82
+ 424 120
+ 5434 1
= 5435 693
imp 5436 82
all 5437
imp 5438 82
+ 693 8
= 5440 126
spec 5437 8 1884
+ 5434 18
= 5443 4008
+ 5111 1
= 5443 5445
= 5443 1
+ 105 206
+ 5 5448
+ 1 5449
+ 5110 106
+ 5111 4620
= 1 5452
= 5452 1
+ 5136 4008
+ 5138 5139
= 5456 1
+ 1 5448
+ 5 5458
spec 4953 1 4954
spec 32 5448 5460
+ 206 4008
+ 5 5462
+ 424 5139
+ 17 5464
= 5465 25
= 5464 1
+ 1 693
+ 5 5434
= 5469 8
spec 1895 105 1896
refl 5468
law 5472
subst 5470 693 5448 5471 5473
+ 424 8
+ 5 544
= 5475 5476
+ 461 8
+ 5 1153
= 5478 5479
all 5480
spec 34 206 1884
spec 5481 1 5482
spec 5477 105 5483
subst 5467 5468 5458 5474 5484
refl 5463
law 5486
subst 5466 5462 5458 5485 5487
+ 5138 1
+ 17 544
= 5489 5490
+ 128 1
= 5492 4950
all 5493
spec 23 5 1884
spec 5494 206 5495
spec 5491 4008 5496
subst 5457 5463 5459 5488 5497
subst 5457 5459 5450 5461 5498
+ 5136 106
+ 5138 4620
= 5501 5489
refl 5500
law 5503
subst 5502 106 4008 4625 5504
+ 1 4620
= 5452 5506
refl 5451
law 5508
subst 5507 5110 5136 5280 5509
subst 5454 5500 5455 5505 5510
subst 5454 5455 5450 5499 5511
subst 5453 5451 5450 5512 5509
+ 5448 13
+ 120 424
+ 5 17
+ 5515 5516
= 5517 1
+ 1 5136
+ 105 5519
+ 5 5138
+ 120 5521
= 5522 1
+ 105 5136
+ 1 5524
+ 120 5138
+ 5 5526
= 5527 8
+ 120 25
+ 17 121
= 5529 5530
spec 4635 5 4636
spec 5531 206 5532
refl 5525
law 5534
subst 5528 5524 5449 5533 5535
+ 120 8
+ 5 121
= 5537 5538
spec 4635 1 4636
spec 5539 5136 5540
subst 5523 5525 5450 5536 5541
+ 206 13
+ 105 5543
+ 424 5516
+ 120 5545
= 5546 121
= 5545 1
+ 1 5110
+ 5 5111
= 5550 8
refl 5549
law 5552
subst 5551 5110 5136 5280 5553
spec 5477 5 5483
subst 5548 5549 5519 5554 5555
refl 5544
law 5557
subst 5547 5543 5519 5556 5558
+ 5515 1
+ 120 544
= 5560 5561
+ 5110 1
= 5563 4632
all 5564
spec 23 105 1884
spec 5565 206 5566
spec 5562 13 5567
subst 5518 5544 5520 5559 5568
subst 5518 5520 5450 5542 5569
+ 5448 8
+ 5515 18
= 5572 5560
refl 5571
law 5574
subst 5573 8 13 4913 5575
+ 1 18
= 5443 5577
refl 5440
law 5579
subst 5578 693 5448 5471 5580
subst 5447 5571 5514 5576 5581
subst 5447 5514 5450 5570 5582
subst 5447 5450 5451 5513 5583
subst 5446 106 17 5126 5584
subst 5444 5110 120 5116 5585
mp 5441 5442 5586
intro 5587
mp 5439 1884 5588
intro 5589
gen 5590
mp 109 1884 5591
intro 5592
dne 5593
mp 5433 1884 5594
intro 5595
gen 5596
mp 124 1884 5597
intro 5598
dne 5599
intro 5600
intro 5601
gen 5602
gen 5603
gen 5604
gen 5605
mp 138 5428 5606
intro 5607
= 121 17
imp 5609 82
all 5610
imp 5611 82
= 896 105
imp 5613 82
all 5614
imp 5615 82
= 5537 17
spec 5614 8 1884
+ 206 18
= 5619 1
= 5619 13
= 1 120
+ 206 17
= 1 5623
refl 4620
law 5625
subst 5624 4620 105 1884 5626
refl 105
law 5628
subst 5622 105 4620 5627 5629
+ 1 5139
+ 4620 1
+ 5623 5
= 1 5633
= 5633 1
+ 5139 1
+ 17 206
+ 5637 5
= 5638 1
+ 5 2321
spec 32 120 5460
+ 17 5110
= 5642 25
= 896 2326
spec 15 120 1884
spec 5644 1 5645
refl 5538
law 5647
subst 5643 121 2321 5646 5648
+ 5637 1
+ 17 896
= 5650 5651
spec 5494 120 5495
spec 5652 1 5653
subst 5639 5538 5640 5649 5654
subst 5639 5640 5631 5641 5655
= 5633 13
spec 5644 5 5645
refl 5632
law 5659
subst 5657 4620 5139 5658 5660
subst 5635 5636 5631 5656 5661
subst 5634 5632 5631 5662 5660
+ 120 13
+ 206 5516
= 5665 1
+ 5 5623
= 5667 8
refl 5506
law 5669
subst 5668 4620 5139 5658 5670
all 5477
spec 34 120 1884
spec 5672 1 5673
spec 4634 5 5674
subst 5666 5506 5631 5671 5675
= 5619 896
refl 5537
law 5678
subst 5677 8 13 4913 5679
subst 5620 5664 5631 5676 5680
subst 5620 5631 5632 5663 5681
subst 5621 4620 105 5630 5682
subst 5620 106 17 5126 5683
mp 5617 5618 5684
intro 5685
mp 5616 1884 5686
intro 5687
gen 5688
mp 109 1884 5689
intro 5690
dne 5691
mp 5612 1884 5692
intro 5693
gen 5694
mp 109 1884 5695
intro 5696
dne 5697
intro 5698
intro 5699
gen 5700
gen 5701
gen 5702
mp 119 5608 5703
intro 5704
= 4650 1
spec 99 0 1884
= 4729 1
subst 5708 5 1 1884 4899
mp 5706 5707 5709
intro 5710
intro 5711
gen 5712
gen 5713
mp 104 5705 5714
intro 5715
= 4642 169
spec 93 322 1884
= 1 6
subst 5719 169 395 4664 4868
subst 4647 395 169 5720 4644
mp 5717 5718 5721
intro 5722
gen 5723
mp 96 5716 5724
intro 5725
spec 88 1 1884
spec 3 1 1884
mp 3 5727 5728
intro 5729
gen 5730
mp 91 5726 5731
intro 5732
= 4648 1
spec 83 0 1884
mp 5734 5735 4654
intro 5736
gen 5737
mp 86 5733 5738
intro 5739
* 62 169
* 5 169
* 17 5742
= 5741 5743
imp 77 5744
all 5745
* 52 0
* 1 0
* 5 5748
= 5747 5749
ind 77
* 62 0
= 5752 1
= 0 1
* 5 0
* 17 0
= 5756 63
= 1 5755
mul0 1
law 5759
refl 5748
law 5761
subst 5758 5748 0 5760 5762
refl 5755
law 5764
subst 5757 0 5748 5763 5765
= 1 5756
mul0 5
law 5768
subst 5767 5755 0 5769 5765
subst 5754 5755 5749 5766 5770
mul0 52
law 5772
subst 5753 0 5749 5771 5773
mp 5750 5751 5774
* 784 6
= 5776 1
+ 75 62
+ 1980 784
= 5779 1
+ 76 62
* 105 62
+ 5782 784
= 5783 1
+ 52 5
* 17 5785
+ 62 17
* 105 5787
= 5788 1910
* 17 6
= 1 5790
mulS 5 1
law 5792
refl 5742
law 5794
subst 5791 5742 5785 5793 5795
refl 5786
law 5797
subst 5789 5785 5742 5796 5798
= 1 5788
+ 62 1
* 105 5801
+ 5782 1910
= 5802 5803
* 120 8
+ 1949 1963
= 5805 5806
all 5807
spec 67 17 1884
spec 5808 52 5809
spec 5804 5 5810
subst 5800 5786 5781 5811 5798
subst 5784 5786 5743 5799 5812
+ 1 784
= 5779 5814
refl 5778
law 5816
subst 5815 75 76 1884 5817
subst 5780 5781 5743 5813 5818
mulS 62 1
law 5820
subst 5777 5778 5743 5819 5821
intro 5822
gen 5823
mp 5746 5775 5824
gen 5825
gen 5826
mp 80 5740 5827
intro 5828
+ 105 17
* 5830 5
= 5831 1
* 1 18
* 5 5830
= 5834 1
+ 1977 57
+ 1941 787
= 5837 1
+ 63 57
+ 141 787
+ 141 1
= 5840 5841
spec 59 1 1884
spec 58 5 5843
refl 5839
law 5845
subst 5842 57 52 5844 5846
+ 1 787
= 5837 5848
spec 58 17 5843
refl 5836
law 5851
subst 5849 1977 63 5850 5852
subst 5838 5839 70 5847 5853
* 5 106
+ 1941 52
= 5855 5856
spec 67 1 1884
spec 66 17 5858
spec 5857 5 5859
subst 5835 5836 70 5854 5860
* 5830 1
* 1 5830
= 5862 5863
spec 59 18 1884
spec 5864 1 5865
subst 5832 5833 70 5861 5866
gen 5867
gen 5868
gen 5869
mp 74 5829 5870
intro 5871
* 17 4879
* 17 169
+ 62 5874
= 5873 5875
imp 65 5876
all 5877
* 5 4648
+ 52 5755
= 5879 5880
ind 65
* 17 4650
= 5883 1
= 62 1
+ 52 0
+ 62 0
= 5887 5801
refl 5886
law 5889
subst 5888 0 5755 5770 5890
= 1 5887
add0 52
law 5893
subst 5892 5886 52 5894 5890
subst 5885 5886 5880 5891 5895
= 5883 63
refl 5879
law 5898
subst 5897 4648 1 4654 5899
subst 5884 52 5880 5896 5900
mp 5881 5882 5901
* 105 4893
= 5903 1
* 17 9
s 18
* 105 5906
= 5907 1
+ 61 17
* 105 18
+ 5910 105
= 5911 1
+ 64 17
+ 784 141
+ 5914 105
= 5915 1
+ 63 17
+ 62 5917
+ 141 105
+ 784 5919
+ 784 1
= 5920 5921
* 105 6
= 1 5923
mulS 17 1
law 5925
refl 5874
law 5927
subst 5924 5874 5917 5926 5928
refl 5918
law 5930
subst 5922 5917 5874 5929 5931
+ 5914 1
+ 784 5841
= 5933 5934
+ 780 5
+ 5936 1
+ 780 8
= 5937 5938
all 5939
spec 23 62 1884
spec 5940 63 5941
spec 5935 17 5942
subst 5916 5918 5875 5932 5943
= 5911 4008
refl 5909
law 5946
subst 5945 61 64 1884 5947
subst 5912 5913 5875 5944 5948
mulS 17 8
law 5950
subst 5908 5909 5875 5949 5951
= 5903 1910
addS 5 1
law 5954
refl 5873
law 5956
subst 5953 4879 9 5955 5957
subst 5904 5905 5875 5952 5958
intro 5959
gen 5960
mp 5878 5902 5961
gen 5962
gen 5963
mp 68 5872 5964
intro 5965
= 5742 3335
imp 58 5967
all 5968
= 5748 48
ind 58
= 5755 1
* 0 5
= 1 5973
spec 49 1 1884
refl 48
law 5976
subst 5974 48 0 5975 5977
subst 5972 0 48 5978 5760
mp 5970 5971 5979
= 5790 1
= 5787 1
+ 57 5
* 6 17
= 1 5984
spec 55 1 1884
spec 54 5 5986
refl 3335
law 5988
subst 5985 3335 5983 5987 5989
= 5787 42
refl 5785
law 5992
subst 5991 52 57 1884 5993
subst 5982 5983 3335 5990 5994
subst 5981 5785 3335 5995 5793
intro 5996
gen 5997
mp 5969 5980 5998
gen 5999
mp 60 5966 6000
intro 6001
* 6 169
+ 5742 169
= 6003 6004
imp 54 6005
all 6006
+ 5748 0
= 3493 6008
ind 54
= 3497 1
+ 5755 0
= 1 6012
add0 5748
law 6014
refl 6008
law 6016
subst 6013 6008 5748 6015 6017
subst 5754 5748 6008 6018 5763
subst 6011 0 6008 6019 3501
mp 6009 6010 6020
* 152 6
= 6022 1
+ 344 152
= 6024 1
+ 53 6
+ 62 5
+ 6027 152
= 6028 1
+ 53 5
s 6030
+ 6027 17
s 6032
= 6033 1
+ 5785 1
s 6035
+ 5787 5
s 6037
= 6038 1
+ 5785 169
+ 5787 6
= 6041 4881
refl 6040
law 6043
subst 6042 5785 5742 5796 6044
= 1 6041
addS 5785 1
law 6047
subst 6046 6040 6036 6048 6044
subst 6039 6040 6004 6045 6049
= 6033 169
+ 6027 1
+ 5801 5
= 6052 6053
+ 784 5
+ 6055 1
+ 5921 5
= 6056 6057
all 6058
spec 29 52 1884
spec 6059 1 6060
spec 6054 5 6061
refl 6031
law 6063
subst 6051 6030 6035 6062 6064
subst 6034 6036 6004 6050 6065
addS 53 5
law 6067
subst 6029 6031 6004 6066 6068
= 6024 4885
subst 6070 51 53 1884 3643
subst 6025 6026 6004 6069 6071
mulS 6 1
law 6073
subst 6023 3641 6004 6072 6074
intro 6075
gen 6076
mp 6007 6021 6077
gen 6078
mp 56 6002 6079
intro 6080
* 0 169
= 6082 0
imp 49 6083
all 6084
* 0 0
= 6086 0
ind 49
mul0 0
law 6089
mp 6087 6088 6090
* 0 6
= 6092 1
+ 48 0
+ 5973 0
= 6095 1
add0 48
law 6097
subst 6096 48 0 1884 6098
mulS 0 1
law 6100
subst 6093 6094 0 6099 6101
intro 6102
gen 6103
mp 6085 6091 6104
mp 50 6081 6105
intro 6106
= 106 25
imp 6108 2741
= 121 8
= 120 5
imp 6110 6111
all 6112
spec 40 17 1884
spec 6113 5 6114
spec 6109 1 6115
= 128 1
= 4996 1
spec 14 5 4643
subst 6118 13 8 6119 1884
subst 6117 42 8 6120 5039
mp 36 6116 6121
intro 6122
gen 6123
gen 6124
gen 6125
mp 47 6107 6126
intro 6127
+ 17 169
= 6129 4879
imp 6130 37
imp 38 6131
all 6132
= 4650 4648
imp 6134 97
ind 38
subst 5708 4648 1 4654 1884
subst 2549 4650 1 6137 4902
intro 6138
mp 6135 6136 6139
= 4991 9
inj 25 8
law 6142
+ 105 6
= 6144 1
subst 6145 4879 9 5955 1884
= 1 6144
addS 17 1
law 6148
refl 6129
law 6150
subst 6147 6129 4991 6149 6151
subst 4994 6129 9 6146 6152
mp 6141 6143 6153
mp 36 1884 6154
intro 6155
intro 6156
gen 6157
mp 6133 6140 6158
gen 6159
gen 6160
mp 41 6128 6161
intro 6162
+ 105 18
= 6164 1
+ 5830 5
= 6166 1
+ 5516 1
+ 17 105
+ 6169 1
+ 17 106
= 6170 6171
spec 5494 17 5495
spec 6172 1 6173
= 6166 13
spec 5007 5 5008
refl 19
law 6177
subst 6175 18 5516 6176 6178
subst 6167 6168 31 6174 6179
= 1 6166
+ 5830 1
+ 105 25
= 6182 6183
= 5632 5537
all 6185
spec 23 17 1884
spec 6186 5 6187
spec 6184 1 6188
subst 6181 19 20 6189 6178
subst 6165 19 31 6180 6190
gen 6191
gen 6192
gen 6193
mp 35 6163 6194
intro 6195
+ 17 13
+ 128 17
= 1 6198
spec 6186 1 6187
spec 5493 5 6200
refl 26
law 6202
subst 6199 26 6197 6201 6203
= 6164 106
refl 20
law 6206
subst 6205 8 13 4913 6207
subst 6165 6197 26 6204 6208
subst 6167 20 26 6209 6189
gen 6210
gen 6211
gen 6212
mp 30 6196 6213
intro 6214
+ 18 169
+ 17 4879
= 6216 6217
imp 21 6218
all 6219
+ 8 0
+ 5 4648
= 6221 6222
ind 21
+ 18 0
= 6225 1
= 18 25
= 1 4650
refl 4648
law 6229
subst 6228 4648 1 4654 6230
refl 8
law 6232
subst 6227 1 4648 6231 6233
add0 8
law 6235
subst 6226 8 6222 6234 6236
mp 6223 6224 6237
+ 5830 6
= 6239 1
s 19
s 6166
= 6242 1
s 20
s 6164
= 6245 1
+ 17 9
+ 105 5906
= 6248 106
= 1 4893
subst 6250 4879 9 5955 4960
refl 6247
law 6252
subst 6249 9 4879 6251 6253
= 1 6248
addS 17 8
law 6256
subst 6255 6247 6244 6257 6253
subst 6246 6247 6217 6254 6258
= 6242 169
refl 6241
law 6261
subst 6260 19 20 1884 6262
subst 6243 6244 6217 6259 6263
addS 18 1
law 6265
subst 6240 6241 6217 6264 6266
intro 6267
gen 6268
mp 6220 6238 6269
gen 6270
gen 6271
mp 24 6215 6272
intro 6273
+ 169 5
= 4879 6275
imp 14 6276
all 6277
= 4648 2
ind 14
+ 0 5
= 1 6281
refl 2
law 6283
subst 6282 2 1 5728 6284
subst 5706 1 2 6285 4654
mp 6279 6280 6286
= 5906 1
s 13
+ 6 17
= 1 6290
spec 11 1 1884
spec 10 5 6292
refl 6275
law 6294
subst 6291 6275 6289 6293 6295
= 5906 169
refl 9
law 6298
subst 6297 8 13 1884 6299
subst 6288 6289 6275 6296 6300
subst 4894 9 6275 6301 5955
intro 6302
gen 6303
mp 6278 6287 6304
gen 6305
mp 16 6274 6306
intro 6307
+ 6 169
s 4879
= 6309 6310
imp 10 6311
all 6312
+ 169 0
= 6314 4649
ind 10
+ 6 0
= 6317 1
subst 4843 1 4648 6231 4868
add0 169
law 6320
subst 6318 169 4649 6319 6321
mp 6315 6316 6322
+ 152 6
= 6324 1
s 7
s 4895
= 6327 1
s 9
s 5906
= 6330 169
refl 6329
law 6332
subst 6331 9 4879 6251 6333
= 6327 169
refl 6326
law 6336
subst 6335 7 9 1884 6337
subst 6328 6329 6310 6334 6338
addS 6 1
law 6340
subst 6325 6326 6310 6339 6341
intro 6342
gen 6343
mp 6313 6323 6344
gen 6345
mp 12 6308 6346
intro 6347
+ 0 169
= 6349 169
imp 3 6350
all 6351
+ 0 0
= 6353 0
ind 3
add0 0
law 6356
mp 6354 6355 6357
+ 0 6
= 6359 1
s 2
s 6281
= 6362 169
refl 6361
law 6364
subst 6363 2 1 1884 6365
addS 0 1
law 6367
subst 6360 6361 169 6366 6368
intro 6369
gen 6370
mp 6352 6358 6371
mp 4 6348 6372"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 6
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 6 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((∀ n6 : Nat, ((((Nat.succ (n0 + n1)) + n6) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n6 : Nat, (((n1 + n6) = (n0 + n1)) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n1 + n6) = (n0 + n1)) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (n0 + n1)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (n0 + n1)) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ (n0 + n1)) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n2) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (n0 + n1)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (n0 + n1)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (n0 + n1)) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n2 * n3) * n4) = n5))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((∃ n6 : Nat, (((Nat.succ (n0 + n1)) + n6) = n1)) → (n2 = 0)) ∧ ((∃ n6 : Nat, ((n1 + n6) = (n0 + n1))) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n1 + n6) = (n0 + n1)) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (n0 + n1))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (n0 + n1)) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ (n0 + n1)) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n1)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n2) = n7))))))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n3)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (n0 + n1))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (n0 + n1)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (n0 + n1)) * n7))) + n5)))))))) → (((n2 * n3) * n4) = n5))))))))))) :=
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
