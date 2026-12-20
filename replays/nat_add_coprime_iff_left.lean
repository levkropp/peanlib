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
  peanis_table% "v n1
v n0
* 0 1
v n2
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n4
v n3
+ 9 10
= 2 11
imp 12 5
all 13
imp 14 5
z
s 16
= 1 17
imp 8 18
imp 15 19
all 20
= 2 9
imp 22 5
all 23
imp 24 5
imp 25 19
all 26
imp 21 27
imp 27 21
imp 29 5
imp 28 30
imp 31 5
imp 8 32
all 33
all 34
all 35"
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
= 52 0
bot
imp 81 82
all 83
imp 84 82
all 85
= 8 5
imp 87 82
all 88
imp 89 82
all 90
= 2 5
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
* 120 17
+ 126 1
* 105 5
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
+ 105 5
+ 139 1
= 140 18
imp 141 82
all 142
imp 143 82
imp 144 110
all 145
all 146
all 147
s 17
+ 149 1
= 150 6
imp 151 82
all 152
imp 153 82
imp 101 154
all 155
all 156
= 7 5
imp 158 82
all 159
imp 160 82
imp 161 82
all 162
= 1 0
imp 164 82
s 1
= 5 166
imp 167 82
all 168
imp 169 82
imp 165 170
all 171
imp 101 82
= 8 17
imp 174 82
all 175
imp 176 82
imp 173 177
all 178
all 179
imp 97 82
= 150 5
imp 182 82
all 183
imp 184 82
imp 181 185
imp 101 186
all 187
all 188
imp 177 97
imp 101 190
all 191
all 192
= 8 0
imp 194 82
all 195
imp 196 82
imp 197 164
all 198
* 105 1
= 200 17
imp 201 82
all 202
imp 203 82
= 200 18
imp 205 82
all 206
imp 207 82
= 200 5
imp 209 82
all 210
imp 211 82
imp 208 212
imp 204 213
all 214
all 215
all 216
imp 208 204
imp 212 218
all 219
all 220
all 221
+ 17 128
+ 0 200
= 223 224
imp 225 82
all 226
imp 227 82
imp 228 82
all 229
imp 230 82
= 63 5
imp 232 82
all 233
imp 234 82
imp 231 235
all 236
all 237
v n5
* 239 5
+ 120 240
* 239 1
+ 105 242
= 241 243
imp 244 82
all 245
imp 246 82
imp 247 82
all 248
imp 249 82
+ 105 240
+ 17 242
= 251 252
imp 253 82
all 254
imp 255 82
imp 256 82
all 257
imp 258 82
= 241 252
imp 260 82
all 261
imp 262 82
imp 263 82
all 264
imp 265 82
imp 259 266
imp 250 267
all 268
all 269
all 270
all 271
* 120 5
+ 105 273
* 120 1
+ 17 275
= 274 276
imp 277 82
all 278
imp 279 82
imp 280 82
all 281
imp 282 82
+ 17 273
+ 105 275
= 284 285
imp 286 82
all 287
imp 288 82
imp 289 82
all 290
imp 291 82
imp 283 292
all 293
all 294
all 295
= 275 105
imp 297 82
all 298
imp 299 82
imp 283 259
imp 300 301
all 302
all 303
all 304
all 305
imp 235 231
all 307
all 308
= 52 105
imp 310 82
all 311
imp 312 82
= 52 120
imp 314 82
all 315
imp 316 82
s 0
= 1 318
imp 317 319
imp 313 320
all 321
= 52 17
imp 323 82
all 324
imp 325 82
imp 326 320
all 327
imp 322 328
imp 283 329
all 330
all 331
all 332
imp 328 322
imp 334 82
imp 329 335
imp 336 82
imp 283 337
all 338
all 339
all 340
hyp
+ 239 120
= 52 343
imp 344 82
all 345
imp 346 82
imp 313 319
imp 347 348
all 349
= 52 239
imp 351 82
all 352
imp 353 82
imp 354 348
all 355
imp 350 356
imp 356 350
imp 358 82
imp 357 359
imp 360 82
+ 343 128
+ 239 200
= 362 363
imp 364 82
all 365
imp 366 82
imp 367 82
all 368
imp 369 82
v n6
+ 371 239
+ 372 273
= 373 276
imp 374 82
all 375
imp 376 82
imp 377 82
all 378
imp 379 82
= 52 372
imp 381 82
all 382
imp 383 82
imp 384 320
all 385
imp 386 328
imp 328 386
imp 388 82
imp 387 389
imp 390 82
imp 380 391
imp 354 319
imp 313 393
all 394
imp 326 393
all 396
imp 395 397
imp 397 395
imp 399 82
imp 398 400
imp 401 82
imp 259 402
all 403
+ 105 17
spec 340 5 342
spec 404 405 406
spec 392 105 407
+ 371 17
+ 409 273
+ 371 275
= 410 411
imp 412 82
all 413
imp 414 82
imp 415 82
all 416
imp 417 82
+ 120 62
* 17 0
+ 419 420
+ 120 63
= 421 422
imp 423 82
all 424
imp 425 82
* 105 17
+ 239 427
+ 428 128
= 429 363
imp 430 82
all 431
imp 432 82
imp 433 82
spec 434 0 342
+ 105 52
* 5 0
+ 436 437
= 438 436
spec 424 1 342
= 421 1
+ 57 105
= 1 419
= 419 1
+ 105 57
+ 1 120
= 121 446
spec 15 105 342
spec 447 57 448
= 419 121
* 1 17
= 63 451
spec 59 5 342
spec 452 1 453
refl 436
law 455
subst 450 52 57 454 456
subst 444 445 442 449 457
subst 443 436 442 458 456
+ 442 0
add0 442
law 461
+ 442 437
* 5 17
+ 464 120
+ 465 420
+ 465 1
= 466 467
mul0 5
law 469
refl 463
law 471
subst 468 437 0 470 472
+ 1 420
= 421 474
refl 438
law 476
subst 475 436 442 458 477
subst 441 463 460 473 478
subst 441 460 442 462 479
subst 441 442 436 459 480
mp 439 440 481
intro 482
mp 426 435 483
intro 484
subst 418 52 17 342 485
mp 370 408 486
mp 361 342 487
intro 488
gen 489
mp 325 342 490
intro 491
dne 492
intro 493
gen 494
gen 495
gen 496
intro 497
imp 317 393
all 499
imp 500 397
imp 266 501
* 371 5
+ 105 503
* 371 1
+ 17 505
= 504 506
imp 507 82
all 508
imp 509 82
imp 510 82
all 511
imp 512 82
= 52 371
imp 514 82
all 515
imp 516 82
imp 517 319
imp 313 518
all 519
imp 326 518
all 521
imp 520 522
imp 513 523
all 524
spec 332 17 342
spec 525 5 526
spec 502 1 527
mp 283 528 342
mp 322 529 342
intro 530
mp 329 342 531
imp 259 398
spec 525 1 526
spec 533 5 534
+ 17 240
+ 120 242
= 536 537
imp 538 82
all 539
imp 540 82
imp 541 82
all 542
imp 543 82
imp 266 544
+ 17 503
+ 105 505
= 546 547
imp 548 82
all 549
imp 550 82
imp 551 82
all 552
imp 553 82
imp 513 554
all 555
spec 295 17 342
spec 556 5 557
spec 545 1 558
mp 283 559 342
mp 292 535 560
mp 328 561 342
intro 562
mp 334 532 563
intro 564
intro 565
gen 566
gen 567
gen 568
mp 341 498 569
intro 570
spec 499 1 342
+ 0 63
= 419 573
imp 574 82
all 575
imp 576 82
imp 577 82
all 578
imp 579 82
spec 237 1 342
spec 236 17 581
+ 105 62
= 583 573
imp 584 82
all 585
imp 586 82
imp 587 82
all 588
imp 589 82
+ 105 63
= 419 591
imp 592 82
all 593
imp 594 82
imp 595 82
all 596
imp 597 82
+ 239 128
+ 120 200
= 599 600
imp 601 82
all 602
imp 603 82
imp 604 82
all 605
imp 606 82
+ 120 128
+ 17 200
= 608 609
imp 610 82
all 611
imp 612 82
imp 613 82
all 614
imp 615 82
= 599 609
imp 617 82
all 618
imp 619 82
imp 620 82
all 621
imp 622 82
imp 616 623
imp 607 624
+ 371 273
= 626 285
imp 627 82
all 628
imp 629 82
imp 630 82
all 631
imp 632 82
= 626 276
imp 634 82
all 635
imp 636 82
imp 637 82
all 638
imp 639 82
imp 283 640
imp 633 641
all 642
spec 271 1 342
spec 270 17 644
spec 643 5 645
spec 625 0 646
= 583 422
imp 648 82
all 649
imp 650 82
imp 651 82
all 652
imp 653 82
= 223 600
imp 655 82
all 656
imp 657 82
imp 658 82
all 659
imp 660 82
imp 616 661
spec 295 1 342
spec 294 5 663
spec 662 17 664
= 251 537
imp 666 82
all 667
imp 668 82
imp 669 82
all 670
imp 671 82
= 63 239
imp 673 82
all 674
imp 675 82
+ 120 503
= 677 506
imp 678 82
all 679
imp 680 82
imp 681 82
all 682
imp 683 82
imp 684 616
imp 676 685
= 200 371
imp 687 82
all 688
imp 689 82
v n7
* 691 5
+ 105 692
* 691 1
+ 17 694
= 693 695
imp 696 82
all 697
imp 698 82
imp 699 82
all 700
imp 701 82
imp 702 283
imp 690 703
all 704
spec 305 1 342
spec 304 105 706
spec 705 5 707
spec 686 17 708
mp 317 709 342
+ 239 503
= 711 506
imp 712 82
all 713
imp 714 82
imp 715 82
all 716
imp 717 82
+ 239 505
= 546 719
imp 720 82
all 721
imp 722 82
imp 723 82
all 724
imp 725 82
imp 718 726
+ 17 692
+ 105 694
= 728 729
imp 730 82
all 731
imp 732 82
imp 733 82
all 734
imp 735 82
imp 702 736
all 737
spec 295 105 342
spec 738 17 739
spec 727 5 740
mp 250 741 342
mp 672 710 742
mp 654 665 743
mp 598 647 744
spec 308 1 342
spec 307 5 746
mp 326 747 342
mp 590 745 748
mp 580 582 749
mp 313 572 750
mp 317 751 342
intro 752
intro 753
gen 754
intro 755
intro 756
gen 757
gen 758
gen 759
mp 333 571 760
intro 761
+ 0 275
= 274 763
imp 764 82
all 765
imp 766 82
imp 767 82
all 768
imp 769 82
* 105 0
+ 17 771
= 772 224
imp 773 82
all 774
imp 775 82
spec 768 0 342
+ 5 420
= 778 573
spec 774 1 342
= 772 1
= 17 1
= 128 1
+ 0 128
= 1 784
= 784 1
+ 0 451
spec 3 451 342
= 784 2
* 1 105
= 200 790
spec 59 17 342
spec 791 1 792
refl 573
law 794
subst 789 63 451 793 795
subst 786 787 451 788 796
subst 785 573 451 797 795
subst 783 451 573 798 793
= 1 128
refl 63
law 801
subst 800 63 5 342 802
subst 782 63 573 799 803
+ 5 0
add0 5
law 806
= 772 25
mul0 17
law 809
refl 778
law 811
subst 808 420 0 810 812
subst 781 805 5 807 813
subst 781 5 573 804 814
mp 779 780 815
intro 816
mp 776 777 817
intro 818
mp 770 342 819
intro 820
gen 821
mp 234 342 822
intro 823
dne 824
intro 825
gen 826
gen 827
mp 309 762 828
intro 829
= 677 547
imp 831 82
all 832
imp 833 82
imp 834 82
all 835
imp 836 82
+ 239 692
+ 120 694
= 838 839
imp 840 82
all 841
imp 842 82
imp 843 82
all 844
imp 845 82
v n8
* 847 5
+ 371 848
* 847 1
+ 239 850
= 849 851
imp 852 82
all 853
imp 854 82
imp 855 82
all 856
imp 857 82
* 691 427
+ 239 859
= 860 839
imp 861 82
all 862
imp 863 82
spec 856 62 342
* 371 62
+ 120 866
* 371 63
+ 105 868
= 867 869
spec 862 63 342
= 860 1
* 371 17
* 873 5
+ 120 874
* 691 105
* 876 17
+ 239 877
= 878 1
+ 239 873
= 880 1
= 677 1
* 873 1
+ 105 883
* 876 5
+ 120 885
= 886 1
* 17 371
* 1 888
+ 889 105
* 691 128
+ 120 891
= 1 892
= 892 1
+ 105 889
spec 447 889 448
= 892 121
= 891 1
* 371 451
* 5 105
* 691 900
= 901 1
* 1 873
* 5 876
= 904 52
* 1 691
= 694 906
spec 59 371 342
spec 907 17 908
refl 903
law 910
subst 905 873 888 909 911
* 1 371
* 913 17
* 5 691
* 915 1
* 5 694
= 916 917
spec 79 1 342
spec 78 371 919
spec 918 17 920
* 505 17
* 692 105
= 923 790
spec 907 1 908
refl 922
law 926
subst 924 505 913 925 927
= 1 923
* 692 1
* 691 52
= 930 931
* 848 1
* 847 52
= 933 934
all 935
spec 79 371 342
spec 936 1 937
spec 932 17 938
subst 929 922 899 939 927
subst 902 922 914 928 940
subst 902 914 903 921 941
subst 902 903 889 912 942
= 891 694
refl 868
law 945
subst 944 63 451 793 946
subst 898 899 889 943 947
refl 869
law 949
subst 897 868 889 948 950
subst 894 895 890 896 951
subst 893 869 890 952 950
= 886 121
= 885 1
* 888 1
* 105 691
* 957 5
= 958 1
* 17 913
* 105 915
= 961 1
* 451 371
* 900 1
* 5 200
= 964 965
spec 78 17 919
spec 966 371 967
* 63 371
* 128 691
= 970 906
refl 969
law 972
subst 971 63 451 793 973
= 1 970
* 128 1
* 105 52
= 976 977
* 273 1
* 120 52
= 979 980
all 981
spec 79 17 342
spec 982 1 983
spec 978 371 984
subst 975 969 960 985 973
subst 962 969 963 974 986
subst 962 963 889 968 987
* 17 505
* 105 692
= 990 200
refl 989
law 992
subst 991 505 913 925 993
* 957 1
* 105 694
= 995 996
spec 982 371 983
spec 997 1 998
subst 959 989 960 994 999
subst 959 960 889 988 1000
= 885 57
refl 883
law 1003
subst 1002 873 888 909 1004
subst 955 956 889 1001 1005
refl 884
law 1007
subst 954 883 889 1006 1008
subst 887 895 890 896 1009
subst 887 890 869 953 1010
+ 120 57
= 677 1012
= 1 876
refl 873
law 1015
subst 1014 873 239 342 1016
refl 243
law 1018
subst 1013 239 873 1017 1019
subst 882 884 869 1011 1020
subst 881 243 869 1021 342
+ 239 451
= 878 1023
refl 875
law 1025
subst 1024 873 239 342 1026
subst 879 241 869 1022 1027
* 5 888
+ 1029 120
= 1 878
+ 120 1029
+ 239 1
+ 1 239
= 1033 1034
spec 15 120 342
spec 1035 1029 1036
= 878 1033
= 877 1
* 888 5
* 957 17
= 1041 1
* 5 371
* 17 1043
* 17 691
* 105 1045
= 1046 1
* 464 371
* 17 105
* 1049 1
* 17 200
= 1050 1051
all 978
spec 79 5 342
spec 1053 17 1054
spec 1052 371 1055
* 62 371
* 427 691
= 1058 906
spec 791 5 792
refl 1057
law 1061
subst 1059 62 464 1060 1062
= 1 1058
* 427 1
* 105 63
= 1065 1066
spec 982 5 983
spec 1067 371 1068
subst 1064 1057 1044 1069 1062
subst 1047 1057 1048 1063 1070
subst 1047 1048 1029 1056 1071
* 17 503
* 691 17
* 105 1074
= 1075 200
spec 907 5 908
refl 1073
law 1078
subst 1076 503 1043 1077 1079
spec 997 5 998
subst 1042 1073 1044 1080 1081
subst 1042 1044 1029 1072 1082
= 877 451
refl 874
law 1085
subst 1084 873 888 909 1086
subst 1039 1040 1029 1083 1087
subst 1038 874 1029 1088 1026
subst 879 1032 1030 1037 1089
subst 1031 875 1030 1090 1026
= 860 1033
= 859 1
* 371 464
* 691 1049
= 1095 1
* 5 873
* 17 876
= 1098 63
refl 1097
law 1100
subst 1099 873 888 909 1101
* 1043 17
* 1045 1
* 17 694
= 1104 1105
spec 1053 371 1054
spec 1106 17 1107
* 503 17
* 1074 105
= 1110 790
refl 1109
law 1112
subst 1111 503 1043 1077 1113
= 1 1110
* 1074 1
* 691 63
= 1116 1117
spec 936 5 937
spec 1118 17 1119
subst 1115 1109 1094 1120 1113
subst 1096 1109 1103 1114 1121
subst 1096 1103 1097 1108 1122
subst 1096 1097 1029 1102 1123
= 859 694
refl 866
law 1126
subst 1125 62 464 1060 1127
subst 1093 1094 1029 1124 1128
refl 867
law 1130
subst 1092 866 1029 1129 1131
subst 872 1032 1030 1037 1132
subst 872 1030 875 1091 1133
subst 872 875 869 1028 1134
mp 870 871 1135
intro 1136
mp 864 865 1137
intro 1138
mp 858 342 1139
intro 1140
gen 1141
mp 246 342 1142
intro 1143
dne 1144
mp 846 342 1145
intro 1146
gen 1147
mp 249 342 1148
intro 1149
dne 1150
mp 837 342 1151
intro 1152
gen 1153
mp 299 342 1154
intro 1155
dne 1156
intro 1157
intro 1158
gen 1159
gen 1160
gen 1161
gen 1162
mp 306 830 1163
intro 1164
= 677 719
imp 1166 82
all 1167
imp 1168 82
imp 1169 82
all 1170
imp 1171 82
spec 1170 1 342
= 276 274
spec 667 5 342
* 239 17
+ 120 1176
= 1 1177
refl 274
law 1179
subst 1178 274 276 342 1180
mp 1174 1175 1181
intro 1182
mp 669 1173 1183
intro 1184
mp 1172 342 1185
intro 1186
gen 1187
mp 279 342 1188
intro 1189
dne 1190
mp 672 342 1191
intro 1192
gen 1193
mp 282 342 1194
intro 1195
dne 1196
intro 1197
gen 1198
gen 1199
gen 1200
mp 296 1165 1201
intro 1202
= 711 547
imp 1204 82
all 1205
imp 1206 82
imp 1207 82
all 1208
imp 1209 82
+ 371 692
= 1211 839
imp 1212 82
all 1213
imp 1214 82
imp 1215 82
all 1216
imp 1217 82
+ 691 848
= 1219 851
imp 1220 82
all 1221
imp 1222 82
imp 1223 82
all 1224
imp 1225 82
v n9
* 1227 5
+ 847 1228
* 1227 1
+ 371 1230
= 1229 1231
imp 1232 82
all 1233
imp 1234 82
imp 1235 82
all 1236
imp 1237 82
+ 120 17
* 847 1239
+ 691 1240
= 1241 851
imp 1242 82
all 1243
imp 1244 82
spec 1236 139 342
* 691 139
+ 371 1247
* 691 25
+ 120 1249
= 1248 1250
spec 1243 25 342
= 1241 1
+ 371 876
+ 1254 692
* 847 120
+ 691 1256
* 847 17
+ 1257 1258
= 1259 1
+ 239 1074
+ 1261 692
* 847 105
+ 371 1263
+ 1264 1258
= 1265 1
+ 838 1074
+ 371 1258
+ 1268 1263
= 1269 1
+ 839 1074
+ 239 848
+ 1272 1263
= 1273 1
+ 1045 120
+ 906 1275
* 847 139
+ 239 1277
= 1 1278
= 1278 1
+ 906 1045
+ 120 1281
* 5 847
* 105 847
+ 1283 1284
+ 239 1285
= 1286 1
+ 120 1045
+ 906 1288
+ 239 1284
+ 1283 1290
+ 1283 1
= 1291 1292
spec 1035 1045 1036
refl 1289
law 1295
subst 1293 1288 1275 1294 1296
+ 239 1292
+ 1283 1033
= 1298 1299
+ 371 8
+ 371 1
+ 5 1302
= 1301 1303
all 1304
spec 34 120 342
spec 1305 906 1306
spec 1300 1045 1307
subst 1287 1289 1276 1297 1308
= 1278 1033
= 1277 1
* 691 42
+ 5 105
* 847 1313
= 1314 1
+ 694 1074
+ 848 1263
= 1317 1
+ 906 1074
+ 1283 1263
= 1320 1292
* 1 847
= 850 1322
spec 59 691 342
spec 1323 17 1324
refl 1319
law 1326
subst 1321 1074 1045 1325 1327
+ 1 1263
= 1317 1329
spec 1323 1 1324
refl 1316
law 1332
subst 1330 694 906 1331 1333
subst 1318 1319 1281 1328 1334
* 847 8
+ 848 850
= 1336 1337
* 1227 8
+ 1228 1230
= 1339 1340
all 1341
spec 67 691 342
spec 1342 1 1343
spec 1338 17 1344
subst 1315 1316 1281 1335 1345
= 1277 850
+ 1 105
= 106 1348
spec 15 17 342
spec 1349 1 1350
refl 1249
law 1352
subst 1347 25 42 1351 1353
subst 1311 1312 1281 1346 1354
refl 1250
law 1356
subst 1310 1249 1281 1355 1357
subst 1280 1282 1276 1309 1358
subst 1279 1250 1276 1359 1357
+ 906 120
+ 1361 1045
+ 1283 239
+ 1363 1284
= 1364 1
+ 1363 1
= 1366 1299
* 17 1227
+ 1368 5
+ 1369 1
+ 1368 8
= 1370 1371
all 1372
spec 23 906 342
spec 1373 120 1374
spec 1367 1045 1375
subst 1365 1289 1276 1297 1376
+ 1361 1074
+ 1363 1263
= 1379 1366
refl 1378
law 1381
subst 1380 1074 1045 1325 1382
= 1273 1329
= 1272 1
+ 120 906
spec 1035 906 1036
= 1272 1033
refl 839
law 1389
subst 1388 694 906 1331 1390
subst 1385 1386 1361 1387 1391
refl 1271
law 1393
subst 1384 839 1361 1392 1394
subst 1274 1378 1362 1383 1395
subst 1274 1362 1276 1377 1396
subst 1274 1276 1250 1360 1397
= 1269 1329
refl 1267
law 1400
subst 1399 838 839 342 1401
subst 1270 1271 1250 1398 1402
+ 1045 239
+ 915 1404
= 1 1269
+ 915 239
+ 1407 1045
* 17 847
+ 1409 371
+ 1410 1284
= 1411 1
+ 239 1045
+ 915 1413
+ 371 1284
+ 1409 1415
+ 1409 1
= 1416 1417
+ 1 371
= 1302 1419
spec 15 239 342
spec 1420 1045 1421
refl 1414
law 1423
subst 1418 1413 1404 1422 1424
+ 1410 1
+ 1409 1302
= 1426 1427
* 105 1227
+ 1429 5
+ 1430 1
+ 1429 8
= 1431 1432
all 1433
spec 23 915 342
spec 1434 239 1435
spec 1428 1045 1436
subst 1412 1414 1405 1425 1437
+ 1407 1074
+ 1410 1263
= 1440 1426
refl 1439
law 1442
subst 1441 1074 1045 1325 1443
= 1268 1
+ 239 915
spec 1420 915 1421
= 1268 1302
spec 1323 5 1324
refl 838
law 1450
subst 1448 692 915 1449 1451
subst 1445 1446 1407 1447 1452
subst 1399 838 1407 1453 1401
subst 1270 1439 1408 1444 1454
subst 1270 1408 1405 1438 1455
subst 1406 1267 1405 1456 1401
+ 1404 915
+ 1284 371
+ 1459 1409
= 1460 1
+ 1045 1407
+ 1284 1417
+ 1284 1
+ 1409 1464
= 1463 1465
* 120 1227
+ 1467 8
+ 1467 1
+ 5 1469
= 1468 1470
all 1471
spec 34 1045 342
spec 1472 915 1473
spec 1466 239 1474
+ 1045 1446
+ 371 1409
+ 1284 1477
= 1478 1464
refl 1476
law 1480
subst 1479 1446 1407 1447 1481
+ 1459 1
+ 1284 1302
= 1483 1484
+ 1467 5
+ 1486 1
= 1487 1468
all 1488
spec 23 1045 342
spec 1489 239 1490
spec 1485 915 1491
subst 1461 1476 1462 1482 1492
subst 1461 1462 1405 1475 1493
+ 1404 692
+ 1459 1258
= 1496 1483
refl 1495
law 1498
subst 1497 692 915 1449 1499
+ 1 1258
= 1265 1501
= 1264 1
= 1264 1302
refl 1261
law 1505
subst 1504 1074 1045 1325 1506
subst 1503 1413 1404 1422 1507
refl 1262
law 1509
subst 1502 1261 1404 1508 1510
subst 1266 1495 1458 1500 1511
subst 1266 1458 1405 1494 1512
subst 1266 1405 1267 1457 1513
subst 1266 1267 1250 1403 1514
= 1259 1501
refl 1255
law 1517
subst 1516 1254 1261 342 1518
subst 1260 1262 1250 1515 1519
+ 957 371
+ 915 1521
= 1 1259
+ 1521 915
* 120 847
+ 1525 691
+ 1526 1409
= 1527 1
+ 915 371
+ 957 1529
+ 1525 1417
+ 1525 1
+ 1409 1532
= 1531 1533
* 239 1227
+ 1535 8
+ 1535 1
+ 5 1537
= 1536 1538
all 1539
spec 34 957 342
spec 1540 915 1541
spec 1534 371 1542
+ 371 915
+ 957 1544
+ 691 1409
+ 1525 1546
= 1547 1532
+ 691 1
+ 1 691
= 1549 1550
spec 15 371 342
spec 1551 915 1552
refl 1545
law 1554
subst 1548 1544 1529 1553 1555
+ 1526 1
+ 1525 1549
= 1557 1558
+ 1535 5
+ 1560 1
= 1561 1536
all 1562
spec 23 957 342
spec 1563 371 1564
spec 1559 915 1565
subst 1528 1545 1530 1556 1566
subst 1528 1530 1522 1543 1567
+ 1521 692
+ 1526 1258
= 1570 1557
refl 1569
law 1572
subst 1571 692 915 1449 1573
= 1257 1
+ 371 957
spec 1551 957 1552
= 1257 1549
spec 1323 105 1324
refl 1254
law 1580
subst 1578 876 957 1579 1581
subst 1575 1576 1521 1577 1582
subst 1516 1254 1521 1583 1518
subst 1260 1569 1524 1574 1584
subst 1260 1524 1522 1568 1585
subst 1523 1255 1522 1586 1518
+ 915 957
+ 371 1588
+ 1409 1525
+ 691 1590
= 1591 1
+ 915 1576
+ 691 1525
+ 1409 1594
= 1595 1417
refl 1593
law 1597
subst 1596 1576 1521 1577 1598
+ 691 1417
+ 1409 1549
= 1600 1601
+ 847 8
+ 847 1
+ 5 1604
= 1603 1605
all 1606
spec 34 371 342
spec 1607 915 1608
spec 1602 957 1609
subst 1592 1593 1522 1599 1610
= 1241 1549
= 1240 1
* 691 1313
+ 17 120
* 847 1615
= 1616 1
+ 692 876
+ 1258 1256
= 1619 1
+ 915 876
+ 1409 1256
= 1622 1417
refl 1621
law 1624
subst 1623 876 957 1579 1625
+ 1 1256
= 1619 1627
refl 1618
law 1629
subst 1628 692 915 1449 1630
subst 1620 1621 1588 1626 1631
* 847 25
+ 1258 850
= 1633 1634
spec 1342 5 1343
spec 1635 105 1636
subst 1617 1618 1588 1632 1637
= 1240 850
spec 447 5 448
refl 1247
law 1641
subst 1639 139 1313 1640 1642
subst 1613 1614 1588 1638 1643
refl 1248
law 1645
subst 1612 1247 1588 1644 1646
subst 1253 1589 1522 1611 1647
subst 1253 1522 1255 1587 1648
subst 1253 1255 1250 1520 1649
mp 1251 1252 1650
intro 1651
mp 1245 1246 1652
intro 1653
mp 1238 342 1654
intro 1655
gen 1656
mp 842 342 1657
intro 1658
dne 1659
mp 1226 342 1660
intro 1661
gen 1662
mp 845 342 1663
intro 1664
dne 1665
mp 1218 342 1666
intro 1667
gen 1668
mp 246 342 1669
intro 1670
dne 1671
mp 1210 342 1672
intro 1673
gen 1674
mp 249 342 1675
intro 1676
dne 1677
intro 1678
intro 1679
gen 1680
gen 1681
gen 1682
gen 1683
mp 272 1203 1684
intro 1685
+ 105 126
= 275 1687
imp 1688 82
all 1689
imp 1690 82
= 275 126
imp 1692 82
all 1693
imp 1694 82
= 242 5
imp 1696 82
all 1697
imp 1698 82
+ 120 5
= 242 1700
imp 1701 82
all 1702
imp 1703 82
= 242 120
imp 1705 82
all 1706
imp 1707 82
imp 1704 1708
imp 1699 1709
= 505 5
imp 1711 82
all 1712
imp 1713 82
= 505 18
imp 1715 82
all 1716
imp 1717 82
= 505 17
imp 1719 82
all 1720
imp 1721 82
imp 1718 1722
imp 1714 1723
all 1724
spec 221 105 342
spec 1725 17 1726
spec 1710 128 1727
= 128 128
spec 1693 5 342
refl 128
law 1731
mp 1729 1730 1732
intro 1733
mp 1695 1728 1734
= 200 223
spec 1689 1 342
= 273 1
= 1 1687
refl 223
law 1740
subst 1739 223 224 342 1741
+ 0 273
= 1 1743
= 1743 1
+ 0 790
spec 3 790 342
= 1743 2
* 1 120
= 275 1749
spec 59 105 342
spec 1750 1 1751
refl 224
law 1753
subst 1748 200 790 1752 1754
subst 1745 1746 790 1747 1755
subst 1744 224 790 1756 1754
subst 1738 790 224 1757 1752
subst 1738 224 223 1742 1758
mp 1736 1737 1759
intro 1760
mp 1691 1735 1761
mp 300 342 1762
intro 1763
gen 1764
mp 227 342 1765
intro 1766
dne 1767
mp 204 342 1768
intro 1769
gen 1770
mp 230 342 1771
intro 1772
dne 1773
intro 1774
gen 1775
gen 1776
mp 238 1686 1777
intro 1778
+ 5 17
= 200 1780
imp 1781 82
all 1782
imp 1783 82
= 275 17
imp 1785 82
all 1786
imp 1787 82
= 275 18
imp 1789 82
all 1790
imp 1791 82
= 275 5
imp 1793 82
all 1794
imp 1795 82
imp 1792 1796
imp 1788 1797
= 242 17
imp 1799 82
all 1800
imp 1801 82
= 242 18
imp 1803 82
all 1804
imp 1805 82
imp 1806 1699
imp 1802 1807
all 1808
spec 216 17 342
spec 1809 1 1810
spec 1798 5 1811
mp 212 1812 342
= 25 42
spec 15 5 342
spec 1814 1 1815
subst 1796 8 13 1816 342
mp 1784 1813 1817
intro 1818
intro 1819
gen 1820
gen 1821
gen 1822
mp 222 1779 1823
intro 1824
= 275 405
imp 1826 82
all 1827
= 242 105
imp 1829 82
all 1830
imp 1831 82
+ 120 105
+ 1833 1
= 1834 120
imp 1835 82
all 1836
imp 1837 82
= 17 0
= 1 105
refl 17
law 1841
subst 1840 17 0 342 1842
spec 85 120 342
subst 1714 0 17 1843 1844
intro 1845
= 106 0
imp 1847 82
all 1848
imp 1849 82
spec 198 17 342
+ 105 120
+ 1852 1
+ 0 120
= 1853 1854
imp 1855 82
all 1856
imp 1857 82
+ 1700 1
+ 0 5
= 1859 1860
imp 1861 82
all 1862
imp 1863 82
= 121 0
imp 1865 82
all 1866
imp 1867 82
imp 1864 1868
+ 239 5
+ 1870 1
= 1871 18
imp 1872 82
all 1873
imp 1874 82
= 1033 17
imp 1876 82
all 1877
imp 1878 82
imp 1875 1879
all 1880
spec 147 17 342
spec 1881 0 1882
spec 1869 105 1883
= 1834 1854
imp 1885 82
all 1886
imp 1887 82
= 1853 1833
imp 1889 82
all 1890
imp 1891 82
+ 120 239
+ 1893 1
= 1894 343
imp 1895 82
all 1896
imp 1897 82
+ 343 1
= 1899 5
imp 1900 82
all 1901
imp 1902 82
= 1894 5
imp 1904 82
all 1905
imp 1906 82
imp 1903 1907
imp 1898 1908
+ 0 105
+ 239 371
+ 1911 1
= 1912 17
imp 1913 82
all 1914
imp 1915 82
= 1912 5
imp 1917 82
all 1918
imp 1919 82
imp 101 1920
imp 1916 1921
all 1922
+ 17 105
spec 118 1924 342
spec 1923 405 1925
spec 1909 1910 1926
= 1924 405
= 1852 1
imp 1929 1907
spec 103 1924 342
spec 1930 405 1931
= 1 1833
spec 447 17 448
refl 405
law 1935
subst 1933 405 1924 1934 1936
mp 1928 1932 1937
mp 1892 1927 1938
= 121 1854
imp 1940 82
all 1941
imp 1942 82
= 1899 239
imp 1944 82
all 1945
imp 1946 82
= 1033 5
imp 1948 82
all 1949
imp 1950 82
imp 1951 1903
imp 1947 1952
+ 372 1
= 1954 17
imp 1955 82
all 1956
imp 1957 82
= 1954 5
imp 1959 82
all 1960
imp 1961 82
imp 101 1962
imp 1958 1963
all 1964
spec 118 405 342
spec 1965 105 1966
spec 1953 1910 1967
mp 1838 1968 342
= 105 1910
= 120 1
imp 1971 1951
spec 103 105 342
spec 1972 1910 1973
= 1 1854
spec 3 105 342
refl 1910
law 1977
subst 1975 1910 105 1976 1978
mp 1970 1974 1979
mp 1943 1969 1980
mp 1888 1939 1981
mp 1858 1884 1982
mp 1850 1851 1983
mp 1839 1846 1984
intro 1985
+ 240 1
= 1987 120
imp 1988 82
all 1989
imp 1990 82
= 1834 240
imp 1992 82
all 1993
imp 1994 82
= 1899 873
imp 1996 82
all 1997
imp 1998 82
+ 873 1
= 2000 5
imp 2001 82
all 2002
imp 2003 82
imp 2004 1903
imp 1999 2005
spec 1965 275 1966
spec 2006 105 2007
= 405 275
= 1833 1
imp 2010 1903
spec 103 405 342
spec 2011 275 2012
= 1 240
refl 275
law 2015
subst 2014 275 405 342 2016
mp 2009 2013 2017
mp 1995 2008 2018
+ 1176 1
= 2020 120
imp 2021 82
all 2022
imp 2023 82
= 1987 1176
imp 2025 82
all 2026
imp 2027 82
* 371 105
= 2000 2029
imp 2030 82
all 2031
imp 2032 82
+ 2029 1
= 2034 5
imp 2035 82
all 2036
imp 2037 82
imp 2038 2004
imp 2033 2039
+ 876 1
= 2041 17
imp 2042 82
all 2043
imp 2044 82
= 2041 5
imp 2046 82
all 2047
imp 2048 82
imp 101 2049
imp 2045 2050
all 2051
spec 118 275 342
spec 2052 273 2053
spec 2040 105 2054
= 1033 239
imp 2056 82
all 2057
imp 2058 82
= 1302 371
imp 2060 82
all 2061
imp 2062 82
= 2000 503
imp 2064 82
all 2065
imp 2066 82
imp 101 2067
imp 2063 2068
= 1549 691
imp 2070 82
all 2071
imp 2072 82
+ 1074 1
= 2074 692
imp 2075 82
all 2076
imp 2077 82
imp 101 2078
imp 2073 2079
all 2080
= 1604 105
imp 2082 82
all 2083
imp 2084 82
+ 1258 1
= 2086 128
imp 2087 82
all 2088
imp 2089 82
imp 101 2090
imp 2085 2091
all 2092
all 2093
spec 137 120 342
spec 2094 120 2095
spec 2081 1 2096
spec 2069 5 2097
spec 90 120 342
mp 2059 2098 2099
imp 114 82
= 8 105
imp 2102 82
all 2103
imp 2104 82
imp 2101 2105
spec 179 5 342
spec 2106 1 2107
mp 173 2108 342
mp 177 2100 2109
mp 2028 2055 2110
= 273 105
= 1176 1
imp 2113 2038
spec 103 273 342
spec 2114 105 2115
mp 2112 2116 342
mp 2024 2111 2117
mp 1991 2019 2118
mp 1838 1986 2119
mp 1832 342 2120
intro 2121
= 505 120
imp 2123 82
all 2124
imp 2125 82
spec 2124 1 342
= 537 1833
+ 1 503
= 2129 446
= 503 120
imp 2130 2131
+ 1 1074
= 2133 13
= 1074 5
imp 2134 2135
all 2136
spec 46 242 342
spec 2137 105 2138
spec 2132 120 2139
= 711 1
+ 1176 242
+ 2029 503
= 2143 1
* 239 25
* 371 139
= 2146 1
= 2146 505
refl 2145
law 2149
subst 2148 25 5 342 2150
subst 2147 240 1833 342 2151
= 1 2146
* 371 106
+ 2029 505
= 2154 2155
* 691 8
+ 692 694
= 2157 2158
all 2159
spec 67 239 342
spec 2160 17 2161
spec 2156 1 2162
subst 2153 2145 2142 2163 2150
subst 2144 2145 1833 2152 2164
= 711 2129
= 1 2029
refl 1176
law 2168
subst 2167 1176 120 342 2169
refl 537
law 2171
subst 2166 120 1176 2170 2172
subst 2141 2142 1833 2165 2173
mp 2128 2140 2174
mp 1829 2127 2175
intro 2176
mp 2126 342 2177
intro 2178
gen 2179
mp 100 342 2180
intro 2181
dne 2182
mp 1832 342 2183
intro 2184
mp 173 2122 2185
intro 2186
dne 2187
mp 1832 342 2188
intro 2189
gen 2190
mp 1828 342 2191
intro 2192
dne 2193
mp 1788 342 2194
intro 2195
gen 2196
mp 203 342 2197
intro 2198
dne 2199
intro 2200
intro 2201
gen 2202
gen 2203
gen 2204
mp 217 1825 2205
intro 2206
spec 192 1 342
spec 191 0 2208
mp 197 2209 342
spec 95 1 342
mp 95 2210 2211
intro 2212
gen 2213
mp 199 2207 2214
intro 2215
= 150 17
imp 2217 82
all 2218
imp 2219 82
spec 162 5 342
s 105
+ 2222 1
= 2223 17
imp 2224 82
all 2225
imp 2226 82
= 2223 5
imp 2228 82
all 2229
imp 2230 82
imp 101 2231
imp 2227 2232
s 120
+ 2234 1
= 2235 17
imp 2236 82
all 2237
imp 2238 82
= 2235 5
imp 2240 82
all 2241
imp 2242 82
imp 101 2243
imp 2239 2244
all 2245
spec 118 6 342
spec 2246 1 2247
spec 2233 5 2248
imp 782 82
imp 2250 2231
imp 114 2251
spec 188 5 342
spec 2252 1 2253
mp 101 2254 342
mp 181 2255 342
mp 185 2249 2256
mp 177 2257 342
mp 2220 2221 2258
intro 2259
dne 2260
intro 2261
intro 2262
gen 2263
gen 2264
mp 193 2216 2265
intro 2266
spec 171 1 342
mp 165 2268 342
= 2235 105
imp 2270 82
all 2271
imp 2272 82
spec 2271 1 342
+ 2234 5
= 2275 1
= 1 1239
refl 139
law 2278
subst 2277 139 17 342 2279
subst 1840 17 139 2280 1842
= 2275 121
= 1 17
refl 5
law 2284
subst 2283 5 166 342 2285
+ 318 1348
+ 105 166
+ 120 6
= 1 2289
= 2289 1
+ 318 1
+ 105 2292
+ 318 5
+ 120 2294
= 2295 1
+ 318 106
+ 318 1700
= 2298 2292
spec 447 1 448
refl 2297
law 2301
subst 2299 106 1348 2300 2302
+ 120 2292
+ 318 121
= 2304 2305
+ 239 8
+ 5 1033
= 2307 2308
all 2309
spec 34 105 342
spec 2310 318 2311
spec 2306 1 2312
subst 2296 2297 2287 2303 2313
= 2289 121
= 6 1
+ 1 318
spec 15 1 342
spec 14 318 2318
+ 5 318
= 1 2320
= 2320 1
+ 1 0
s 2323
s 805
= 2325 166
add0 1
law 2327
refl 2324
law 2329
subst 2326 2323 1 2328 2330
addS 1 0
law 2332
subst 2322 2324 166 2331 2333
refl 2317
law 2335
subst 2321 2317 166 2334 2336
subst 2316 2317 2292 2319 2337
refl 2288
law 2339
subst 2315 166 2292 2338 2340
subst 2291 2293 2287 2314 2341
subst 2290 2288 2287 2342 2340
+ 318 105
+ 2344 1
+ 318 120
+ 2346 5
= 2347 1
+ 2346 1
= 2349 2305
+ 2294 1
+ 318 8
= 2351 2352
all 2353
spec 23 318 342
spec 2354 105 2355
spec 2350 1 2356
subst 2348 2297 2287 2303 2357
= 2275 13
= 2234 1
+ 105 318
spec 447 318 448
+ 120 318
= 1 2363
= 2363 1
+ 105 0
s 2366
+ 120 0
s 2368
= 2369 166
add0 105
law 2371
refl 2367
law 2373
subst 2370 2366 105 2372 2374
addS 105 0
law 2376
subst 2365 2367 2222 2375 2377
refl 2361
law 2379
subst 2364 2361 2222 2378 2380
subst 2360 2361 2344 2362 2381
refl 2223
law 2383
subst 2359 2222 2344 2382 2384
subst 2276 2345 2287 2358 2385
subst 2276 2287 2288 2343 2386
subst 2282 166 5 2286 2387
subst 2276 139 17 2281 2388
mp 2224 2274 2389
intro 2390
mp 2273 342 2391
intro 2392
gen 2393
mp 169 2269 2394
intro 2395
dne 2396
mp 2227 342 2397
intro 2398
= 105 1
= 105 106
= 1 5
refl 1
law 2403
subst 2402 1 0 342 2404
= 1 2366
+ 17 0
add0 17
law 2408
refl 2407
law 2410
subst 2406 2407 17 2409 2411
subst 2401 0 1 2405 2412
subst 2400 25 5 342 2413
mp 37 342 2414
intro 2415
dne 2416
mp 2227 342 2417
intro 2418
mp 165 2399 2419
intro 2420
dne 2421
mp 2227 342 2422
intro 2423
gen 2424
mp 100 342 2425
intro 2426
dne 2427
intro 2428
intro 2429
gen 2430
gen 2431
mp 189 2267 2432
intro 2433
imp 185 82
= 8 149
imp 2436 82
all 2437
imp 2438 82
imp 2435 2439
all 2440
imp 179 2441
all 2442
imp 95 82
imp 2444 197
all 2445
ind 179
mp 95 342 2211
intro 2448
dne 2449
intro 2450
gen 2451
mp 2446 2447 2452
= 25 2222
imp 2454 82
all 2455
imp 2456 82
= 8 2234
imp 2458 82
all 2459
imp 2460 82
spec 156 1 342
spec 155 17 2462
= 121 5
imp 2464 82
all 2465
imp 2466 82
imp 2467 82
= 8 120
imp 2469 82
all 2470
imp 2471 82
imp 2468 2472
spec 2473 1 342
= 2235 6
imp 2475 82
all 2476
imp 2477 82
imp 2467 2478
spec 156 17 342
spec 2479 1 2480
mp 114 2481 342
subst 2243 166 5 2286 2482
mp 2227 342 2483
intro 2484
mp 2101 2474 2485
mp 2105 2463 2486
subst 2461 166 5 2286 2487
mp 2457 342 2488
intro 2489
gen 2490
mp 169 2269 2491
intro 2492
dne 2493
mp 2439 342 2494
intro 2495
= 8 2222
imp 2497 82
all 2498
imp 2499 82
spec 95 6 342
subst 2500 0 1 2405 2501
mp 2439 342 2502
intro 2503
mp 165 2496 2504
intro 2505
dne 2506
intro 2507
gen 2508
intro 2509
gen 2510
mp 2443 2453 2511
mp 180 2434 2512
intro 2513
= 166 0
imp 2515 82
= 6 166
imp 2517 82
all 2518
imp 2519 82
imp 2516 2520
imp 171 2521
all 2522
= 0 0
imp 2524 82
= 0 166
imp 2526 82
all 2527
imp 2528 82
imp 2525 2529
ind 171
refl 0
law 2532
mp 2524 342 2533
intro 2534
dne 2535
intro 2536
mp 2530 2531 2537
= 166 166
spec 2518 1 342
refl 166
law 2541
mp 2539 2540 2542
intro 2543
intro 2544
intro 2545
gen 2546
mp 2523 2538 2547
mp 172 2514 2548
intro 2549
nz 1
law 2551
+ 5 166
= 2553 805
+ 1 6
= 2555 2323
= 6 0
imp 2556 2557
+ 1 149
= 2559 13
= 149 5
imp 2560 2561
all 2562
spec 46 166 342
spec 2563 0 2564
spec 2558 5 2565
+ 17 6
= 2567 1
+ 149 5
= 2569 1
= 1 2407
refl 805
law 2572
subst 2571 805 5 807 2573
subst 2570 5 805 2574 342
+ 318 13
= 1 2569
+ 318 17
+ 2578 5
= 2579 1
+ 318 18
= 2581 2292
refl 2352
law 2583
subst 2582 8 13 1816 2584
+ 2578 1
+ 318 25
= 2586 2587
spec 2354 5 2355
spec 2588 1 2589
subst 2580 2352 2576 2585 2590
= 2569 13
= 149 1
spec 1814 318 1815
+ 17 318
= 1 2595
= 2595 1
s 2407
= 2598 166
refl 2325
law 2600
subst 2599 805 5 807 2601
addS 5 0
law 2603
subst 2597 2325 6 2602 2604
refl 2320
law 2606
subst 2596 2320 6 2605 2607
subst 2593 2320 2294 2594 2608
refl 7
law 2610
subst 2592 6 2294 2609 2611
subst 2570 2351 2576 2591 2612
subst 2577 7 2576 2613 2611
+ 5 2292
+ 17 2294
= 2616 1
+ 17 2292
= 2618 2587
+ 105 8
+ 5 106
= 2620 2621
all 2622
spec 34 5 342
spec 2623 318 2624
spec 2619 1 2625
subst 2617 2352 2576 2585 2626
= 2567 25
refl 2553
law 2629
subst 2628 166 2292 2338 2630
subst 2568 2615 2576 2627 2631
subst 2568 2576 7 2614 2632
subst 2568 7 805 2575 2633
mp 2554 2566 2634
mp 2515 2552 2635
mp 82 342 2636
intro 2637
gen 2638
mp 160 342 2639
intro 2640
dne 2641
intro 2642
gen 2643
mp 163 2550 2644
intro 2645
= 2223 149
imp 2647 82
all 2648
imp 2649 82
spec 2648 1 342
+ 2222 5
= 2652 166
= 1 139
refl 25
law 2655
subst 2654 25 5 342 2656
subst 2283 5 25 2657 2285
= 2652 1
+ 318 42
s 25
s 139
= 1 2662
= 2662 1
+ 42 318
+ 1313 318
= 2666 1
+ 1 2578
= 2615 2352
spec 34 1 342
spec 33 318 2670
spec 2669 17 2671
+ 1 2595
+ 5 2361
= 2674 8
spec 1349 318 1350
refl 2673
law 2677
subst 2675 2595 2578 2676 2678
+ 1313 1
= 2680 2621
spec 23 1 342
spec 22 17 2682
spec 2681 318 2683
subst 2667 2673 2668 2679 2684
subst 2667 2668 2660 2672 2685
s 42
= 1 2666
+ 42 0
s 2689
+ 1313 0
s 2691
= 2692 166
add0 42
law 2694
refl 2690
law 2696
subst 2693 2689 42 2695 2697
addS 42 0
law 2699
subst 2667 2690 2687 2698 2700
refl 2665
law 2702
subst 2688 2665 2687 2701 2703
= 2662 166
refl 2661
law 2706
subst 2705 25 42 1351 2707
subst 2664 2687 2665 2704 2708
subst 2664 2665 2660 2686 2709
subst 2663 2661 2660 2710 2707
+ 2344 5
= 2712 1
+ 318 139
= 2714 2292
refl 2587
law 2716
subst 2715 25 42 1351 2717
= 2345 2297
spec 2354 17 2355
spec 2719 1 2720
subst 2713 2587 2660 2718 2721
= 2652 13
= 2222 1
= 1 2361
= 2361 1
= 2367 166
refl 2598
law 2728
subst 2727 2407 17 2409 2729
addS 17 0
law 2731
subst 2726 2598 149 2730 2732
refl 2595
law 2734
subst 2725 2595 149 2733 2735
subst 2724 2595 2578 2676 2736
refl 150
law 2738
subst 2723 149 2578 2737 2739
subst 2659 2586 2660 2722 2740
subst 2659 2660 2661 2711 2741
subst 2653 25 5 2658 2742
mp 151 2651 2743
intro 2744
mp 2650 342 2745
intro 2746
gen 2747
mp 100 342 2748
intro 2749
dne 2750
intro 2751
gen 2752
gen 2753
mp 157 2646 2754
intro 2755
spec 123 1 342
+ 106 5
= 2758 18
= 1859 106
= 1700 105
imp 2760 2761
+ 239 17
+ 2763 1
= 2764 8
= 2763 5
imp 2765 2766
all 2767
spec 40 106 342
spec 2768 17 2769
spec 2762 5 2770
+ 1700 17
= 2772 1
+ 1 1313
+ 1239 5
= 1 2775
= 2775 1
+ 1615 5
= 2778 1
+ 5 1348
spec 2623 1 2624
spec 32 105 2781
+ 17 1700
= 2783 25
refl 2621
law 2785
subst 2784 106 1348 2300 2786
+ 1615 1
+ 17 121
= 2788 2789
= 140 2620
all 2791
spec 23 5 342
spec 2792 105 2793
spec 2790 1 2794
subst 2779 2621 2780 2787 2795
subst 2779 2780 2774 2782 2796
= 2775 13
refl 140
law 2799
subst 2798 139 1313 1640 2800
subst 2777 2680 2774 2797 2801
subst 2776 140 2774 2802 2800
+ 1348 5
+ 5 120
+ 2805 17
= 2806 1
+ 1 139
+ 5 1239
= 2809 8
refl 2808
law 2811
subst 2810 139 1313 1640 2812
+ 2805 1
+ 5 121
= 2814 2815
spec 22 105 2682
spec 2816 5 2817
subst 2807 2808 2774 2813 2818
= 2772 42
refl 2758
law 2821
subst 2820 106 1348 2300 2822
subst 2773 2804 2774 2819 2823
subst 2773 2774 140 2803 2824
subst 2773 140 18 342 2825
mp 2759 2771 2826
mp 107 2757 2827
intro 2828
mp 125 342 2829
intro 2830
gen 2831
mp 143 342 2832
intro 2833
dne 2834
intro 2835
gen 2836
gen 2837
gen 2838
mp 148 2756 2839
intro 2840
* 239 105
+ 2842 1
= 2843 126
imp 2844 82
all 2845
imp 2846 82
* 371 120
+ 2848 1
= 2849 2842
imp 2850 82
all 2851
imp 2852 82
+ 900 275
+ 2842 2854
= 2855 126
spec 2851 2854 342
* 17 120
+ 2858 57
+ 2848 2859
= 2860 790
= 1 239
= 1 409
refl 1870
law 2864
subst 2863 1870 120 342 2865
refl 120
law 2867
subst 2862 120 1870 2866 2868
* 409 5
+ 2858 2870
+ 2848 2871
* 409 1
= 2872 2873
= 1 1700
refl 106
law 2876
subst 2875 106 17 342 2877
subst 1840 17 106 2878 1842
= 2872 1
* 1 239
* 105 239
+ 900 2882
+ 2881 2883
+ 57 2884
* 1870 106
* 409 1700
= 1 2887
= 2887 1
+ 5 239
* 2890 1348
+ 17 371
* 2892 2805
= 2893 1
+ 57 900
+ 2881 2882
+ 2895 2896
+ 464 2858
* 120 371
+ 1043 2899
+ 2898 2900
= 2901 1
+ 900 2896
+ 57 2903
+ 2858 2900
+ 464 2905
+ 464 1
= 2906 2907
+ 1043 1
+ 2858 2909
+ 2858 1
+ 1043 2911
= 2910 2912
+ 2882 8
+ 2882 1
+ 5 2915
= 2914 2916
all 2917
spec 34 900 342
spec 2918 2881 2919
spec 2913 2882 2920
refl 2904
law 2922
subst 2908 2903 2884 2921 2923
+ 2898 1
+ 464 2911
= 2925 2926
+ 1049 5
+ 2928 1
+ 1049 8
= 2929 2930
all 2931
spec 23 57 342
spec 2932 900 2933
spec 2927 2896 2934
subst 2902 2904 2885 2924 2935
* 5 1348
* 239 1348
+ 2937 2938
* 17 2805
* 371 2805
+ 2940 2941
= 2942 1
+ 2895 2938
+ 2898 2941
= 2945 2925
= 2941 1
+ 242 2842
+ 503 2848
= 2949 1
+ 2881 2842
+ 1043 2848
= 2952 2909
= 505 913
spec 59 239 342
spec 2954 105 2955
refl 2951
law 2957
subst 2953 2842 2882 2956 2958
+ 1 2848
= 2949 2960
spec 2954 1 2955
refl 2948
law 2963
subst 2961 242 2881 2962 2964
subst 2950 2951 2896 2959 2965
* 371 8
+ 503 505
= 2967 2968
spec 2160 1 2161
spec 2969 105 2970
subst 2947 2948 2896 2966 2971
refl 2944
law 2973
subst 2946 2938 2896 2972 2974
+ 1 2941
= 2942 2976
= 2940 1
+ 52 900
+ 62 2858
+ 1 2858
= 2980 2981
refl 2979
law 2983
subst 2982 52 57 454 2984
* 105 8
+ 128 200
= 2986 2987
all 2988
spec 67 5 342
spec 2989 1 2990
spec 65 105 2991
subst 2978 2979 2895 2985 2992
refl 2939
law 2994
subst 2977 2937 2895 2993 2995
subst 2943 2944 2897 2975 2996
* 2892 1
+ 63 505
= 2998 2999
* 139 1
+ 200 52
= 3001 3002
all 3003
spec 73 5 342
spec 3004 239 3005
spec 3000 1348 3006
subst 2894 2939 2897 2997 3007
subst 2894 2897 2885 2936 3008
* 2890 106
* 2892 1700
= 3011 2998
refl 3010
law 3013
subst 3012 106 1348 2300 3014
* 1 1700
= 2887 3016
spec 1420 5 1421
refl 2886
law 3019
subst 3017 1870 2890 3018 3020
subst 2889 3010 2891 3015 3021
subst 2889 2891 2885 3009 3022
subst 2888 2886 2885 3023 3020
+ 2881 900
+ 57 3025
+ 2882 3026
+ 1043 2858
+ 464 3028
+ 2899 3029
= 3030 1
+ 2882 3025
+ 57 3032
+ 2899 3028
+ 464 3034
= 3035 2907
= 3034 1
+ 2882 900
+ 2881 3038
+ 2899 2858
+ 1043 3040
= 3041 2909
+ 2899 1
+ 1 2899
= 3043 3044
spec 15 2882 342
spec 3045 900 3046
refl 3039
law 3048
subst 3042 3038 2883 3047 3049
+ 2899 2909
+ 1043 3043
= 3051 3052
* 239 691
+ 3054 8
+ 3054 1
+ 5 3056
= 3055 3057
all 3058
spec 34 2882 342
spec 3059 2881 3060
spec 3053 900 3061
subst 3037 3039 2884 3050 3062
refl 3033
law 3064
subst 3036 3032 2884 3063 3065
+ 2899 2907
+ 464 3043
= 3067 3068
spec 3059 57 3060
spec 3069 3025 3070
subst 3031 3033 2885 3066 3071
* 1870 1
+ 900 3073
+ 2882 3074
+ 2899 2871
= 3076 3043
= 2871 1
+ 57 2881
+ 900 3079
+ 464 1043
+ 2858 3081
= 3082 1
+ 900 2881
+ 57 3084
+ 2858 1043
+ 464 3086
= 3087 2907
= 2911 2981
spec 15 900 342
spec 3089 2881 3090
refl 3085
law 3092
subst 3088 3084 3025 3091 3093
+ 2858 2907
= 3095 2926
spec 2918 57 2919
spec 3096 2881 3097
subst 3083 3085 3026 3094 3098
= 2871 2911
= 2870 1
* 2890 1
* 2892 5
= 3103 1
+ 52 242
+ 62 503
= 3106 1
+ 57 242
+ 464 503
= 3109 2907
refl 3108
law 3111
subst 3110 242 2881 2962 3112
= 3106 2129
refl 3105
law 3115
subst 3114 52 57 454 3116
subst 3107 3108 3079 3113 3117
spec 3000 1 3006
subst 3104 3105 3079 3118 3119
= 2870 57
refl 3073
law 3122
subst 3121 1870 2890 3018 3123
subst 3101 3102 3079 3120 3124
refl 3074
law 3126
subst 3100 3073 3079 3125 3127
subst 3078 3080 3026 3099 3128
refl 3075
law 3130
subst 3077 3074 3026 3129 3131
+ 1 2871
= 2872 3133
+ 2842 3074
refl 3135
law 3136
subst 3134 2842 2882 2956 3137
subst 2880 3075 3027 3132 3138
subst 2880 3027 2885 3072 3139
subst 2880 2885 2886 3024 3140
subst 2874 106 17 2879 3141
subst 2861 1870 120 2869 3142
mp 2856 2857 3143
intro 3144
mp 2853 342 3145
intro 3146
gen 3147
mp 109 342 3148
intro 3149
dne 3150
mp 2847 342 3151
intro 3152
gen 3153
mp 124 342 3154
intro 3155
dne 3156
intro 3157
intro 3158
gen 3159
gen 3160
gen 3161
gen 3162
mp 138 2841 3163
intro 3164
= 121 17
imp 3166 82
all 3167
imp 3168 82
= 1033 105
imp 3170 82
all 3171
imp 3172 82
+ 120 8
= 3174 17
spec 3171 8 342
+ 239 18
= 3177 1
= 3177 13
= 1 120
= 1 2763
refl 1700
law 3182
subst 3181 1700 105 342 3183
refl 105
law 3185
subst 3180 105 1700 3184 3186
+ 1 2805
+ 2763 5
= 1 3189
= 3189 1
+ 17 239
+ 3192 5
= 3193 1
+ 5 446
spec 32 120 2781
+ 17 1870
= 3197 25
spec 1035 1 1036
refl 2815
law 3200
subst 3198 121 446 3199 3201
+ 3192 1
+ 17 1033
= 3203 3204
spec 2792 120 2793
spec 3205 1 3206
subst 3194 2815 3195 3202 3207
subst 3194 3195 3188 3196 3208
= 3189 13
spec 1035 5 1036
refl 1859
law 3212
subst 3210 1700 2805 3211 3213
subst 3191 2814 3188 3209 3214
subst 3190 1859 3188 3215 3213
+ 120 13
+ 239 1780
= 3218 1
+ 1 1700
+ 5 2763
= 3221 8
refl 3220
law 3223
subst 3222 1700 2805 3211 3224
spec 1305 1 1306
spec 2309 5 3226
subst 3219 3220 3188 3225 3227
= 3177 1033
refl 3174
law 3230
subst 3229 8 13 1816 3231
subst 3178 3217 3188 3228 3232
subst 3178 3188 1859 3216 3233
subst 3179 1700 105 3187 3234
subst 3178 106 17 2879 3235
mp 3175 3176 3236
intro 3237
mp 3173 342 3238
intro 3239
gen 3240
mp 109 342 3241
intro 3242
dne 3243
mp 3169 342 3244
intro 3245
gen 3246
mp 109 342 3247
intro 3248
dne 3249
intro 3250
intro 3251
gen 3252
gen 3253
gen 3254
mp 119 3165 3255
intro 3256
= 805 1
spec 99 0 342
= 2407 1
subst 3260 5 1 342 807
mp 3258 3259 3261
intro 3262
intro 3263
gen 3264
gen 3265
mp 104 3257 3266
intro 3267
spec 93 1 342
spec 3 1 342
mp 3 3269 3270
intro 3271
gen 3272
mp 96 3268 3273
intro 3274
= 2323 1
spec 88 0 342
mp 3276 3277 2328
intro 3278
gen 3279
mp 91 3275 3280
intro 3281
* 1 0
= 3283 0
spec 83 0 342
mul0 1
law 3286
mp 3284 3285 3287
intro 3288
gen 3289
mp 86 3282 3290
intro 3291
* 62 166
* 5 166
* 17 3294
= 3293 3295
imp 77 3296
all 3297
* 52 0
* 5 3283
= 3299 3300
ind 77
* 62 0
= 3303 1
= 0 1
= 420 63
= 1 437
refl 3283
law 3308
subst 3307 3283 0 3287 3309
refl 437
law 3311
subst 3306 0 3283 3310 3312
= 1 420
subst 3314 437 0 470 3312
subst 3305 437 3300 3313 3315
mul0 52
law 3317
subst 3304 0 3300 3316 3318
mp 3301 3302 3319
* 427 6
= 3321 1
+ 75 62
* 427 5
+ 3324 427
= 3325 1
+ 76 62
* 105 62
+ 3328 427
= 3329 1
+ 52 5
* 17 3331
+ 62 17
* 105 3333
= 3334 200
* 17 6
= 1 3336
mulS 5 1
law 3338
refl 3294
law 3340
subst 3337 3294 3331 3339 3341
refl 3332
law 3343
subst 3335 3331 3294 3342 3344
= 1 3334
+ 62 1
* 105 3347
+ 3328 200
= 3348 3349
* 120 8
+ 273 275
= 3351 3352
all 3353
spec 67 17 342
spec 3354 52 3355
spec 3350 5 3356
subst 3346 3332 3327 3357 3344
subst 3330 3332 3295 3345 3358
+ 1 427
= 3325 3360
refl 3323
law 3362
subst 3361 75 76 342 3363
subst 3326 3327 3295 3359 3364
mulS 62 1
law 3366
subst 3322 3323 3295 3365 3367
intro 3368
gen 3369
mp 3298 3320 3370
gen 3371
gen 3372
mp 80 3292 3373
intro 3374
* 405 5
= 3376 1
* 1 18
* 5 405
= 3379 1
+ 451 57
+ 900 464
= 3382 1
+ 63 57
+ 128 464
+ 128 1
= 3385 3386
spec 59 1 342
spec 58 5 3388
refl 3384
law 3390
subst 3387 57 52 3389 3391
+ 1 464
= 3382 3393
spec 58 17 3388
refl 3381
law 3396
subst 3394 451 63 3395 3397
subst 3383 3384 70 3392 3398
* 5 106
+ 900 52
= 3400 3401
spec 67 1 342
spec 66 17 3403
spec 3402 5 3404
subst 3380 3381 70 3399 3405
* 405 1
* 1 405
= 3407 3408
spec 59 18 342
spec 3409 1 3410
subst 3377 3378 70 3406 3411
gen 3412
gen 3413
gen 3414
mp 74 3375 3415
intro 3416
* 17 2553
* 17 166
+ 62 3419
= 3418 3420
imp 65 3421
all 3422
* 5 2323
+ 52 437
= 3424 3425
ind 65
* 17 805
= 3428 1
= 62 1
+ 52 0
+ 62 0
= 3432 3347
refl 3431
law 3434
subst 3433 0 437 3315 3435
= 1 3432
add0 52
law 3438
subst 3437 3431 52 3439 3435
subst 3430 3431 3425 3436 3440
= 3428 63
refl 3424
law 3443
subst 3442 2323 1 2328 3444
subst 3429 52 3425 3441 3445
mp 3426 3427 3446
* 105 2567
= 3448 1
* 17 9
s 18
* 105 3451
= 3452 1
+ 61 17
* 105 18
+ 3455 105
= 3456 1
+ 64 17
+ 427 128
+ 3459 105
= 3460 1
+ 63 17
+ 62 3462
+ 128 105
+ 427 3464
+ 427 1
= 3465 3466
* 105 6
= 1 3468
mulS 17 1
law 3470
refl 3419
law 3472
subst 3469 3419 3462 3471 3473
refl 3463
law 3475
subst 3467 3462 3419 3474 3476
+ 3459 1
+ 427 3386
= 3478 3479
* 120 105
+ 3481 5
+ 3482 1
+ 3481 8
= 3483 3484
all 3485
spec 23 62 342
spec 3486 63 3487
spec 3480 17 3488
subst 3461 3463 3420 3477 3489
= 3456 1348
refl 3454
law 3492
subst 3491 61 64 342 3493
subst 3457 3458 3420 3490 3494
mulS 17 8
law 3496
subst 3453 3454 3420 3495 3497
= 3448 200
addS 5 1
law 3500
refl 3418
law 3502
subst 3499 2553 9 3501 3503
subst 3449 3450 3420 3498 3504
intro 3505
gen 3506
mp 3423 3447 3507
gen 3508
gen 3509
mp 68 3417 3510
intro 3511
* 166 5
= 3294 3513
imp 58 3514
all 3515
= 3283 48
ind 58
= 437 1
* 0 5
= 1 3520
spec 49 1 342
refl 48
law 3523
subst 3521 48 0 3522 3524
subst 3519 0 48 3525 3287
mp 3517 3518 3526
= 3336 1
= 3333 1
+ 57 5
* 6 17
= 1 3531
spec 55 1 342
spec 54 5 3533
refl 3513
law 3535
subst 3532 3513 3530 3534 3536
= 3333 42
refl 3331
law 3539
subst 3538 52 57 342 3540
subst 3529 3530 3513 3537 3541
subst 3528 3331 3513 3542 3339
intro 3543
gen 3544
mp 3516 3527 3545
gen 3546
mp 60 3512 3547
intro 3548
* 6 166
+ 3294 166
= 3550 3551
imp 54 3552
all 3553
* 166 0
+ 3283 0
= 3555 3556
ind 54
* 6 0
= 3559 1
+ 437 0
= 1 3561
add0 3283
law 3563
refl 3556
law 3565
subst 3562 3556 3283 3564 3566
subst 3305 3283 3556 3567 3310
mul0 166
law 3569
subst 3560 0 3556 3568 3570
mp 3557 3558 3571
* 149 6
= 3573 1
+ 51 6
* 149 5
+ 3576 149
= 3577 1
+ 53 6
+ 62 5
+ 3580 149
= 3581 1
+ 53 5
s 3583
+ 3580 17
s 3585
= 3586 1
+ 3331 1
s 3588
+ 3333 5
s 3590
= 3591 1
+ 3331 166
+ 3333 6
= 3594 2555
refl 3593
law 3596
subst 3595 3331 3294 3342 3597
= 1 3594
addS 3331 1
law 3600
subst 3599 3593 3589 3601 3597
subst 3592 3593 3551 3598 3602
= 3586 166
+ 3580 1
+ 3347 5
= 3605 3606
+ 427 5
+ 3608 1
+ 3466 5
= 3609 3610
all 3611
spec 29 52 342
spec 3612 1 3613
spec 3607 5 3614
refl 3584
law 3616
subst 3604 3583 3588 3615 3617
subst 3587 3589 3551 3603 3618
addS 53 5
law 3620
subst 3582 3584 3551 3619 3621
= 3577 2559
refl 3575
law 3624
subst 3623 51 53 342 3625
subst 3578 3579 3551 3622 3626
mulS 6 1
law 3628
subst 3574 3575 3551 3627 3629
intro 3630
gen 3631
mp 3554 3572 3632
gen 3633
mp 56 3549 3634
intro 3635
* 0 166
= 3637 0
imp 49 3638
all 3639
* 0 0
= 3641 0
ind 49
mul0 0
law 3644
mp 3642 3643 3645
* 0 6
= 3647 1
+ 48 0
+ 3520 0
= 3650 1
add0 48
law 3652
subst 3651 48 0 342 3653
mulS 0 1
law 3655
subst 3648 3649 0 3654 3656
intro 3657
gen 3658
mp 3640 3646 3659
mp 50 3636 3660
intro 3661
= 106 25
= 105 17
imp 3663 3664
= 121 8
= 120 5
imp 3666 3667
all 3668
spec 40 17 342
spec 3669 5 3670
spec 3665 1 3671
= 139 1
= 1313 1
spec 14 5 2318
subst 3674 13 8 3675 342
subst 3673 42 8 3676 1351
mp 36 3672 3677
intro 3678
gen 3679
gen 3680
gen 3681
mp 47 3662 3682
intro 3683
+ 17 166
= 3685 2553
imp 3686 37
imp 38 3687
all 3688
= 805 2323
imp 3690 97
ind 38
subst 3260 2323 1 2328 342
subst 782 805 1 3693 2574
intro 3694
mp 3691 3692 3695
= 2661 9
inj 25 8
law 3698
+ 105 6
= 3700 1
subst 3701 2553 9 3501 342
= 1 3700
addS 17 1
law 3704
refl 3685
law 3706
subst 3703 3685 2661 3705 3707
subst 2664 3685 9 3702 3708
mp 3697 3699 3709
mp 36 342 3710
intro 3711
intro 3712
gen 3713
mp 3689 3696 3714
gen 3715
gen 3716
mp 41 3684 3717
intro 3718
+ 105 18
= 3720 1
+ 405 5
= 3722 1
+ 1780 1
+ 1924 1
+ 17 106
= 3725 3726
spec 2792 17 2793
spec 3727 1 3728
= 3722 13
spec 1349 5 1350
refl 19
law 3732
subst 3730 18 1780 3731 3733
subst 3723 3724 31 3729 3734
= 1 3722
+ 405 1
+ 105 25
= 3737 3738
= 1859 3174
all 3740
spec 23 17 342
spec 3741 5 3742
spec 3739 1 3743
subst 3736 19 20 3744 3733
subst 3721 19 31 3735 3745
gen 3746
gen 3747
gen 3748
mp 35 3719 3749
intro 3750
+ 17 13
+ 139 17
= 1 3753
spec 3741 1 3742
spec 2791 5 3755
refl 26
law 3757
subst 3754 26 3752 3756 3758
= 3720 106
refl 20
law 3761
subst 3760 8 13 1816 3762
subst 3721 3752 26 3759 3763
subst 3723 20 26 3764 3744
gen 3765
gen 3766
gen 3767
mp 30 3751 3768
intro 3769
+ 18 166
+ 17 2553
= 3771 3772
imp 21 3773
all 3774
+ 8 0
+ 5 2323
= 3776 3777
ind 21
+ 18 0
= 3780 1
= 18 25
= 1 805
refl 2323
law 3784
subst 3783 2323 1 2328 3785
refl 8
law 3787
subst 3782 1 2323 3786 3788
add0 8
law 3790
subst 3781 8 3777 3789 3791
mp 3778 3779 3792
+ 405 6
= 3794 1
s 19
s 3722
= 3797 1
s 20
s 3720
= 3800 1
+ 17 9
+ 105 3451
= 3803 106
= 1 2567
subst 3805 2553 9 3501 2630
refl 3802
law 3807
subst 3804 9 2553 3806 3808
= 1 3803
addS 17 8
law 3811
subst 3810 3802 3799 3812 3808
subst 3801 3802 3772 3809 3813
= 3797 166
refl 3796
law 3816
subst 3815 19 20 342 3817
subst 3798 3799 3772 3814 3818
addS 18 1
law 3820
subst 3795 3796 3772 3819 3821
intro 3822
gen 3823
mp 3775 3793 3824
gen 3825
gen 3826
mp 24 3770 3827
intro 3828
+ 166 5
= 2553 3830
imp 14 3831
all 3832
= 2323 2
ind 14
= 1 1860
refl 2
law 3837
subst 3836 2 1 3270 3838
subst 3258 1 2 3839 2328
mp 3834 3835 3840
= 3451 1
s 13
+ 6 17
= 1 3844
spec 11 1 342
spec 10 5 3846
refl 3830
law 3848
subst 3845 3830 3843 3847 3849
= 3451 166
refl 9
law 3852
subst 3851 8 13 342 3853
subst 3842 3843 3830 3850 3854
subst 2568 9 3830 3855 3501
intro 3856
gen 3857
mp 3833 3841 3858
gen 3859
mp 16 3829 3860
intro 3861
+ 6 166
s 2553
= 3863 3864
imp 10 3865
all 3866
+ 166 0
= 3868 2324
ind 10
+ 6 0
= 3871 1
subst 2517 1 2323 3786 2542
add0 166
law 3874
subst 3872 166 2324 3873 3875
mp 3869 3870 3876
+ 149 6
= 3878 1
s 7
s 2569
= 3881 1
s 9
s 3451
= 3884 166
refl 3883
law 3886
subst 3885 9 2553 3806 3887
= 3881 166
refl 3880
law 3890
subst 3889 7 9 342 3891
subst 3882 3883 3864 3888 3892
addS 6 1
law 3894
subst 3879 3880 3864 3893 3895
intro 3896
gen 3897
mp 3867 3877 3898
gen 3899
mp 12 3862 3900
intro 3901
+ 0 166
= 3903 166
imp 3 3904
all 3905
+ 0 0
= 3907 0
ind 3
add0 0
law 3910
mp 3908 3909 3911
+ 0 6
= 3913 1
s 2
s 1860
= 3916 166
refl 3915
law 3918
subst 3917 2 1 342 3919
addS 0 1
law 3921
subst 3914 3915 166 3920 3922
intro 3923
gen 3924
mp 3906 3912 3925
mp 4 3902 3926"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 5 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = (n0 + n1)) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0)))))) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = (n0 + n1)) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0)))))) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = (n0 + n1))) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0)))))) ∧ ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = (n0 + n1))) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0))))))))))) :=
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
