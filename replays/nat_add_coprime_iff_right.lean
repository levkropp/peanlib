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
v n3
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n4
+ 9 3
= 2 10
imp 11 5
all 12
imp 13 5
v n2
= 2 15
imp 16 5
all 17
imp 18 5
z
s 20
= 1 21
imp 19 22
imp 14 23
all 24
imp 8 23
all 26
imp 25 27
imp 27 25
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
imp 317 348
all 351
imp 350 352
imp 352 350
imp 354 82
imp 353 355
imp 356 82
+ 343 128
+ 120 200
= 358 359
imp 360 82
all 361
imp 362 82
imp 363 82
all 364
imp 365 82
v n6
+ 367 239
+ 368 273
= 369 276
imp 370 82
all 371
imp 372 82
imp 373 82
all 374
imp 375 82
= 52 368
imp 377 82
all 378
imp 379 82
imp 380 320
all 381
imp 382 328
imp 328 382
imp 384 82
imp 383 385
imp 386 82
imp 376 387
= 52 239
imp 389 82
all 390
imp 391 82
imp 392 319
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
spec 388 17 407
+ 17 239
+ 409 273
+ 239 275
= 410 411
imp 412 82
all 413
imp 414 82
imp 415 82
all 416
imp 417 82
+ 62 105
* 17 0
+ 419 420
+ 105 63
= 421 422
imp 423 82
all 424
imp 425 82
* 105 17
+ 427 120
+ 428 128
= 429 359
imp 430 82
all 431
imp 432 82
imp 433 82
spec 434 0 342
+ 52 17
* 5 0
+ 436 437
+ 17 52
= 438 439
spec 424 1 342
= 421 1
+ 57 17
+ 105 62
= 1 444
= 444 1
+ 17 57
+ 1 105
= 106 448
spec 15 17 342
spec 449 57 450
= 444 106
* 1 17
= 63 453
spec 59 5 342
spec 454 1 455
refl 439
law 457
subst 452 52 57 456 458
subst 446 447 443 451 459
subst 445 439 443 460 458
+ 443 0
add0 443
law 463
+ 443 437
* 5 17
+ 466 105
+ 467 420
+ 467 1
= 468 469
mul0 5
law 471
refl 465
law 473
subst 470 437 0 472 474
+ 1 420
= 421 476
= 419 448
refl 436
law 479
subst 478 52 57 456 480
refl 438
law 482
subst 477 436 443 481 483
subst 442 465 462 475 484
subst 442 462 443 464 485
subst 442 443 439 461 486
mp 440 441 487
intro 488
mp 426 435 489
intro 490
subst 418 52 105 342 491
mp 366 408 492
mp 357 342 493
intro 494
gen 495
mp 312 342 496
intro 497
dne 498
intro 499
gen 500
gen 501
gen 502
intro 503
imp 317 393
all 505
imp 506 397
imp 266 507
* 367 5
+ 105 509
* 367 1
+ 17 511
= 510 512
imp 513 82
all 514
imp 515 82
imp 516 82
all 517
imp 518 82
= 52 367
imp 520 82
all 521
imp 522 82
imp 523 319
imp 313 524
all 525
imp 326 524
all 527
imp 526 528
imp 519 529
all 530
spec 332 17 342
spec 531 5 532
spec 508 1 533
mp 283 534 342
mp 322 535 342
intro 536
mp 329 342 537
imp 259 398
spec 531 1 532
spec 539 5 540
+ 17 240
+ 120 242
= 542 543
imp 544 82
all 545
imp 546 82
imp 547 82
all 548
imp 549 82
imp 266 550
+ 17 509
+ 105 511
= 552 553
imp 554 82
all 555
imp 556 82
imp 557 82
all 558
imp 559 82
imp 519 560
all 561
spec 295 17 342
spec 562 5 563
spec 551 1 564
mp 283 565 342
mp 292 541 566
mp 328 567 342
intro 568
mp 334 538 569
intro 570
intro 571
gen 572
gen 573
gen 574
mp 341 504 575
intro 576
spec 505 1 342
+ 120 62
+ 0 63
= 579 580
imp 581 82
all 582
imp 583 82
imp 584 82
all 585
imp 586 82
spec 237 1 342
spec 236 17 588
= 444 580
imp 590 82
all 591
imp 592 82
imp 593 82
all 594
imp 595 82
= 579 422
imp 597 82
all 598
imp 599 82
imp 600 82
all 601
imp 602 82
+ 239 128
= 604 359
imp 605 82
all 606
imp 607 82
imp 608 82
all 609
imp 610 82
+ 120 128
+ 17 200
= 612 613
imp 614 82
all 615
imp 616 82
imp 617 82
all 618
imp 619 82
= 604 613
imp 621 82
all 622
imp 623 82
imp 624 82
all 625
imp 626 82
imp 620 627
imp 611 628
+ 367 273
= 630 285
imp 631 82
all 632
imp 633 82
imp 634 82
all 635
imp 636 82
= 630 276
imp 638 82
all 639
imp 640 82
imp 641 82
all 642
imp 643 82
imp 283 644
imp 637 645
all 646
spec 271 1 342
spec 270 17 648
spec 647 5 649
spec 629 0 650
+ 120 63
= 444 652
imp 653 82
all 654
imp 655 82
imp 656 82
all 657
imp 658 82
= 223 359
imp 660 82
all 661
imp 662 82
imp 663 82
all 664
imp 665 82
imp 620 666
spec 295 1 342
spec 294 5 668
spec 667 17 669
= 251 543
imp 671 82
all 672
imp 673 82
imp 674 82
all 675
imp 676 82
= 63 239
imp 678 82
all 679
imp 680 82
+ 120 509
= 682 512
imp 683 82
all 684
imp 685 82
imp 686 82
all 687
imp 688 82
imp 689 620
imp 681 690
= 200 367
imp 692 82
all 693
imp 694 82
v n7
* 696 5
+ 105 697
* 696 1
+ 17 699
= 698 700
imp 701 82
all 702
imp 703 82
imp 704 82
all 705
imp 706 82
imp 707 283
imp 695 708
all 709
spec 305 1 342
spec 304 105 711
spec 710 5 712
spec 691 17 713
mp 317 714 342
+ 239 509
= 716 512
imp 717 82
all 718
imp 719 82
imp 720 82
all 721
imp 722 82
+ 239 511
= 552 724
imp 725 82
all 726
imp 727 82
imp 728 82
all 729
imp 730 82
imp 723 731
+ 17 697
+ 105 699
= 733 734
imp 735 82
all 736
imp 737 82
imp 738 82
all 739
imp 740 82
imp 707 741
all 742
spec 295 105 342
spec 743 17 744
spec 732 5 745
mp 250 746 342
mp 677 715 747
mp 659 670 748
mp 603 651 749
spec 308 1 342
spec 307 5 751
mp 326 752 342
mp 596 750 753
mp 587 589 754
mp 313 578 755
mp 317 756 342
intro 757
intro 758
gen 759
intro 760
intro 761
gen 762
gen 763
gen 764
mp 333 577 765
intro 766
+ 0 275
= 274 768
imp 769 82
all 770
imp 771 82
imp 772 82
all 773
imp 774 82
* 105 0
+ 17 776
= 777 224
imp 778 82
all 779
imp 780 82
spec 773 0 342
+ 5 420
= 783 580
spec 779 1 342
= 777 1
= 17 1
= 128 1
+ 0 128
= 1 789
= 789 1
+ 0 453
spec 3 453 342
= 789 2
* 1 105
= 200 795
spec 59 17 342
spec 796 1 797
refl 580
law 799
subst 794 63 453 798 800
subst 791 792 453 793 801
subst 790 580 453 802 800
subst 788 453 580 803 798
= 1 128
refl 63
law 806
subst 805 63 5 342 807
subst 787 63 580 804 808
+ 5 0
add0 5
law 811
= 777 25
mul0 17
law 814
refl 783
law 816
subst 813 420 0 815 817
subst 786 810 5 812 818
subst 786 5 580 809 819
mp 784 785 820
intro 821
mp 781 782 822
intro 823
mp 775 342 824
intro 825
gen 826
mp 234 342 827
intro 828
dne 829
intro 830
gen 831
gen 832
mp 309 767 833
intro 834
= 682 553
imp 836 82
all 837
imp 838 82
imp 839 82
all 840
imp 841 82
+ 239 697
+ 120 699
= 843 844
imp 845 82
all 846
imp 847 82
imp 848 82
all 849
imp 850 82
v n8
* 852 5
+ 367 853
* 852 1
+ 239 855
= 854 856
imp 857 82
all 858
imp 859 82
imp 860 82
all 861
imp 862 82
* 696 427
+ 239 864
= 865 844
imp 866 82
all 867
imp 868 82
spec 861 62 342
* 367 62
+ 120 871
* 367 63
+ 105 873
= 872 874
spec 867 63 342
= 865 1
* 367 17
* 878 5
+ 120 879
* 696 105
* 881 17
+ 239 882
= 883 1
+ 239 878
= 885 1
= 682 1
* 878 1
+ 105 888
* 881 5
+ 120 890
= 891 1
* 17 367
* 1 893
+ 894 105
* 696 128
+ 120 896
= 1 897
= 897 1
+ 105 894
+ 1 120
= 121 901
spec 15 105 342
spec 902 894 903
= 897 121
= 896 1
* 367 453
* 5 105
* 696 908
= 909 1
* 1 878
* 5 881
= 912 52
* 1 696
= 699 914
spec 59 367 342
spec 915 17 916
refl 911
law 918
subst 913 878 893 917 919
* 1 367
* 921 17
* 5 696
* 923 1
* 5 699
= 924 925
spec 79 1 342
spec 78 367 927
spec 926 17 928
* 511 17
* 697 105
= 931 795
spec 915 1 916
refl 930
law 934
subst 932 511 921 933 935
= 1 931
* 697 1
* 696 52
= 938 939
* 853 1
* 852 52
= 941 942
all 943
spec 79 367 342
spec 944 1 945
spec 940 17 946
subst 937 930 907 947 935
subst 910 930 922 936 948
subst 910 922 911 929 949
subst 910 911 894 920 950
= 896 699
refl 873
law 953
subst 952 63 453 798 954
subst 906 907 894 951 955
refl 874
law 957
subst 905 873 894 956 958
subst 899 900 895 904 959
subst 898 874 895 960 958
= 891 121
= 890 1
* 893 1
* 105 696
* 965 5
= 966 1
* 17 921
* 105 923
= 969 1
* 453 367
* 908 1
* 5 200
= 972 973
spec 78 17 927
spec 974 367 975
* 63 367
* 128 696
= 978 914
refl 977
law 980
subst 979 63 453 798 981
= 1 978
* 128 1
* 105 52
= 984 985
* 273 1
* 120 52
= 987 988
all 989
spec 79 17 342
spec 990 1 991
spec 986 367 992
subst 983 977 968 993 981
subst 970 977 971 982 994
subst 970 971 894 976 995
* 17 511
* 105 697
= 998 200
refl 997
law 1000
subst 999 511 921 933 1001
* 965 1
* 105 699
= 1003 1004
spec 990 367 991
spec 1005 1 1006
subst 967 997 968 1002 1007
subst 967 968 894 996 1008
= 890 57
refl 888
law 1011
subst 1010 878 893 917 1012
subst 963 964 894 1009 1013
refl 889
law 1015
subst 962 888 894 1014 1016
subst 892 900 895 904 1017
subst 892 895 874 961 1018
+ 120 57
= 682 1020
= 1 881
refl 878
law 1023
subst 1022 878 239 342 1024
refl 243
law 1026
subst 1021 239 878 1025 1027
subst 887 889 874 1019 1028
subst 886 243 874 1029 342
+ 239 453
= 883 1031
refl 880
law 1033
subst 1032 878 239 342 1034
subst 884 241 874 1030 1035
* 5 893
+ 1037 120
= 1 883
+ 120 1037
+ 239 1
+ 1 239
= 1041 1042
spec 15 120 342
spec 1043 1037 1044
= 883 1041
= 882 1
* 893 5
* 965 17
= 1049 1
* 5 367
* 17 1051
* 17 696
* 105 1053
= 1054 1
* 466 367
* 17 105
* 1057 1
* 17 200
= 1058 1059
all 986
spec 79 5 342
spec 1061 17 1062
spec 1060 367 1063
* 62 367
* 427 696
= 1066 914
spec 796 5 797
refl 1065
law 1069
subst 1067 62 466 1068 1070
= 1 1066
* 427 1
* 105 63
= 1073 1074
spec 990 5 991
spec 1075 367 1076
subst 1072 1065 1052 1077 1070
subst 1055 1065 1056 1071 1078
subst 1055 1056 1037 1064 1079
* 17 509
* 696 17
* 105 1082
= 1083 200
spec 915 5 916
refl 1081
law 1086
subst 1084 509 1051 1085 1087
spec 1005 5 1006
subst 1050 1081 1052 1088 1089
subst 1050 1052 1037 1080 1090
= 882 453
refl 879
law 1093
subst 1092 878 893 917 1094
subst 1047 1048 1037 1091 1095
subst 1046 879 1037 1096 1034
subst 884 1040 1038 1045 1097
subst 1039 880 1038 1098 1034
= 865 1041
= 864 1
* 367 466
* 696 1057
= 1103 1
* 5 878
* 17 881
= 1106 63
refl 1105
law 1108
subst 1107 878 893 917 1109
* 1051 17
* 1053 1
* 17 699
= 1112 1113
spec 1061 367 1062
spec 1114 17 1115
* 509 17
* 1082 105
= 1118 795
refl 1117
law 1120
subst 1119 509 1051 1085 1121
= 1 1118
* 1082 1
* 696 63
= 1124 1125
spec 944 5 945
spec 1126 17 1127
subst 1123 1117 1102 1128 1121
subst 1104 1117 1111 1122 1129
subst 1104 1111 1105 1116 1130
subst 1104 1105 1037 1110 1131
= 864 699
refl 871
law 1134
subst 1133 62 466 1068 1135
subst 1101 1102 1037 1132 1136
refl 872
law 1138
subst 1100 871 1037 1137 1139
subst 877 1040 1038 1045 1140
subst 877 1038 880 1099 1141
subst 877 880 874 1036 1142
mp 875 876 1143
intro 1144
mp 869 870 1145
intro 1146
mp 863 342 1147
intro 1148
gen 1149
mp 246 342 1150
intro 1151
dne 1152
mp 851 342 1153
intro 1154
gen 1155
mp 249 342 1156
intro 1157
dne 1158
mp 842 342 1159
intro 1160
gen 1161
mp 299 342 1162
intro 1163
dne 1164
intro 1165
intro 1166
gen 1167
gen 1168
gen 1169
gen 1170
mp 306 835 1171
intro 1172
= 682 724
imp 1174 82
all 1175
imp 1176 82
imp 1177 82
all 1178
imp 1179 82
spec 1178 1 342
= 276 274
spec 672 5 342
* 239 17
+ 120 1184
= 1 1185
refl 274
law 1187
subst 1186 274 276 342 1188
mp 1182 1183 1189
intro 1190
mp 674 1181 1191
intro 1192
mp 1180 342 1193
intro 1194
gen 1195
mp 279 342 1196
intro 1197
dne 1198
mp 677 342 1199
intro 1200
gen 1201
mp 282 342 1202
intro 1203
dne 1204
intro 1205
gen 1206
gen 1207
gen 1208
mp 296 1173 1209
intro 1210
= 716 553
imp 1212 82
all 1213
imp 1214 82
imp 1215 82
all 1216
imp 1217 82
+ 367 697
= 1219 844
imp 1220 82
all 1221
imp 1222 82
imp 1223 82
all 1224
imp 1225 82
+ 696 853
= 1227 856
imp 1228 82
all 1229
imp 1230 82
imp 1231 82
all 1232
imp 1233 82
v n9
* 1235 5
+ 852 1236
* 1235 1
+ 367 1238
= 1237 1239
imp 1240 82
all 1241
imp 1242 82
imp 1243 82
all 1244
imp 1245 82
+ 120 17
* 852 1247
+ 696 1248
= 1249 856
imp 1250 82
all 1251
imp 1252 82
spec 1244 139 342
* 696 139
+ 367 1255
* 696 25
+ 120 1257
= 1256 1258
spec 1251 25 342
= 1249 1
+ 367 881
+ 1262 697
* 852 120
+ 696 1264
* 852 17
+ 1265 1266
= 1267 1
+ 239 1082
+ 1269 697
* 852 105
+ 367 1271
+ 1272 1266
= 1273 1
+ 843 1082
+ 367 1266
+ 1276 1271
= 1277 1
+ 844 1082
+ 239 853
+ 1280 1271
= 1281 1
+ 1053 120
+ 914 1283
* 852 139
+ 239 1285
= 1 1286
= 1286 1
+ 914 1053
+ 120 1289
* 5 852
* 105 852
+ 1291 1292
+ 239 1293
= 1294 1
+ 120 1053
+ 914 1296
+ 239 1292
+ 1291 1298
+ 1291 1
= 1299 1300
spec 1043 1053 1044
refl 1297
law 1303
subst 1301 1296 1283 1302 1304
+ 239 1300
+ 1291 1041
= 1306 1307
+ 367 8
+ 367 1
+ 5 1310
= 1309 1311
all 1312
spec 34 120 342
spec 1313 914 1314
spec 1308 1053 1315
subst 1295 1297 1284 1305 1316
= 1286 1041
= 1285 1
* 696 42
+ 5 105
* 852 1321
= 1322 1
+ 699 1082
+ 853 1271
= 1325 1
+ 914 1082
+ 1291 1271
= 1328 1300
* 1 852
= 855 1330
spec 59 696 342
spec 1331 17 1332
refl 1327
law 1334
subst 1329 1082 1053 1333 1335
+ 1 1271
= 1325 1337
spec 1331 1 1332
refl 1324
law 1340
subst 1338 699 914 1339 1341
subst 1326 1327 1289 1336 1342
* 852 8
+ 853 855
= 1344 1345
* 1235 8
+ 1236 1238
= 1347 1348
all 1349
spec 67 696 342
spec 1350 1 1351
spec 1346 17 1352
subst 1323 1324 1289 1343 1353
= 1285 855
spec 449 1 450
refl 1257
law 1357
subst 1355 25 42 1356 1358
subst 1319 1320 1289 1354 1359
refl 1258
law 1361
subst 1318 1257 1289 1360 1362
subst 1288 1290 1284 1317 1363
subst 1287 1258 1284 1364 1362
+ 914 120
+ 1366 1053
+ 1291 239
+ 1368 1292
= 1369 1
+ 1368 1
= 1371 1307
* 17 1235
+ 1373 5
+ 1374 1
+ 1373 8
= 1375 1376
all 1377
spec 23 914 342
spec 1378 120 1379
spec 1372 1053 1380
subst 1370 1297 1284 1305 1381
+ 1366 1082
+ 1368 1271
= 1384 1371
refl 1383
law 1386
subst 1385 1082 1053 1333 1387
= 1281 1337
= 1280 1
+ 120 914
spec 1043 914 1044
= 1280 1041
refl 844
law 1394
subst 1393 699 914 1339 1395
subst 1390 1391 1366 1392 1396
refl 1279
law 1398
subst 1389 844 1366 1397 1399
subst 1282 1383 1367 1388 1400
subst 1282 1367 1284 1382 1401
subst 1282 1284 1258 1365 1402
= 1277 1337
refl 1275
law 1405
subst 1404 843 844 342 1406
subst 1278 1279 1258 1403 1407
+ 1053 239
+ 923 1409
= 1 1277
+ 923 239
+ 1412 1053
* 17 852
+ 1414 367
+ 1415 1292
= 1416 1
+ 239 1053
+ 923 1418
+ 367 1292
+ 1414 1420
+ 1414 1
= 1421 1422
+ 1 367
= 1310 1424
spec 15 239 342
spec 1425 1053 1426
refl 1419
law 1428
subst 1423 1418 1409 1427 1429
+ 1415 1
+ 1414 1310
= 1431 1432
* 105 1235
+ 1434 5
+ 1435 1
+ 1434 8
= 1436 1437
all 1438
spec 23 923 342
spec 1439 239 1440
spec 1433 1053 1441
subst 1417 1419 1410 1430 1442
+ 1412 1082
+ 1415 1271
= 1445 1431
refl 1444
law 1447
subst 1446 1082 1053 1333 1448
= 1276 1
+ 239 923
spec 1425 923 1426
= 1276 1310
spec 1331 5 1332
refl 843
law 1455
subst 1453 697 923 1454 1456
subst 1450 1451 1412 1452 1457
subst 1404 843 1412 1458 1406
subst 1278 1444 1413 1449 1459
subst 1278 1413 1410 1443 1460
subst 1411 1275 1410 1461 1406
+ 1409 923
+ 1292 367
+ 1464 1414
= 1465 1
+ 1053 1412
+ 1292 1422
+ 1292 1
+ 1414 1469
= 1468 1470
* 120 1235
+ 1472 8
+ 1472 1
+ 5 1474
= 1473 1475
all 1476
spec 34 1053 342
spec 1477 923 1478
spec 1471 239 1479
+ 1053 1451
+ 367 1414
+ 1292 1482
= 1483 1469
refl 1481
law 1485
subst 1484 1451 1412 1452 1486
+ 1464 1
+ 1292 1310
= 1488 1489
+ 1472 5
+ 1491 1
= 1492 1473
all 1493
spec 23 1053 342
spec 1494 239 1495
spec 1490 923 1496
subst 1466 1481 1467 1487 1497
subst 1466 1467 1410 1480 1498
+ 1409 697
+ 1464 1266
= 1501 1488
refl 1500
law 1503
subst 1502 697 923 1454 1504
+ 1 1266
= 1273 1506
= 1272 1
= 1272 1310
refl 1269
law 1510
subst 1509 1082 1053 1333 1511
subst 1508 1418 1409 1427 1512
refl 1270
law 1514
subst 1507 1269 1409 1513 1515
subst 1274 1500 1463 1505 1516
subst 1274 1463 1410 1499 1517
subst 1274 1410 1275 1462 1518
subst 1274 1275 1258 1408 1519
= 1267 1506
refl 1263
law 1522
subst 1521 1262 1269 342 1523
subst 1268 1270 1258 1520 1524
+ 965 367
+ 923 1526
= 1 1267
+ 1526 923
* 120 852
+ 1530 696
+ 1531 1414
= 1532 1
+ 923 367
+ 965 1534
+ 1530 1422
+ 1530 1
+ 1414 1537
= 1536 1538
* 239 1235
+ 1540 8
+ 1540 1
+ 5 1542
= 1541 1543
all 1544
spec 34 965 342
spec 1545 923 1546
spec 1539 367 1547
+ 367 923
+ 965 1549
+ 696 1414
+ 1530 1551
= 1552 1537
+ 696 1
+ 1 696
= 1554 1555
spec 15 367 342
spec 1556 923 1557
refl 1550
law 1559
subst 1553 1549 1534 1558 1560
+ 1531 1
+ 1530 1554
= 1562 1563
+ 1540 5
+ 1565 1
= 1566 1541
all 1567
spec 23 965 342
spec 1568 367 1569
spec 1564 923 1570
subst 1533 1550 1535 1561 1571
subst 1533 1535 1527 1548 1572
+ 1526 697
+ 1531 1266
= 1575 1562
refl 1574
law 1577
subst 1576 697 923 1454 1578
= 1265 1
+ 367 965
spec 1556 965 1557
= 1265 1554
spec 1331 105 1332
refl 1262
law 1585
subst 1583 881 965 1584 1586
subst 1580 1581 1526 1582 1587
subst 1521 1262 1526 1588 1523
subst 1268 1574 1529 1579 1589
subst 1268 1529 1527 1573 1590
subst 1528 1263 1527 1591 1523
+ 923 965
+ 367 1593
+ 1414 1530
+ 696 1595
= 1596 1
+ 923 1581
+ 696 1530
+ 1414 1599
= 1600 1422
refl 1598
law 1602
subst 1601 1581 1526 1582 1603
+ 696 1422
+ 1414 1554
= 1605 1606
+ 852 8
+ 852 1
+ 5 1609
= 1608 1610
all 1611
spec 34 367 342
spec 1612 923 1613
spec 1607 965 1614
subst 1597 1598 1527 1604 1615
= 1249 1554
= 1248 1
* 696 1321
+ 17 120
* 852 1620
= 1621 1
+ 697 881
+ 1266 1264
= 1624 1
+ 923 881
+ 1414 1264
= 1627 1422
refl 1626
law 1629
subst 1628 881 965 1584 1630
+ 1 1264
= 1624 1632
refl 1623
law 1634
subst 1633 697 923 1454 1635
subst 1625 1626 1593 1631 1636
* 852 25
+ 1266 855
= 1638 1639
spec 1350 5 1351
spec 1640 105 1641
subst 1622 1623 1593 1637 1642
= 1248 855
spec 902 5 903
refl 1255
law 1646
subst 1644 139 1321 1645 1647
subst 1618 1619 1593 1643 1648
refl 1256
law 1650
subst 1617 1255 1593 1649 1651
subst 1261 1594 1527 1616 1652
subst 1261 1527 1263 1592 1653
subst 1261 1263 1258 1525 1654
mp 1259 1260 1655
intro 1656
mp 1253 1254 1657
intro 1658
mp 1246 342 1659
intro 1660
gen 1661
mp 847 342 1662
intro 1663
dne 1664
mp 1234 342 1665
intro 1666
gen 1667
mp 850 342 1668
intro 1669
dne 1670
mp 1226 342 1671
intro 1672
gen 1673
mp 246 342 1674
intro 1675
dne 1676
mp 1218 342 1677
intro 1678
gen 1679
mp 249 342 1680
intro 1681
dne 1682
intro 1683
intro 1684
gen 1685
gen 1686
gen 1687
gen 1688
mp 272 1211 1689
intro 1690
+ 105 126
= 275 1692
imp 1693 82
all 1694
imp 1695 82
= 275 126
imp 1697 82
all 1698
imp 1699 82
= 242 5
imp 1701 82
all 1702
imp 1703 82
+ 120 5
= 242 1705
imp 1706 82
all 1707
imp 1708 82
= 242 120
imp 1710 82
all 1711
imp 1712 82
imp 1709 1713
imp 1704 1714
= 511 5
imp 1716 82
all 1717
imp 1718 82
= 511 18
imp 1720 82
all 1721
imp 1722 82
= 511 17
imp 1724 82
all 1725
imp 1726 82
imp 1723 1727
imp 1719 1728
all 1729
spec 221 105 342
spec 1730 17 1731
spec 1715 128 1732
= 128 128
spec 1698 5 342
refl 128
law 1736
mp 1734 1735 1737
intro 1738
mp 1700 1733 1739
= 200 223
spec 1694 1 342
= 273 1
= 1 1692
refl 223
law 1745
subst 1744 223 224 342 1746
+ 0 273
= 1 1748
= 1748 1
+ 0 795
spec 3 795 342
= 1748 2
* 1 120
= 275 1754
spec 59 105 342
spec 1755 1 1756
refl 224
law 1758
subst 1753 200 795 1757 1759
subst 1750 1751 795 1752 1760
subst 1749 224 795 1761 1759
subst 1743 795 224 1762 1757
subst 1743 224 223 1747 1763
mp 1741 1742 1764
intro 1765
mp 1696 1740 1766
mp 300 342 1767
intro 1768
gen 1769
mp 227 342 1770
intro 1771
dne 1772
mp 204 342 1773
intro 1774
gen 1775
mp 230 342 1776
intro 1777
dne 1778
intro 1779
gen 1780
gen 1781
mp 238 1691 1782
intro 1783
+ 5 17
= 200 1785
imp 1786 82
all 1787
imp 1788 82
= 275 17
imp 1790 82
all 1791
imp 1792 82
= 275 18
imp 1794 82
all 1795
imp 1796 82
= 275 5
imp 1798 82
all 1799
imp 1800 82
imp 1797 1801
imp 1793 1802
= 242 17
imp 1804 82
all 1805
imp 1806 82
= 242 18
imp 1808 82
all 1809
imp 1810 82
imp 1811 1704
imp 1807 1812
all 1813
spec 216 17 342
spec 1814 1 1815
spec 1803 5 1816
mp 212 1817 342
= 25 42
spec 15 5 342
spec 1819 1 1820
subst 1801 8 13 1821 342
mp 1789 1818 1822
intro 1823
intro 1824
gen 1825
gen 1826
gen 1827
mp 222 1784 1828
intro 1829
= 275 405
imp 1831 82
all 1832
= 242 105
imp 1834 82
all 1835
imp 1836 82
+ 120 105
+ 1838 1
= 1839 120
imp 1840 82
all 1841
imp 1842 82
= 17 0
= 1 105
refl 17
law 1846
subst 1845 17 0 342 1847
spec 85 120 342
subst 1719 0 17 1848 1849
intro 1850
= 106 0
imp 1852 82
all 1853
imp 1854 82
spec 198 17 342
+ 105 120
+ 1857 1
+ 0 120
= 1858 1859
imp 1860 82
all 1861
imp 1862 82
+ 1705 1
+ 0 5
= 1864 1865
imp 1866 82
all 1867
imp 1868 82
= 121 0
imp 1870 82
all 1871
imp 1872 82
imp 1869 1873
+ 239 5
+ 1875 1
= 1876 18
imp 1877 82
all 1878
imp 1879 82
= 1041 17
imp 1881 82
all 1882
imp 1883 82
imp 1880 1884
all 1885
spec 147 17 342
spec 1886 0 1887
spec 1874 105 1888
= 1839 1859
imp 1890 82
all 1891
imp 1892 82
= 1858 1838
imp 1894 82
all 1895
imp 1896 82
+ 120 239
+ 1898 1
= 1899 343
imp 1900 82
all 1901
imp 1902 82
+ 343 1
= 1904 5
imp 1905 82
all 1906
imp 1907 82
= 1899 5
imp 1909 82
all 1910
imp 1911 82
imp 1908 1912
imp 1903 1913
+ 0 105
+ 239 367
+ 1916 1
= 1917 17
imp 1918 82
all 1919
imp 1920 82
= 1917 5
imp 1922 82
all 1923
imp 1924 82
imp 101 1925
imp 1921 1926
all 1927
+ 17 105
spec 118 1929 342
spec 1928 405 1930
spec 1914 1915 1931
= 1929 405
= 1857 1
imp 1934 1912
spec 103 1929 342
spec 1935 405 1936
= 1 1838
spec 902 17 903
refl 405
law 1940
subst 1938 405 1929 1939 1941
mp 1933 1937 1942
mp 1897 1932 1943
= 121 1859
imp 1945 82
all 1946
imp 1947 82
= 1904 239
imp 1949 82
all 1950
imp 1951 82
= 1041 5
imp 1953 82
all 1954
imp 1955 82
imp 1956 1908
imp 1952 1957
+ 368 1
= 1959 17
imp 1960 82
all 1961
imp 1962 82
= 1959 5
imp 1964 82
all 1965
imp 1966 82
imp 101 1967
imp 1963 1968
all 1969
spec 118 405 342
spec 1970 105 1971
spec 1958 1915 1972
mp 1843 1973 342
= 105 1915
= 120 1
imp 1976 1956
spec 103 105 342
spec 1977 1915 1978
= 1 1859
spec 3 105 342
refl 1915
law 1982
subst 1980 1915 105 1981 1983
mp 1975 1979 1984
mp 1948 1974 1985
mp 1893 1944 1986
mp 1863 1889 1987
mp 1855 1856 1988
mp 1844 1851 1989
intro 1990
+ 240 1
= 1992 120
imp 1993 82
all 1994
imp 1995 82
= 1839 240
imp 1997 82
all 1998
imp 1999 82
= 1904 878
imp 2001 82
all 2002
imp 2003 82
+ 878 1
= 2005 5
imp 2006 82
all 2007
imp 2008 82
imp 2009 1908
imp 2004 2010
spec 1970 275 1971
spec 2011 105 2012
= 405 275
= 1838 1
imp 2015 1908
spec 103 405 342
spec 2016 275 2017
= 1 240
refl 275
law 2020
subst 2019 275 405 342 2021
mp 2014 2018 2022
mp 2000 2013 2023
+ 1184 1
= 2025 120
imp 2026 82
all 2027
imp 2028 82
= 1992 1184
imp 2030 82
all 2031
imp 2032 82
* 367 105
= 2005 2034
imp 2035 82
all 2036
imp 2037 82
+ 2034 1
= 2039 5
imp 2040 82
all 2041
imp 2042 82
imp 2043 2009
imp 2038 2044
+ 881 1
= 2046 17
imp 2047 82
all 2048
imp 2049 82
= 2046 5
imp 2051 82
all 2052
imp 2053 82
imp 101 2054
imp 2050 2055
all 2056
spec 118 275 342
spec 2057 273 2058
spec 2045 105 2059
= 1041 239
imp 2061 82
all 2062
imp 2063 82
= 1310 367
imp 2065 82
all 2066
imp 2067 82
= 2005 509
imp 2069 82
all 2070
imp 2071 82
imp 101 2072
imp 2068 2073
= 1554 696
imp 2075 82
all 2076
imp 2077 82
+ 1082 1
= 2079 697
imp 2080 82
all 2081
imp 2082 82
imp 101 2083
imp 2078 2084
all 2085
= 1609 105
imp 2087 82
all 2088
imp 2089 82
+ 1266 1
= 2091 128
imp 2092 82
all 2093
imp 2094 82
imp 101 2095
imp 2090 2096
all 2097
all 2098
spec 137 120 342
spec 2099 120 2100
spec 2086 1 2101
spec 2074 5 2102
spec 90 120 342
mp 2064 2103 2104
imp 114 82
= 8 105
imp 2107 82
all 2108
imp 2109 82
imp 2106 2110
spec 179 5 342
spec 2111 1 2112
mp 173 2113 342
mp 177 2105 2114
mp 2033 2060 2115
= 273 105
= 1184 1
imp 2118 2043
spec 103 273 342
spec 2119 105 2120
mp 2117 2121 342
mp 2029 2116 2122
mp 1996 2024 2123
mp 1843 1991 2124
mp 1837 342 2125
intro 2126
= 511 120
imp 2128 82
all 2129
imp 2130 82
spec 2129 1 342
= 543 1838
+ 1 509
= 2134 901
= 509 120
imp 2135 2136
+ 1 1082
= 2138 13
= 1082 5
imp 2139 2140
all 2141
spec 46 242 342
spec 2142 105 2143
spec 2137 120 2144
= 716 1
+ 1184 242
+ 2034 509
= 2148 1
* 239 25
* 367 139
= 2151 1
= 2151 511
refl 2150
law 2154
subst 2153 25 5 342 2155
subst 2152 240 1838 342 2156
= 1 2151
* 367 106
+ 2034 511
= 2159 2160
* 696 8
+ 697 699
= 2162 2163
all 2164
spec 67 239 342
spec 2165 17 2166
spec 2161 1 2167
subst 2158 2150 2147 2168 2155
subst 2149 2150 1838 2157 2169
= 716 2134
= 1 2034
refl 1184
law 2173
subst 2172 1184 120 342 2174
refl 543
law 2176
subst 2171 120 1184 2175 2177
subst 2146 2147 1838 2170 2178
mp 2133 2145 2179
mp 1834 2132 2180
intro 2181
mp 2131 342 2182
intro 2183
gen 2184
mp 100 342 2185
intro 2186
dne 2187
mp 1837 342 2188
intro 2189
mp 173 2127 2190
intro 2191
dne 2192
mp 1837 342 2193
intro 2194
gen 2195
mp 1833 342 2196
intro 2197
dne 2198
mp 1793 342 2199
intro 2200
gen 2201
mp 203 342 2202
intro 2203
dne 2204
intro 2205
intro 2206
gen 2207
gen 2208
gen 2209
mp 217 1830 2210
intro 2211
spec 192 1 342
spec 191 0 2213
mp 197 2214 342
spec 95 1 342
mp 95 2215 2216
intro 2217
gen 2218
mp 199 2212 2219
intro 2220
= 150 17
imp 2222 82
all 2223
imp 2224 82
spec 162 5 342
s 105
+ 2227 1
= 2228 17
imp 2229 82
all 2230
imp 2231 82
= 2228 5
imp 2233 82
all 2234
imp 2235 82
imp 101 2236
imp 2232 2237
s 120
+ 2239 1
= 2240 17
imp 2241 82
all 2242
imp 2243 82
= 2240 5
imp 2245 82
all 2246
imp 2247 82
imp 101 2248
imp 2244 2249
all 2250
spec 118 6 342
spec 2251 1 2252
spec 2238 5 2253
imp 787 82
imp 2255 2236
imp 114 2256
spec 188 5 342
spec 2257 1 2258
mp 101 2259 342
mp 181 2260 342
mp 185 2254 2261
mp 177 2262 342
mp 2225 2226 2263
intro 2264
dne 2265
intro 2266
intro 2267
gen 2268
gen 2269
mp 193 2221 2270
intro 2271
spec 171 1 342
mp 165 2273 342
= 2240 105
imp 2275 82
all 2276
imp 2277 82
spec 2276 1 342
+ 2239 5
= 2280 1
= 1 1247
refl 139
law 2283
subst 2282 139 17 342 2284
subst 1845 17 139 2285 1847
= 2280 121
= 1 17
refl 5
law 2289
subst 2288 5 166 342 2290
+ 318 448
+ 105 166
+ 120 6
= 1 2294
= 2294 1
+ 318 1
+ 105 2297
+ 318 5
+ 120 2299
= 2300 1
+ 318 106
+ 318 1705
= 2303 2297
spec 902 1 903
refl 2302
law 2306
subst 2304 106 448 2305 2307
+ 120 2297
+ 318 121
= 2309 2310
+ 239 8
+ 5 1041
= 2312 2313
all 2314
spec 34 105 342
spec 2315 318 2316
spec 2311 1 2317
subst 2301 2302 2292 2308 2318
= 2294 121
= 6 1
+ 1 318
spec 15 1 342
spec 14 318 2323
+ 5 318
= 1 2325
= 2325 1
+ 1 0
s 2328
s 810
= 2330 166
add0 1
law 2332
refl 2329
law 2334
subst 2331 2328 1 2333 2335
addS 1 0
law 2337
subst 2327 2329 166 2336 2338
refl 2322
law 2340
subst 2326 2322 166 2339 2341
subst 2321 2322 2297 2324 2342
refl 2293
law 2344
subst 2320 166 2297 2343 2345
subst 2296 2298 2292 2319 2346
subst 2295 2293 2292 2347 2345
+ 318 105
+ 2349 1
+ 318 120
+ 2351 5
= 2352 1
+ 2351 1
= 2354 2310
+ 2299 1
+ 318 8
= 2356 2357
all 2358
spec 23 318 342
spec 2359 105 2360
spec 2355 1 2361
subst 2353 2302 2292 2308 2362
= 2280 13
= 2239 1
+ 105 318
spec 902 318 903
+ 120 318
= 1 2368
= 2368 1
+ 105 0
s 2371
+ 120 0
s 2373
= 2374 166
add0 105
law 2376
refl 2372
law 2378
subst 2375 2371 105 2377 2379
addS 105 0
law 2381
subst 2370 2372 2227 2380 2382
refl 2366
law 2384
subst 2369 2366 2227 2383 2385
subst 2365 2366 2349 2367 2386
refl 2228
law 2388
subst 2364 2227 2349 2387 2389
subst 2281 2350 2292 2363 2390
subst 2281 2292 2293 2348 2391
subst 2287 166 5 2291 2392
subst 2281 139 17 2286 2393
mp 2229 2279 2394
intro 2395
mp 2278 342 2396
intro 2397
gen 2398
mp 169 2274 2399
intro 2400
dne 2401
mp 2232 342 2402
intro 2403
= 105 1
= 105 106
= 1 5
refl 1
law 2408
subst 2407 1 0 342 2409
= 1 2371
+ 17 0
add0 17
law 2413
refl 2412
law 2415
subst 2411 2412 17 2414 2416
subst 2406 0 1 2410 2417
subst 2405 25 5 342 2418
mp 37 342 2419
intro 2420
dne 2421
mp 2232 342 2422
intro 2423
mp 165 2404 2424
intro 2425
dne 2426
mp 2232 342 2427
intro 2428
gen 2429
mp 100 342 2430
intro 2431
dne 2432
intro 2433
intro 2434
gen 2435
gen 2436
mp 189 2272 2437
intro 2438
imp 185 82
= 8 149
imp 2441 82
all 2442
imp 2443 82
imp 2440 2444
all 2445
imp 179 2446
all 2447
imp 95 82
imp 2449 197
all 2450
ind 179
mp 95 342 2216
intro 2453
dne 2454
intro 2455
gen 2456
mp 2451 2452 2457
= 25 2227
imp 2459 82
all 2460
imp 2461 82
= 8 2239
imp 2463 82
all 2464
imp 2465 82
spec 156 1 342
spec 155 17 2467
= 121 5
imp 2469 82
all 2470
imp 2471 82
imp 2472 82
= 8 120
imp 2474 82
all 2475
imp 2476 82
imp 2473 2477
spec 2478 1 342
= 2240 6
imp 2480 82
all 2481
imp 2482 82
imp 2472 2483
spec 156 17 342
spec 2484 1 2485
mp 114 2486 342
subst 2248 166 5 2291 2487
mp 2232 342 2488
intro 2489
mp 2106 2479 2490
mp 2110 2468 2491
subst 2466 166 5 2291 2492
mp 2462 342 2493
intro 2494
gen 2495
mp 169 2274 2496
intro 2497
dne 2498
mp 2444 342 2499
intro 2500
= 8 2227
imp 2502 82
all 2503
imp 2504 82
spec 95 6 342
subst 2505 0 1 2410 2506
mp 2444 342 2507
intro 2508
mp 165 2501 2509
intro 2510
dne 2511
intro 2512
gen 2513
intro 2514
gen 2515
mp 2448 2458 2516
mp 180 2439 2517
intro 2518
= 166 0
imp 2520 82
= 6 166
imp 2522 82
all 2523
imp 2524 82
imp 2521 2525
imp 171 2526
all 2527
= 0 0
imp 2529 82
= 0 166
imp 2531 82
all 2532
imp 2533 82
imp 2530 2534
ind 171
refl 0
law 2537
mp 2529 342 2538
intro 2539
dne 2540
intro 2541
mp 2535 2536 2542
= 166 166
spec 2523 1 342
refl 166
law 2546
mp 2544 2545 2547
intro 2548
intro 2549
intro 2550
gen 2551
mp 2528 2543 2552
mp 172 2519 2553
intro 2554
nz 1
law 2556
+ 5 166
= 2558 810
+ 1 6
= 2560 2328
= 6 0
imp 2561 2562
+ 1 149
= 2564 13
= 149 5
imp 2565 2566
all 2567
spec 46 166 342
spec 2568 0 2569
spec 2563 5 2570
+ 17 6
= 2572 1
+ 149 5
= 2574 1
= 1 2412
refl 810
law 2577
subst 2576 810 5 812 2578
subst 2575 5 810 2579 342
+ 318 13
= 1 2574
+ 318 17
+ 2583 5
= 2584 1
+ 318 18
= 2586 2297
refl 2357
law 2588
subst 2587 8 13 1821 2589
+ 2583 1
+ 318 25
= 2591 2592
spec 2359 5 2360
spec 2593 1 2594
subst 2585 2357 2581 2590 2595
= 2574 13
= 149 1
spec 1819 318 1820
+ 17 318
= 1 2600
= 2600 1
s 2412
= 2603 166
refl 2330
law 2605
subst 2604 810 5 812 2606
addS 5 0
law 2608
subst 2602 2330 6 2607 2609
refl 2325
law 2611
subst 2601 2325 6 2610 2612
subst 2598 2325 2299 2599 2613
refl 7
law 2615
subst 2597 6 2299 2614 2616
subst 2575 2356 2581 2596 2617
subst 2582 7 2581 2618 2616
+ 5 2297
+ 17 2299
= 2621 1
+ 17 2297
= 2623 2592
+ 105 8
+ 5 106
= 2625 2626
all 2627
spec 34 5 342
spec 2628 318 2629
spec 2624 1 2630
subst 2622 2357 2581 2590 2631
= 2572 25
refl 2558
law 2634
subst 2633 166 2297 2343 2635
subst 2573 2620 2581 2632 2636
subst 2573 2581 7 2619 2637
subst 2573 7 810 2580 2638
mp 2559 2571 2639
mp 2520 2557 2640
mp 82 342 2641
intro 2642
gen 2643
mp 160 342 2644
intro 2645
dne 2646
intro 2647
gen 2648
mp 163 2555 2649
intro 2650
= 2228 149
imp 2652 82
all 2653
imp 2654 82
spec 2653 1 342
+ 2227 5
= 2657 166
= 1 139
refl 25
law 2660
subst 2659 25 5 342 2661
subst 2288 5 25 2662 2290
= 2657 1
+ 318 42
s 25
s 139
= 1 2667
= 2667 1
+ 42 318
+ 1321 318
= 2671 1
+ 1 2583
= 2620 2357
spec 34 1 342
spec 33 318 2675
spec 2674 17 2676
+ 1 2600
+ 5 2366
= 2679 8
spec 449 318 450
refl 2678
law 2682
subst 2680 2600 2583 2681 2683
+ 1321 1
= 2685 2626
spec 23 1 342
spec 22 17 2687
spec 2686 318 2688
subst 2672 2678 2673 2684 2689
subst 2672 2673 2665 2677 2690
s 42
= 1 2671
+ 42 0
s 2694
+ 1321 0
s 2696
= 2697 166
add0 42
law 2699
refl 2695
law 2701
subst 2698 2694 42 2700 2702
addS 42 0
law 2704
subst 2672 2695 2692 2703 2705
refl 2670
law 2707
subst 2693 2670 2692 2706 2708
= 2667 166
refl 2666
law 2711
subst 2710 25 42 1356 2712
subst 2669 2692 2670 2709 2713
subst 2669 2670 2665 2691 2714
subst 2668 2666 2665 2715 2712
+ 2349 5
= 2717 1
+ 318 139
= 2719 2297
refl 2592
law 2721
subst 2720 25 42 1356 2722
= 2350 2302
spec 2359 17 2360
spec 2724 1 2725
subst 2718 2592 2665 2723 2726
= 2657 13
= 2227 1
= 1 2366
= 2366 1
= 2372 166
refl 2603
law 2733
subst 2732 2412 17 2414 2734
addS 17 0
law 2736
subst 2731 2603 149 2735 2737
refl 2600
law 2739
subst 2730 2600 149 2738 2740
subst 2729 2600 2583 2681 2741
refl 150
law 2743
subst 2728 149 2583 2742 2744
subst 2664 2591 2665 2727 2745
subst 2664 2665 2666 2716 2746
subst 2658 25 5 2663 2747
mp 151 2656 2748
intro 2749
mp 2655 342 2750
intro 2751
gen 2752
mp 100 342 2753
intro 2754
dne 2755
intro 2756
gen 2757
gen 2758
mp 157 2651 2759
intro 2760
spec 123 1 342
+ 106 5
= 2763 18
= 1864 106
= 1705 105
imp 2765 2766
+ 239 17
+ 2768 1
= 2769 8
= 2768 5
imp 2770 2771
all 2772
spec 40 106 342
spec 2773 17 2774
spec 2767 5 2775
+ 1705 17
= 2777 1
+ 1 1321
+ 1247 5
= 1 2780
= 2780 1
+ 1620 5
= 2783 1
+ 5 448
spec 2628 1 2629
spec 32 105 2786
+ 17 1705
= 2788 25
refl 2626
law 2790
subst 2789 106 448 2305 2791
+ 1620 1
+ 17 121
= 2793 2794
= 140 2625
all 2796
spec 23 5 342
spec 2797 105 2798
spec 2795 1 2799
subst 2784 2626 2785 2792 2800
subst 2784 2785 2779 2787 2801
= 2780 13
refl 140
law 2804
subst 2803 139 1321 1645 2805
subst 2782 2685 2779 2802 2806
subst 2781 140 2779 2807 2805
+ 448 5
+ 5 120
+ 2810 17
= 2811 1
+ 1 139
+ 5 1247
= 2814 8
refl 2813
law 2816
subst 2815 139 1321 1645 2817
+ 2810 1
+ 5 121
= 2819 2820
spec 22 105 2687
spec 2821 5 2822
subst 2812 2813 2779 2818 2823
= 2777 42
refl 2763
law 2826
subst 2825 106 448 2305 2827
subst 2778 2809 2779 2824 2828
subst 2778 2779 140 2808 2829
subst 2778 140 18 342 2830
mp 2764 2776 2831
mp 107 2762 2832
intro 2833
mp 125 342 2834
intro 2835
gen 2836
mp 143 342 2837
intro 2838
dne 2839
intro 2840
gen 2841
gen 2842
gen 2843
mp 148 2761 2844
intro 2845
* 239 105
+ 2847 1
= 2848 126
imp 2849 82
all 2850
imp 2851 82
* 367 120
+ 2853 1
= 2854 2847
imp 2855 82
all 2856
imp 2857 82
+ 908 275
+ 2847 2859
= 2860 126
spec 2856 2859 342
* 17 120
+ 2863 57
+ 2853 2864
= 2865 795
= 1 239
+ 367 17
= 1 2868
refl 1875
law 2870
subst 2869 1875 120 342 2871
refl 120
law 2873
subst 2867 120 1875 2872 2874
* 2868 5
+ 2863 2876
+ 2853 2877
* 2868 1
= 2878 2879
= 1 1705
refl 106
law 2882
subst 2881 106 17 342 2883
subst 1845 17 106 2884 1847
= 2878 1
* 1 239
* 105 239
+ 908 2888
+ 2887 2889
+ 57 2890
* 1875 106
* 2868 1705
= 1 2893
= 2893 1
+ 5 239
* 2896 448
+ 17 367
* 2898 2810
= 2899 1
+ 57 908
+ 2887 2888
+ 2901 2902
+ 466 2863
* 120 367
+ 1051 2905
+ 2904 2906
= 2907 1
+ 908 2902
+ 57 2909
+ 2863 2906
+ 466 2911
+ 466 1
= 2912 2913
+ 1051 1
+ 2863 2915
+ 2863 1
+ 1051 2917
= 2916 2918
+ 2888 8
+ 2888 1
+ 5 2921
= 2920 2922
all 2923
spec 34 908 342
spec 2924 2887 2925
spec 2919 2888 2926
refl 2910
law 2928
subst 2914 2909 2890 2927 2929
+ 2904 1
+ 466 2917
= 2931 2932
+ 1057 5
+ 2934 1
+ 1057 8
= 2935 2936
all 2937
spec 23 57 342
spec 2938 908 2939
spec 2933 2902 2940
subst 2908 2910 2891 2930 2941
* 5 448
* 239 448
+ 2943 2944
* 17 2810
* 367 2810
+ 2946 2947
= 2948 1
+ 2901 2944
+ 2904 2947
= 2951 2931
= 2947 1
+ 242 2847
+ 509 2853
= 2955 1
+ 2887 2847
+ 1051 2853
= 2958 2915
= 511 921
spec 59 239 342
spec 2960 105 2961
refl 2957
law 2963
subst 2959 2847 2888 2962 2964
+ 1 2853
= 2955 2966
spec 2960 1 2961
refl 2954
law 2969
subst 2967 242 2887 2968 2970
subst 2956 2957 2902 2965 2971
* 367 8
+ 509 511
= 2973 2974
spec 2165 1 2166
spec 2975 105 2976
subst 2953 2954 2902 2972 2977
refl 2950
law 2979
subst 2952 2944 2902 2978 2980
+ 1 2947
= 2948 2982
= 2946 1
+ 52 908
+ 62 2863
+ 1 2863
= 2986 2987
refl 2985
law 2989
subst 2988 52 57 456 2990
* 105 8
+ 128 200
= 2992 2993
all 2994
spec 67 5 342
spec 2995 1 2996
spec 65 105 2997
subst 2984 2985 2901 2991 2998
refl 2945
law 3000
subst 2983 2943 2901 2999 3001
subst 2949 2950 2903 2981 3002
* 2898 1
+ 63 511
= 3004 3005
* 139 1
+ 200 52
= 3007 3008
all 3009
spec 73 5 342
spec 3010 239 3011
spec 3006 448 3012
subst 2900 2945 2903 3003 3013
subst 2900 2903 2891 2942 3014
* 2896 106
* 2898 1705
= 3017 3004
refl 3016
law 3019
subst 3018 106 448 2305 3020
* 1 1705
= 2893 3022
spec 1425 5 1426
refl 2892
law 3025
subst 3023 1875 2896 3024 3026
subst 2895 3016 2897 3021 3027
subst 2895 2897 2891 3015 3028
subst 2894 2892 2891 3029 3026
+ 2887 908
+ 57 3031
+ 2888 3032
+ 1051 2863
+ 466 3034
+ 2905 3035
= 3036 1
+ 2888 3031
+ 57 3038
+ 2905 3034
+ 466 3040
= 3041 2913
= 3040 1
+ 2888 908
+ 2887 3044
+ 2905 2863
+ 1051 3046
= 3047 2915
+ 2905 1
+ 1 2905
= 3049 3050
spec 15 2888 342
spec 3051 908 3052
refl 3045
law 3054
subst 3048 3044 2889 3053 3055
+ 2905 2915
+ 1051 3049
= 3057 3058
* 239 696
+ 3060 8
+ 3060 1
+ 5 3062
= 3061 3063
all 3064
spec 34 2888 342
spec 3065 2887 3066
spec 3059 908 3067
subst 3043 3045 2890 3056 3068
refl 3039
law 3070
subst 3042 3038 2890 3069 3071
+ 2905 2913
+ 466 3049
= 3073 3074
spec 3065 57 3066
spec 3075 3031 3076
subst 3037 3039 2891 3072 3077
* 1875 1
+ 908 3079
+ 2888 3080
+ 2905 2877
= 3082 3049
= 2877 1
+ 57 2887
+ 908 3085
+ 466 1051
+ 2863 3087
= 3088 1
+ 908 2887
+ 57 3090
+ 2863 1051
+ 466 3092
= 3093 2913
= 2917 2987
spec 15 908 342
spec 3095 2887 3096
refl 3091
law 3098
subst 3094 3090 3031 3097 3099
+ 2863 2913
= 3101 2932
spec 2924 57 2925
spec 3102 2887 3103
subst 3089 3091 3032 3100 3104
= 2877 2917
= 2876 1
* 2896 1
* 2898 5
= 3109 1
+ 52 242
+ 62 509
= 3112 1
+ 57 242
+ 466 509
= 3115 2913
refl 3114
law 3117
subst 3116 242 2887 2968 3118
= 3112 2134
refl 3111
law 3121
subst 3120 52 57 456 3122
subst 3113 3114 3085 3119 3123
spec 3006 1 3012
subst 3110 3111 3085 3124 3125
= 2876 57
refl 3079
law 3128
subst 3127 1875 2896 3024 3129
subst 3107 3108 3085 3126 3130
refl 3080
law 3132
subst 3106 3079 3085 3131 3133
subst 3084 3086 3032 3105 3134
refl 3081
law 3136
subst 3083 3080 3032 3135 3137
+ 1 2877
= 2878 3139
+ 2847 3080
refl 3141
law 3142
subst 3140 2847 2888 2962 3143
subst 2886 3081 3033 3138 3144
subst 2886 3033 2891 3078 3145
subst 2886 2891 2892 3030 3146
subst 2880 106 17 2885 3147
subst 2866 1875 120 2875 3148
mp 2861 2862 3149
intro 3150
mp 2858 342 3151
intro 3152
gen 3153
mp 109 342 3154
intro 3155
dne 3156
mp 2852 342 3157
intro 3158
gen 3159
mp 124 342 3160
intro 3161
dne 3162
intro 3163
intro 3164
gen 3165
gen 3166
gen 3167
gen 3168
mp 138 2846 3169
intro 3170
= 121 17
imp 3172 82
all 3173
imp 3174 82
= 1041 105
imp 3176 82
all 3177
imp 3178 82
+ 120 8
= 3180 17
spec 3177 8 342
+ 239 18
= 3183 1
= 3183 13
= 1 120
= 1 2768
refl 1705
law 3188
subst 3187 1705 105 342 3189
refl 105
law 3191
subst 3186 105 1705 3190 3192
+ 1 2810
+ 2768 5
= 1 3195
= 3195 1
+ 409 5
= 3198 1
+ 5 901
spec 32 120 2786
+ 17 1875
= 3202 25
spec 1043 1 1044
refl 2820
law 3205
subst 3203 121 901 3204 3206
+ 409 1
+ 17 1041
= 3208 3209
spec 2797 120 2798
spec 3210 1 3211
subst 3199 2820 3200 3207 3212
subst 3199 3200 3194 3201 3213
= 3195 13
spec 1043 5 1044
refl 1864
law 3217
subst 3215 1705 2810 3216 3218
subst 3197 2819 3194 3214 3219
subst 3196 1864 3194 3220 3218
+ 120 13
+ 239 1785
= 3223 1
+ 1 1705
+ 5 2768
= 3226 8
refl 3225
law 3228
subst 3227 1705 2810 3216 3229
spec 1313 1 1314
spec 2314 5 3231
subst 3224 3225 3194 3230 3232
= 3183 1041
refl 3180
law 3235
subst 3234 8 13 1821 3236
subst 3184 3222 3194 3233 3237
subst 3184 3194 1864 3221 3238
subst 3185 1705 105 3193 3239
subst 3184 106 17 2885 3240
mp 3181 3182 3241
intro 3242
mp 3179 342 3243
intro 3244
gen 3245
mp 109 342 3246
intro 3247
dne 3248
mp 3175 342 3249
intro 3250
gen 3251
mp 109 342 3252
intro 3253
dne 3254
intro 3255
intro 3256
gen 3257
gen 3258
gen 3259
mp 119 3171 3260
intro 3261
= 810 1
spec 99 0 342
= 2412 1
subst 3265 5 1 342 812
mp 3263 3264 3266
intro 3267
intro 3268
gen 3269
gen 3270
mp 104 3262 3271
intro 3272
spec 93 1 342
spec 3 1 342
mp 3 3274 3275
intro 3276
gen 3277
mp 96 3273 3278
intro 3279
= 2328 1
spec 88 0 342
mp 3281 3282 2333
intro 3283
gen 3284
mp 91 3280 3285
intro 3286
* 1 0
= 3288 0
spec 83 0 342
mul0 1
law 3291
mp 3289 3290 3292
intro 3293
gen 3294
mp 86 3287 3295
intro 3296
* 62 166
* 5 166
* 17 3299
= 3298 3300
imp 77 3301
all 3302
* 52 0
* 5 3288
= 3304 3305
ind 77
* 62 0
= 3308 1
= 0 1
= 420 63
= 1 437
refl 3288
law 3313
subst 3312 3288 0 3292 3314
refl 437
law 3316
subst 3311 0 3288 3315 3317
= 1 420
subst 3319 437 0 472 3317
subst 3310 437 3305 3318 3320
mul0 52
law 3322
subst 3309 0 3305 3321 3323
mp 3306 3307 3324
* 427 6
= 3326 1
+ 75 62
* 427 5
+ 3329 427
= 3330 1
+ 76 62
* 105 62
+ 3333 427
= 3334 1
+ 52 5
* 17 3336
+ 62 17
* 105 3338
= 3339 200
* 17 6
= 1 3341
mulS 5 1
law 3343
refl 3299
law 3345
subst 3342 3299 3336 3344 3346
refl 3337
law 3348
subst 3340 3336 3299 3347 3349
= 1 3339
+ 62 1
* 105 3352
+ 3333 200
= 3353 3354
* 120 8
+ 273 275
= 3356 3357
all 3358
spec 67 17 342
spec 3359 52 3360
spec 3355 5 3361
subst 3351 3337 3332 3362 3349
subst 3335 3337 3300 3350 3363
+ 1 427
= 3330 3365
refl 3328
law 3367
subst 3366 75 76 342 3368
subst 3331 3332 3300 3364 3369
mulS 62 1
law 3371
subst 3327 3328 3300 3370 3372
intro 3373
gen 3374
mp 3303 3325 3375
gen 3376
gen 3377
mp 80 3297 3378
intro 3379
* 405 5
= 3381 1
* 1 18
* 5 405
= 3384 1
+ 453 57
+ 908 466
= 3387 1
+ 63 57
+ 128 466
+ 128 1
= 3390 3391
spec 59 1 342
spec 58 5 3393
refl 3389
law 3395
subst 3392 57 52 3394 3396
+ 1 466
= 3387 3398
spec 58 17 3393
refl 3386
law 3401
subst 3399 453 63 3400 3402
subst 3388 3389 70 3397 3403
* 5 106
+ 908 52
= 3405 3406
spec 67 1 342
spec 66 17 3408
spec 3407 5 3409
subst 3385 3386 70 3404 3410
* 405 1
* 1 405
= 3412 3413
spec 59 18 342
spec 3414 1 3415
subst 3382 3383 70 3411 3416
gen 3417
gen 3418
gen 3419
mp 74 3380 3420
intro 3421
* 17 2558
* 17 166
+ 62 3424
= 3423 3425
imp 65 3426
all 3427
* 5 2328
+ 52 437
= 3429 3430
ind 65
* 17 810
= 3433 1
= 62 1
+ 52 0
+ 62 0
= 3437 3352
refl 3436
law 3439
subst 3438 0 437 3320 3440
= 1 3437
add0 52
law 3443
subst 3442 3436 52 3444 3440
subst 3435 3436 3430 3441 3445
= 3433 63
refl 3429
law 3448
subst 3447 2328 1 2333 3449
subst 3434 52 3430 3446 3450
mp 3431 3432 3451
* 105 2572
= 3453 1
* 17 9
s 18
* 105 3456
= 3457 1
+ 61 17
* 105 18
+ 3460 105
= 3461 1
+ 64 17
+ 427 128
+ 3464 105
= 3465 1
+ 63 17
+ 62 3467
+ 128 105
+ 427 3469
+ 427 1
= 3470 3471
* 105 6
= 1 3473
mulS 17 1
law 3475
refl 3424
law 3477
subst 3474 3424 3467 3476 3478
refl 3468
law 3480
subst 3472 3467 3424 3479 3481
+ 3464 1
+ 427 3391
= 3483 3484
* 120 105
+ 3486 5
+ 3487 1
+ 3486 8
= 3488 3489
all 3490
spec 23 62 342
spec 3491 63 3492
spec 3485 17 3493
subst 3466 3468 3425 3482 3494
= 3461 448
refl 3459
law 3497
subst 3496 61 64 342 3498
subst 3462 3463 3425 3495 3499
mulS 17 8
law 3501
subst 3458 3459 3425 3500 3502
= 3453 200
addS 5 1
law 3505
refl 3423
law 3507
subst 3504 2558 9 3506 3508
subst 3454 3455 3425 3503 3509
intro 3510
gen 3511
mp 3428 3452 3512
gen 3513
gen 3514
mp 68 3422 3515
intro 3516
* 166 5
= 3299 3518
imp 58 3519
all 3520
= 3288 48
ind 58
= 437 1
* 0 5
= 1 3525
spec 49 1 342
refl 48
law 3528
subst 3526 48 0 3527 3529
subst 3524 0 48 3530 3292
mp 3522 3523 3531
= 3341 1
= 3338 1
+ 57 5
* 6 17
= 1 3536
spec 55 1 342
spec 54 5 3538
refl 3518
law 3540
subst 3537 3518 3535 3539 3541
= 3338 42
refl 3336
law 3544
subst 3543 52 57 342 3545
subst 3534 3535 3518 3542 3546
subst 3533 3336 3518 3547 3344
intro 3548
gen 3549
mp 3521 3532 3550
gen 3551
mp 60 3517 3552
intro 3553
* 6 166
+ 3299 166
= 3555 3556
imp 54 3557
all 3558
* 166 0
+ 3288 0
= 3560 3561
ind 54
* 6 0
= 3564 1
+ 437 0
= 1 3566
add0 3288
law 3568
refl 3561
law 3570
subst 3567 3561 3288 3569 3571
subst 3310 3288 3561 3572 3315
mul0 166
law 3574
subst 3565 0 3561 3573 3575
mp 3562 3563 3576
* 149 6
= 3578 1
+ 51 6
* 149 5
+ 3581 149
= 3582 1
+ 53 6
+ 62 5
+ 3585 149
= 3586 1
+ 53 5
s 3588
+ 3585 17
s 3590
= 3591 1
+ 3336 1
s 3593
+ 3338 5
s 3595
= 3596 1
+ 3336 166
+ 3338 6
= 3599 2560
refl 3598
law 3601
subst 3600 3336 3299 3347 3602
= 1 3599
addS 3336 1
law 3605
subst 3604 3598 3594 3606 3602
subst 3597 3598 3556 3603 3607
= 3591 166
+ 3585 1
+ 3352 5
= 3610 3611
+ 427 5
+ 3613 1
+ 3471 5
= 3614 3615
all 3616
spec 29 52 342
spec 3617 1 3618
spec 3612 5 3619
refl 3589
law 3621
subst 3609 3588 3593 3620 3622
subst 3592 3594 3556 3608 3623
addS 53 5
law 3625
subst 3587 3589 3556 3624 3626
= 3582 2564
refl 3580
law 3629
subst 3628 51 53 342 3630
subst 3583 3584 3556 3627 3631
mulS 6 1
law 3633
subst 3579 3580 3556 3632 3634
intro 3635
gen 3636
mp 3559 3577 3637
gen 3638
mp 56 3554 3639
intro 3640
* 0 166
= 3642 0
imp 49 3643
all 3644
* 0 0
= 3646 0
ind 49
mul0 0
law 3649
mp 3647 3648 3650
* 0 6
= 3652 1
+ 48 0
+ 3525 0
= 3655 1
add0 48
law 3657
subst 3656 48 0 342 3658
mulS 0 1
law 3660
subst 3653 3654 0 3659 3661
intro 3662
gen 3663
mp 3645 3651 3664
mp 50 3641 3665
intro 3666
= 106 25
= 105 17
imp 3668 3669
= 121 8
= 120 5
imp 3671 3672
all 3673
spec 40 17 342
spec 3674 5 3675
spec 3670 1 3676
= 139 1
= 1321 1
spec 14 5 2323
subst 3679 13 8 3680 342
subst 3678 42 8 3681 1356
mp 36 3677 3682
intro 3683
gen 3684
gen 3685
gen 3686
mp 47 3667 3687
intro 3688
+ 17 166
= 3690 2558
imp 3691 37
imp 38 3692
all 3693
= 810 2328
imp 3695 97
ind 38
subst 3265 2328 1 2333 342
subst 787 810 1 3698 2579
intro 3699
mp 3696 3697 3700
= 2666 9
inj 25 8
law 3703
+ 105 6
= 3705 1
subst 3706 2558 9 3506 342
= 1 3705
addS 17 1
law 3709
refl 3690
law 3711
subst 3708 3690 2666 3710 3712
subst 2669 3690 9 3707 3713
mp 3702 3704 3714
mp 36 342 3715
intro 3716
intro 3717
gen 3718
mp 3694 3701 3719
gen 3720
gen 3721
mp 41 3689 3722
intro 3723
+ 105 18
= 3725 1
+ 405 5
= 3727 1
+ 1785 1
+ 1929 1
+ 17 106
= 3730 3731
spec 2797 17 2798
spec 3732 1 3733
= 3727 13
spec 449 5 450
refl 19
law 3737
subst 3735 18 1785 3736 3738
subst 3728 3729 31 3734 3739
= 1 3727
+ 405 1
+ 105 25
= 3742 3743
= 1864 3180
all 3745
spec 23 17 342
spec 3746 5 3747
spec 3744 1 3748
subst 3741 19 20 3749 3738
subst 3726 19 31 3740 3750
gen 3751
gen 3752
gen 3753
mp 35 3724 3754
intro 3755
+ 17 13
+ 139 17
= 1 3758
spec 3746 1 3747
spec 2796 5 3760
refl 26
law 3762
subst 3759 26 3757 3761 3763
= 3725 106
refl 20
law 3766
subst 3765 8 13 1821 3767
subst 3726 3757 26 3764 3768
subst 3728 20 26 3769 3749
gen 3770
gen 3771
gen 3772
mp 30 3756 3773
intro 3774
+ 18 166
+ 17 2558
= 3776 3777
imp 21 3778
all 3779
+ 8 0
+ 5 2328
= 3781 3782
ind 21
+ 18 0
= 3785 1
= 18 25
= 1 810
refl 2328
law 3789
subst 3788 2328 1 2333 3790
refl 8
law 3792
subst 3787 1 2328 3791 3793
add0 8
law 3795
subst 3786 8 3782 3794 3796
mp 3783 3784 3797
+ 405 6
= 3799 1
s 19
s 3727
= 3802 1
s 20
s 3725
= 3805 1
+ 17 9
+ 105 3456
= 3808 106
= 1 2572
subst 3810 2558 9 3506 2635
refl 3807
law 3812
subst 3809 9 2558 3811 3813
= 1 3808
addS 17 8
law 3816
subst 3815 3807 3804 3817 3813
subst 3806 3807 3777 3814 3818
= 3802 166
refl 3801
law 3821
subst 3820 19 20 342 3822
subst 3803 3804 3777 3819 3823
addS 18 1
law 3825
subst 3800 3801 3777 3824 3826
intro 3827
gen 3828
mp 3780 3798 3829
gen 3830
gen 3831
mp 24 3775 3832
intro 3833
+ 166 5
= 2558 3835
imp 14 3836
all 3837
= 2328 2
ind 14
= 1 1865
refl 2
law 3842
subst 3841 2 1 3275 3843
subst 3263 1 2 3844 2333
mp 3839 3840 3845
= 3456 1
s 13
+ 6 17
= 1 3849
spec 11 1 342
spec 10 5 3851
refl 3835
law 3853
subst 3850 3835 3848 3852 3854
= 3456 166
refl 9
law 3857
subst 3856 8 13 342 3858
subst 3847 3848 3835 3855 3859
subst 2573 9 3835 3860 3506
intro 3861
gen 3862
mp 3838 3846 3863
gen 3864
mp 16 3834 3865
intro 3866
+ 6 166
s 2558
= 3868 3869
imp 10 3870
all 3871
+ 166 0
= 3873 2329
ind 10
+ 6 0
= 3876 1
subst 2522 1 2328 3791 2547
add0 166
law 3879
subst 3877 166 2329 3878 3880
mp 3874 3875 3881
+ 149 6
= 3883 1
s 7
s 2574
= 3886 1
s 9
s 3456
= 3889 166
refl 3888
law 3891
subst 3890 9 2558 3811 3892
= 3886 166
refl 3885
law 3895
subst 3894 7 9 342 3896
subst 3887 3888 3869 3893 3897
addS 6 1
law 3899
subst 3884 3885 3869 3898 3900
intro 3901
gen 3902
mp 3872 3882 3903
gen 3904
mp 12 3867 3905
intro 3906
+ 0 166
= 3908 166
imp 3 3909
all 3910
+ 0 0
= 3912 0
ind 3
add0 0
law 3915
mp 3913 3914 3916
+ 0 6
= 3918 1
s 2
s 1865
= 3921 166
refl 3920
law 3923
subst 3922 2 1 342 3924
addS 0 1
law 3926
subst 3919 3920 166 3925 3927
intro 3928
gen 3929
mp 3911 3917 3930
mp 4 3907 3931"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → ((((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = (n0 + n1)) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0)))))) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = (n0 + n1)) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0)))))) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = (n0 + n1))) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0)))))) ∧ ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = (n0 + n1))) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0))))))))))) :=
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
