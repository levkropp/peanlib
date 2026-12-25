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
s 1
v n0
+ 2 3
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n9
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
* 23 5
s 49
+ 50 3
s 23
* 52 32
s 53
= 51 54
imp 55 9
all 56
imp 57 9
* 3 54
+ 59 49
= 39 60
imp 61 9
all 62
imp 63 9
imp 64 9
imp 58 65
imp 66 9
imp 48 67
imp 29 68
all 69
all 70
s 39
+ 72 3
v n7
s 74
* 75 5
s 76
= 73 77
imp 78 9
all 79
imp 80 9
* 3 77
+ 82 39
= 13 83
imp 84 9
all 85
imp 86 9
imp 87 9
imp 81 88
imp 89 9
imp 90 9
imp 71 91
imp 92 9
imp 93 9
imp 22 94
imp 95 9
imp 96 9
all 97
imp 98 9
imp 99 9
all 100
imp 101 9
v n6
v n5
+ 103 104
s 105
+ 106 3
= 107 104
imp 108 9
all 109
imp 110 9
= 3 0
imp 111 112
+ 104 3
= 114 105
imp 115 9
all 116
imp 117 9
v n8
+ 119 32
+ 25 119
= 120 121
v n14
v n13
+ 123 124
= 24 125
imp 126 9
all 127
imp 128 9
imp 129 68
all 130
all 131
s 104
+ 133 3
v n12
v n11
+ 135 136
s 137
* 138 5
s 139
= 134 140
imp 141 9
all 142
imp 143 9
* 3 140
+ 145 104
= 13 146
imp 147 9
all 148
imp 149 9
imp 150 9
imp 144 151
imp 152 9
imp 153 9
imp 132 154
imp 155 9
imp 156 9
imp 22 157
imp 158 9
imp 159 9
all 160
imp 161 9
imp 162 9
all 163
imp 164 9
= 24 124
imp 166 9
all 167
imp 168 9
imp 169 68
all 170
all 171
s 136
* 173 5
s 174
= 73 175
imp 176 9
all 177
imp 178 9
* 3 175
+ 180 39
= 13 181
imp 182 9
all 183
imp 184 9
imp 185 9
imp 179 186
imp 187 9
imp 188 9
imp 172 189
imp 190 9
imp 191 9
imp 22 192
imp 193 9
imp 194 9
all 195
imp 196 9
imp 197 9
all 198
imp 199 9
= 24 119
imp 201 9
all 202
imp 203 9
imp 204 68
all 205
all 206
s 32
+ 208 3
s 103
* 210 5
s 211
= 209 212
imp 213 9
all 214
imp 215 9
* 3 212
+ 217 32
= 13 218
imp 219 9
all 220
imp 221 9
imp 222 9
imp 216 223
imp 224 9
imp 225 9
imp 207 226
imp 227 9
imp 228 9
imp 22 229
imp 230 9
imp 231 9
all 232
imp 233 9
imp 234 9
all 235
imp 236 9
* 5 3
* 238 39
= 239 13
imp 240 9
imp 237 241
imp 242 9
imp 243 9
imp 200 244
imp 245 9
imp 246 9
imp 165 247
imp 248 9
imp 249 9
imp 122 250
imp 251 9
imp 252 9
all 253
imp 254 9
imp 255 9
all 256
imp 257 9
imp 258 9
all 259
imp 260 9
imp 261 9
all 262
imp 263 9
imp 118 264
imp 265 9
imp 113 266
imp 267 9
= 32 238
imp 269 9
imp 268 270
imp 271 9
imp 272 9
imp 102 273
imp 274 9
imp 275 9
all 276
imp 277 9
imp 278 9
all 279
imp 280 9
+ 1 3
+ 74 1
+ 283 103
= 282 284
imp 285 9
all 286
imp 287 9
+ 103 1
+ 289 104
= 282 290
imp 288 291
+ 284 3
= 293 1
imp 294 9
all 295
imp 296 9
imp 297 112
imp 298 9
imp 292 299
imp 300 9
= 31 103
imp 302 9
all 303
imp 304 9
= 5 0
imp 305 306
+ 103 3
= 308 5
imp 309 9
all 310
imp 311 9
+ 25 32
= 313 39
= 134 77
imp 315 9
all 316
imp 317 9
+ 82 104
= 13 319
imp 320 9
all 321
imp 322 9
imp 323 9
imp 318 324
imp 325 9
imp 326 9
imp 71 327
imp 328 9
imp 329 9
imp 22 330
imp 331 9
imp 332 9
all 333
imp 334 9
imp 335 9
all 336
imp 337 9
= 24 123
imp 339 9
all 340
imp 341 9
imp 342 68
all 343
all 344
s 135
* 346 5
s 347
= 73 348
imp 349 9
all 350
imp 351 9
* 3 348
+ 353 39
= 13 354
imp 355 9
all 356
imp 357 9
imp 358 9
imp 352 359
imp 360 9
imp 361 9
imp 345 362
imp 363 9
imp 364 9
imp 22 365
imp 366 9
imp 367 9
all 368
imp 369 9
imp 370 9
all 371
imp 372 9
* 238 104
= 374 13
imp 375 9
imp 237 376
imp 377 9
imp 378 9
imp 373 379
imp 380 9
imp 381 9
imp 338 382
imp 383 9
imp 384 9
imp 314 385
imp 386 9
imp 387 9
all 388
imp 389 9
imp 390 9
all 391
imp 392 9
imp 393 9
all 394
imp 395 9
imp 396 9
all 397
imp 398 9
imp 312 399
imp 400 9
imp 307 401
imp 402 9
imp 403 9
imp 301 404
imp 405 9
imp 406 9
all 407
imp 408 9
= 13 238
imp 410 9
imp 409 411
imp 412 9
imp 413 9
imp 102 414
imp 415 9
imp 416 9
all 417
imp 418 9
imp 419 9
all 420
imp 421 9
= 5 3
imp 422 423
imp 281 424
all 425
all 426
all 427
all 428"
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
s 51
+ 231 1
* 51 5
s 233
= 232 234
imp 235 89
all 236
imp 237 89
* 1 234
+ 239 51
= 17 240
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 169 0
imp 248 89
all 249
imp 250 89
* 168 112
s 252
= 7 253
imp 254 89
all 255
imp 256 89
* 1 253
+ 258 5
= 127 259
imp 260 89
all 261
imp 262 89
imp 263 89
imp 257 264
imp 265 89
* 168 5
s 267
+ 268 1
s 168
* 270 112
s 271
= 269 272
imp 273 89
all 274
imp 275 89
* 1 272
+ 277 267
= 127 278
imp 279 89
all 280
imp 281 89
imp 282 89
imp 276 283
imp 284 89
imp 266 285
imp 251 286
all 287
all 288
imp 247 89
imp 289 290
imp 291 89
imp 292 89
imp 247 293
imp 294 89
imp 295 89
all 296
imp 297 89
imp 298 89
all 299
imp 300 89
+ 51 1
= 302 6
imp 303 89
all 304
imp 305 89
all 306
= 302 17
imp 308 89
all 309
imp 310 89
= 302 5
imp 312 89
all 313
imp 314 89
= 302 69
imp 316 89
all 317
imp 318 89
imp 315 319
imp 311 320
all 321
all 322
* 112 1
= 324 17
imp 325 89
all 326
imp 327 89
= 324 69
imp 329 89
all 330
imp 331 89
imp 328 332
all 333
all 334
all 335
imp 173 108
all 337
all 338
= 25 69
imp 340 89
all 341
imp 342 89
imp 315 343
all 344
all 345
= 8 112
imp 347 89
all 348
imp 349 89
= 59 17
imp 351 89
all 352
imp 353 89
imp 350 354
imp 315 355
all 356
imp 121 89
imp 357 358
imp 359 89
imp 360 89
imp 315 361
imp 362 89
imp 363 89
all 364
imp 365 89
all 366
all 367
s 112
= 7 369
imp 370 89
all 371
imp 372 89
* 369 1
+ 374 5
= 375 17
imp 376 89
all 377
imp 378 89
imp 379 89
imp 373 380
imp 381 89
imp 382 89
all 383
imp 384 89
all 385
all 386
* 253 1
+ 388 5
= 389 127
imp 390 89
all 391
imp 392 89
imp 393 89
imp 257 394
imp 395 89
imp 396 266
all 397
all 398
all 399
all 400
imp 266 89
all 402
imp 403 89
all 404
all 405
all 406
imp 315 197
all 408
* 5 5
* 5 410
s 411
= 58 412
imp 413 89
all 414
imp 415 89
imp 315 416
all 417
* 112 17
* 419 59
* 148 70
= 420 421
all 422
all 423
all 424
all 425
= 302 127
imp 427 89
all 428
imp 429 89
= 8 127
imp 431 89
all 432
imp 433 89
v n5
= 59 435
imp 436 89
all 437
imp 438 89
imp 434 439
imp 315 440
all 441
= 25 112
imp 443 89
all 444
imp 445 89
= 7 17
imp 447 89
all 448
imp 449 89
* 168 435
s 451
* 452 5
* 369 435
s 454
* 455 1
s 456
= 453 457
imp 458 89
all 459
imp 460 89
imp 461 89
all 462
imp 463 89
imp 450 464
imp 446 465
imp 442 466
imp 430 467
all 468
all 469
all 470
all 471
s 70
* 5 473
+ 474 1
* 17 475
s 476
s 69
* 478 473
= 477 479
all 480
all 481
all 482
= 59 112
imp 484 89
all 485
imp 486 89
imp 204 487
imp 315 488
all 489
= 7 112
imp 491 89
all 492
imp 493 89
* 6 127
s 495
* 496 1
* 369 127
s 498
* 499 17
s 500
= 497 501
imp 502 89
all 503
imp 504 89
imp 494 505
all 506
imp 507 89
all 508
imp 509 89
imp 490 510
imp 311 511
all 512
all 513
s 374
+ 419 5
* 515 516
+ 17 517
* 1 516
+ 519 17
* 520 369
+ 521 5
= 518 522
all 523
all 524
all 525
all 526
= 169 499
imp 528 89
all 529
imp 530 89
* 1 499
+ 532 17
= 435 533
imp 534 89
all 535
imp 536 89
imp 537 89
imp 531 538
imp 539 89
* 499 1
= 541 5
imp 542 89
all 543
imp 544 89
+ 435 5
= 546 533
imp 547 89
all 548
imp 549 89
imp 550 89
imp 531 551
imp 552 89
imp 545 553
imp 540 554
all 555
all 556
all 557
all 558
all 559
= 302 112
imp 561 89
all 562
imp 563 89
= 59 127
imp 565 89
all 566
imp 567 89
imp 350 568
imp 315 569
all 570
= 5 533
imp 572 89
all 573
imp 574 89
imp 575 89
imp 531 576
imp 577 89
= 169 435
imp 579 89
all 580
imp 581 89
v n6
* 168 583
s 584
= 7 585
imp 586 89
all 587
imp 588 89
v n7
* 1 585
+ 591 5
= 590 592
imp 593 89
all 594
imp 595 89
imp 596 89
imp 589 597
imp 598 89
= 112 592
imp 600 89
all 601
imp 602 89
imp 603 89
imp 589 604
imp 605 89
imp 599 606
imp 582 607
all 608
all 609
imp 610 89
imp 578 611
imp 612 89
imp 613 89
all 614
imp 615 89
imp 350 616
imp 571 617
imp 564 618
all 619
all 620
all 621
all 622
imp 266 434
all 624
all 625
all 626
all 627
imp 200 450
all 629
all 630
s 127
+ 632 1
s 435
= 633 634
imp 635 89
all 636
imp 637 89
* 632 5
+ 639 112
= 640 435
* 632 1
+ 642 17
= 643 435
imp 644 204
imp 641 645
imp 638 646
all 647
all 648
all 649
all 650
all 651
all 652
= 169 369
imp 654 89
all 655
imp 656 89
+ 374 17
= 658 127
imp 659 89
all 660
imp 661 89
imp 662 89
imp 657 663
imp 664 89
= 375 127
imp 666 89
all 667
imp 668 89
imp 669 89
imp 373 670
imp 671 89
imp 672 104
imp 665 673
all 674
all 675
all 676
all 677
imp 266 396
all 679
all 680
all 681
all 682
= 7 499
imp 684 89
all 685
imp 686 89
+ 532 5
= 435 688
imp 689 89
all 690
imp 691 89
imp 692 89
imp 687 693
imp 694 89
imp 695 104
imp 540 696
all 697
all 698
all 699
all 700
all 701
= 128 5
imp 703 89
all 704
imp 705 89
* 168 127
s 707
= 7 708
imp 709 89
all 710
imp 711 89
* 1 708
+ 713 5
= 112 714
imp 715 89
all 716
imp 717 89
imp 718 89
imp 712 719
imp 720 89
imp 599 721
imp 582 722
all 723
all 724
imp 725 89
all 726
imp 727 89
imp 706 728
imp 357 729
imp 315 730
all 731
all 732
all 733
all 734
+ 369 1
s 639
= 736 737
imp 738 89
all 739
imp 740 89
* 1 737
+ 742 112
= 17 743
imp 744 89
all 745
imp 746 89
imp 747 89
imp 741 748
imp 749 89
= 169 583
imp 751 89
all 752
imp 753 89
* 168 590
s 755
= 7 756
imp 757 89
all 758
imp 759 89
v n8
* 1 756
+ 762 5
= 761 763
imp 764 89
all 765
imp 766 89
imp 767 89
imp 760 768
imp 769 89
imp 770 266
imp 754 771
all 772
all 773
imp 774 89
imp 750 775
imp 776 89
imp 777 89
all 778
imp 779 89
imp 780 89
all 781
imp 782 89
all 783
all 784
all 785
all 786
* 168 761
s 788
= 7 789
imp 790 89
all 791
imp 792 89
v n9
* 1 789
+ 795 5
= 794 796
imp 797 89
all 798
imp 799 89
imp 800 89
imp 793 801
imp 802 89
imp 803 599
imp 582 804
all 805
all 806
= 169 112
imp 808 89
all 809
imp 810 89
= 435 714
imp 812 89
all 813
imp 814 89
imp 815 89
imp 712 816
imp 817 89
imp 818 599
imp 811 819
imp 807 820
all 821
all 822
all 823
all 824
all 825
all 826
all 827
imp 754 286
all 829
all 830
imp 750 89
imp 831 832
imp 833 89
imp 834 89
imp 247 835
imp 836 89
imp 837 89
all 838
imp 839 89
imp 840 89
all 841
imp 842 89
s 583
= 169 844
imp 845 89
all 846
imp 847 89
imp 848 286
all 849
all 850
* 632 112
s 852
+ 853 1
s 632
* 855 5
s 856
= 854 857
imp 858 89
all 859
imp 860 89
* 1 857
+ 862 852
= 17 863
imp 864 89
all 865
imp 866 89
imp 867 89
imp 861 868
imp 869 89
imp 870 89
imp 851 871
imp 872 89
imp 873 89
imp 247 874
imp 875 89
imp 876 89
all 877
imp 878 89
imp 879 89
all 880
imp 881 89
imp 843 882
all 883
all 884
imp 843 89
all 886
imp 887 89
all 888
= 0 0
imp 186 890
+ 127 112
= 892 435
v n10
= 169 894
imp 895 89
all 896
imp 897 89
imp 898 286
all 899
all 900
+ 634 1
s 761
* 903 5
s 904
= 902 905
imp 906 89
all 907
imp 908 89
* 1 905
+ 910 435
= 17 911
imp 912 89
all 913
imp 914 89
imp 915 89
imp 909 916
imp 917 89
imp 918 89
imp 901 919
imp 920 89
imp 921 89
imp 247 922
imp 923 89
imp 924 89
all 925
imp 926 89
imp 927 89
all 928
imp 929 89
= 169 794
imp 931 89
all 932
imp 933 89
imp 934 286
all 935
all 936
s 590
* 938 5
s 939
= 633 940
imp 941 89
all 942
imp 943 89
* 1 940
+ 945 127
= 17 946
imp 947 89
all 948
imp 949 89
imp 950 89
imp 944 951
imp 952 89
imp 953 89
imp 937 954
imp 955 89
imp 956 89
imp 247 957
imp 958 89
imp 959 89
all 960
imp 961 89
imp 962 89
all 963
imp 964 89
= 169 761
imp 966 89
all 967
imp 968 89
imp 969 286
all 970
all 971
* 844 5
s 973
= 736 974
imp 975 89
all 976
imp 977 89
* 1 974
+ 979 112
= 17 980
imp 981 89
all 982
imp 983 89
imp 984 89
imp 978 985
imp 986 89
imp 987 89
imp 972 988
imp 989 89
imp 990 89
imp 247 991
imp 992 89
imp 993 89
all 994
imp 995 89
imp 996 89
all 997
imp 998 89
* 59 0
= 1000 17
imp 1001 89
imp 999 1002
imp 1003 89
imp 1004 89
imp 965 1005
imp 1006 89
imp 1007 89
imp 930 1008
imp 1009 89
imp 1010 89
imp 893 1011
imp 1012 89
imp 1013 89
all 1014
imp 1015 89
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
imp 204 1025
imp 1026 89
imp 891 1027
imp 1028 89
imp 186 1029
all 1030
all 1031
+ 435 112
= 1033 583
v n11
= 169 1035
imp 1036 89
all 1037
imp 1038 89
imp 1039 286
all 1040
all 1041
s 794
* 1043 5
s 1044
= 902 1045
imp 1046 89
all 1047
imp 1048 89
* 1 1045
+ 1050 435
= 17 1051
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
imp 1049 1056
imp 1057 89
imp 1058 89
imp 1042 1059
imp 1060 89
imp 1061 89
imp 247 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
= 633 905
imp 1071 89
all 1072
imp 1073 89
+ 910 127
= 17 1075
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
imp 1074 1080
imp 1081 89
imp 1082 89
imp 901 1083
imp 1084 89
imp 1085 89
imp 247 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
* 59 127
= 1095 17
+ 938 1
= 1097 583
imp 1098 89
all 1099
imp 1100 89
= 127 0
imp 1101 1102
+ 583 1
= 1104 590
imp 1105 89
all 1106
imp 1107 89
+ 794 112
= 1109 894
v n15
= 169 1111
imp 1112 89
all 1113
imp 1114 89
imp 1115 286
all 1116
all 1117
v n13
s 1119
* 1120 5
s 1121
= 902 1122
imp 1123 89
all 1124
imp 1125 89
* 1 1122
+ 1127 435
= 17 1128
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
imp 1126 1133
imp 1134 89
imp 1135 89
imp 1118 1136
imp 1137 89
imp 1138 89
imp 247 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
v n14
= 169 1148
imp 1149 89
all 1150
imp 1151 89
imp 1152 286
all 1153
all 1154
v n12
s 1156
* 1157 5
s 1158
= 633 1159
imp 1160 89
all 1161
imp 1162 89
* 1 1159
+ 1164 127
= 17 1165
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
imp 1163 1170
imp 1171 89
imp 1172 89
imp 1155 1173
imp 1174 89
imp 1175 89
imp 247 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
* 59 761
= 1185 17
imp 1186 89
imp 999 1187
imp 1188 89
imp 1189 89
imp 1184 1190
imp 1191 89
imp 1192 89
imp 1147 1193
imp 1194 89
imp 1195 89
imp 1110 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
imp 1201 89
all 1202
imp 1203 89
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
all 1208
imp 1209 89
imp 1108 1210
imp 1211 89
imp 1103 1212
imp 1213 89
imp 1096 1214
imp 999 1215
imp 1094 1216
imp 1070 1217
imp 1034 1218
all 1219
all 1220
all 1221
all 1222
all 1223
all 1224
all 1225
= 7 0
imp 1227 89
all 1228
imp 1229 89
= 51 0
imp 1230 1231
+ 0 112
= 1233 127
= 902 940
imp 1235 89
all 1236
imp 1237 89
+ 945 435
= 17 1239
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
imp 1238 1244
imp 1245 89
imp 1246 89
imp 937 1247
imp 1248 89
imp 1249 89
imp 247 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
= 633 234
imp 1259 89
all 1260
imp 1261 89
+ 239 127
= 17 1263
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
imp 1262 1268
imp 1269 89
imp 1270 89
imp 289 1271
imp 1272 89
imp 1273 89
imp 247 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
all 1280
imp 1281 89
* 59 51
= 1283 17
imp 1284 89
imp 999 1285
imp 1286 89
imp 1287 89
imp 1282 1288
imp 1289 89
imp 1290 89
imp 1258 1291
imp 1292 89
imp 1293 89
imp 1234 1294
imp 1295 89
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
all 1306
imp 1307 89
imp 97 1308
imp 1309 89
imp 1232 1310
imp 1311 89
all 1312
imp 186 89
imp 1314 204
all 1315
all 1316
= 736 234
imp 1318 89
all 1319
imp 1320 89
+ 239 112
= 17 1322
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
imp 1321 1327
imp 1328 89
imp 1329 89
imp 289 1330
imp 1331 89
imp 1332 89
imp 247 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
= 1 51
imp 1341 1342
all 1343
= 736 857
imp 1345 89
all 1346
imp 1347 89
+ 862 112
= 17 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1348 1354
imp 1355 89
imp 1356 89
imp 851 1357
imp 1358 89
imp 1359 89
imp 247 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
= 169 590
imp 1369 89
all 1370
imp 1371 89
imp 1372 286
all 1373
all 1374
* 634 5
s 1376
= 736 1377
imp 1378 89
all 1379
imp 1380 89
* 1 1377
+ 1382 112
= 17 1383
imp 1384 89
all 1385
imp 1386 89
imp 1387 89
imp 1381 1388
imp 1389 89
imp 1390 89
imp 1375 1391
imp 1392 89
imp 1393 89
imp 247 1394
imp 1395 89
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
all 1400
imp 1401 89
* 168 1
= 5 1403
imp 1404 89
imp 1402 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 1368 1410
all 1411
all 1412
= 633 1377
imp 1414 89
all 1415
imp 1416 89
+ 1382 127
= 17 1418
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1417 1423
imp 1424 89
imp 1425 89
imp 1375 1426
imp 1427 89
imp 1428 89
imp 247 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1402 104
imp 1437 1438
all 1439
all 1440
all 1441
imp 999 1096
imp 1094 1443
imp 1070 1444
imp 1034 1445
imp 1214 1446
all 1447
all 1448
all 1449
all 1450
all 1451
all 1452
all 1453
+ 369 17
= 1455 127
= 902 127
imp 1457 89
all 1458
imp 1459 89
= 5 0
imp 1460 1461
= 128 435
imp 1463 89
all 1464
imp 1465 89
+ 590 112
= 1467 761
= 169 1119
imp 1469 89
all 1470
imp 1471 89
imp 1472 286
all 1473
all 1474
s 1035
* 1476 5
s 1477
= 902 1478
imp 1479 89
all 1480
imp 1481 89
* 1 1478
+ 1483 435
= 17 1484
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
imp 1482 1489
imp 1490 89
imp 1491 89
imp 1475 1492
imp 1493 89
imp 1494 89
imp 247 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
= 169 1156
imp 1504 89
all 1505
imp 1506 89
imp 1507 286
all 1508
all 1509
s 894
* 1511 5
s 1512
= 633 1513
imp 1514 89
all 1515
imp 1516 89
* 1 1513
+ 1518 127
= 17 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
imp 1517 1524
imp 1525 89
imp 1526 89
imp 1510 1527
imp 1528 89
imp 1529 89
imp 247 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
* 59 435
= 1539 17
imp 1540 89
imp 999 1541
imp 1542 89
imp 1543 89
imp 1538 1544
imp 1545 89
imp 1546 89
imp 1503 1547
imp 1548 89
imp 1549 89
imp 1468 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
all 1562
imp 1563 89
imp 1466 1564
imp 1565 89
imp 1462 1566
imp 1567 89
= 902 632
imp 1569 89
all 1570
imp 1571 89
imp 1572 191
= 633 435
imp 1574 89
all 1575
imp 1576 89
+ 938 112
= 1578 761
= 169 1157
imp 1580 89
all 1581
imp 1582 89
imp 1583 286
all 1584
all 1585
s 1511
* 1587 5
s 1588
= 633 1589
imp 1590 89
all 1591
imp 1592 89
* 1 1589
+ 1594 127
= 17 1595
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
imp 1593 1600
imp 1601 89
imp 1602 89
imp 1586 1603
imp 1604 89
imp 1605 89
imp 247 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
imp 1096 89
imp 999 1615
imp 1616 89
imp 1617 89
imp 1614 1618
imp 1619 89
imp 1620 89
imp 1503 1621
imp 1622 89
imp 1623 89
imp 1579 1624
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
imp 1635 89
all 1636
imp 1637 89
imp 1577 1638
imp 1639 89
imp 1573 1640
imp 1641 89
s 634
+ 1643 1
= 1644 632
imp 1645 89
all 1646
imp 1647 89
imp 1648 216
= 1578 903
= 169 1120
imp 1651 89
all 1652
imp 1653 89
imp 1654 286
all 1655
all 1656
s 1476
* 1658 5
s 1659
= 902 1660
imp 1661 89
all 1662
imp 1663 89
* 1 1660
+ 1665 435
= 17 1666
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
imp 1664 1671
imp 1672 89
imp 1673 89
imp 1657 1674
imp 1675 89
imp 1676 89
imp 247 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
+ 435 127
* 59 1686
= 1687 17
imp 1688 89
imp 999 1689
imp 1690 89
imp 1691 89
imp 1614 1692
imp 1693 89
imp 1694 89
imp 1685 1695
imp 1696 89
imp 1697 89
imp 1650 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 638 1712
imp 1713 89
imp 1649 1714
imp 1715 89
imp 1642 1716
imp 1568 1717
imp 1456 1718
all 1719
all 1720
all 1721
all 1722
all 1723
imp 843 315
all 1725
all 1726
= 736 17
imp 1728 89
all 1729
imp 1730 89
imp 1731 191
imp 1094 1618
imp 1733 89
imp 1734 89
imp 1070 1735
imp 1736 89
imp 1737 89
imp 1034 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
imp 446 1752
imp 1753 89
imp 1732 1754
imp 1755 89
imp 1756 191
imp 1731 1757
all 1758
all 1759
all 1760
= 633 112
imp 1762 89
all 1763
imp 1764 89
imp 1765 1461
= 113 127
imp 1767 89
all 1768
imp 1769 89
+ 583 112
= 1771 590
= 902 1513
imp 1773 89
all 1774
imp 1775 89
+ 1518 435
= 17 1777
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
imp 1776 1782
imp 1783 89
imp 1784 89
imp 1510 1785
imp 1786 89
imp 1787 89
imp 247 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
= 633 1045
imp 1797 89
all 1798
imp 1799 89
+ 1050 127
= 17 1801
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
imp 1800 1806
imp 1807 89
imp 1808 89
imp 1042 1809
imp 1810 89
imp 1811 89
imp 247 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
imp 1820 1544
imp 1821 89
imp 1822 89
imp 1796 1823
imp 1824 89
imp 1825 89
imp 1772 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
imp 1770 1840
imp 1841 89
imp 1766 1842
imp 1843 89
imp 1765 191
imp 1820 1618
imp 1846 89
imp 1847 89
imp 1796 1848
imp 1849 89
imp 1850 89
imp 1772 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
imp 1770 1865
imp 1866 89
imp 1845 1867
imp 1868 89
imp 1869 104
imp 1844 1870
all 1871
all 1872
all 1873
all 1874
imp 180 1231
= 892 127
imp 965 1288
imp 1878 89
imp 1879 89
imp 1258 1880
imp 1881 89
imp 1882 89
imp 1877 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 92 1897
imp 1898 89
imp 1876 1899
imp 1900 89
all 1901
= 633 369
imp 1903 89
all 1904
imp 1905 89
imp 1906 191
= 736 127
imp 1908 89
all 1909
imp 1910 89
+ 844 112
= 1912 590
= 169 1476
imp 1914 89
all 1915
imp 1916 89
imp 1917 286
all 1918
all 1919
s 1043
* 1921 5
s 1922
= 633 1923
imp 1924 89
all 1925
imp 1926 89
* 1 1923
+ 1928 127
= 17 1929
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
imp 1927 1934
imp 1935 89
imp 1936 89
imp 1920 1937
imp 1938 89
imp 1939 89
imp 247 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1948 1618
imp 1949 89
imp 1950 89
imp 1796 1951
imp 1952 89
imp 1953 89
imp 1913 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
imp 1911 1968
imp 1969 89
imp 1907 1970
imp 1971 89
+ 855 1
= 1973 369
imp 1974 89
all 1975
imp 1976 89
imp 1977 216
= 736 632
imp 1979 89
all 1980
imp 1981 89
= 1912 938
= 902 1589
imp 1984 89
all 1985
imp 1986 89
+ 1594 435
= 17 1988
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
imp 1987 1993
imp 1994 89
imp 1995 89
imp 1586 1996
imp 1997 89
imp 1998 89
imp 247 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 1948 1692
imp 2008 89
imp 2009 89
imp 2007 2010
imp 2011 89
imp 2012 89
imp 1983 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
all 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
imp 1982 2027
imp 2028 89
imp 1978 2029
imp 2030 89
imp 1972 2031
imp 1844 2032
all 2033
all 2034
all 2035
all 2036
imp 1756 89
all 2038
imp 2039 89
all 2040
all 2041
imp 1101 191
imp 1184 1618
imp 2044 89
imp 2045 89
imp 1147 2046
imp 2047 89
imp 2048 89
imp 1110 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
all 2055
imp 2056 89
imp 2057 89
all 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
imp 1108 2063
imp 2064 89
imp 2043 2065
imp 2066 89
= 127 59
imp 2068 89
imp 2067 2069
imp 2070 89
imp 2071 89
imp 1094 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
imp 2077 89
all 2078
imp 2079 89
= 633 974
imp 2081 89
all 2082
imp 2083 89
+ 979 127
= 17 2085
imp 2086 89
all 2087
imp 2088 89
imp 2089 89
imp 2084 2090
imp 2091 89
imp 2092 89
imp 972 2093
imp 2094 89
imp 2095 89
imp 247 2096
imp 2097 89
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
imp 1460 191
imp 1538 1618
imp 2106 89
imp 2107 89
imp 1503 2108
imp 2109 89
imp 2110 89
imp 1468 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
imp 2122 89
all 2123
imp 2124 89
imp 1466 2125
imp 2126 89
imp 2105 2127
imp 2128 89
= 17 59
imp 2129 2130
imp 2104 2131
imp 2080 2132
all 2133
all 2134
all 2135
all 2136
all 2137
+ 844 1
= 2139 435
imp 2140 89
all 2141
imp 2142 89
imp 2143 191
+ 435 1
= 2145 583
imp 2146 89
all 2147
imp 2148 89
+ 761 112
= 2150 794
= 902 1159
imp 2152 89
all 2153
imp 2154 89
+ 1164 435
= 17 2156
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
imp 2155 2161
imp 2162 89
imp 2163 89
imp 1155 2164
imp 2165 89
imp 2166 89
imp 247 2167
imp 2168 89
imp 2169 89
all 2170
imp 2171 89
imp 2172 89
all 2173
imp 2174 89
= 633 1478
imp 2176 89
all 2177
imp 2178 89
+ 1483 127
= 17 2180
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
imp 2179 2185
imp 2186 89
imp 2187 89
imp 1475 2188
imp 2189 89
imp 2190 89
imp 247 2191
imp 2192 89
imp 2193 89
all 2194
imp 2195 89
imp 2196 89
all 2197
imp 2198 89
imp 2199 1618
imp 2200 89
imp 2201 89
imp 2175 2202
imp 2203 89
imp 2204 89
imp 2151 2205
imp 2206 89
imp 2207 89
all 2208
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
all 2217
imp 2218 89
imp 2149 2219
imp 2220 89
imp 2144 2221
imp 2222 89
= 112 59
imp 2224 89
imp 2223 2225
imp 2226 89
imp 2227 89
imp 965 2228
imp 2229 89
imp 2230 89
all 2231
imp 2232 89
imp 2233 89
all 2234
imp 2235 89
imp 2130 89
imp 2223 2237
imp 2238 89
imp 2239 89
imp 965 2240
imp 2241 89
imp 2242 89
all 2243
imp 2244 89
imp 2245 89
all 2246
imp 2247 89
imp 2248 104
imp 2236 2249
all 2250
all 2251
all 2252
all 2253
imp 446 201
imp 117 191
imp 2256 89
imp 2255 2257
imp 2258 89
imp 2259 89
all 2260
imp 2261 89
all 2262
all 2263
= 302 892
imp 2265 89
all 2266
imp 2267 89
+ 112 17
= 302 2269
imp 2268 2270
+ 892 1
= 2272 51
imp 2273 89
all 2274
imp 2275 89
imp 2276 191
imp 2277 89
imp 2271 2278
imp 2279 89
imp 494 1461
= 1771 127
imp 1258 1823
imp 2283 89
imp 2284 89
imp 2282 2285
imp 2286 89
imp 2287 89
all 2288
imp 2289 89
imp 2290 89
all 2291
imp 2292 89
imp 2293 89
all 2294
imp 2295 89
imp 2296 89
all 2297
imp 2298 89
imp 121 2299
imp 2300 89
imp 2281 2301
imp 2302 89
imp 2303 89
imp 2280 2304
imp 2305 89
imp 2306 89
all 2307
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
all 2312
all 2313
= 18 112
imp 1770 2315
imp 132 1461
imp 2317 89
imp 2316 2318
imp 2319 89
imp 1770 443
imp 132 191
imp 2322 89
imp 2321 2323
imp 2324 89
imp 2325 104
imp 2320 2326
all 2327
all 2328
all 2329
all 2330
= 302 1686
imp 2332 89
all 2333
imp 2334 89
imp 2335 2265
+ 1686 1
= 2337 51
imp 2338 89
all 2339
imp 2340 89
imp 2341 191
imp 2342 89
imp 2336 2343
imp 2344 89
= 7 127
imp 2346 89
all 2347
imp 2348 89
= 17 0
imp 2349 2350
= 1467 127
* 59 583
= 2353 17
imp 2354 89
imp 999 2355
imp 2356 89
imp 2357 89
imp 1538 2358
imp 2359 89
imp 2360 89
imp 1258 2361
imp 2362 89
imp 2363 89
imp 2352 2364
imp 2365 89
imp 2366 89
all 2367
imp 2368 89
imp 2369 89
all 2370
imp 2371 89
imp 2372 89
all 2373
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
imp 706 2378
imp 2379 89
imp 2351 2380
imp 2381 89
imp 2382 89
imp 2345 2383
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
imp 2280 2303
imp 2388 2389
all 2390
all 2391
all 2392
all 2393
imp 2349 1461
imp 1258 1547
imp 2396 89
imp 2397 89
imp 2352 2398
imp 2399 89
imp 2400 89
all 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
imp 706 2412
imp 2413 89
imp 2395 2414
imp 2415 89
imp 2416 89
imp 2345 2417
imp 2418 89
imp 2419 89
all 2420
imp 2421 89
imp 2422 104
imp 2388 2423
all 2424
all 2425
all 2426
all 2427
+ 761 590
= 302 2429
imp 2430 89
all 2431
imp 2432 89
+ 590 583
= 302 2434
imp 2433 2435
+ 2429 1
= 2437 51
imp 2438 89
all 2439
imp 2440 89
imp 2441 191
imp 2442 89
imp 2436 2443
imp 2444 89
= 7 590
imp 2446 89
all 2447
imp 2448 89
imp 2449 1461
+ 590 1
= 2451 5
imp 2452 89
all 2453
imp 2454 89
+ 894 112
= 2456 127
= 633 1122
imp 2458 89
all 2459
imp 2460 89
+ 1127 127
= 17 2462
imp 2463 89
all 2464
imp 2465 89
imp 2466 89
imp 2461 2467
imp 2468 89
imp 2469 89
imp 1118 2470
imp 2471 89
imp 2472 89
imp 247 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
all 2479
imp 2480 89
imp 2481 1544
imp 2482 89
imp 2483 89
imp 1258 2484
imp 2485 89
imp 2486 89
imp 2457 2487
imp 2488 89
imp 2489 89
all 2490
imp 2491 89
imp 2492 89
all 2493
imp 2494 89
imp 2495 89
all 2496
imp 2497 89
imp 2498 89
all 2499
imp 2500 89
imp 2455 2501
imp 2502 89
imp 2450 2503
imp 2504 89
imp 2505 89
imp 2445 2506
imp 2507 89
imp 2508 89
all 2509
imp 2510 89
imp 2511 2069
imp 2512 89
imp 2513 89
imp 1094 2514
imp 2515 89
imp 2516 89
all 2517
imp 2518 89
imp 2519 89
all 2520
imp 2521 89
+ 583 435
= 302 2523
imp 2524 89
all 2525
imp 2526 89
imp 2527 2332
+ 2523 1
= 2529 51
imp 2530 89
all 2531
imp 2532 89
imp 2533 191
imp 2534 89
imp 2528 2535
imp 2536 89
= 7 435
imp 2538 89
all 2539
imp 2540 89
imp 2541 1461
= 2145 5
imp 2543 89
all 2544
imp 2545 89
= 2150 127
imp 2199 1544
imp 2548 89
imp 2549 89
imp 1258 2550
imp 2551 89
imp 2552 89
imp 2547 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
all 2565
imp 2566 89
imp 2546 2567
imp 2568 89
imp 2542 2569
imp 2570 89
imp 2571 89
imp 2537 2572
imp 2573 89
imp 2574 89
all 2575
imp 2576 89
imp 2577 2130
imp 2104 2578
imp 2522 2579
all 2580
all 2581
all 2582
all 2583
all 2584
imp 2435 89
all 2586
imp 2587 89
imp 2588 2524
+ 2434 1
= 2590 51
imp 2591 89
all 2592
imp 2593 89
imp 2594 191
imp 2595 89
imp 2589 2596
imp 2597 89
= 7 583
imp 2599 89
all 2600
imp 2601 89
imp 2602 1461
= 1104 5
imp 2604 89
all 2605
imp 2606 89
= 1109 127
imp 1184 1544
imp 2609 89
imp 2610 89
imp 1258 2611
imp 2612 89
imp 2613 89
imp 2608 2614
imp 2615 89
imp 2616 89
all 2617
imp 2618 89
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
all 2623
imp 2624 89
imp 2625 89
all 2626
imp 2627 89
imp 2607 2628
imp 2629 89
imp 2603 2630
imp 2631 89
imp 2632 89
imp 2598 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
imp 2638 2225
imp 2639 89
imp 2640 89
imp 965 2641
imp 2642 89
imp 2643 89
all 2644
imp 2645 89
imp 2646 89
all 2647
imp 2648 89
= 736 435
imp 2650 89
all 2651
imp 2652 89
imp 2653 191
= 2145 112
imp 2655 89
all 2656
imp 2657 89
= 2150 583
imp 1070 2202
imp 2660 89
imp 2661 89
imp 2659 2662
imp 2663 89
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
all 2668
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
all 2674
imp 2675 89
imp 2658 2676
imp 2677 89
imp 2654 2678
imp 2679 89
imp 2680 2225
imp 2681 89
imp 2682 89
imp 965 2683
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
all 2689
imp 2690 89
imp 2280 2691
imp 2649 2692
all 2693
all 2694
all 2695
all 2696
imp 201 2259
all 2698
all 2699
all 2700
s 2523
+ 2702 1
= 2703 435
imp 2704 89
all 2705
imp 2706 89
imp 2707 191
= 2145 2523
imp 2709 89
all 2710
imp 2711 89
+ 794 761
= 2150 2713
+ 1148 1119
= 169 2715
imp 2716 89
all 2717
imp 2718 89
imp 2719 286
all 2720
all 2721
+ 1156 1035
s 2723
* 2724 5
s 2725
= 902 2726
imp 2727 89
all 2728
imp 2729 89
* 1 2726
+ 2731 435
= 17 2732
imp 2733 89
all 2734
imp 2735 89
imp 2736 89
imp 2730 2737
imp 2738 89
imp 2739 89
imp 2722 2740
imp 2741 89
imp 2742 89
imp 247 2743
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
imp 2751 2202
imp 2752 89
imp 2753 89
imp 2714 2754
imp 2755 89
imp 2756 89
all 2757
imp 2758 89
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
all 2763
imp 2764 89
imp 2765 89
all 2766
imp 2767 89
imp 2712 2768
imp 2769 89
imp 2708 2770
imp 2771 89
imp 2772 2237
imp 2773 89
imp 2774 89
imp 965 2775
imp 2776 89
imp 2777 89
all 2778
imp 2779 89
imp 2780 89
all 2781
imp 2782 89
imp 2772 2225
imp 2784 89
imp 2785 89
imp 965 2786
imp 2787 89
imp 2788 89
all 2789
imp 2790 89
imp 2791 89
all 2792
imp 2793 89
s 2434
+ 2795 1
= 2796 583
imp 2797 89
all 2798
imp 2799 89
imp 2800 191
= 1104 2434
imp 2802 89
all 2803
imp 2804 89
+ 894 794
= 1109 2806
+ 1111 1148
= 169 2808
imp 2809 89
all 2810
imp 2811 89
imp 2812 286
all 2813
all 2814
+ 1119 1156
s 2816
* 2817 5
s 2818
= 902 2819
imp 2820 89
all 2821
imp 2822 89
* 1 2819
+ 2824 435
= 17 2825
imp 2826 89
all 2827
imp 2828 89
imp 2829 89
imp 2823 2830
imp 2831 89
imp 2832 89
imp 2815 2833
imp 2834 89
imp 2835 89
imp 247 2836
imp 2837 89
imp 2838 89
all 2839
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
imp 2844 2046
imp 2845 89
imp 2846 89
imp 2807 2847
imp 2848 89
imp 2849 89
all 2850
imp 2851 89
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
all 2856
imp 2857 89
imp 2858 89
all 2859
imp 2860 89
imp 2805 2861
imp 2862 89
imp 2801 2863
imp 2864 89
imp 2865 2069
imp 2866 89
imp 2867 89
imp 1094 2868
imp 2869 89
imp 2870 89
all 2871
imp 2872 89
imp 2873 89
all 2874
imp 2875 89
imp 2865 2237
imp 2877 89
imp 2878 89
imp 1094 2879
imp 2880 89
imp 2881 89
all 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
= 17 1
imp 2887 2888
imp 2876 2889
s 2429
+ 2891 1
= 2892 590
imp 2893 89
all 2894
imp 2895 89
imp 2896 191
= 2451 2429
imp 2898 89
all 2899
imp 2900 89
+ 1035 894
= 2456 2902
v n16
+ 2904 1111
= 169 2905
imp 2906 89
all 2907
imp 2908 89
imp 2909 286
all 2910
all 2911
s 2715
* 2913 5
s 2914
= 902 2915
imp 2916 89
all 2917
imp 2918 89
* 1 2915
+ 2920 435
= 17 2921
imp 2922 89
all 2923
imp 2924 89
imp 2925 89
imp 2919 2926
imp 2927 89
imp 2928 89
imp 2912 2929
imp 2930 89
imp 2931 89
imp 247 2932
imp 2933 89
imp 2934 89
all 2935
imp 2936 89
imp 2937 89
all 2938
imp 2939 89
imp 2481 1618
imp 2941 89
imp 2942 89
imp 2940 2943
imp 2944 89
imp 2945 89
imp 2903 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
all 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
imp 2901 2960
imp 2961 89
imp 2897 2962
imp 2963 89
imp 2964 2225
imp 2965 89
imp 2966 89
imp 1820 2967
imp 2968 89
imp 2969 89
all 2970
imp 2971 89
imp 2972 89
all 2973
imp 2974 89
imp 2964 2237
imp 2976 89
imp 2977 89
imp 1820 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
imp 2986 104
imp 2975 2987
all 2988
s 2713
+ 2990 1
= 2991 435
imp 2992 89
all 2993
imp 2994 89
imp 2995 191
= 2145 2713
imp 2997 89
all 2998
imp 2999 89
= 2150 2723
v n17
+ 3002 2904
= 169 3003
imp 3004 89
all 3005
imp 3006 89
imp 3007 286
all 3008
all 3009
s 2808
* 3011 5
s 3012
= 902 3013
imp 3014 89
all 3015
imp 3016 89
* 1 3013
+ 3018 435
= 17 3019
imp 3020 89
all 3021
imp 3022 89
imp 3023 89
imp 3017 3024
imp 3025 89
imp 3026 89
imp 3010 3027
imp 3028 89
imp 3029 89
imp 247 3030
imp 3031 89
imp 3032 89
all 3033
imp 3034 89
imp 3035 89
all 3036
imp 3037 89
imp 3038 2202
imp 3039 89
imp 3040 89
imp 3001 3041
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
imp 3052 89
all 3053
imp 3054 89
imp 3000 3055
imp 3056 89
imp 2996 3057
imp 3058 89
imp 3059 2225
imp 3060 89
imp 3061 89
imp 965 3062
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
imp 3067 89
all 3068
imp 3069 89
imp 3059 2237
imp 3071 89
imp 3072 89
imp 965 3073
imp 3074 89
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
all 3079
imp 3080 89
imp 3081 104
imp 3070 3082
all 3083
all 3084
hyp
spec 2253 2269 3086
spec 3085 17 3087
spec 2989 5 3088
spec 2890 1 3089
mp 2794 3090 3086
+ 127 51
+ 3092 112
= 302 3093
imp 3094 89
all 3095
imp 3096 89
+ 51 2269
+ 112 51
+ 3099 17
= 3098 3100
imp 3097 3101
+ 3093 1
= 3103 51
imp 3104 89
all 3105
imp 3106 89
= 2269 0
imp 3107 3108
imp 3109 89
imp 3102 3110
imp 3111 89
+ 590 51
+ 3113 583
= 302 3114
imp 3115 89
all 3116
imp 3117 89
+ 583 51
+ 3119 435
= 302 3120
imp 3118 3121
+ 3114 1
= 3123 51
imp 3124 89
all 3125
imp 3126 89
imp 3127 191
imp 3128 89
imp 3122 3129
imp 3130 89
imp 3131 2633
imp 3132 89
imp 3133 89
all 3134
imp 3135 89
imp 3136 2237
imp 3137 89
imp 3138 89
imp 965 3139
imp 3140 89
imp 3141 89
all 3142
imp 3143 89
imp 3144 89
all 3145
imp 3146 89
+ 761 51
+ 3148 590
= 302 3149
imp 3150 89
all 3151
imp 3152 89
imp 3153 3115
+ 3149 1
= 3155 51
imp 3156 89
all 3157
imp 3158 89
imp 3159 191
imp 3160 89
imp 3154 3161
imp 3162 89
imp 3163 2506
imp 3164 89
imp 3165 89
all 3166
imp 3167 89
imp 3168 2225
imp 3169 89
imp 3170 89
imp 1094 3171
imp 3172 89
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
+ 435 51
+ 3180 127
= 302 3181
imp 3182 89
all 3183
imp 3184 89
imp 3185 3094
+ 3181 1
= 3187 51
imp 3188 89
all 3189
imp 3190 89
imp 3191 191
imp 3192 89
imp 3186 3193
imp 3194 89
= 736 583
imp 3196 89
all 3197
imp 3198 89
imp 3199 191
= 1104 112
imp 3201 89
all 3202
imp 3203 89
= 1109 583
imp 1070 2046
imp 3206 89
imp 3207 89
imp 3205 3208
imp 3209 89
imp 3210 89
all 3211
imp 3212 89
imp 3213 89
all 3214
imp 3215 89
imp 3216 89
all 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
imp 3204 3222
imp 3223 89
imp 3200 3224
imp 3225 89
imp 3226 2225
imp 3227 89
imp 3228 89
imp 1094 3229
imp 3230 89
imp 3231 89
all 3232
imp 3233 89
imp 3234 89
all 3235
imp 3236 89
imp 3195 3237
imp 3179 3238
+ 794 51
+ 3240 761
= 302 3241
imp 3242 89
all 3243
imp 3244 89
imp 3245 3150
+ 3241 1
= 3247 51
imp 3248 89
all 3249
imp 3250 89
imp 3251 191
imp 3252 89
imp 3246 3253
imp 3254 89
= 7 761
imp 3256 89
all 3257
imp 3258 89
imp 3259 1461
+ 761 1
= 3261 5
imp 3262 89
all 3263
imp 3264 89
+ 1035 112
= 3266 127
= 169 2904
imp 3268 89
all 3269
imp 3270 89
imp 3271 286
all 3272
all 3273
s 1148
* 3275 5
s 3276
= 633 3277
imp 3278 89
all 3279
imp 3280 89
* 1 3277
+ 3282 127
= 17 3283
imp 3284 89
all 3285
imp 3286 89
imp 3287 89
imp 3281 3288
imp 3289 89
imp 3290 89
imp 3274 3291
imp 3292 89
imp 3293 89
imp 247 3294
imp 3295 89
imp 3296 89
all 3297
imp 3298 89
imp 3299 89
all 3300
imp 3301 89
imp 3302 1544
imp 3303 89
imp 3304 89
imp 1258 3305
imp 3306 89
imp 3307 89
imp 3267 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
imp 3313 89
all 3314
imp 3315 89
imp 3316 89
all 3317
imp 3318 89
imp 3319 89
all 3320
imp 3321 89
imp 3265 3322
imp 3323 89
imp 3260 3324
imp 3325 89
imp 3326 89
imp 3255 3327
imp 3328 89
imp 3329 89
all 3330
imp 3331 89
imp 3332 2225
imp 3333 89
imp 3334 89
imp 1820 3335
imp 3336 89
imp 3337 89
all 3338
imp 3339 89
imp 3340 89
all 3341
imp 3342 89
imp 3121 89
all 3344
imp 3345 89
imp 3346 3182
+ 3120 1
= 3348 51
imp 3349 89
all 3350
imp 3351 89
imp 3352 191
imp 3353 89
imp 3347 3354
imp 3355 89
= 736 590
imp 3357 89
all 3358
imp 3359 89
imp 3360 191
= 2451 112
imp 3362 89
all 3363
imp 3364 89
= 2456 583
imp 1070 2943
imp 3367 89
imp 3368 89
imp 3366 3369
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
imp 3380 89
all 3381
imp 3382 89
imp 3365 3383
imp 3384 89
imp 3361 3385
imp 3386 89
imp 3387 2225
imp 3388 89
imp 3389 89
imp 1820 3390
imp 3391 89
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
all 3396
imp 3397 89
imp 3356 3398
imp 3343 3399
all 3400
+ 894 51
+ 3402 583
= 302 3403
imp 3404 89
all 3405
imp 3406 89
+ 3240 435
= 302 3408
imp 3407 3409
+ 3403 1
= 3411 51
imp 3412 89
all 3413
imp 3414 89
imp 3415 191
imp 3416 89
imp 3410 3417
imp 3418 89
imp 3419 2633
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
imp 3424 2225
imp 3425 89
imp 3426 89
imp 965 3427
imp 3428 89
imp 3429 89
all 3430
imp 3431 89
imp 3432 89
all 3433
imp 3434 89
+ 3113 112
= 302 3436
imp 3437 89
all 3438
imp 3439 89
+ 3119 17
= 302 3441
imp 3440 3442
+ 3436 1
= 3444 51
imp 3445 89
all 3446
imp 3447 89
imp 3448 191
imp 3449 89
imp 3443 3450
imp 3451 89
imp 3452 2691
imp 3435 3453
all 3454
all 3455
spec 2696 3099 3086
spec 3456 17 3457
spec 3401 1 3458
spec 3239 2269 3459
mp 3147 3460 3086
imp 3094 3195
= 8 3181
= 25 3120
imp 3464 89
all 3465
imp 3466 89
imp 3467 3463
= 3348 17
imp 3469 89
all 3470
imp 3471 89
imp 3472 191
imp 3473 89
imp 3468 3474
imp 3475 89
imp 3463 3476
all 3477
spec 2700 3100 3086
spec 3478 51 3479
spec 3462 2269 3480
+ 51 892
= 3482 1
+ 17 112
+ 51 3484
= 1 3093
= 3093 1
+ 51 112
+ 3488 17
+ 51 127
+ 3490 112
= 3491 1
= 3482 302
+ 1 127
= 128 3494
spec 15 112 3086
spec 3495 17 3496
refl 3098
law 3498
subst 3493 2269 3484 3497 3499
+ 3490 1
+ 51 128
= 3501 3502
+ 51 5
+ 3504 1
+ 51 8
= 3505 3506
all 3507
spec 23 51 3086
spec 3508 112 3509
spec 3503 17 3510
subst 3492 3098 3485 3500 3511
+ 1 112
= 3093 3513
spec 3495 51 3496
refl 3100
law 3516
subst 3514 3099 3488 3515 3517
subst 3487 3489 3485 3512 3518
subst 3486 3100 3485 3519 3517
subst 3483 3485 3100 3520 3500
mp 3101 3481 3521
mp 3112 3461 3522
mp 2783 3091 3523
intro 3524
intro 3525
gen 3526
gen 3527
gen 3528
gen 3529
intro 3530
imp 2325 89
all 3532
= 25 435
imp 3534 89
all 3535
imp 3536 89
imp 3537 431
= 2145 17
imp 3539 89
all 3540
imp 3541 89
imp 3542 191
imp 3543 89
imp 3538 3544
imp 3545 89
imp 3546 89
all 3547
imp 3548 89
spec 2263 17 3086
spec 3549 5 3550
imp 1466 1767
= 2145 127
imp 3553 89
all 3554
imp 3555 89
imp 3556 191
imp 3557 89
imp 3552 3558
imp 3559 89
= 25 18
= 13 42
= 5 17
imp 3562 3563
spec 46 1 3086
spec 45 5 3565
spec 3564 17 3566
= 135 1
= 1 2269
refl 18
law 3570
subst 3569 18 112 3086 3571
mp 2321 3086 3086
intro 3573
intro 3574
mp 2324 3086 3575
intro 3576
dne 3577
spec 1768 5 3086
mp 2315 3579 3086
intro 3580
mp 1770 3578 3581
subst 3568 112 18 3572 3582
mp 3561 3567 3583
subst 3560 1 5 3584 3086
mp 2320 3086 3585
intro 3586
gen 3587
mp 3533 3551 3588
intro 3589
dne 3590
intro 3591
gen 3592
gen 3593
gen 3594
mp 2701 3531 3595
intro 3596
imp 999 89
all 3598
spec 888 17 3086
= 633 583
imp 3601 89
all 3602
imp 3603 89
imp 3604 191
= 1104 127
imp 3606 89
all 3607
imp 3608 89
= 1109 590
imp 1796 2046
imp 3611 89
imp 3612 89
imp 3610 3613
imp 3614 89
imp 3615 89
all 3616
imp 3617 89
imp 3618 89
all 3619
imp 3620 89
imp 3621 89
all 3622
imp 3623 89
imp 3624 89
all 3625
imp 3626 89
imp 3609 3627
imp 3628 89
imp 3605 3629
imp 3630 89
imp 3631 2069
imp 3632 89
imp 3633 89
imp 1094 3634
imp 3635 89
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
imp 2638 89
all 3643
= 302 2150
imp 3645 89
all 3646
imp 3647 89
+ 590 17
= 302 3649
imp 3648 3650
+ 2150 1
= 3652 51
imp 3653 89
all 3654
imp 3655 89
imp 3656 191
imp 3657 89
imp 3651 3658
imp 3659 89
imp 3660 2304
imp 3661 89
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
all 3666
imp 3667 89
spec 2313 127 3086
spec 3668 112 3669
= 902 590
imp 3671 89
all 3672
imp 3673 89
imp 3674 191
= 2451 435
imp 3676 89
all 3677
imp 3678 89
= 2456 761
imp 1503 2943
imp 3681 89
imp 3682 89
imp 3680 3683
imp 3684 89
imp 3685 89
all 3686
imp 3687 89
imp 3688 89
all 3689
imp 3690 89
imp 3691 89
all 3692
imp 3693 89
imp 3694 89
all 3695
imp 3696 89
imp 3679 3697
imp 3698 89
imp 3675 3699
imp 3700 89
= 435 59
imp 3702 89
imp 3701 3703
imp 3704 89
imp 3705 89
imp 1820 3706
imp 3707 89
imp 3708 89
all 3709
imp 3710 89
imp 3711 89
all 3712
imp 3713 89
= 127 70
imp 3715 89
imp 3631 3716
imp 3717 89
imp 3718 89
imp 930 3719
imp 3720 89
imp 3721 89
all 3722
imp 3723 89
spec 3712 5 3086
spec 3722 1 3086
mp 965 3086 3086
+ 51 17
= 3728 1686
imp 2527 3729
imp 2533 2350
imp 3731 89
imp 3730 3732
imp 3733 89
imp 2449 2350
imp 2481 2358
imp 3736 89
imp 3737 89
imp 1258 3738
imp 3739 89
imp 3740 89
imp 2457 3741
imp 3742 89
imp 3743 89
all 3744
imp 3745 89
imp 3746 89
all 3747
imp 3748 89
imp 3749 89
all 3750
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
imp 2455 3755
imp 3756 89
imp 3735 3757
imp 3758 89
imp 3759 89
imp 2445 3760
imp 3761 89
imp 3762 89
all 3763
imp 3764 89
imp 2598 2632
imp 3765 3766
= 302 2713
imp 3768 89
all 3769
imp 3770 89
imp 3771 2430
+ 2713 1
= 3773 51
imp 3774 89
all 3775
imp 3776 89
imp 3777 191
imp 3778 89
imp 3772 3779
imp 3780 89
imp 3259 2350
imp 3302 2358
imp 3783 89
imp 3784 89
imp 1258 3785
imp 3786 89
imp 3787 89
imp 3267 3788
imp 3789 89
imp 3790 89
all 3791
imp 3792 89
imp 3793 89
all 3794
imp 3795 89
imp 3796 89
all 3797
imp 3798 89
imp 3799 89
all 3800
imp 3801 89
imp 3265 3802
imp 3803 89
imp 3782 3804
imp 3805 89
imp 3806 89
imp 3781 3807
imp 3808 89
imp 3809 89
all 3810
imp 3811 89
imp 2445 2505
imp 3812 3813
all 3814
+ 894 127
= 302 3816
imp 3817 89
all 3818
imp 3819 89
= 302 1109
imp 3820 3821
+ 3816 1
= 3823 51
imp 3824 89
all 3825
imp 3826 89
imp 3827 191
imp 3828 89
imp 3822 3829
imp 3830 89
imp 3831 2383
imp 3832 89
imp 3833 89
all 3834
imp 3835 89
imp 3821 89
all 3837
imp 3838 89
+ 761 17
= 302 3840
imp 3839 3841
+ 1109 1
= 3843 51
imp 3844 89
all 3845
imp 3846 89
imp 3847 191
imp 3848 89
imp 3842 3849
imp 3850 89
imp 3851 2303
imp 3836 3852
all 3853
all 3854
spec 2393 435 3086
spec 3855 127 3856
spec 3815 1 3857
spec 3767 17 3858
mp 2638 3859 3086
mp 3734 3860 3086
mp 2680 3086 3861
imp 3781 3327
imp 3863 89
imp 3864 89
all 3865
imp 3866 89
imp 3867 3703
imp 3868 89
imp 3869 89
imp 1820 3870
imp 3871 89
imp 3872 89
all 3873
imp 3874 89
imp 3875 89
all 3876
imp 3877 89
= 302 2806
imp 3879 89
all 3880
imp 3881 89
imp 3882 3768
+ 2806 1
= 3884 51
imp 3885 89
all 3886
imp 3887 89
imp 3888 191
imp 3889 89
imp 3883 3890
imp 3891 89
= 7 794
imp 3893 89
all 3894
imp 3895 89
imp 3896 1461
+ 794 1
= 3898 5
imp 3899 89
all 3900
imp 3901 89
+ 1156 112
= 3903 127
= 169 3002
imp 3905 89
all 3906
imp 3907 89
imp 3908 286
all 3909
all 3910
s 1111
* 3912 5
s 3913
= 633 3914
imp 3915 89
all 3916
imp 3917 89
* 1 3914
+ 3919 127
= 17 3920
imp 3921 89
all 3922
imp 3923 89
imp 3924 89
imp 3918 3925
imp 3926 89
imp 3927 89
imp 3911 3928
imp 3929 89
imp 3930 89
imp 247 3931
imp 3932 89
imp 3933 89
all 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
imp 3939 1544
imp 3940 89
imp 3941 89
imp 1258 3942
imp 3943 89
imp 3944 89
imp 3904 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
imp 3953 89
all 3954
imp 3955 89
imp 3956 89
all 3957
imp 3958 89
imp 3902 3959
imp 3960 89
imp 3897 3961
imp 3962 89
imp 3963 89
imp 3892 3964
imp 3965 89
imp 3966 89
all 3967
imp 3968 89
= 583 59
imp 3970 89
imp 3969 3971
imp 3972 89
imp 3973 89
imp 1538 3974
imp 3975 89
imp 3976 89
all 3977
imp 3978 89
imp 3979 89
all 3980
imp 3981 89
imp 2511 3715
imp 930 3983
imp 3982 3984
= 302 2902
imp 3986 89
all 3987
imp 3988 89
imp 3989 3879
+ 2902 1
= 3991 51
imp 3992 89
all 3993
imp 3994 89
imp 3995 191
imp 3996 89
imp 3990 3997
imp 3998 89
= 7 894
imp 4000 89
all 4001
imp 4002 89
imp 4003 1461
+ 894 1
= 4005 5
imp 4006 89
all 4007
imp 4008 89
+ 1119 112
= 4010 127
v n18
= 169 4012
imp 4013 89
all 4014
imp 4015 89
imp 4016 286
all 4017
all 4018
s 2904
* 4020 5
s 4021
= 633 4022
imp 4023 89
all 4024
imp 4025 89
* 1 4022
+ 4027 127
= 17 4028
imp 4029 89
all 4030
imp 4031 89
imp 4032 89
imp 4026 4033
imp 4034 89
imp 4035 89
imp 4019 4036
imp 4037 89
imp 4038 89
imp 247 4039
imp 4040 89
imp 4041 89
all 4042
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
imp 4047 1544
imp 4048 89
imp 4049 89
imp 1258 4050
imp 4051 89
imp 4052 89
imp 4011 4053
imp 4054 89
imp 4055 89
all 4056
imp 4057 89
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
all 4062
imp 4063 89
imp 4064 89
all 4065
imp 4066 89
imp 4009 4067
imp 4068 89
imp 4004 4069
imp 4070 89
imp 4071 89
imp 3999 4072
imp 4073 89
imp 4074 89
all 4075
imp 4076 89
= 590 59
imp 4078 89
imp 4077 4079
imp 4080 89
imp 4081 89
imp 2199 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
imp 3867 3702
imp 1820 4091
imp 4090 4092
all 4093
= 302 2723
imp 4095 89
all 4096
imp 4097 89
imp 4098 3986
+ 2723 1
= 4100 51
imp 4101 89
all 4102
imp 4103 89
imp 4104 191
imp 4105 89
imp 4099 4106
imp 4107 89
= 7 1035
imp 4109 89
all 4110
imp 4111 89
imp 4112 1461
+ 1035 1
= 4114 5
imp 4115 89
all 4116
imp 4117 89
+ 1148 112
= 4119 127
v n19
= 169 4121
imp 4122 89
all 4123
imp 4124 89
imp 4125 286
all 4126
all 4127
s 3002
* 4129 5
s 4130
= 633 4131
imp 4132 89
all 4133
imp 4134 89
* 1 4131
+ 4136 127
= 17 4137
imp 4138 89
all 4139
imp 4140 89
imp 4141 89
imp 4135 4142
imp 4143 89
imp 4144 89
imp 4128 4145
imp 4146 89
imp 4147 89
imp 247 4148
imp 4149 89
imp 4150 89
all 4151
imp 4152 89
imp 4153 89
all 4154
imp 4155 89
imp 4156 1544
imp 4157 89
imp 4158 89
imp 1258 4159
imp 4160 89
imp 4161 89
imp 4120 4162
imp 4163 89
imp 4164 89
all 4165
imp 4166 89
imp 4167 89
all 4168
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
imp 4173 89
all 4174
imp 4175 89
imp 4118 4176
imp 4177 89
imp 4113 4178
imp 4179 89
imp 4180 89
imp 4108 4181
imp 4182 89
imp 4183 89
all 4184
imp 4185 89
imp 4186 2069
imp 4187 89
imp 4188 89
imp 1184 4189
imp 4190 89
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
imp 3969 2130
imp 1538 4198
imp 4197 4199
all 4200
all 4201
+ 1119 590
= 302 4203
imp 4204 89
all 4205
imp 4206 89
+ 1156 583
= 302 4208
imp 4207 4209
+ 4203 1
= 4211 51
imp 4212 89
all 4213
imp 4214 89
imp 4215 191
imp 4216 89
imp 4210 4217
imp 4218 89
imp 4219 2506
imp 4220 89
imp 4221 89
all 4222
imp 4223 89
imp 4224 2069
imp 4225 89
imp 4226 89
imp 1094 4227
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
+ 1035 435
= 302 4236
imp 4237 89
all 4238
imp 4239 89
imp 4240 3817
+ 4236 1
= 4242 51
imp 4243 89
all 4244
imp 4245 89
imp 4246 191
imp 4247 89
imp 4241 4248
imp 4249 89
imp 4250 2572
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
imp 4255 2130
imp 2104 4256
imp 4235 4257
all 4258
all 4259
all 4260
spec 2584 435 3086
spec 4261 127 4262
spec 4202 112 4263
spec 4094 5 4264
spec 3985 1 4265
mp 3878 4266 3086
mp 965 4267 3086
mp 2638 4268 3086
mp 2224 3862 4269
intro 4270
mp 2682 3727 4271
intro 4272
mp 2685 3726 4273
intro 4274
mp 3724 3725 4275
intro 4276
mp 3714 3086 4277
intro 4278
gen 4279
mp 3644 3670 4280
intro 4281
dne 4282
mp 3642 3086 4283
intro 4284
gen 4285
mp 3599 3600 4286
intro 4287
dne 4288
intro 4289
intro 4290
gen 4291
gen 4292
gen 4293
gen 4294
mp 2697 3597 4295
intro 4296
= 112 69
= 127 419
= 435 1
* 127 112
= 64 4301
= 1 17
= 2139 905
imp 4304 89
all 4305
imp 4306 89
+ 910 583
= 17 4308
imp 4309 89
all 4310
imp 4311 89
imp 4312 89
imp 4307 4313
imp 4314 89
imp 4315 89
imp 901 4316
imp 4317 89
imp 4318 89
imp 247 4319
imp 4320 89
imp 4321 89
all 4322
imp 4323 89
imp 4324 89
all 4325
imp 4326 89
= 736 1045
imp 4328 89
all 4329
imp 4330 89
+ 1050 112
= 17 4332
imp 4333 89
all 4334
imp 4335 89
imp 4336 89
imp 4331 4337
imp 4338 89
imp 4339 89
imp 1042 4340
imp 4341 89
imp 4342 89
imp 247 4343
imp 4344 89
imp 4345 89
all 4346
imp 4347 89
imp 4348 89
all 4349
imp 4350 89
imp 4351 2888
imp 1070 4352
= 736 1513
imp 4354 89
all 4355
imp 4356 89
+ 1518 112
= 17 4358
imp 4359 89
all 4360
imp 4361 89
imp 4362 89
imp 4357 4363
imp 4364 89
imp 4365 89
imp 1510 4366
imp 4367 89
imp 4368 89
imp 247 4369
imp 4370 89
imp 4371 89
all 4372
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
imp 4377 104
imp 1538 4378
all 4379
spec 1441 435 3086
spec 4380 5 4381
spec 4353 112 4382
mp 1094 4383 3086
mp 4327 4384 3086
refl 5
law 4386
subst 4303 5 112 4385 4387
* 127 1
= 4389 4301
= 1 5
= 112 0
imp 2449 4392
* 59 590
= 4394 17
imp 4395 89
imp 999 4396
imp 4397 89
imp 4398 89
imp 2481 4399
imp 4400 89
imp 4401 89
imp 1258 4402
imp 4403 89
imp 4404 89
imp 2457 4405
imp 4406 89
imp 4407 89
all 4408
imp 4409 89
imp 4410 89
all 4411
imp 4412 89
imp 4413 89
all 4414
imp 4415 89
imp 4416 89
all 4417
imp 4418 89
imp 2455 4419
imp 4420 89
imp 4393 4421
imp 4422 89
imp 4423 89
imp 2445 4424
imp 4425 89
imp 4426 89
all 4427
imp 4428 89
imp 3867 104
imp 3812 4430
imp 3896 2350
imp 3939 2358
imp 4433 89
imp 4434 89
imp 1258 4435
imp 4436 89
imp 4437 89
imp 3904 4438
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
imp 4443 89
all 4444
imp 4445 89
imp 4446 89
all 4447
imp 4448 89
imp 4449 89
all 4450
imp 4451 89
imp 3902 4452
imp 4453 89
imp 4432 4454
imp 4455 89
imp 4456 89
imp 3892 4457
imp 4458 89
imp 4459 89
all 4460
imp 4461 89
imp 3969 104
imp 4462 4463
all 4464
+ 1035 127
= 302 4466
imp 4467 89
all 4468
imp 4469 89
= 302 2456
imp 4470 4471
+ 4466 1
= 4473 51
imp 4474 89
all 4475
imp 4476 89
imp 4477 191
imp 4478 89
imp 4472 4479
imp 4480 89
imp 4481 2383
imp 4482 89
imp 4483 89
all 4484
imp 4485 89
imp 4481 2417
imp 4487 89
imp 4488 89
all 4489
imp 4490 89
imp 4491 104
imp 4486 4492
all 4493
all 4494
spec 2427 583 3086
spec 4495 435 4496
spec 4465 1 4497
spec 4431 17 4498
mp 2511 4499 3086
mp 4429 4500 3086
refl 1
law 4502
subst 4391 1 17 4501 4503
refl 419
law 4505
subst 4390 17 1 4504 4506
subst 4302 112 5 4388 4507
subst 4300 59 419 4508 3086
intro 4509
mp 2068 3086 3086
intro 4511
intro 4512
mp 2512 3086 4513
intro 4514
dne 4515
mp 2068 4510 4516
intro 4517
mp 2511 3086 3086
intro 4519
intro 4520
mp 2512 3086 4521
intro 4522
dne 4523
mp 2511 4518 4524
intro 4525
mp 2513 3086 3086
intro 4527
intro 4528
mp 2515 3086 4529
intro 4530
dne 4531
mp 2513 4526 4532
intro 4533
mp 1094 3086 3086
intro 4535
intro 4536
mp 2515 3086 4537
intro 4538
dne 4539
mp 1094 4534 4540
intro 4541
mp 2516 4542 3086
mp 4299 3086 4543
intro 4544
gen 4545
mp 2518 3086 4546
intro 4547
dne 4548
mp 4298 3086 4549
intro 4550
gen 4551
mp 2521 3086 4552
intro 4553
dne 4554
intro 4555
intro 4556
intro 4557
gen 4558
gen 4559
gen 4560
gen 4561
gen 4562
mp 2585 4297 4563
intro 4564
imp 582 4392
= 2150 435
imp 2199 4399
imp 4568 89
imp 4569 89
imp 930 4570
imp 4571 89
imp 4572 89
imp 4567 4573
imp 4574 89
imp 4575 89
all 4576
imp 4577 89
imp 4578 89
all 4579
imp 4580 89
imp 4581 89
all 4582
imp 4583 89
imp 4584 89
all 4585
imp 4586 89
imp 3542 4587
imp 4588 89
imp 4566 4589
imp 4590 89
imp 582 191
imp 930 2202
imp 4593 89
imp 4594 89
imp 4567 4595
imp 4596 89
imp 4597 89
all 4598
imp 4599 89
imp 4600 89
all 4601
imp 4602 89
imp 4603 89
all 4604
imp 4605 89
imp 4606 89
all 4607
imp 4608 89
imp 3542 4609
imp 4610 89
imp 4592 4611
imp 4612 89
= 112 1
imp 4613 4614
imp 4591 4615
imp 3199 1461
imp 1070 2611
imp 4618 89
imp 4619 89
imp 3205 4620
imp 4621 89
imp 4622 89
all 4623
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
imp 3204 4634
imp 4635 89
imp 4617 4636
imp 4637 89
imp 3226 104
imp 4638 4639
all 4640
spec 1874 1 3086
spec 1873 112 4642
spec 4641 17 4643
spec 4616 5 4644
mp 2382 4645 3086
imp 2541 2350
imp 2199 2358
imp 4648 89
imp 4649 89
imp 1258 4650
imp 4651 89
imp 4652 89
imp 2547 4653
imp 4654 89
imp 4655 89
all 4656
imp 4657 89
imp 4658 89
all 4659
imp 4660 89
imp 4661 89
all 4662
imp 4663 89
imp 4664 89
all 4665
imp 4666 89
imp 2546 4667
imp 4668 89
imp 4647 4669
imp 4670 89
imp 4671 89
imp 2537 4672
imp 4673 89
imp 4674 89
all 4675
imp 4676 89
imp 2602 4392
imp 1184 4399
imp 4679 89
imp 4680 89
imp 1258 4681
imp 4682 89
imp 4683 89
imp 2608 4684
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
imp 2607 4698
imp 4699 89
imp 4678 4700
imp 4701 89
imp 4702 89
imp 2598 4703
imp 4704 89
imp 4705 89
all 4706
imp 4707 89
imp 2537 4671
imp 4708 4709
all 3767
+ 794 127
= 302 4712
imp 4713 89
all 4714
imp 4715 89
imp 4716 3645
+ 4712 1
= 4718 51
imp 4719 89
all 4720
imp 4721 89
imp 4722 191
imp 4723 89
imp 4717 4724
imp 4725 89
imp 4726 2383
imp 4727 89
imp 4728 89
all 4729
imp 4730 89
imp 3660 2303
imp 4731 4732
all 4733
all 4734
spec 2393 127 3086
spec 4735 112 4736
spec 4711 5 4737
spec 4710 1 4738
mp 4677 4739 3086
mp 2345 4740 3086
mp 2416 4646 4741
intro 4742
mp 2382 3086 3086
intro 4744
intro 4745
mp 2384 3086 4746
intro 4747
dne 4748
mp 2382 4743 4749
intro 4750
mp 2345 3086 3086
intro 4752
intro 4753
mp 2384 3086 4754
intro 4755
dne 4756
mp 2345 4751 4757
intro 4758
mp 2385 4759 3086
mp 37 3086 4760
intro 4761
gen 4762
mp 2387 3086 4763
intro 4764
dne 4765
intro 4766
intro 4767
gen 4768
gen 4769
gen 4770
gen 4771
mp 2428 4565 4772
intro 4773
= 169 127
imp 4775 89
all 4776
imp 4777 89
imp 4778 2350
= 128 17
imp 4780 89
all 4781
imp 4782 89
= 1467 435
imp 930 2361
imp 4785 89
imp 4786 89
imp 4784 4787
imp 4788 89
imp 4789 89
all 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
all 4799
imp 4800 89
imp 4783 4801
imp 4802 89
imp 4779 4803
imp 4804 89
imp 2541 4392
imp 1258 4570
imp 4807 89
imp 4808 89
imp 2547 4809
imp 4810 89
imp 4811 89
all 4812
imp 4813 89
imp 4814 89
all 4815
imp 4816 89
imp 4817 89
all 4818
imp 4819 89
imp 4820 89
all 4821
imp 4822 89
imp 2546 4823
imp 4824 89
imp 4806 4825
imp 4826 89
= 3504 892
imp 2335 4828
imp 2341 1461
imp 4830 89
imp 4829 4831
imp 4832 89
= 3504 1686
imp 2527 4834
imp 2533 1461
imp 4836 89
imp 4835 4837
imp 4838 89
imp 2537 104
imp 4839 4840
= 3504 2523
imp 2588 4842
imp 2594 1461
imp 4844 89
imp 4843 4845
imp 4846 89
imp 2598 104
imp 4847 4848
all 4849
= 113 2429
imp 4851 89
all 4852
imp 4853 89
= 18 2434
imp 4854 4855
= 2437 112
imp 4857 89
all 4858
imp 4859 89
imp 4860 1461
imp 4861 89
imp 4856 4862
imp 4863 89
= 25 2434
imp 4854 4865
imp 4860 191
imp 4867 89
imp 4866 4868
imp 4869 89
imp 4870 104
imp 4864 4871
all 4872
all 4873
spec 2330 892 3086
spec 4874 51 4875
spec 4850 1 4876
spec 4841 5 4877
mp 2345 4878 3086
mp 4833 4879 3086
subst 4827 1 5 4880 3086
intro 4881
mp 2382 4882 4749
intro 4883
mp 2345 4884 4757
intro 4885
mp 2385 4886 3086
mp 4805 3086 4887
intro 4888
gen 4889
mp 2387 3086 4890
intro 4891
dne 4892
intro 4893
intro 4894
gen 4895
gen 4896
gen 4897
gen 4898
mp 2394 4774 4899
intro 4900
imp 132 89
= 18 25
= 3513 13
= 112 5
imp 4904 4905
all 4906
spec 46 5 3086
spec 4907 1 4908
spec 44 17 4909
= 2269 1
= 1 135
imp 2546 89
= 8 435
imp 4914 89
all 4915
imp 4916 89
imp 4913 4917
spec 206 112 3086
spec 4918 17 4919
mp 4902 4920 3086
mp 1770 3578 4921
refl 25
law 4923
subst 4912 25 112 4922 4924
mp 2316 3086 3086
intro 4926
intro 4927
mp 2319 3086 4928
intro 4929
dne 4930
mp 1770 4931 4921
subst 4911 112 25 4925 4932
mp 4903 4910 4933
mp 104 3086 4934
intro 4935
mp 2322 3086 3086
intro 4937
intro 4938
mp 2324 3086 4939
intro 4940
dne 4941
mp 132 4942 3086
subst 4391 1 0 4943 4503
mp 2317 3086 3086
intro 4945
intro 4946
mp 2319 3086 4947
intro 4948
dne 4949
mp 132 4950 3086
subst 2888 0 1 4944 4951
mp 104 3086 4952
intro 4953
mp 4902 4936 4954
intro 4955
dne 4956
intro 4957
intro 4958
gen 4959
gen 4960
gen 4961
gen 4962
mp 2331 4901 4963
intro 4964
imp 2270 89
all 4966
imp 4967 89
= 302 18
imp 4968 4969
+ 2269 1
= 4971 51
imp 4972 89
all 4973
imp 4974 89
imp 4975 191
imp 4976 89
imp 4970 4977
imp 4978 89
imp 4979 89
all 4980
= 25 892
imp 4982 89
all 4983
imp 4984 89
= 8 2269
imp 4985 4986
= 2272 17
imp 4988 89
all 4989
imp 4990 89
imp 4991 191
imp 4992 89
imp 4987 4993
imp 4994 89
imp 4995 89
all 4996
imp 4997 89
spec 2263 8 3086
spec 4998 51 4999
imp 2422 89
all 5001
imp 5002 89
imp 811 191
= 1771 435
imp 930 1848
imp 5006 89
imp 5007 89
imp 5005 5008
imp 5009 89
imp 5010 89
all 5011
imp 5012 89
imp 5013 89
all 5014
imp 5015 89
imp 5016 89
all 5017
imp 5018 89
imp 5019 89
all 5020
imp 5021 89
imp 117 5022
imp 5023 89
imp 5004 5024
imp 5025 89
imp 5026 89
all 5027
spec 2041 1 3086
spec 2040 5 5029
imp 2577 89
all 5031
imp 5032 89
spec 5031 1 3086
= 3504 2269
imp 2268 5035
imp 2276 1461
imp 5037 89
imp 5036 5038
imp 5039 89
imp 5040 5027
imp 5041 89
spec 2420 5 3086
mp 5040 3086 3086
mp 5026 5044 3086
intro 5045
mp 5042 5043 5046
intro 5047
mp 2422 5034 5048
intro 5049
mp 5033 3086 5050
intro 5051
gen 5052
mp 5028 5030 5053
intro 5054
dne 5055
mp 5003 3086 5056
intro 5057
gen 5058
mp 4981 5000 5059
intro 5060
dne 5061
gen 5062
gen 5063
mp 2314 4965 5064
intro 5065
imp 358 350
spec 206 5 3086
spec 5067 1 5068
mp 200 5069 3086
imp 3533 89
spec 3532 1 3086
intro 3086
mp 2255 3086 5073
mp 117 3086 3086
intro 5075
dne 5076
intro 5077
mp 2256 5074 5078
intro 5079
mp 2259 5072 5080
intro 5081
mp 5071 3086 5082
intro 5083
gen 5084
mp 203 5070 5085
intro 5086
dne 5087
mp 2262 3086 5088
intro 5089
+ 1 0
= 5091 5
imp 204 5092
imp 108 890
imp 5094 89
imp 5093 5095
imp 5096 89
spec 2260 0 3086
+ 5 0
= 5099 1
spec 214 1 3086
spec 213 5 5101
mp 204 5102 3086
mp 108 5103 3086
add0 1
law 5105
subst 5100 1 5 5104 5106
intro 5107
mp 5093 3086 5108
refl 0
law 5110
intro 5111
mp 5094 5109 5112
intro 5113
mp 5097 5098 5114
intro 5115
mp 2262 3086 5116
intro 5117
mp 200 5090 5118
intro 5119
dne 5120
gen 5121
gen 5122
mp 2264 5066 5123
intro 5124
imp 2223 89
all 5126
= 1097 17
imp 5128 89
all 5129
imp 5130 89
imp 5131 191
= 25 590
imp 5133 89
all 5134
imp 5135 89
= 1033 894
imp 1147 1735
imp 5138 89
imp 5139 89
imp 5137 5140
imp 5141 89
imp 5142 89
all 5143
imp 5144 89
imp 5145 89
all 5146
imp 5147 89
imp 5148 89
all 5149
imp 5150 89
imp 5151 89
all 5152
imp 5153 89
imp 5136 5154
imp 5155 89
imp 5132 5156
imp 5157 89
imp 5158 89
all 5159
imp 5160 89
spec 2041 127 3086
spec 5161 112 5162
= 112 17
= 127 1
= 1 112
+ 903 1
= 5167 590
imp 5168 89
all 5169
imp 5170 89
imp 5171 191
= 2451 761
imp 5173 89
all 5174
imp 5175 89
= 2456 1035
= 902 3277
imp 5178 89
all 5179
imp 5180 89
+ 3282 435
= 17 5182
imp 5183 89
all 5184
imp 5185 89
imp 5186 89
imp 5181 5187
imp 5188 89
imp 5189 89
imp 3274 5190
imp 5191 89
imp 5192 89
imp 247 5193
imp 5194 89
imp 5195 89
all 5196
imp 5197 89
imp 5198 89
all 5199
imp 5200 89
imp 5201 2943
imp 5202 89
imp 5203 89
imp 5177 5204
imp 5205 89
imp 5206 89
all 5207
imp 5208 89
imp 5209 89
all 5210
imp 5211 89
imp 5212 89
all 5213
imp 5214 89
imp 5215 89
all 5216
imp 5217 89
imp 5176 5218
imp 5219 89
imp 5172 5220
imp 5221 89
imp 5222 2069
imp 5223 89
imp 5224 89
imp 1820 5225
imp 5226 89
imp 5227 89
all 5228
imp 5229 89
imp 5230 89
all 5231
imp 5232 89
+ 1043 1
= 5234 761
imp 5235 89
all 5236
imp 5237 89
imp 5238 191
= 3261 794
imp 5240 89
all 5241
imp 5242 89
= 3266 1156
= 902 3914
imp 5245 89
all 5246
imp 5247 89
+ 3919 435
= 17 5249
imp 5250 89
all 5251
imp 5252 89
imp 5253 89
imp 5248 5254
imp 5255 89
imp 5256 89
imp 3911 5257
imp 5258 89
imp 5259 89
imp 247 5260
imp 5261 89
imp 5262 89
all 5263
imp 5264 89
imp 5265 89
all 5266
imp 5267 89
imp 3302 1618
imp 5269 89
imp 5270 89
imp 5268 5271
imp 5272 89
imp 5273 89
imp 5244 5274
imp 5275 89
imp 5276 89
all 5277
imp 5278 89
imp 5279 89
all 5280
imp 5281 89
imp 5282 89
all 5283
imp 5284 89
imp 5285 89
all 5286
imp 5287 89
imp 5243 5288
imp 5289 89
imp 5239 5290
imp 5291 89
imp 5292 3703
imp 5293 89
imp 5294 89
imp 1538 5295
imp 5296 89
imp 5297 89
all 5298
imp 5299 89
imp 5300 89
all 5301
imp 5302 89
= 112 70
imp 2067 5304
imp 930 5305
imp 5303 5306
+ 1511 1
= 5308 794
imp 5309 89
all 5310
imp 5311 89
imp 5312 191
= 3898 894
imp 5314 89
all 5315
imp 5316 89
= 3903 1119
= 902 4022
imp 5319 89
all 5320
imp 5321 89
+ 4027 435
= 17 5323
imp 5324 89
all 5325
imp 5326 89
imp 5327 89
imp 5322 5328
imp 5329 89
imp 5330 89
imp 4019 5331
imp 5332 89
imp 5333 89
imp 247 5334
imp 5335 89
imp 5336 89
all 5337
imp 5338 89
imp 5339 89
all 5340
imp 5341 89
imp 3939 1618
imp 5343 89
imp 5344 89
imp 5342 5345
imp 5346 89
imp 5347 89
imp 5318 5348
imp 5349 89
imp 5350 89
all 5351
imp 5352 89
imp 5353 89
all 5354
imp 5355 89
imp 5356 89
all 5357
imp 5358 89
imp 5359 89
all 5360
imp 5361 89
imp 5317 5362
imp 5363 89
imp 5313 5364
imp 5365 89
imp 5366 3971
imp 5367 89
imp 5368 89
imp 2199 5369
imp 5370 89
imp 5371 89
all 5372
imp 5373 89
imp 5374 89
all 5375
imp 5376 89
imp 5222 2068
imp 1820 5378
imp 5377 5379
all 5380
+ 1476 1
= 5382 894
imp 5383 89
all 5384
imp 5385 89
imp 5386 191
= 4005 1035
imp 5388 89
all 5389
imp 5390 89
= 4010 1148
= 902 4131
imp 5393 89
all 5394
imp 5395 89
+ 4136 435
= 17 5397
imp 5398 89
all 5399
imp 5400 89
imp 5401 89
imp 5396 5402
imp 5403 89
imp 5404 89
imp 4128 5405
imp 5406 89
imp 5407 89
imp 247 5408
imp 5409 89
imp 5410 89
all 5411
imp 5412 89
imp 5413 89
all 5414
imp 5415 89
imp 4047 1618
imp 5417 89
imp 5418 89
imp 5416 5419
imp 5420 89
imp 5421 89
imp 5392 5422
imp 5423 89
imp 5424 89
all 5425
imp 5426 89
imp 5427 89
all 5428
imp 5429 89
imp 5430 89
all 5431
imp 5432 89
imp 5433 89
all 5434
imp 5435 89
imp 5391 5436
imp 5437 89
imp 5387 5438
imp 5439 89
imp 5440 2069
imp 5441 89
imp 5442 89
imp 1184 5443
imp 5444 89
imp 5445 89
all 5446
imp 5447 89
imp 5448 89
all 5449
imp 5450 89
imp 5292 2130
imp 1538 5452
imp 5451 5453
all 5454
all 5455
+ 1157 1
= 5457 583
imp 5458 89
all 5459
imp 5460 89
imp 5461 191
= 1104 1156
imp 5463 89
all 5464
imp 5465 89
= 1109 1111
v n20
= 169 5468
imp 5469 89
all 5470
imp 5471 89
imp 5472 286
all 5473
all 5474
s 4012
* 5476 5
s 5477
= 902 5478
imp 5479 89
all 5480
imp 5481 89
* 1 5478
+ 5483 435
= 17 5484
imp 5485 89
all 5486
imp 5487 89
imp 5488 89
imp 5482 5489
imp 5490 89
imp 5491 89
imp 5475 5492
imp 5493 89
imp 5494 89
imp 247 5495
imp 5496 89
imp 5497 89
all 5498
imp 5499 89
imp 5500 89
all 5501
imp 5502 89
imp 5503 2046
imp 5504 89
imp 5505 89
imp 5467 5506
imp 5507 89
imp 5508 89
all 5509
imp 5510 89
imp 5511 89
all 5512
imp 5513 89
imp 5514 89
all 5515
imp 5516 89
imp 5517 89
all 5518
imp 5519 89
imp 5466 5520
imp 5521 89
imp 5462 5522
imp 5523 89
imp 5524 2069
imp 5525 89
imp 5526 89
imp 1094 5527
imp 5528 89
imp 5529 89
all 5530
imp 5531 89
imp 5532 89
all 5533
imp 5534 89
= 5308 127
imp 5536 89
all 5537
imp 5538 89
imp 5539 191
= 128 894
imp 5541 89
all 5542
imp 5543 89
= 1467 1119
imp 5342 2108
imp 5546 89
imp 5547 89
imp 5545 5548
imp 5549 89
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
all 5554
imp 5555 89
imp 5556 89
all 5557
imp 5558 89
imp 5559 89
all 5560
imp 5561 89
imp 5544 5562
imp 5563 89
imp 5540 5564
imp 5565 89
imp 5566 2130
imp 2104 5567
imp 5535 5568
all 5569
all 5570
all 5571
spec 2137 435 3086
spec 5572 127 5573
spec 5456 17 5574
spec 5381 5 5575
spec 5307 1 5576
mp 5233 5577 3086
mp 965 5578 3086
mp 2223 5579 3086
refl 17
law 5581
subst 5166 17 59 5580 5582
imp 5222 3703
imp 5584 89
imp 5585 89
imp 1820 5586
imp 5587 89
imp 5588 89
all 5589
imp 5590 89
imp 5591 89
all 5592
imp 5593 89
imp 5292 3971
imp 5595 89
imp 5596 89
imp 1538 5597
imp 5598 89
imp 5599 89
all 5600
imp 5601 89
imp 5602 89
all 5603
imp 5604 89
imp 2067 3715
imp 930 5606
imp 5605 5607
imp 5366 4079
imp 5609 89
imp 5610 89
imp 2199 5611
imp 5612 89
imp 5613 89
all 5614
imp 5615 89
imp 5616 89
all 5617
imp 5618 89
imp 5222 3702
imp 1820 5620
imp 5619 5621
all 5622
spec 5456 112 5574
spec 5623 5 5624
spec 5608 1 5625
mp 5594 5626 3086
mp 965 5627 3086
mp 2223 5628 3086
subst 5165 59 17 5583 5629
mp 5164 3086 5630
intro 5631
gen 5632
mp 5127 5163 5633
intro 5634
dne 5635
mp 37 3086 5636
intro 5637
gen 5638
mp 3599 3600 5639
intro 5640
dne 5641
intro 5642
intro 5643
gen 5644
gen 5645
gen 5646
gen 5647
mp 2254 5125 5648
intro 5649
imp 1101 2350
imp 1184 2358
imp 5652 89
imp 5653 89
imp 1147 5654
imp 5655 89
imp 5656 89
imp 1110 5657
imp 5658 89
imp 5659 89
all 5660
imp 5661 89
imp 5662 89
all 5663
imp 5664 89
imp 5665 89
all 5666
imp 5667 89
imp 5668 89
all 5669
imp 5670 89
imp 1108 5671
imp 5672 89
imp 5651 5673
imp 5674 89
imp 5171 1461
imp 5201 2484
imp 5677 89
imp 5678 89
imp 5177 5679
imp 5680 89
imp 5681 89
all 5682
imp 5683 89
imp 5684 89
all 5685
imp 5686 89
imp 5687 89
all 5688
imp 5689 89
imp 5690 89
all 5691
imp 5692 89
imp 5176 5693
imp 5694 89
imp 5676 5695
imp 5696 89
imp 5222 104
imp 5697 5698
imp 5238 1461
imp 5268 3305
imp 5701 89
imp 5702 89
imp 5244 5703
imp 5704 89
imp 5705 89
all 5706
imp 5707 89
imp 5708 89
all 5709
imp 5710 89
imp 5711 89
all 5712
imp 5713 89
imp 5714 89
all 5715
imp 5716 89
imp 5243 5717
imp 5718 89
imp 5700 5719
imp 5720 89
imp 5292 104
imp 5721 5722
all 5723
= 5308 112
imp 5725 89
all 5726
imp 5727 89
imp 5728 1461
= 113 894
imp 5730 89
all 5731
imp 5732 89
= 1771 1119
imp 5342 1823
imp 5735 89
imp 5736 89
imp 5734 5737
imp 5738 89
imp 5739 89
all 5740
imp 5741 89
imp 5742 89
all 5743
imp 5744 89
imp 5745 89
all 5746
imp 5747 89
imp 5748 89
all 5749
imp 5750 89
imp 5733 5751
imp 5752 89
imp 5729 5753
imp 5754 89
imp 5728 191
imp 5342 1848
imp 5757 89
imp 5758 89
imp 5734 5759
imp 5760 89
imp 5761 89
all 5762
imp 5763 89
imp 5764 89
all 5765
imp 5766 89
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
all 5771
imp 5772 89
imp 5733 5773
imp 5774 89
imp 5756 5775
imp 5776 89
imp 5777 104
imp 5755 5778
all 5779
all 5780
spec 1874 583 3086
spec 5781 435 5782
spec 5724 1 5783
spec 5699 17 5784
mp 2067 5785 3086
mp 5675 5786 3086
subst 4391 1 17 5787 4503
subst 4390 17 1 5788 4506
subst 4302 112 5 4388 5789
subst 4300 59 419 5790 3086
intro 5791
mp 2070 3086 4513
intro 5793
dne 5794
mp 2068 5792 5795
intro 5796
mp 2067 3086 3086
intro 5798
intro 5799
mp 2070 3086 5800
intro 5801
dne 5802
mp 2067 5797 5803
intro 5804
mp 2071 3086 3086
intro 5806
intro 5807
mp 2073 3086 5808
intro 5809
dne 5810
mp 2071 5805 5811
intro 5812
mp 2073 3086 4537
intro 5814
dne 5815
mp 1094 5813 5816
intro 5817
mp 2074 5818 3086
mp 4299 3086 5819
intro 5820
gen 5821
mp 2076 3086 5822
intro 5823
dne 5824
mp 4298 3086 5825
intro 5826
gen 5827
mp 2079 3086 5828
intro 5829
dne 5830
intro 5831
intro 5832
intro 5833
gen 5834
gen 5835
gen 5836
gen 5837
gen 5838
mp 2138 5650 5839
intro 5840
s 369
+ 5842 1
= 5843 17
imp 5844 89
all 5845
imp 5846 89
imp 5847 191
= 25 369
imp 5849 89
all 5850
imp 5851 89
= 1033 844
= 902 1923
imp 5854 89
all 5855
imp 5856 89
+ 1928 435
= 17 5858
imp 5859 89
all 5860
imp 5861 89
imp 5862 89
imp 5857 5863
imp 5864 89
imp 5865 89
imp 1920 5866
imp 5867 89
imp 5868 89
imp 247 5869
imp 5870 89
imp 5871 89
all 5872
imp 5873 89
imp 5874 89
all 5875
imp 5876 89
imp 5877 1735
imp 5878 89
imp 5879 89
imp 5853 5880
imp 5881 89
imp 5882 89
all 5883
imp 5884 89
imp 5885 89
all 5886
imp 5887 89
imp 5888 89
all 5889
imp 5890 89
imp 5891 89
all 5892
imp 5893 89
imp 5852 5894
imp 5895 89
imp 5848 5896
imp 5897 89
imp 5898 89
all 5899
imp 5900 89
all 5901
imp 2041 5902
all 5903
imp 311 191
= 25 0
imp 5906 89
all 5907
imp 5908 89
= 1033 0
= 902 234
imp 5911 89
all 5912
imp 5913 89
+ 239 435
= 17 5915
imp 5916 89
all 5917
imp 5918 89
imp 5919 89
imp 5914 5920
imp 5921 89
imp 5922 89
imp 289 5923
imp 5924 89
imp 5925 89
imp 247 5926
imp 5927 89
imp 5928 89
all 5929
imp 5930 89
imp 5931 89
all 5932
imp 5933 89
imp 5934 1735
imp 5935 89
imp 5936 89
imp 5910 5937
imp 5938 89
imp 5939 89
all 5940
imp 5941 89
imp 5942 89
all 5943
imp 5944 89
imp 5945 89
all 5946
imp 5947 89
imp 5948 89
all 5949
imp 5950 89
imp 5909 5951
imp 5952 89
imp 5905 5953
imp 5954 89
imp 5955 89
all 5956
imp 5957 89
all 5958
ind 2041
imp 315 890
imp 216 89
all 5962
imp 5963 89
= 892 0
imp 5934 1008
imp 5966 89
imp 5967 89
imp 5965 5968
imp 5969 89
imp 5970 89
all 5971
imp 5972 89
imp 5973 89
all 5974
imp 5975 89
imp 5976 89
all 5977
imp 5978 89
imp 5979 89
all 5980
imp 5981 89
imp 5964 5982
imp 5983 89
imp 5961 5984
imp 5985 89
spec 5956 0 3086
imp 315 5986
spec 1031 0 3086
spec 5988 1 5989
= 0 1
imp 5991 89
imp 5992 315
imp 97 5993
spec 210 0 3086
spec 5994 1 5995
spec 97 1 3086
mp 97 5996 5997
subst 191 0 1 3086 5111
mp 191 3086 5999
intro 6000
mp 5992 5998 6001
mp 315 5990 6002
mp 5986 5987 6003
intro 6004
mp 5958 3086 6005
intro 6006
imp 315 1231
imp 5934 1880
imp 6009 89
imp 6010 89
imp 5965 6011
imp 6012 89
imp 6013 89
all 6014
imp 6015 89
imp 6016 89
all 6017
imp 6018 89
imp 6019 89
all 6020
imp 6021 89
imp 6022 89
all 6023
imp 6024 89
imp 5964 6025
imp 6026 89
imp 6008 6027
imp 6028 89
spec 5956 51 3086
subst 4391 1 0 3086 4503
spec 1312 0 3086
subst 6029 0 1 6031 6032
mp 6029 6030 6033
intro 6034
mp 5958 3086 6035
intro 6036
mp 192 6007 6037
intro 6038
dne 6039
gen 6040
mp 5959 5960 6041
spec 198 1 3086
mp 192 6043 3086
= 1973 112
imp 6045 89
all 6046
imp 6047 89
imp 6048 191
= 113 632
imp 6050 89
all 6051
imp 6052 89
= 1771 938
imp 2007 1848
imp 6055 89
imp 6056 89
imp 6054 6057
imp 6058 89
imp 6059 89
all 6060
imp 6061 89
imp 6062 89
all 6063
imp 6064 89
imp 6065 89
all 6066
imp 6067 89
imp 6068 89
all 6069
imp 6070 89
imp 6053 6071
imp 6072 89
imp 6049 6073
imp 6074 89
imp 6075 89
all 6076
imp 6077 89
= 633 17
imp 6079 89
all 6080
imp 6081 89
imp 6082 191
= 25 127
imp 6084 89
all 6085
imp 6086 89
= 1033 590
imp 1796 1735
imp 6089 89
imp 6090 89
imp 6088 6091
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
imp 6102 89
all 6103
imp 6104 89
imp 6087 6105
imp 6106 89
imp 6083 6107
imp 6108 89
imp 6109 89
all 6110
= 902 17
imp 6112 89
all 6113
imp 6114 89
imp 6115 191
= 1033 761
imp 1503 1735
imp 6118 89
imp 6119 89
imp 6117 6120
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
imp 3537 6134
imp 6135 89
imp 6116 6136
imp 6137 89
imp 6138 89
all 6139
imp 6140 89
spec 6141 1 3086
= 1644 127
imp 6143 89
all 6144
imp 6145 89
imp 6146 191
= 128 634
imp 6148 89
all 6149
imp 6150 89
= 1467 903
imp 1685 2108
imp 6153 89
imp 6154 89
imp 6152 6155
imp 6156 89
imp 6157 89
all 6158
imp 6159 89
imp 6160 89
all 6161
imp 6162 89
imp 6163 89
all 6164
imp 6165 89
imp 6166 89
all 6167
imp 6168 89
imp 6151 6169
imp 6170 89
imp 6147 6171
imp 6172 89
imp 6173 89
all 6174
imp 6175 89
= 902 369
imp 6177 89
all 6178
imp 6179 89
imp 6180 191
= 1912 761
imp 1503 1951
imp 6183 89
imp 6184 89
imp 6182 6185
imp 6186 89
imp 6187 89
all 6188
imp 6189 89
imp 6190 89
all 6191
imp 6192 89
imp 6193 89
all 6194
imp 6195 89
imp 6196 89
all 6197
imp 6198 89
imp 2653 6199
imp 6200 89
imp 6181 6201
imp 6202 89
imp 6203 89
all 6204
= 2139 17
imp 6206 89
all 6207
imp 6208 89
imp 6209 191
= 25 583
imp 6211 89
all 6212
imp 6213 89
= 1033 794
imp 2175 1735
imp 6216 89
imp 6217 89
imp 6215 6218
imp 6219 89
imp 6220 89
all 6221
imp 6222 89
imp 6223 89
all 6224
imp 6225 89
imp 6226 89
all 6227
imp 6228 89
imp 6229 89
all 6230
imp 6231 89
imp 6214 6232
imp 6233 89
imp 6210 6234
imp 6235 89
imp 6236 89
all 6237
imp 6238 89
spec 6239 6 3086
s 844
+ 6241 1
= 6242 435
imp 6243 89
all 6244
imp 6245 89
imp 6246 191
= 2145 844
imp 6248 89
all 6249
imp 6250 89
= 2150 1043
= 169 3275
imp 6253 89
all 6254
imp 6255 89
imp 6256 286
all 6257
all 6258
s 1157
* 6260 5
s 6261
= 902 6262
imp 6263 89
all 6264
imp 6265 89
* 1 6262
+ 6267 435
= 17 6268
imp 6269 89
all 6270
imp 6271 89
imp 6272 89
imp 6266 6273
imp 6274 89
imp 6275 89
imp 6259 6276
imp 6277 89
imp 6278 89
imp 247 6279
imp 6280 89
imp 6281 89
all 6282
imp 6283 89
imp 6284 89
all 6285
imp 6286 89
imp 6287 2202
imp 6288 89
imp 6289 89
imp 6252 6290
imp 6291 89
imp 6292 89
all 6293
imp 6294 89
imp 6295 89
all 6296
imp 6297 89
imp 6298 89
all 6299
imp 6300 89
imp 6301 89
all 6302
imp 6303 89
imp 6251 6304
imp 6305 89
imp 6247 6306
imp 6307 89
imp 6308 89
all 6309
imp 6310 89
imp 6146 216
imp 1538 1692
imp 6313 89
imp 6314 89
imp 1685 6315
imp 6316 89
imp 6317 89
imp 6152 6318
imp 6319 89
imp 6320 89
all 6321
imp 6322 89
imp 6323 89
all 6324
imp 6325 89
imp 6326 89
all 6327
imp 6328 89
imp 6329 89
all 6330
imp 6331 89
imp 6151 6332
imp 6333 89
imp 6312 6334
imp 6335 89
spec 6309 8 3086
= 6242 5
imp 6338 89
all 6339
imp 6340 89
= 18 0
imp 6341 6342
= 8 844
imp 6344 89
all 6345
imp 6346 89
= 892 1043
* 59 2523
= 6349 17
imp 6350 89
imp 999 6351
imp 6352 89
imp 6353 89
imp 965 6354
imp 6355 89
imp 6356 89
imp 6287 6357
imp 6358 89
imp 6359 89
imp 6348 6360
imp 6361 89
imp 6362 89
all 6363
imp 6364 89
imp 6365 89
all 6366
imp 6367 89
imp 6368 89
all 6369
imp 6370 89
imp 6371 89
all 6372
imp 6373 89
imp 6347 6374
imp 6375 89
imp 6343 6376
imp 6377 89
= 1 127
refl 112
law 6380
subst 6379 112 168 3086 6381
= 902 112
imp 6383 89
all 6384
imp 6385 89
imp 6386 1461
= 113 435
imp 6388 89
all 6389
imp 6390 89
= 1771 761
imp 1503 1823
imp 6393 89
imp 6394 89
imp 6392 6395
imp 6396 89
imp 6397 89
all 6398
imp 6399 89
imp 6400 89
all 6401
imp 6402 89
imp 6403 89
all 6404
imp 6405 89
imp 6406 89
all 6407
imp 6408 89
imp 6391 6409
imp 6410 89
imp 6387 6411
imp 6412 89
= 2139 127
imp 6414 89
all 6415
imp 6416 89
imp 6417 2350
= 128 583
imp 6419 89
all 6420
imp 6421 89
= 1467 794
imp 2175 2361
imp 6424 89
imp 6425 89
imp 6423 6426
imp 6427 89
imp 6428 89
all 6429
imp 6430 89
imp 6431 89
all 6432
imp 6433 89
imp 6434 89
all 6435
imp 6436 89
imp 6437 89
all 6438
imp 6439 89
imp 6422 6440
imp 6441 89
imp 6418 6442
imp 6443 89
= 2139 632
imp 6445 89
all 6446
imp 6447 89
imp 6448 191
= 1578 794
imp 2175 1621
imp 6451 89
imp 6452 89
imp 6450 6453
imp 6454 89
imp 6455 89
all 6456
imp 6457 89
imp 6458 89
all 6459
imp 6460 89
imp 6461 89
all 6462
imp 6463 89
imp 6464 89
all 6465
imp 6466 89
imp 3604 6467
imp 6468 89
imp 6449 6469
imp 6470 89
= 6242 632
imp 6472 89
all 6473
imp 6474 89
imp 6475 5906
= 633 844
imp 6477 89
all 6478
imp 6479 89
= 1578 1043
+ 583 127
* 59 6482
= 6483 17
imp 6484 89
imp 999 6485
imp 6486 89
imp 6487 89
imp 1614 6488
imp 6489 89
imp 6490 89
imp 6287 6491
imp 6492 89
imp 6493 89
imp 6481 6494
imp 6495 89
imp 6496 89
all 6497
imp 6498 89
imp 6499 89
all 6500
imp 6501 89
imp 6502 89
all 6503
imp 6504 89
imp 6505 89
all 6506
imp 6507 89
imp 6480 6508
imp 6509 89
imp 6476 6510
imp 6511 89
imp 6471 6512
imp 6444 6513
= 1097 435
imp 6515 89
all 6516
imp 6517 89
imp 6518 1461
= 2145 590
imp 6520 89
all 6521
imp 6522 89
= 2150 894
imp 1147 2550
imp 6525 89
imp 6526 89
imp 6524 6527
imp 6528 89
imp 6529 89
all 6530
imp 6531 89
imp 6532 89
all 6533
imp 6534 89
imp 6535 89
all 6536
imp 6537 89
imp 6538 89
all 6539
imp 6540 89
imp 6523 6541
imp 6542 89
imp 6519 6543
imp 6544 89
= 1097 634
imp 6546 89
all 6547
imp 6548 89
imp 6549 191
+ 903 112
= 6551 894
= 633 1660
imp 6553 89
all 6554
imp 6555 89
+ 1665 127
= 17 6557
imp 6558 89
all 6559
imp 6560 89
imp 6561 89
imp 6556 6562
imp 6563 89
imp 6564 89
imp 1657 6565
imp 6566 89
imp 6567 89
imp 247 6568
imp 6569 89
imp 6570 89
all 6571
imp 6572 89
imp 6573 89
all 6574
imp 6575 89
imp 6576 1618
imp 6577 89
imp 6578 89
imp 1147 6579
imp 6580 89
imp 6581 89
imp 6552 6582
imp 6583 89
imp 6584 89
all 6585
imp 6586 89
imp 6587 89
all 6588
imp 6589 89
imp 6590 89
all 6591
imp 6592 89
imp 6593 89
all 6594
imp 6595 89
imp 3674 6596
imp 6597 89
imp 6550 6598
imp 6599 89
s 938
+ 6601 1
= 6602 634
imp 6603 89
all 6604
imp 6605 89
imp 6606 216
= 902 938
imp 6608 89
all 6609
imp 6610 89
= 6551 1511
= 169 3912
imp 6613 89
all 6614
imp 6615 89
imp 6616 286
all 6617
all 6618
s 1120
* 6620 5
s 6621
= 902 6622
imp 6623 89
all 6624
imp 6625 89
* 1 6622
+ 6627 435
= 17 6628
imp 6629 89
all 6630
imp 6631 89
imp 6632 89
imp 6626 6633
imp 6634 89
imp 6635 89
imp 6619 6636
imp 6637 89
imp 6638 89
imp 247 6639
imp 6640 89
imp 6641 89
all 6642
imp 6643 89
imp 6644 89
all 6645
imp 6646 89
imp 6576 1692
imp 6648 89
imp 6649 89
imp 6647 6650
imp 6651 89
imp 6652 89
imp 6612 6653
imp 6654 89
imp 6655 89
all 6656
imp 6657 89
imp 6658 89
all 6659
imp 6660 89
imp 6661 89
all 6662
imp 6663 89
imp 6664 89
all 6665
imp 6666 89
imp 6611 6667
imp 6668 89
imp 6607 6669
imp 6670 89
imp 6600 6671
imp 6545 6672
all 6673
= 5167 112
imp 6675 89
all 6676
imp 6677 89
imp 6678 1461
= 113 761
imp 6680 89
all 6681
imp 6682 89
= 1771 1035
imp 5201 1823
imp 6685 89
imp 6686 89
imp 6684 6687
imp 6688 89
imp 6689 89
all 6690
imp 6691 89
imp 6692 89
all 6693
imp 6694 89
imp 6695 89
all 6696
imp 6697 89
imp 6698 89
all 6699
imp 6700 89
imp 6683 6701
imp 6702 89
imp 6679 6703
imp 6704 89
= 5167 369
imp 6706 89
all 6707
imp 6708 89
imp 6709 191
= 736 761
imp 6711 89
all 6712
imp 6713 89
= 1912 1035
imp 5201 1951
imp 6716 89
imp 6717 89
imp 6715 6718
imp 6719 89
imp 6720 89
all 6721
imp 6722 89
imp 6723 89
all 6724
imp 6725 89
imp 6726 89
all 6727
imp 6728 89
imp 6729 89
all 6730
imp 6731 89
imp 6714 6732
imp 6733 89
imp 6710 6734
imp 6735 89
s 903
+ 6737 1
= 6738 369
imp 6739 89
all 6740
imp 6741 89
imp 6742 216
= 736 903
imp 6744 89
all 6745
imp 6746 89
= 1912 1476
= 169 4020
imp 6749 89
all 6750
imp 6751 89
imp 6752 286
all 6753
all 6754
s 3275
* 6756 5
s 6757
= 902 6758
imp 6759 89
all 6760
imp 6761 89
* 1 6758
+ 6763 435
= 17 6764
imp 6765 89
all 6766
imp 6767 89
imp 6768 89
imp 6762 6769
imp 6770 89
imp 6771 89
imp 6755 6772
imp 6773 89
imp 6774 89
imp 247 6775
imp 6776 89
imp 6777 89
all 6778
imp 6779 89
imp 6780 89
all 6781
imp 6782 89
imp 6783 2010
imp 6784 89
imp 6785 89
imp 6748 6786
imp 6787 89
imp 6788 89
all 6789
imp 6790 89
imp 6791 89
all 6792
imp 6793 89
imp 6794 89
all 6795
imp 6796 89
imp 6797 89
all 6798
imp 6799 89
imp 6747 6800
imp 6801 89
imp 6743 6802
imp 6803 89
imp 6736 6804
imp 6705 6805
all 6806
all 6807
spec 2036 127 3086
spec 6808 17 6809
spec 6674 5 6810
spec 6514 1 6811
mp 6413 6812 3086
mp 6203 6813 3086
subst 6378 168 112 6382 6814
mp 6336 6337 6815
intro 6816
mp 6311 3086 6817
intro 6818
gen 6819
mp 6205 6240 6820
intro 6821
dne 6822
mp 6176 3086 6823
intro 6824
gen 6825
mp 6111 6142 6826
intro 6827
dne 6828
mp 6078 3086 6829
intro 6830
gen 6831
mp 196 6044 6832
intro 6833
dne 6834
mp 5901 3086 6835
intro 6836
+ 270 1
= 6838 5
imp 6839 89
all 6840
imp 6841 89
imp 6842 1231
= 8 168
imp 6844 89
all 6845
imp 6846 89
= 892 634
= 169 1511
imp 6849 89
all 6850
imp 6851 89
imp 6852 286
all 6853
all 6854
* 6737 5
s 6856
= 902 6857
imp 6858 89
all 6859
imp 6860 89
* 1 6857
+ 6862 435
= 17 6863
imp 6864 89
all 6865
imp 6866 89
imp 6867 89
imp 6861 6868
imp 6869 89
imp 6870 89
imp 6855 6871
imp 6872 89
imp 6873 89
imp 247 6874
imp 6875 89
imp 6876 89
all 6877
imp 6878 89
imp 6879 89
all 6880
imp 6881 89
imp 6882 1880
imp 6883 89
imp 6884 89
imp 6848 6885
imp 6886 89
imp 6887 89
all 6888
imp 6889 89
imp 6890 89
all 6891
imp 6892 89
imp 6893 89
all 6894
imp 6895 89
imp 6896 89
all 6897
imp 6898 89
imp 6847 6899
imp 6900 89
imp 6843 6901
imp 6902 89
spec 5899 51 3086
= 5843 5
imp 6905 89
all 6906
imp 6907 89
imp 6908 1231
= 8 369
imp 6910 89
all 6911
imp 6912 89
= 892 844
imp 5877 1880
imp 6915 89
imp 6916 89
imp 6914 6917
imp 6918 89
imp 6919 89
all 6920
imp 6921 89
imp 6922 89
all 6923
imp 6924 89
imp 6925 89
all 6926
imp 6927 89
imp 6928 89
all 6929
imp 6930 89
imp 6913 6931
imp 6932 89
imp 6909 6933
imp 6934 89
spec 1312 6 3086
subst 6935 0 1 6031 6936
mp 6903 6904 6937
intro 6938
mp 5901 3086 6939
intro 6940
mp 192 6837 6941
intro 6942
dne 6943
gen 6944
intro 6945
gen 6946
mp 5904 6042 6947
mp 2042 5841 6948
intro 6949
imp 1765 89
imp 5164 89
= 17 112
imp 6953 89
imp 4614 89
= 633 5
imp 6956 89
all 6957
imp 6958 89
imp 6955 6959
imp 706 6960
spec 210 17 3086
spec 6961 112 6962
= 902 5
imp 6964 89
all 6965
imp 6966 89
imp 6967 89
imp 6968 4917
spec 1316 112 3086
spec 6969 17 6970
mp 6951 6971 3086
mp 1770 6963 6972
subst 5166 17 112 3086 5582
mp 5164 3086 6974
intro 6975
mp 6954 6973 6976
imp 1648 6342
imp 1614 6354
imp 6979 89
imp 6980 89
imp 1685 6981
imp 6982 89
imp 6983 89
imp 1650 6984
imp 6985 89
imp 6986 89
all 6987
imp 6988 89
imp 6989 89
all 6990
imp 6991 89
imp 6992 89
all 6993
imp 6994 89
imp 6995 89
all 6996
imp 6997 89
imp 638 6998
imp 6999 89
imp 6978 7000
imp 7001 89
imp 1572 1461
imp 1614 1544
imp 7004 89
imp 7005 89
imp 1503 7006
imp 7007 89
imp 7008 89
imp 1579 7009
imp 7010 89
imp 7011 89
all 7012
imp 7013 89
imp 7014 89
all 7015
imp 7016 89
imp 7017 89
all 7018
imp 7019 89
imp 7020 89
all 7021
imp 7022 89
imp 1577 7023
imp 7024 89
imp 7003 7025
imp 7026 89
imp 1460 2350
imp 1503 2361
imp 7029 89
imp 7030 89
imp 1468 7031
imp 7032 89
imp 7033 89
all 7034
imp 7035 89
imp 7036 89
all 7037
imp 7038 89
imp 7039 89
all 7040
imp 7041 89
imp 7042 89
all 7043
imp 7044 89
imp 1466 7045
imp 7046 89
imp 7028 7047
imp 7048 89
+ 632 5
= 7050 435
imp 2143 4392
imp 2175 4570
imp 7053 89
imp 7054 89
imp 2151 7055
imp 7056 89
imp 7057 89
all 7058
imp 7059 89
imp 7060 89
all 7061
imp 7062 89
imp 7063 89
all 7064
imp 7065 89
imp 7066 89
all 7067
imp 7068 89
imp 2149 7069
imp 7070 89
imp 7052 7071
imp 7072 89
= 2139 634
imp 7074 89
all 7075
imp 7076 89
imp 7077 191
= 902 583
imp 7079 89
all 7080
imp 7081 89
= 6551 794
imp 2175 6579
imp 7084 89
imp 7085 89
imp 7083 7086
imp 7087 89
imp 7088 89
all 7089
imp 7090 89
imp 7091 89
all 7092
imp 7093 89
imp 7094 89
all 7095
imp 7096 89
imp 7097 89
all 7098
imp 7099 89
imp 7082 7100
imp 7101 89
imp 7078 7102
imp 7103 89
= 6242 634
imp 7105 89
all 7106
imp 7107 89
= 113 0
imp 7108 7109
= 902 844
imp 7111 89
all 7112
imp 7113 89
= 6551 1043
+ 590 127
* 59 7116
= 7117 17
imp 7118 89
imp 999 7119
imp 7120 89
imp 7121 89
imp 6576 7122
imp 7123 89
imp 7124 89
imp 6287 7125
imp 7126 89
imp 7127 89
imp 7115 7128
imp 7129 89
imp 7130 89
all 7131
imp 7132 89
imp 7133 89
all 7134
imp 7135 89
imp 7136 89
all 7137
imp 7138 89
imp 7139 89
all 7140
imp 7141 89
imp 7114 7142
imp 7143 89
imp 7110 7144
imp 7145 89
imp 7104 7146
imp 7073 7147
imp 7051 7148
+ 634 17
= 7150 583
imp 1101 1461
imp 1147 2611
imp 7153 89
imp 7154 89
imp 1110 7155
imp 7156 89
imp 7157 89
all 7158
imp 7159 89
imp 7160 89
all 7161
imp 7162 89
imp 7163 89
all 7164
imp 7165 89
imp 7166 89
all 7167
imp 7168 89
imp 1108 7169
imp 7170 89
imp 7152 7171
imp 7172 89
= 1097 844
imp 7174 89
all 7175
imp 7176 89
imp 7177 191
= 2139 590
imp 7179 89
all 7180
imp 7181 89
+ 1043 112
= 7183 894
= 633 6262
imp 7185 89
all 7186
imp 7187 89
+ 6267 127
= 17 7189
imp 7190 89
all 7191
imp 7192 89
imp 7193 89
imp 7188 7194
imp 7195 89
imp 7196 89
imp 6259 7197
imp 7198 89
imp 7199 89
imp 247 7200
imp 7201 89
imp 7202 89
all 7203
imp 7204 89
imp 7205 89
all 7206
imp 7207 89
imp 7208 1618
imp 7209 89
imp 7210 89
imp 1147 7211
imp 7212 89
imp 7213 89
imp 7184 7214
imp 7215 89
imp 7216 89
all 7217
imp 7218 89
imp 7219 89
all 7220
imp 7221 89
imp 7222 89
all 7223
imp 7224 89
imp 7225 89
all 7226
imp 7227 89
imp 7182 7228
imp 7229 89
imp 7178 7230
imp 7231 89
= 6602 844
imp 7233 89
all 7234
imp 7235 89
imp 7236 216
= 2139 938
imp 7238 89
all 7239
imp 7240 89
= 7183 1511
imp 7208 1692
imp 7243 89
imp 7244 89
imp 6647 7245
imp 7246 89
imp 7247 89
imp 7242 7248
imp 7249 89
imp 7250 89
all 7251
imp 7252 89
imp 7253 89
all 7254
imp 7255 89
imp 7256 89
all 7257
imp 7258 89
imp 7259 89
all 7260
imp 7261 89
imp 7241 7262
imp 7263 89
imp 7237 7264
imp 7265 89
imp 7232 7266
imp 7173 7267
imp 7151 7268
all 7269
+ 844 17
= 7271 590
= 5167 938
imp 7273 89
all 7274
imp 7275 89
imp 7276 191
= 1097 761
imp 7278 89
all 7279
imp 7280 89
+ 1511 112
= 7282 1035
= 633 6622
imp 7284 89
all 7285
imp 7286 89
+ 6627 127
= 17 7288
imp 7289 89
all 7290
imp 7291 89
imp 7292 89
imp 7287 7293
imp 7294 89
imp 7295 89
imp 6619 7296
imp 7297 89
imp 7298 89
imp 247 7299
imp 7300 89
imp 7301 89
all 7302
imp 7303 89
imp 7304 89
all 7305
imp 7306 89
imp 7307 1618
imp 7308 89
imp 7309 89
imp 5201 7310
imp 7311 89
imp 7312 89
imp 7283 7313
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
imp 7281 7327
imp 7328 89
imp 7277 7329
imp 7330 89
= 6738 938
imp 7332 89
all 7333
imp 7334 89
imp 7335 216
= 1097 903
imp 7337 89
all 7338
imp 7339 89
= 7282 1476
imp 7307 1692
imp 7342 89
imp 7343 89
imp 6783 7344
imp 7345 89
imp 7346 89
imp 7341 7347
imp 7348 89
imp 7349 89
all 7350
imp 7351 89
imp 7352 89
all 7353
imp 7354 89
imp 7355 89
all 7356
imp 7357 89
imp 7358 89
all 7359
imp 7360 89
imp 7340 7361
imp 7362 89
imp 7336 7363
imp 7364 89
imp 7331 7365
imp 5697 7366
imp 7272 7367
all 7368
all 7369
= 1455 761
= 5234 127
imp 7372 89
all 7373
imp 7374 89
imp 7375 1461
= 128 794
imp 7377 89
all 7378
imp 7379 89
= 1467 1156
imp 5268 1547
imp 7382 89
imp 7383 89
imp 7381 7384
imp 7385 89
imp 7386 89
all 7387
imp 7388 89
imp 7389 89
all 7390
imp 7391 89
imp 7392 89
all 7393
imp 7394 89
imp 7395 89
all 7396
imp 7397 89
imp 7380 7398
imp 7399 89
imp 7376 7400
imp 7401 89
= 5234 632
imp 7403 89
all 7404
imp 7405 89
imp 7406 191
= 633 794
imp 7408 89
all 7409
imp 7410 89
= 1578 1156
imp 5268 1621
imp 7413 89
imp 7414 89
imp 7412 7415
imp 7416 89
imp 7417 89
all 7418
imp 7419 89
imp 7420 89
all 7421
imp 7422 89
imp 7423 89
all 7424
imp 7425 89
imp 7426 89
all 7427
imp 7428 89
imp 7411 7429
imp 7430 89
imp 7407 7431
imp 7432 89
+ 1921 1
= 7434 632
imp 7435 89
all 7436
imp 7437 89
imp 7438 216
= 633 1043
imp 7440 89
all 7441
imp 7442 89
= 1578 1157
= 169 4129
imp 7445 89
all 7446
imp 7447 89
imp 7448 286
all 7449
all 7450
s 3912
* 7452 5
s 7453
= 902 7454
imp 7455 89
all 7456
imp 7457 89
* 1 7454
+ 7459 435
= 17 7460
imp 7461 89
all 7462
imp 7463 89
imp 7464 89
imp 7458 7465
imp 7466 89
imp 7467 89
imp 7451 7468
imp 7469 89
imp 7470 89
imp 247 7471
imp 7472 89
imp 7473 89
all 7474
imp 7475 89
imp 7476 89
all 7477
imp 7478 89
imp 7479 1695
imp 7480 89
imp 7481 89
imp 7444 7482
imp 7483 89
imp 7484 89
all 7485
imp 7486 89
imp 7487 89
all 7488
imp 7489 89
imp 7490 89
all 7491
imp 7492 89
imp 7493 89
all 7494
imp 7495 89
imp 7443 7496
imp 7497 89
imp 7439 7498
imp 7499 89
imp 7433 7500
imp 7402 7501
imp 7371 7502
all 7503
all 7504
all 7505
spec 1723 127 3086
spec 7506 112 7507
spec 7370 1 7508
spec 7270 17 7509
spec 7149 5 7510
mp 1908 7511 3086
mp 7049 7512 3086
mp 7027 7513 3086
mp 7002 3086 7514
intro 7515
gen 7516
mp 1910 6977 7517
intro 7518
dne 7519
mp 2031 3086 7520
intro 7521
imp 1648 191
imp 1685 1621
imp 7524 89
imp 7525 89
imp 1650 7526
imp 7527 89
imp 7528 89
all 7529
imp 7530 89
imp 7531 89
all 7532
imp 7533 89
imp 7534 89
all 7535
imp 7536 89
imp 7537 89
all 7538
imp 7539 89
imp 638 7540
imp 7541 89
imp 7523 7542
imp 7543 89
= 1 18
= 13 51
= 736 112
imp 7547 89
all 7548
imp 7549 89
imp 7550 1231
= 113 112
imp 7552 89
all 7553
imp 7554 89
= 1771 583
imp 1820 1288
imp 7557 89
imp 7558 89
imp 1070 7559
imp 7560 89
imp 7561 89
imp 7556 7562
imp 7563 89
imp 7564 89
all 7565
imp 7566 89
imp 7567 89
all 7568
imp 7569 89
imp 7570 89
all 7571
imp 7572 89
imp 7573 89
all 7574
imp 7575 89
imp 7555 7576
imp 7577 89
imp 7551 7578
imp 7579 89
imp 7550 1461
imp 1070 1823
imp 7582 89
imp 7583 89
imp 7556 7584
imp 7585 89
imp 7586 89
all 7587
imp 7588 89
imp 7589 89
all 7590
imp 7591 89
imp 7592 89
all 7593
imp 7594 89
imp 7595 89
all 7596
imp 7597 89
imp 7555 7598
imp 7599 89
imp 7581 7600
imp 7601 89
= 633 127
imp 7603 89
all 7604
imp 7605 89
imp 7606 2350
= 128 127
imp 7608 89
all 7609
imp 7610 89
= 1467 590
imp 1796 2361
imp 7613 89
imp 7614 89
imp 7612 7615
imp 7616 89
imp 7617 89
all 7618
imp 7619 89
imp 7620 89
all 7621
imp 7622 89
imp 7623 89
all 7624
imp 7625 89
imp 7626 89
all 7627
imp 7628 89
imp 7611 7629
imp 7630 89
imp 7607 7631
imp 7632 89
imp 7606 191
imp 1796 2108
imp 7635 89
imp 7636 89
imp 7612 7637
imp 7638 89
imp 7639 89
all 7640
imp 7641 89
imp 7642 89
all 7643
imp 7644 89
imp 7645 89
all 7646
imp 7647 89
imp 7648 89
all 7649
imp 7650 89
imp 7611 7651
imp 7652 89
imp 7634 7653
imp 7654 89
imp 7655 2888
imp 7633 7656
= 902 435
imp 7658 89
all 7659
imp 7660 89
imp 7661 1461
= 2145 435
imp 7663 89
all 7664
imp 7665 89
= 2150 761
imp 1503 2550
imp 7668 89
imp 7669 89
imp 7667 7670
imp 7671 89
imp 7672 89
all 7673
imp 7674 89
imp 7675 89
all 7676
imp 7677 89
imp 7678 89
all 7679
imp 7680 89
imp 7681 89
all 7682
imp 7683 89
imp 7666 7684
imp 7685 89
imp 7662 7686
imp 7687 89
imp 7661 191
imp 1503 2202
imp 7690 89
imp 7691 89
imp 7667 7692
imp 7693 89
imp 7694 89
all 7695
imp 7696 89
imp 7697 89
all 7698
imp 7699 89
imp 7700 89
all 7701
imp 7702 89
imp 7703 89
all 7704
imp 7705 89
imp 7666 7706
imp 7707 89
imp 7689 7708
imp 7709 89
imp 7710 104
imp 7688 7711
all 7712
= 2139 112
imp 7714 89
all 7715
imp 7716 89
imp 7717 1461
= 113 583
imp 7719 89
all 7720
imp 7721 89
= 1771 794
imp 2175 1823
imp 7724 89
imp 7725 89
imp 7723 7726
imp 7727 89
imp 7728 89
all 7729
imp 7730 89
imp 7731 89
all 7732
imp 7733 89
imp 7734 89
all 7735
imp 7736 89
imp 7737 89
all 7738
imp 7739 89
imp 7722 7740
imp 7741 89
imp 7718 7742
imp 7743 89
imp 7717 191
imp 2175 1848
imp 7746 89
imp 7747 89
imp 7723 7748
imp 7749 89
imp 7750 89
all 7751
imp 7752 89
imp 7753 89
all 7754
imp 7755 89
imp 7756 89
all 7757
imp 7758 89
imp 7759 89
all 7760
imp 7761 89
imp 7722 7762
imp 7763 89
imp 7745 7764
imp 7765 89
imp 7766 104
imp 7744 7767
all 7768
all 7769
spec 1874 17 3086
spec 7770 17 7771
spec 7713 5 7772
spec 7657 51 7773
subst 2382 112 17 3086 3086
mp 7602 7774 7775
spec 1901 17 3086
mp 7580 7776 7777
subst 4303 5 51 7778 4387
= 302 51
imp 1642 191
imp 1572 7781
imp 6236 191
imp 6209 7783
all 7784
spec 1760 112 3086
spec 7785 168 7786
spec 7782 1 7787
= 7 632
imp 7789 89
all 7790
imp 7791 89
subst 6379 112 17 3086 6381
spec 92 168 3086
subst 7792 17 112 7793 7794
mp 1906 7788 7795
mp 1972 7796 3086
subst 4391 1 0 7797 4503
add0 51
law 7799
subst 7780 0 1 7798 7800
subst 7546 51 5 7779 7801
refl 8
law 7803
subst 7545 8 51 7802 7804
imp 7792 1231
= 1578 127
imp 1614 1288
imp 7808 89
imp 7809 89
imp 1258 7810
imp 7811 89
imp 7812 89
imp 7807 7813
imp 7814 89
imp 7815 89
all 7816
imp 7817 89
imp 7818 89
all 7819
imp 7820 89
imp 7821 89
all 7822
imp 7823 89
imp 7824 89
all 7825
imp 7826 89
imp 6959 7827
imp 7828 89
imp 7806 7829
imp 7830 89
= 369 193
refl 168
law 7833
subst 7832 17 112 7793 7834
spec 1901 168 3086
subst 7831 168 369 7835 7836
subst 7544 51 8 7805 7837
mp 2031 3086 7838
intro 7839
mp 6952 7522 7840
intro 7841
dne 7842
mp 2031 3086 7843
intro 7844
= 13 0
imp 2129 191
imp 1460 7847
spec 7785 17 7786
spec 7848 5 7849
mp 1765 7850 3086
mp 1844 7851 3086
subst 4303 5 0 7852 4387
= 2 0
= 113 369
imp 7855 89
all 7856
imp 7857 89
imp 706 6967
imp 1460 7859
= 2139 5
imp 7861 89
all 7862
imp 7863 89
imp 108 7864
imp 6209 7865
all 7866
spec 125 369 3086
spec 7867 17 7868
spec 7860 168 7869
mp 1765 7870 3086
spec 102 17 3086
mp 7858 7871 7872
mp 1906 7788 7873
mp 1972 7874 3086
subst 4391 1 0 7875 4503
add0 0
law 7877
subst 7854 0 1 7876 7878
subst 7846 0 5 7853 7879
subst 7545 8 0 7880 7804
= 1644 5
imp 7882 89
all 7883
imp 7884 89
imp 7885 890
= 8 634
imp 7887 89
all 7888
imp 7889 89
= 892 903
imp 1685 1008
imp 7892 89
imp 7893 89
imp 7891 7894
imp 7895 89
imp 7896 89
all 7897
imp 7898 89
imp 7899 89
all 7900
imp 7901 89
imp 7902 89
all 7903
imp 7904 89
imp 7905 89
all 7906
imp 7907 89
imp 7890 7908
imp 7909 89
imp 7886 7910
imp 7911 89
imp 7885 7912
spec 1031 369 3086
spec 7913 168 7914
= 1644 6
imp 7916 89
all 7917
imp 7918 89
imp 6967 7919
spec 175 369 3086
spec 7920 17 7921
mp 1765 7922 3086
mp 1977 7915 7923
subst 7544 0 8 7881 7924
mp 2031 3086 7925
intro 7926
mp 6951 7845 7927
intro 7928
dne 7929
intro 7930
intro 7931
gen 7932
gen 7933
gen 7934
gen 7935
mp 2037 6950 7936
intro 7937
spec 888 1 3086
= 169 17
imp 7940 89
all 7941
imp 7942 89
imp 7943 1231
= 25 17
imp 7945 89
all 7946
imp 7947 89
= 1033 435
imp 1094 1288
imp 7950 89
imp 7951 89
imp 930 7952
imp 7953 89
imp 7954 89
imp 7949 7955
imp 7956 89
imp 7957 89
all 7958
imp 7959 89
imp 7960 89
all 7961
imp 7962 89
imp 7963 89
all 7964
imp 7965 89
imp 7966 89
all 7967
imp 7968 89
imp 7948 7969
imp 7970 89
imp 7944 7971
imp 7972 89
* 52 51
= 7974 1
= 5099 5
+ 17 0
= 7977 17
= 1283 5
imp 7979 7580
imp 1341 7980
imp 1437 7981
imp 1437 7982
imp 7978 7983
+ 112 0
= 7985 112
= 902 974
imp 7987 89
all 7988
imp 7989 89
+ 979 435
= 17 7991
imp 7992 89
all 7993
imp 7994 89
imp 7995 89
imp 7990 7996
imp 7997 89
imp 7998 89
imp 972 7999
imp 8000 89
imp 8001 89
imp 247 8002
imp 8003 89
imp 8004 89
all 8005
imp 8006 89
imp 8007 89
all 8008
imp 8009 89
imp 7606 1231
imp 1538 1288
imp 8012 89
imp 8013 89
imp 1796 8014
imp 8015 89
imp 8016 89
imp 7612 8017
imp 8018 89
imp 8019 89
all 8020
imp 8021 89
imp 8022 89
all 8023
imp 8024 89
imp 8025 89
all 8026
imp 8027 89
imp 8028 89
all 8029
imp 8030 89
imp 7611 8031
imp 8032 89
imp 8011 8033
imp 8034 89
imp 1284 8035
imp 1341 8036
imp 2104 8037
imp 8010 8038
imp 7986 8039
all 8040
+ 127 0
= 8042 127
imp 7661 1231
imp 2199 1288
imp 8045 89
imp 8046 89
imp 1503 8047
imp 8048 89
imp 8049 89
imp 7667 8050
imp 8051 89
imp 8052 89
all 8053
imp 8054 89
imp 8055 89
all 8056
imp 8057 89
imp 8058 89
all 8059
imp 8060 89
imp 8061 89
all 8062
imp 8063 89
imp 7666 8064
imp 8065 89
imp 8044 8066
imp 8067 89
imp 1284 8068
imp 1341 8069
imp 965 8070
imp 1258 8071
imp 8043 8072
all 8073
all 8074
= 2139 583
imp 8076 89
all 8077
imp 8078 89
imp 8079 1231
= 1104 583
imp 8081 89
all 8082
imp 8083 89
= 1109 794
imp 1184 1288
imp 8086 89
imp 8087 89
imp 2175 8088
imp 8089 89
imp 8090 89
imp 8085 8091
imp 8092 89
imp 8093 89
all 8094
imp 8095 89
imp 8096 89
all 8097
imp 8098 89
imp 8099 89
all 8100
imp 8101 89
imp 8102 89
all 8103
imp 8104 89
imp 8084 8105
imp 8106 89
imp 8080 8107
imp 8108 89
imp 1284 8109
imp 999 8110
imp 1094 8111
imp 930 8112
imp 7949 8113
all 8114
all 8115
all 8116
= 1097 590
imp 8118 89
all 8119
imp 8120 89
imp 8121 1102
= 2451 590
imp 8123 89
all 8124
imp 8125 89
= 2456 894
imp 2481 1190
imp 8128 89
imp 8129 89
imp 1147 8130
imp 8131 89
imp 8132 89
imp 8127 8133
imp 8134 89
imp 8135 89
all 8136
imp 8137 89
imp 8138 89
all 8139
imp 8140 89
imp 8141 89
all 8142
imp 8143 89
imp 8144 89
all 8145
imp 8146 89
imp 8126 8147
imp 8148 89
imp 8122 8149
imp 8150 89
imp 1096 8151
imp 999 8152
imp 1820 8153
imp 1070 8154
imp 7556 8155
all 8156
all 8157
all 8158
all 8159
= 5167 583
imp 8161 89
all 8162
imp 8163 89
imp 8164 1102
= 1104 761
imp 8166 89
all 8167
imp 8168 89
= 1109 1035
imp 5201 1193
imp 8171 89
imp 8172 89
imp 8170 8173
imp 8174 89
imp 8175 89
all 8176
imp 8177 89
imp 8178 89
all 8179
imp 8180 89
imp 8181 89
all 8182
imp 8183 89
imp 8184 89
all 8185
imp 8186 89
imp 8169 8187
imp 8188 89
imp 8165 8189
imp 8190 89
imp 1096 8191
imp 999 8192
imp 1094 8193
imp 1796 8194
imp 6088 8195
all 8196
all 8197
all 8198
all 8199
all 8200
spec 1225 5 3086
spec 8201 5 8202
spec 8160 51 8203
spec 8117 0 8204
spec 8075 1 8205
spec 8041 1 8206
spec 7984 51 8207
add0 5
law 8209
mp 7976 8208 8210
mp 843 8211 3086
mp 843 8212 3086
mp 301 8213 3086
* 5 51
* 8215 51
= 8216 1
spec 53 1 3086
= 8216 52
refl 7974
law 8220
subst 8219 52 1 8218 8221
subst 8217 52 1 8218 8222
mp 7975 8214 8223
mp 7973 3086 8224
intro 8225
gen 8226
mp 887 7939 8227
intro 8228
dne 8229
gen 8230
mp 1902 7938 8231
intro 8232
= 736 905
imp 8234 89
all 8235
imp 8236 89
+ 910 112
= 17 8238
imp 8239 89
all 8240
imp 8241 89
imp 8242 89
imp 8237 8243
imp 8244 89
imp 8245 89
imp 901 8246
imp 8247 89
imp 8248 89
imp 247 8249
imp 8250 89
imp 8251 89
all 8252
imp 8253 89
imp 8254 89
all 8255
imp 8256 89
imp 8257 89
all 8258
spec 888 127 3086
= 127 112
= 435 127
= 69 193
imp 8263 89
all 8264
= 59 0
imp 8266 89
spec 198 59 3086
= 0 59
imp 315 5992
spec 189 0 3086
spec 8270 59 8271
= 302 148
imp 8273 89
all 8274
imp 8275 89
imp 315 8276
imp 564 8277
spec 322 5 3086
spec 8278 1 8279
imp 4377 315
spec 1726 583 3086
spec 8281 5 8282
mp 1820 8283 3086
mp 311 8280 8284
= 736 940
imp 8286 89
all 8287
imp 8288 89
+ 945 112
= 17 8290
imp 8291 89
all 8292
imp 8293 89
imp 8294 89
imp 8289 8295
imp 8296 89
imp 8297 89
imp 937 8298
imp 8299 89
imp 8300 89
imp 247 8301
imp 8302 89
imp 8303 89
all 8304
imp 8305 89
imp 8306 89
all 8307
imp 8308 89
imp 8309 315
spec 1726 112 3086
spec 8310 1 8311
mp 999 8312 3086
mp 315 8285 8313
mp 319 8272 8314
= 1 69
refl 59
law 8317
subst 8316 59 0 3086 8318
mp 8269 8315 8319
intro 8320
mp 8267 8268 8321
= 583 435
* 583 193
* 435 193
= 8324 8325
* 590 193
= 8327 8324
= 590 583
imp 8328 8329
* 761 193
= 8331 221
= 761 5
imp 8332 8333
all 8334
spec 229 583 3086
spec 8335 435 8336
spec 8330 1 8337
* 590 1
* 583 1
= 8339 8340
* 590 419
= 8342 1
* 69 583
* 435 69
* 419 590
= 8346 1
* 69 435
* 419 583
= 8349 1
* 17 435
* 5 8351
* 583 419
= 1 8353
= 8353 1
* 5 17
* 435 8356
* 17 112
* 583 8358
= 8359 1
* 435 17
* 5 8361
* 583 112
* 17 8363
= 8364 70
* 1 583
= 8340 8366
spec 66 435 3086
spec 8367 17 8368
refl 8362
law 8370
subst 8365 8361 8351 8369 8371
* 5 435
* 8373 17
* 17 583
* 8375 1
* 17 8340
= 8376 8377
* 148 1
* 112 59
= 8379 8380
all 8381
spec 86 5 3086
spec 8382 435 8383
spec 8378 17 8384
* 435 5
* 8386 17
* 583 17
* 8388 112
* 1 112
= 8389 8390
spec 8367 5 8368
refl 8387
law 8393
subst 8391 8386 8373 8392 8394
= 1 8389
* 8388 1
* 583 70
= 8397 8398
* 590 5
* 8400 1
* 590 59
= 8401 8402
all 8403
spec 86 435 3086
spec 8404 5 8405
spec 8399 17 8406
subst 8396 8387 8357 8407 8394
subst 8360 8387 8374 8395 8408
subst 8360 8374 8362 8385 8409
subst 8360 8362 8352 8372 8410
= 8353 8340
= 324 8390
spec 66 17 3086
spec 8413 5 8414
refl 8345
law 8416
subst 8412 69 8356 8415 8417
subst 8355 8357 8352 8411 8418
subst 8354 8345 8352 8419 8417
* 8356 435
* 8358 1
* 17 324
= 8422 8423
spec 8382 17 8383
spec 8424 435 8425
= 8349 8366
refl 8348
law 8428
subst 8427 69 8356 8415 8429
subst 8350 8421 8352 8426 8430
subst 8350 8352 8345 8420 8431
= 1 8349
= 2139 1478
imp 8434 89
all 8435
imp 8436 89
+ 1483 583
= 17 8438
imp 8439 89
all 8440
imp 8441 89
imp 8442 89
imp 8437 8443
imp 8444 89
imp 8445 89
imp 1475 8446
imp 8447 89
imp 8448 89
imp 247 8449
imp 8450 89
imp 8451 89
all 8452
imp 8453 89
imp 8454 89
all 8455
imp 8456 89
= 7116 761
= 435 0
imp 5238 8459
* 59 794
= 8461 17
imp 8462 89
imp 999 8463
imp 8464 89
imp 8465 89
imp 3302 8466
imp 8467 89
imp 8468 89
imp 5268 8469
imp 8470 89
imp 8471 89
imp 5244 8472
imp 8473 89
imp 8474 89
all 8475
imp 8476 89
imp 8477 89
all 8478
imp 8479 89
imp 8480 89
all 8481
imp 8482 89
imp 8483 89
all 8484
imp 8485 89
imp 5243 8486
imp 8487 89
imp 8460 8488
imp 8489 89
= 583 0
imp 5312 8491
* 59 894
= 8493 17
imp 8494 89
imp 999 8495
imp 8496 89
imp 8497 89
imp 3939 8498
imp 8499 89
imp 8500 89
imp 5342 8501
imp 8502 89
imp 8503 89
imp 5318 8504
imp 8505 89
imp 8506 89
all 8507
imp 8508 89
imp 8509 89
all 8510
imp 8511 89
imp 8512 89
all 8513
imp 8514 89
imp 8515 89
all 8516
imp 8517 89
imp 5317 8518
imp 8519 89
imp 8492 8520
imp 8521 89
+ 761 435
= 8523 794
= 1097 1159
imp 8525 89
all 8526
imp 8527 89
+ 1164 590
= 17 8529
imp 8530 89
all 8531
imp 8532 89
imp 8533 89
imp 8528 8534
imp 8535 89
imp 8536 89
imp 1155 8537
imp 8538 89
imp 8539 89
imp 247 8540
imp 8541 89
imp 8542 89
all 8543
imp 8544 89
imp 8545 89
all 8546
imp 8547 89
* 324 583
= 8549 127
imp 8257 8550
imp 8457 8551
imp 8548 8552
imp 8524 8553
imp 8522 8554
= 590 0
imp 5386 8556
* 59 1035
= 8558 17
imp 8559 89
imp 999 8560
imp 8561 89
imp 8562 89
imp 4047 8563
imp 8564 89
imp 8565 89
imp 5416 8566
imp 8567 89
imp 8568 89
imp 5392 8569
imp 8570 89
imp 8571 89
all 8572
imp 8573 89
imp 8574 89
all 8575
imp 8576 89
imp 8577 89
all 8578
imp 8579 89
imp 8580 89
all 8581
imp 8582 89
imp 5391 8583
imp 8584 89
imp 8557 8585
imp 8586 89
+ 794 583
= 8588 894
= 5167 1122
imp 8590 89
all 8591
imp 8592 89
+ 1127 761
= 17 8594
imp 8595 89
all 8596
imp 8597 89
imp 8598 89
imp 8593 8599
imp 8600 89
imp 8601 89
imp 1118 8602
imp 8603 89
imp 8604 89
imp 247 8605
imp 8606 89
imp 8607 89
all 8608
imp 8609 89
imp 8610 89
all 8611
imp 8612 89
= 4394 435
imp 4351 8614
imp 1184 8615
imp 8613 8616
imp 8589 8617
imp 8587 8618
all 8619
= 5457 1035
imp 8621 89
all 8622
imp 8623 89
= 761 0
imp 8624 8625
= 4114 1156
imp 8627 89
all 8628
imp 8629 89
= 4119 1111
* 59 1156
= 8632 17
imp 8633 89
imp 999 8634
imp 8635 89
imp 8636 89
imp 4156 8637
imp 8638 89
imp 8639 89
imp 5503 8640
imp 8641 89
imp 8642 89
imp 8631 8643
imp 8644 89
imp 8645 89
all 8646
imp 8647 89
imp 8648 89
all 8649
imp 8650 89
imp 8651 89
all 8652
imp 8653 89
imp 8654 89
all 8655
imp 8656 89
imp 8630 8657
imp 8658 89
imp 8626 8659
imp 8660 89
+ 894 590
= 8662 1035
imp 4377 1186
imp 2481 8664
imp 5201 8665
imp 8663 8666
imp 8661 8667
all 8668
all 8669
+ 1120 1
= 8671 1156
imp 8672 89
all 8673
imp 8674 89
= 794 0
imp 8675 8676
+ 1156 1
= 8678 1119
imp 8679 89
all 8680
imp 8681 89
+ 1111 112
= 8683 2904
v n21
= 169 8685
imp 8686 89
all 8687
imp 8688 89
imp 8689 286
all 8690
all 8691
s 4121
* 8693 5
s 8694
= 902 8695
imp 8696 89
all 8697
imp 8698 89
* 1 8695
+ 8700 435
= 17 8701
imp 8702 89
all 8703
imp 8704 89
imp 8705 89
imp 8699 8706
imp 8707 89
imp 8708 89
imp 8692 8709
imp 8710 89
imp 8711 89
imp 247 8712
imp 8713 89
imp 8714 89
all 8715
imp 8716 89
imp 8717 89
all 8718
imp 8719 89
= 633 5478
imp 8721 89
all 8722
imp 8723 89
+ 5483 127
= 17 8725
imp 8726 89
all 8727
imp 8728 89
imp 8729 89
imp 8724 8730
imp 8731 89
imp 8732 89
imp 5475 8733
imp 8734 89
imp 8735 89
imp 247 8736
imp 8737 89
imp 8738 89
all 8739
imp 8740 89
imp 8741 89
all 8742
imp 8743 89
* 59 1119
= 8745 17
imp 8746 89
imp 999 8747
imp 8748 89
imp 8749 89
imp 8744 8750
imp 8751 89
imp 8752 89
imp 8720 8753
imp 8754 89
imp 8755 89
imp 8684 8756
imp 8757 89
imp 8758 89
all 8759
imp 8760 89
imp 8761 89
all 8762
imp 8763 89
imp 8764 89
all 8765
imp 8766 89
imp 8767 89
all 8768
imp 8769 89
imp 8682 8770
imp 8771 89
imp 8677 8772
imp 8773 89
imp 999 8462
imp 3302 8775
imp 5268 8776
imp 5244 8777
imp 8774 8778
all 8779
all 8780
all 8781
+ 3275 1
= 8783 1119
imp 8784 89
all 8785
imp 8786 89
imp 8787 1102
+ 1119 1
= 8789 1148
imp 8790 89
all 8791
imp 8792 89
+ 2904 112
= 8794 3002
v n22
= 169 8796
imp 8797 89
all 8798
imp 8799 89
imp 8800 286
all 8801
all 8802
s 5468
* 8804 5
s 8805
= 902 8806
imp 8807 89
all 8808
imp 8809 89
* 1 8806
+ 8811 435
= 17 8812
imp 8813 89
all 8814
imp 8815 89
imp 8816 89
imp 8810 8817
imp 8818 89
imp 8819 89
imp 8803 8820
imp 8821 89
imp 8822 89
imp 247 8823
imp 8824 89
imp 8825 89
all 8826
imp 8827 89
imp 8828 89
all 8829
imp 8830 89
= 633 8695
imp 8832 89
all 8833
imp 8834 89
+ 8700 127
= 17 8836
imp 8837 89
all 8838
imp 8839 89
imp 8840 89
imp 8835 8841
imp 8842 89
imp 8843 89
imp 8692 8844
imp 8845 89
imp 8846 89
imp 247 8847
imp 8848 89
imp 8849 89
all 8850
imp 8851 89
imp 8852 89
all 8853
imp 8854 89
imp 8855 1190
imp 8856 89
imp 8857 89
imp 8831 8858
imp 8859 89
imp 8860 89
imp 8795 8861
imp 8862 89
imp 8863 89
all 8864
imp 8865 89
imp 8866 89
all 8867
imp 8868 89
imp 8869 89
all 8870
imp 8871 89
imp 8872 89
all 8873
imp 8874 89
imp 8793 8875
imp 8876 89
imp 8788 8877
imp 8878 89
imp 3939 1443
imp 5342 8880
imp 5318 8881
imp 8879 8882
all 8883
all 8884
all 8885
all 8886
+ 3912 1
= 8888 583
imp 8889 89
all 8890
imp 8891 89
imp 8892 1102
= 1104 1111
imp 8894 89
all 8895
imp 8896 89
= 1109 4012
v n23
= 169 8899
imp 8900 89
all 8901
imp 8902 89
imp 8903 286
all 8904
all 8905
s 8685
* 8907 5
s 8908
= 902 8909
imp 8910 89
all 8911
imp 8912 89
* 1 8909
+ 8914 435
= 17 8915
imp 8916 89
all 8917
imp 8918 89
imp 8919 89
imp 8913 8920
imp 8921 89
imp 8922 89
imp 8906 8923
imp 8924 89
imp 8925 89
imp 247 8926
imp 8927 89
imp 8928 89
all 8929
imp 8930 89
imp 8931 89
all 8932
imp 8933 89
imp 8934 1193
imp 8935 89
imp 8936 89
imp 8898 8937
imp 8938 89
imp 8939 89
all 8940
imp 8941 89
imp 8942 89
all 8943
imp 8944 89
imp 8945 89
all 8946
imp 8947 89
imp 8948 89
all 8949
imp 8950 89
imp 8897 8951
imp 8952 89
imp 8893 8953
imp 8954 89
= 1033 1148
imp 5416 1444
imp 8956 8957
imp 8955 8958
all 8959
all 8960
all 8961
all 8962
all 8963
spec 1453 761 3086
spec 8964 590 8965
spec 8887 435 8966
spec 8782 127 8967
spec 8670 112 8968
spec 8620 17 8969
spec 8555 5 8970
mp 8490 8971 3086
mp 8458 8972 3086
mp 8457 8973 3086
mp 1796 8974 3086
mp 965 8975 3086
subst 8433 8348 112 8976 8429
subst 5165 8348 8345 8432 8977
imp 5238 8491
imp 3302 8498
imp 8980 89
imp 8981 89
imp 5268 8982
imp 8983 89
imp 8984 89
imp 5244 8985
imp 8986 89
imp 8987 89
all 8988
imp 8989 89
imp 8990 89
all 8991
imp 8992 89
imp 8993 89
all 8994
imp 8995 89
imp 8996 89
all 8997
imp 8998 89
imp 5243 8999
imp 9000 89
imp 8979 9001
imp 9002 89
imp 5312 8556
imp 3939 8563
imp 9005 89
imp 9006 89
imp 5342 9007
imp 9008 89
imp 9009 89
imp 5318 9010
imp 9011 89
imp 9012 89
all 9013
imp 9014 89
imp 9015 89
all 9016
imp 9017 89
imp 9018 89
all 9019
imp 9020 89
imp 9021 89
all 9022
imp 9023 89
imp 5317 9024
imp 9025 89
imp 9004 9026
imp 9027 89
* 324 590
= 9029 127
imp 8257 9030
imp 8457 9031
imp 8548 9032
imp 8524 9033
imp 9028 9034
imp 5386 8625
imp 4047 8637
imp 9037 89
imp 9038 89
imp 5416 9039
imp 9040 89
imp 9041 89
imp 5392 9042
imp 9043 89
imp 9044 89
all 9045
imp 9046 89
imp 9047 89
all 9048
imp 9049 89
imp 9050 89
all 9051
imp 9052 89
imp 9053 89
all 9054
imp 9055 89
imp 5391 9056
imp 9057 89
imp 9036 9058
imp 9059 89
= 1185 435
imp 4351 9061
imp 1184 9062
imp 8613 9063
imp 8589 9064
imp 9060 9065
all 9066
imp 8624 8676
imp 4156 8750
imp 9069 89
imp 9070 89
imp 5503 9071
imp 9072 89
imp 9073 89
imp 8631 9074
imp 9075 89
imp 9076 89
all 9077
imp 9078 89
imp 9079 89
all 9080
imp 9081 89
imp 9082 89
all 9083
imp 9084 89
imp 9085 89
all 9086
imp 9087 89
imp 8630 9088
imp 9089 89
imp 9068 9090
imp 9091 89
imp 4377 8462
imp 2481 9093
imp 5201 9094
imp 8663 9095
imp 9092 9096
all 9097
all 9098
= 894 0
imp 8675 9100
* 59 1148
= 9102 17
imp 9103 89
imp 999 9104
imp 9105 89
imp 9106 89
imp 8744 9107
imp 9108 89
imp 9109 89
imp 8720 9110
imp 9111 89
imp 9112 89
imp 8684 9113
imp 9114 89
imp 9115 89
all 9116
imp 9117 89
imp 9118 89
all 9119
imp 9120 89
imp 9121 89
all 9122
imp 9123 89
imp 9124 89
all 9125
imp 9126 89
imp 8682 9127
imp 9128 89
imp 9101 9129
imp 9130 89
imp 999 8494
imp 3302 9132
imp 5268 9133
imp 5244 9134
imp 9131 9135
all 9136
all 9137
all 9138
spec 8887 583 8966
spec 9139 127 9140
spec 9099 112 9141
spec 9067 17 9142
spec 9035 5 9143
mp 9003 9144 3086
mp 8458 9145 3086
mp 8457 9146 3086
mp 1796 9147 3086
mp 965 9148 3086
subst 8347 112 8345 8978 9149
* 5 8375
= 1 8346
* 8356 583
spec 8424 583 8425
* 1 590
= 8346 9155
refl 8344
law 9157
subst 9156 69 8356 8415 9158
subst 8347 9153 9151 9154 9159
subst 9152 8344 9151 9160 9158
* 583 8356
* 590 8358
= 9163 1
* 5 8388
* 590 112
* 17 9166
= 9167 70
= 8339 9155
spec 66 583 3086
spec 9169 17 9170
refl 9165
law 9172
subst 9168 8388 8375 9171 9173
* 5 583
* 9175 17
* 17 590
* 9177 1
* 17 8339
= 9178 9179
spec 8382 583 8383
spec 9180 17 9181
* 583 5
* 9183 17
* 590 17
* 9185 112
= 9186 8390
spec 9169 5 9170
refl 9184
law 9189
subst 9187 9183 9175 9188 9190
= 1 9186
* 9185 1
* 590 70
= 9193 9194
* 761 5
* 9196 1
* 761 59
= 9197 9198
all 9199
spec 86 583 3086
spec 9200 5 9201
spec 9195 17 9202
subst 9192 9184 9162 9203 9190
subst 9164 9184 9176 9191 9204
subst 9164 9176 9165 9182 9205
subst 9164 9165 9151 9174 9206
= 8342 8339
* 583 69
refl 9209
law 9210
subst 9208 69 8356 8415 9211
subst 8343 9162 9151 9207 9212
subst 8343 9151 8344 9161 9213
subst 8343 8344 8345 9150 9214
subst 8341 69 193 3086 9215
mp 8326 8338 9216
mp 8323 3086 9217
intro 9218
gen 9219
mp 8265 8322 9220
intro 9221
dne 9222
mp 8262 3086 9223
intro 9224
gen 9225
mp 3599 3600 9226
intro 9227
dne 9228
mp 8261 3086 9229
intro 9230
gen 9231
mp 8259 8260 9232
intro 9233
dne 9234
mp 5164 3086 9235
intro 9236
gen 9237
mp 8259 8260 9238
intro 9239
dne 9240
mp 37 3086 9241
intro 9242
gen 9243
mp 1769 6972 9244
intro 9245
dne 9246
mp 104 3086 9247
intro 9248
spec 7848 1 7849
mp 1765 9250 3086
mp 1869 9251 3086
subst 4391 1 0 9252 4503
subst 2888 0 1 9253 7852
mp 104 3086 9254
intro 9255
mp 6951 9249 9256
intro 9257
dne 9258
intro 9259
intro 9260
gen 9261
gen 9262
gen 9263
gen 9264
mp 1875 8233 9265
intro 9266
mp 1732 3086 3086
intro 9268
intro 9269
mp 1755 3086 9270
intro 9271
dne 9272
mp 1731 9273 3086
intro 9274
intro 9275
gen 9276
gen 9277
gen 9278
mp 1761 9267 9279
intro 9280
imp 1368 315
all 9282
imp 1726 9283
all 9284
imp 1341 315
all 9286
ind 1726
spec 1343 1 3086
mp 1341 9289 3086
subst 4391 1 51 9290 4503
spec 306 0 3086
subst 315 51 1 9291 9292
intro 9293
gen 9294
mp 9287 9288 9295
= 169 938
imp 9297 89
all 9298
imp 9299 89
imp 9300 286
all 9301
all 9302
* 1643 5
s 9304
= 736 9305
imp 9306 89
all 9307
imp 9308 89
* 1 9305
+ 9310 112
= 17 9311
imp 9312 89
all 9313
imp 9314 89
imp 9315 89
imp 9309 9316
imp 9317 89
imp 9318 89
imp 9303 9319
imp 9320 89
imp 9321 89
imp 247 9322
imp 9323 89
imp 9324 89
all 9325
imp 9326 89
imp 9327 89
all 9328
imp 9329 89
= 5 374
imp 9331 89
imp 999 9332
imp 9333 89
imp 9334 89
all 9335
imp 9336 89
imp 9330 9337
spec 1412 5 3086
spec 9338 1 9339
mp 1368 9340 3086
subst 4303 5 1403 3086 4387
= 302 369
imp 9343 89
all 9344
imp 9345 89
= 302 632
imp 9347 89
all 9348
imp 9349 89
= 302 639
imp 9351 89
all 9352
imp 9353 89
imp 315 9354
imp 9350 9355
spec 322 168 3086
spec 9356 1 9357
spec 306 17 3086
mp 9346 9358 9359
imp 999 315
spec 9361 1 3086
mp 1402 9362 3086
mp 315 9360 9363
subst 315 1403 5 9342 9364
intro 9365
mp 1404 3086 3086
intro 9367
intro 9368
mp 1406 3086 9369
intro 9370
dne 9371
mp 1404 9366 9372
intro 9373
mp 1402 3086 3086
intro 9375
intro 9376
mp 1406 3086 9377
intro 9378
dne 9379
mp 1402 9374 9380
intro 9381
mp 1407 9382 3086
mp 311 3086 9383
intro 9384
gen 9385
mp 1409 9341 9386
intro 9387
dne 9388
intro 9389
gen 9390
intro 9391
gen 9392
mp 9285 9296 9393
mp 1727 9281 9394
intro 9395
imp 7108 6342
imp 6576 6354
imp 9398 89
imp 9399 89
imp 6287 9400
imp 9401 89
imp 9402 89
imp 7115 9403
imp 9404 89
imp 9405 89
all 9406
imp 9407 89
imp 9408 89
all 9409
imp 9410 89
imp 9411 89
all 9412
imp 9413 89
imp 9414 89
all 9415
imp 9416 89
imp 7114 9417
imp 9418 89
imp 9397 9419
imp 9420 89
imp 7236 3108
* 59 2434
= 9423 17
imp 9424 89
imp 999 9425
imp 9426 89
imp 9427 89
imp 7208 9428
imp 9429 89
imp 9430 89
imp 6647 9431
imp 9432 89
imp 9433 89
imp 7242 9434
imp 9435 89
imp 9436 89
all 9437
imp 9438 89
imp 9439 89
all 9440
imp 9441 89
imp 9442 89
all 9443
imp 9444 89
imp 9445 89
all 9446
imp 9447 89
imp 7241 9448
imp 9449 89
imp 9422 9450
imp 9451 89
imp 7335 5965
* 59 2429
= 9454 17
imp 9455 89
imp 999 9456
imp 9457 89
imp 9458 89
imp 7307 9459
imp 9460 89
imp 9461 89
imp 6783 9462
imp 9463 89
imp 9464 89
imp 7341 9465
imp 9466 89
imp 9467 89
all 9468
imp 9469 89
imp 9470 89
all 9471
imp 9472 89
imp 9473 89
all 9474
imp 9475 89
imp 9476 89
all 9477
imp 9478 89
imp 7340 9479
imp 9480 89
imp 9453 9481
imp 9482 89
* 634 1
* 973 9484
* 9485 892
* 938 17
= 9486 9487
* 903 112
s 9489
+ 9490 1
= 9491 6857
imp 9492 89
all 9493
imp 9494 89
+ 6862 9489
= 17 9496
imp 9497 89
all 9498
imp 9499 89
imp 9500 89
imp 9495 9501
imp 9502 89
imp 9503 89
imp 6855 9504
imp 9505 89
imp 9506 89
imp 247 9507
imp 9508 89
imp 9509 89
all 9510
imp 9511 89
imp 9512 89
all 9513
imp 9514 89
* 1043 127
s 9516
+ 9517 1
= 9518 1923
imp 9519 89
all 9520
imp 9521 89
+ 1928 9516
= 17 9523
imp 9524 89
all 9525
imp 9526 89
imp 9527 89
imp 9522 9528
imp 9529 89
imp 9530 89
imp 1920 9531
imp 9532 89
imp 9533 89
imp 247 9534
imp 9535 89
imp 9536 89
all 9537
imp 9538 89
imp 9539 89
all 9540
imp 9541 89
* 1511 435
s 9543
+ 9544 1
= 9545 1589
imp 9546 89
all 9547
imp 9548 89
+ 1594 9543
= 17 9550
imp 9551 89
all 9552
imp 9553 89
imp 9554 89
imp 9549 9555
imp 9556 89
imp 9557 89
imp 1586 9558
imp 9559 89
imp 9560 89
imp 247 9561
imp 9562 89
imp 9563 89
all 9564
imp 9565 89
imp 9566 89
all 9567
imp 9568 89
+ 844 634
= 9570 938
+ 938 844
= 9572 903
* 1476 583
s 9574
+ 9575 1
= 9576 1660
imp 9577 89
all 9578
imp 9579 89
+ 1665 9574
= 17 9581
imp 9582 89
all 9583
imp 9584 89
imp 9585 89
imp 9580 9586
imp 9587 89
imp 9588 89
imp 1657 9589
imp 9590 89
imp 9591 89
imp 247 9592
imp 9593 89
imp 9594 89
all 9595
imp 9596 89
imp 9597 89
all 9598
imp 9599 89
= 736 1923
imp 9601 89
all 9602
imp 9603 89
+ 1928 112
= 17 9605
imp 9606 89
all 9607
imp 9608 89
imp 9609 89
imp 9604 9610
imp 9611 89
imp 9612 89
imp 1920 9613
imp 9614 89
imp 9615 89
imp 247 9616
imp 9617 89
imp 9618 89
all 9619
imp 9620 89
imp 9621 89
all 9622
imp 9623 89
* 9487 1
* 9625 1686
= 9626 9489
= 7434 903
imp 9628 89
all 9629
imp 9630 89
= 1686 0
imp 9631 9632
= 5167 1043
imp 9634 89
all 9635
imp 9636 89
+ 1476 112
= 9638 1157
= 633 6758
imp 9640 89
all 9641
imp 9642 89
+ 6763 127
= 17 9644
imp 9645 89
all 9646
imp 9647 89
imp 9648 89
imp 9643 9649
imp 9650 89
imp 9651 89
imp 6755 9652
imp 9653 89
imp 9654 89
imp 247 9655
imp 9656 89
imp 9657 89
all 9658
imp 9659 89
imp 9660 89
all 9661
imp 9662 89
* 59 2713
= 9664 17
imp 9665 89
imp 999 9666
imp 9667 89
imp 9668 89
imp 9663 9669
imp 9670 89
imp 9671 89
imp 7479 9672
imp 9673 89
imp 9674 89
imp 9639 9675
imp 9676 89
imp 9677 89
all 9678
imp 9679 89
imp 9680 89
all 9681
imp 9682 89
imp 9683 89
all 9684
imp 9685 89
imp 9686 89
all 9687
imp 9688 89
imp 9637 9689
imp 9690 89
imp 9633 9691
imp 9692 89
imp 9627 9693
imp 9624 9694
imp 9569 9695
imp 9600 9696
imp 9573 9697
+ 903 938
= 9699 1043
* 1157 590
s 9701
+ 9702 1
= 9703 6262
imp 9704 89
all 9705
imp 9706 89
+ 6267 9701
= 17 9708
imp 9709 89
all 9710
imp 9711 89
imp 9712 89
imp 9707 9713
imp 9714 89
imp 9715 89
imp 6259 9716
imp 9717 89
imp 9718 89
imp 247 9719
imp 9720 89
imp 9721 89
all 9722
imp 9723 89
imp 9724 89
all 9725
imp 9726 89
= 736 1589
imp 9728 89
all 9729
imp 9730 89
+ 1594 112
= 17 9732
imp 9733 89
all 9734
imp 9735 89
imp 9736 89
imp 9731 9737
imp 9738 89
imp 9739 89
imp 1586 9740
imp 9741 89
imp 9742 89
imp 247 9743
imp 9744 89
imp 9745 89
all 9746
imp 9747 89
imp 9748 89
all 9749
imp 9750 89
= 6349 9516
+ 1587 1
= 9753 1043
imp 9754 89
all 9755
imp 9756 89
= 2523 0
imp 9757 9758
= 5234 1511
imp 9760 89
all 9761
imp 9762 89
+ 1157 112
= 9764 1120
= 169 5476
imp 9766 89
all 9767
imp 9768 89
imp 9769 286
all 9770
all 9771
s 4020
* 9773 5
s 9774
= 902 9775
imp 9776 89
all 9777
imp 9778 89
* 1 9775
+ 9780 435
= 17 9781
imp 9782 89
all 9783
imp 9784 89
imp 9785 89
imp 9779 9786
imp 9787 89
imp 9788 89
imp 9772 9789
imp 9790 89
imp 9791 89
imp 247 9792
imp 9793 89
imp 9794 89
all 9795
imp 9796 89
imp 9797 89
all 9798
imp 9799 89
= 633 7454
imp 9801 89
all 9802
imp 9803 89
+ 7459 127
= 17 9805
imp 9806 89
all 9807
imp 9808 89
imp 9809 89
imp 9804 9810
imp 9811 89
imp 9812 89
imp 7451 9813
imp 9814 89
imp 9815 89
imp 247 9816
imp 9817 89
imp 9818 89
all 9819
imp 9820 89
imp 9821 89
all 9822
imp 9823 89
* 59 2806
= 9825 17
imp 9826 89
imp 999 9827
imp 9828 89
imp 9829 89
imp 9824 9830
imp 9831 89
imp 9832 89
imp 9800 9833
imp 9834 89
imp 9835 89
imp 9765 9836
imp 9837 89
imp 9838 89
all 9839
imp 9840 89
imp 9841 89
all 9842
imp 9843 89
imp 9844 89
all 9845
imp 9846 89
imp 9847 89
all 9848
imp 9849 89
imp 9763 9850
imp 9851 89
imp 9759 9852
imp 9853 89
imp 9752 9854
imp 9751 9855
imp 6576 9856
imp 9727 9857
imp 9700 9858
all 9859
+ 1043 903
= 9861 1511
= 736 1660
imp 9863 89
all 9864
imp 9865 89
+ 1665 112
= 17 9867
imp 9868 89
all 9869
imp 9870 89
imp 9871 89
imp 9866 9872
imp 9873 89
imp 9874 89
imp 1657 9875
imp 9876 89
imp 9877 89
imp 247 9878
imp 9879 89
imp 9880 89
all 9881
imp 9882 89
imp 9883 89
all 9884
imp 9885 89
+ 1658 1
= 9887 1511
imp 9888 89
all 9889
imp 9890 89
= 2434 0
imp 9891 9892
= 5308 1476
imp 9894 89
all 9895
imp 9896 89
+ 1120 112
= 9898 3275
= 169 8693
imp 9900 89
all 9901
imp 9902 89
imp 9903 286
all 9904
all 9905
s 4129
* 9907 5
s 9908
= 902 9909
imp 9910 89
all 9911
imp 9912 89
* 1 9909
+ 9914 435
= 17 9915
imp 9916 89
all 9917
imp 9918 89
imp 9919 89
imp 9913 9920
imp 9921 89
imp 9922 89
imp 9906 9923
imp 9924 89
imp 9925 89
imp 247 9926
imp 9927 89
imp 9928 89
all 9929
imp 9930 89
imp 9931 89
all 9932
imp 9933 89
= 633 9775
imp 9935 89
all 9936
imp 9937 89
+ 9780 127
= 17 9939
imp 9940 89
all 9941
imp 9942 89
imp 9943 89
imp 9938 9944
imp 9945 89
imp 9946 89
imp 9772 9947
imp 9948 89
imp 9949 89
imp 247 9950
imp 9951 89
imp 9952 89
all 9953
imp 9954 89
imp 9955 89
all 9956
imp 9957 89
* 59 2902
= 9959 17
imp 9960 89
imp 999 9961
imp 9962 89
imp 9963 89
imp 9958 9964
imp 9965 89
imp 9966 89
imp 9934 9967
imp 9968 89
imp 9969 89
imp 9899 9970
imp 9971 89
imp 9972 89
all 9973
imp 9974 89
imp 9975 89
all 9976
imp 9977 89
imp 9978 89
all 9979
imp 9980 89
imp 9981 89
all 9982
imp 9983 89
imp 9897 9984
imp 9985 89
imp 9893 9986
imp 9987 89
imp 9424 9988
imp 9886 9989
imp 7208 9990
imp 6647 9991
imp 9862 9992
all 9993
all 9994
+ 6260 1
= 9996 1476
imp 9997 89
all 9998
imp 9999 89
= 2429 0
imp 10000 10001
= 5382 1157
imp 10003 89
all 10004
imp 10005 89
+ 3275 112
= 10007 3912
= 169 8804
imp 10009 89
all 10010
imp 10011 89
imp 10012 286
all 10013
all 10014
s 5476
* 10016 5
s 10017
= 902 10018
imp 10019 89
all 10020
imp 10021 89
* 1 10018
+ 10023 435
= 17 10024
imp 10025 89
all 10026
imp 10027 89
imp 10028 89
imp 10022 10029
imp 10030 89
imp 10031 89
imp 10015 10032
imp 10033 89
imp 10034 89
imp 247 10035
imp 10036 89
imp 10037 89
all 10038
imp 10039 89
imp 10040 89
all 10041
imp 10042 89
= 633 9909
imp 10044 89
all 10045
imp 10046 89
+ 9914 127
= 17 10048
imp 10049 89
all 10050
imp 10051 89
imp 10052 89
imp 10047 10053
imp 10054 89
imp 10055 89
imp 9906 10056
imp 10057 89
imp 10058 89
imp 247 10059
imp 10060 89
imp 10061 89
all 10062
imp 10063 89
imp 10064 89
all 10065
imp 10066 89
* 59 2723
= 10068 17
imp 10069 89
imp 999 10070
imp 10071 89
imp 10072 89
imp 10067 10073
imp 10074 89
imp 10075 89
imp 10043 10076
imp 10077 89
imp 10078 89
imp 10008 10079
imp 10080 89
imp 10081 89
all 10082
imp 10083 89
imp 10084 89
all 10085
imp 10086 89
imp 10087 89
all 10088
imp 10089 89
imp 10090 89
all 10091
imp 10092 89
imp 10006 10093
imp 10094 89
imp 10002 10095
imp 10096 89
imp 9455 10097
imp 999 10098
imp 7307 10099
imp 6783 10100
imp 7341 10101
all 10102
all 10103
all 10104
+ 6620 1
= 10106 1157
imp 10107 89
all 10108
imp 10109 89
imp 10110 1102
= 5457 1120
imp 10112 89
all 10113
imp 10114 89
+ 3912 112
= 10116 4020
= 169 8907
imp 10118 89
all 10119
imp 10120 89
imp 10121 286
all 10122
all 10123
s 8693
* 10125 5
s 10126
= 902 10127
imp 10128 89
all 10129
imp 10130 89
* 1 10127
+ 10132 435
= 17 10133
imp 10134 89
all 10135
imp 10136 89
imp 10137 89
imp 10131 10138
imp 10139 89
imp 10140 89
imp 10124 10141
imp 10142 89
imp 10143 89
imp 247 10144
imp 10145 89
imp 10146 89
all 10147
imp 10148 89
imp 10149 89
all 10150
imp 10151 89
= 633 10018
imp 10153 89
all 10154
imp 10155 89
+ 10023 127
= 17 10157
imp 10158 89
all 10159
imp 10160 89
imp 10161 89
imp 10156 10162
imp 10163 89
imp 10164 89
imp 10015 10165
imp 10166 89
imp 10167 89
imp 247 10168
imp 10169 89
imp 10170 89
all 10171
imp 10172 89
imp 10173 89
all 10174
imp 10175 89
imp 10176 1190
imp 10177 89
imp 10178 89
imp 10152 10179
imp 10180 89
imp 10181 89
imp 10117 10182
imp 10183 89
imp 10184 89
all 10185
imp 10186 89
imp 10187 89
all 10188
imp 10189 89
imp 10190 89
all 10191
imp 10192 89
imp 10193 89
all 10194
imp 10195 89
imp 10115 10196
imp 10197 89
imp 10111 10198
imp 10199 89
imp 1096 10200
imp 999 10201
imp 9663 10202
imp 7479 10203
imp 9639 10204
all 10205
all 10206
all 10207
all 10208
= 1033 1120
+ 6756 1
= 10211 583
imp 10212 89
all 10213
imp 10214 89
imp 10215 1102
= 1104 3275
imp 10217 89
all 10218
imp 10219 89
= 1109 4129
s 8796
= 169 10222
imp 10223 89
all 10224
imp 10225 89
imp 10226 286
all 10227
all 10228
s 8804
* 10230 5
s 10231
= 902 10232
imp 10233 89
all 10234
imp 10235 89
* 1 10232
+ 10237 435
= 17 10238
imp 10239 89
all 10240
imp 10241 89
imp 10242 89
imp 10236 10243
imp 10244 89
imp 10245 89
imp 10229 10246
imp 10247 89
imp 10248 89
imp 247 10249
imp 10250 89
imp 10251 89
all 10252
imp 10253 89
imp 10254 89
all 10255
imp 10256 89
imp 10257 1193
imp 10258 89
imp 10259 89
imp 10221 10260
imp 10261 89
imp 10262 89
all 10263
imp 10264 89
imp 10265 89
all 10266
imp 10267 89
imp 10268 89
all 10269
imp 10270 89
imp 10271 89
all 10272
imp 10273 89
imp 10220 10274
imp 10275 89
imp 10216 10276
imp 10277 89
imp 1096 10278
imp 999 10279
imp 1094 10280
imp 9800 10281
imp 10210 10282
all 10283
all 10284
all 10285
all 10286
all 10287
spec 1225 938 3086
spec 10288 844 10289
spec 10209 892 10290
spec 10105 634 10291
spec 9995 9487 10292
spec 9860 973 10293
spec 9698 9484 10294
= 9572 1
+ 844 435
s 10297
+ 938 583
s 10299
= 10300 193
refl 10298
law 10302
subst 10301 10297 590 3086 10303
+ 435 583
+ 51 10305
+ 51 10306
= 1 10300
= 10300 1
+ 10306 51
+ 583 590
+ 51 10311
+ 10312 51
= 10313 1
+ 10305 51
+ 51 10315
+ 10311 51
+ 51 10317
= 10318 302
= 10317 1
+ 51 583
+ 435 10321
+ 583 302
+ 51 1104
= 10323 10324
+ 590 8
+ 5 2451
= 10326 10327
all 10328
spec 34 435 3086
spec 10329 51 10330
spec 10325 583 10331
+ 435 3119
+ 583 3113
= 10334 1104
+ 1 590
= 2451 10336
spec 15 583 3086
spec 10337 51 10338
refl 10333
law 10340
subst 10335 3119 10321 10339 10341
+ 10311 1
+ 583 2451
= 10343 10344
+ 590 5
+ 10346 1
= 10347 10326
all 10348
spec 23 435 3086
spec 10349 583 10350
spec 10345 51 10351
subst 10320 10333 10322 10342 10352
subst 10320 10322 10306 10332 10353
refl 10316
law 10355
subst 10319 10315 10306 10354 10356
+ 10312 1
+ 51 10343
= 10358 10359
spec 3508 10305 3509
spec 10360 51 10361
subst 10314 10316 10307 10357 10362
s 10306
= 1 10313
+ 10306 0
s 10366
+ 10312 0
s 10368
= 10369 193
add0 10306
law 10371
refl 10367
law 10373
subst 10370 10366 10306 10372 10374
addS 10306 0
law 10376
subst 10314 10367 10364 10375 10377
refl 10310
law 10379
subst 10365 10310 10364 10378 10380
= 10299 1
+ 10321 435
+ 51 590
+ 10384 583
= 10385 1
+ 51 2523
+ 51 2434
= 10388 302
spec 10337 435 10338
refl 10387
law 10391
subst 10389 2523 10305 10390 10392
+ 10384 1
+ 51 2451
= 10394 10395
spec 3508 583 3509
spec 10396 435 10397
subst 10386 10387 10306 10393 10398
+ 1 583
= 10299 10400
= 938 1
= 1 3113
= 3113 1
+ 583 0
s 10405
+ 590 0
s 10407
= 10408 193
add0 583
law 10410
refl 10406
law 10412
subst 10409 10405 583 10411 10413
addS 583 0
law 10415
subst 10404 10406 844 10414 10416
refl 3119
law 10418
subst 10403 3119 844 10417 10419
subst 10402 3119 10321 10339 10420
refl 10297
law 10422
subst 10401 844 10321 10421 10423
subst 10382 10383 10306 10399 10424
subst 10301 10297 10306 10425 10303
subst 10309 10364 10310 10381 10426
subst 10309 10310 10307 10363 10427
subst 10308 10298 10307 10428 10303
+ 51 435
+ 10321 10430
+ 10384 10321
= 10432 1
+ 583 10430
+ 51 10434
+ 590 10321
+ 51 10436
= 10437 302
= 10436 1
+ 590 302
= 10440 10395
+ 761 8
+ 5 3261
= 10442 10443
all 10444
spec 34 583 3086
spec 10445 51 10446
spec 10441 435 10447
subst 10439 10387 10306 10393 10448
refl 10435
law 10450
subst 10438 10434 10306 10449 10451
spec 10396 10430 10397
subst 10433 10435 10307 10452 10453
+ 10321 634
+ 10384 844
= 10456 10394
= 844 1
= 1104 10400
spec 15 435 3086
spec 10459 51 10460
= 1 3119
= 3119 1
+ 435 0
s 10464
= 10406 193
add0 435
law 10467
refl 10465
law 10469
subst 10466 10464 435 10468 10470
addS 435 0
law 10472
subst 10463 10465 634 10471 10473
refl 3180
law 10475
subst 10462 3180 634 10474 10476
subst 10458 3180 10430 10461 10477
refl 10455
law 10479
subst 10457 634 10430 10478 10480
+ 1 844
= 9572 10482
refl 9570
law 10484
subst 10483 844 10321 10421 10485
subst 10296 10455 10431 10481 10486
subst 10296 10431 10307 10454 10487
subst 10296 10307 10298 10429 10488
subst 10296 10298 938 10304 10489
mp 9571 10295 10490
= 736 1478
imp 10492 89
all 10493
imp 10494 89
+ 1483 112
= 17 10496
imp 10497 89
all 10498
imp 10499 89
imp 10500 89
imp 10495 10501
imp 10502 89
imp 10503 89
imp 1475 10504
imp 10505 89
imp 10506 89
imp 247 10507
imp 10508 89
imp 10509 89
all 10510
imp 10511 89
imp 10512 89
all 10513
imp 10514 89
* 1476 112
s 10516
+ 10517 1
= 10518 1660
imp 10519 89
all 10520
imp 10521 89
+ 1665 10516
= 17 10523
imp 10524 89
all 10525
imp 10526 89
imp 10527 89
imp 10522 10528
imp 10529 89
imp 10530 89
imp 1657 10531
imp 10532 89
imp 10533 89
imp 247 10534
imp 10535 89
imp 10536 89
all 10537
imp 10538 89
imp 10539 89
all 10540
imp 10541 89
imp 10515 10542
spec 884 590 3086
spec 10543 17 10544
mp 1796 10545 3086
mp 9569 10491 10546
* 1511 112
s 10548
+ 10549 1
= 10550 1589
imp 10551 89
all 10552
imp 10553 89
+ 1594 10548
= 17 10555
imp 10556 89
all 10557
imp 10558 89
imp 10559 89
imp 10554 10560
imp 10561 89
imp 10562 89
imp 1586 10563
imp 10564 89
imp 10565 89
imp 247 10566
imp 10567 89
imp 10568 89
all 10569
imp 10570 89
imp 10571 89
all 10572
imp 10573 89
imp 4377 10574
spec 884 583 3086
spec 10575 5 10576
mp 1820 10577 3086
mp 9542 10547 10578
* 1043 112
s 10580
+ 10581 1
= 10582 1923
imp 10583 89
all 10584
imp 10585 89
+ 1928 10580
= 17 10587
imp 10588 89
all 10589
imp 10590 89
imp 10591 89
imp 10586 10592
imp 10593 89
imp 10594 89
imp 1920 10595
imp 10596 89
imp 10597 89
imp 247 10598
imp 10599 89
imp 10600 89
all 10601
imp 10602 89
imp 10603 89
all 10604
imp 10605 89
imp 4351 10606
spec 884 435 3086
spec 10607 1 10608
mp 8257 10609 3086
mp 9515 10579 10610
* 9487 973
* 10612 1686
= 10613 1
* 5 9484
* 10615 127
* 844 10616
* 973 1
* 10618 112
* 634 10619
+ 10617 10620
* 17 973
* 10622 435
* 938 10623
* 9487 5
* 10625 127
* 844 10626
+ 10624 10627
= 10628 1
* 844 17
* 634 17
+ 10630 10631
* 938 112
* 844 112
+ 10633 10634
* 193 112
= 10635 10636
= 1 761
= 1 10299
subst 10639 10297 590 3086 10423
refl 590
law 10641
subst 10638 590 10297 10640 10642
= 10635 1
+ 8351 8375
+ 17 10645
+ 17 10646
* 10298 17
* 10300 112
= 1 10649
= 10649 1
* 10307 17
+ 51 10312
* 10653 112
= 10654 1
* 51 17
* 10306 17
+ 10656 10657
* 51 112
* 10312 112
+ 10659 10660
= 10661 1
+ 17 10657
+ 112 10660
= 10664 113
= 10660 1
* 10305 17
+ 10656 10667
* 10311 112
+ 10659 10669
= 10670 1
+ 17 10667
+ 112 10669
= 10673 113
= 10669 1
+ 8361 8388
+ 8363 9166
= 10677 1
+ 8351 8388
* 112 583
+ 10680 9166
+ 10680 1
= 10681 10682
refl 10679
law 10684
subst 10683 8388 8375 9171 10685
+ 1 9166
= 10677 10687
refl 10676
law 10689
subst 10688 8361 8351 8369 10690
subst 10678 10679 10645 10686 10691
* 10311 1
+ 8340 8339
= 10693 10694
* 10346 1
+ 8339 59
= 10696 10697
all 10698
spec 80 435 3086
spec 10699 583 10700
spec 10695 17 10701
subst 10675 10676 10645 10692 10702
refl 10672
law 10704
subst 10674 10667 10645 10703 10705
+ 1 10669
= 10670 10707
spec 56 17 3086
refl 10668
law 10710
subst 10708 10656 17 10709 10711
subst 10671 10672 10646 10706 10712
* 10312 1
+ 55 10693
= 10714 10715
* 3504 1
+ 55 59
= 10717 10718
all 10719
spec 80 51 3086
spec 10720 10305 10721
spec 10716 17 10722
subst 10666 10668 10646 10713 10723
refl 10663
law 10725
subst 10665 10657 10646 10724 10726
+ 1 10660
= 10661 10728
refl 10658
law 10730
subst 10729 10656 17 10709 10731
subst 10662 10663 10647 10727 10732
* 10653 1
+ 55 10714
= 10734 10735
spec 10720 10306 10721
spec 10736 17 10737
subst 10655 10658 10647 10733 10738
= 10649 8390
refl 10648
law 10741
subst 10740 10298 10307 10428 10742
subst 10651 10652 10647 10739 10743
subst 10650 10648 10647 10744 10742
+ 17 8375
+ 17 8351
+ 10746 10747
* 112 590
+ 112 10749
+ 112 10680
+ 10750 10751
= 10752 1
+ 8375 10747
+ 17 10754
+ 10749 10751
+ 112 10756
= 10757 113
= 10756 1
+ 8375 8351
+ 17 10760
+ 10749 10680
+ 112 10762
= 10763 113
+ 10749 1
+ 1 10749
= 10765 10766
spec 15 8375 3086
spec 10767 8351 10768
refl 10761
law 10770
subst 10764 10760 10645 10769 10771
+ 10749 113
+ 112 10765
= 10773 10774
* 127 761
+ 10776 8
+ 10776 1
+ 5 10778
= 10777 10779
all 10780
spec 34 8375 3086
spec 10781 17 10782
spec 10775 8351 10783
subst 10759 10761 10646 10772 10784
refl 10755
law 10786
subst 10758 10754 10646 10785 10787
+ 10750 1
= 10789 10774
+ 127 5
+ 10791 1
+ 127 8
= 10792 10793
all 10794
spec 23 17 3086
spec 10795 8375 10796
spec 10790 10747 10797
subst 10753 10755 10647 10788 10798
+ 10746 10631
+ 10750 10634
= 10801 10789
= 10634 1
* 10430 17
* 10321 112
= 10805 1
+ 10656 8361
+ 10659 8363
= 10808 1
+ 17 8361
+ 112 8363
= 10811 113
refl 10810
law 10813
subst 10812 8361 8351 8369 10814
+ 1 8363
= 10808 10816
refl 10807
law 10818
subst 10817 10656 17 10709 10819
subst 10809 10810 10747 10815 10820
* 10321 1
+ 55 8340
= 10822 10823
spec 10720 435 10721
spec 10824 17 10825
subst 10806 10807 10747 10821 10826
= 10634 8390
refl 10631
law 10829
subst 10828 634 10430 10478 10830
subst 10803 10804 10747 10827 10831
refl 10800
law 10833
subst 10802 10631 10747 10832 10834
+ 1 10634
= 10635 10836
= 10633 1
* 10321 17
* 10384 112
= 10840 1
+ 10656 8388
+ 10659 9166
= 10843 1
+ 17 8388
+ 112 9166
= 10846 113
refl 10845
law 10848
subst 10847 8388 8375 9171 10849
= 10843 10687
refl 10842
law 10852
subst 10851 10656 17 10709 10853
subst 10844 10845 10746 10850 10854
* 10384 1
+ 55 8339
= 10856 10857
spec 10720 583 10721
spec 10858 17 10859
subst 10841 10842 10746 10855 10860
= 10633 8390
refl 10630
law 10863
subst 10862 844 10321 10421 10864
subst 10838 10839 10746 10861 10865
refl 10632
law 10867
subst 10837 10630 10746 10866 10868
subst 10644 10800 10748 10835 10869
subst 10644 10748 10647 10799 10870
subst 10644 10647 10648 10745 10871
subst 10637 10297 590 10643 10872
* 938 1
+ 10874 10627
= 10875 10635
= 1 10623
+ 583 634
= 10878 590
imp 5171 1102
imp 5201 8130
imp 10881 89
imp 10882 89
imp 5177 10883
imp 10884 89
imp 10885 89
all 10886
imp 10887 89
imp 10888 89
all 10889
imp 10890 89
imp 10891 89
all 10892
imp 10893 89
imp 10894 89
all 10895
imp 10896 89
imp 5176 10897
imp 10898 89
imp 10880 10899
imp 10900 89
+ 590 844
= 10902 761
* 70 435
= 10904 112
imp 9624 10905
imp 1796 10906
imp 8457 10907
imp 10903 10908
imp 8490 10909
+ 761 938
= 10911 794
= 2353 127
imp 9751 10913
imp 2199 10914
imp 8548 10915
imp 10912 10916
imp 8522 10917
all 10918
+ 794 903
= 10920 894
imp 9886 4395
imp 1184 10922
imp 1147 10923
imp 10921 10924
imp 8587 10925
all 10926
all 10927
imp 999 1186
imp 2481 10929
imp 5201 10930
imp 5177 10931
imp 8661 10932
all 10933
all 10934
all 10935
imp 8675 1102
imp 8744 1190
imp 10938 89
imp 10939 89
imp 8720 10940
imp 10941 89
imp 10942 89
imp 8684 10943
imp 10944 89
imp 10945 89
all 10946
imp 10947 89
imp 10948 89
all 10949
imp 10950 89
imp 10951 89
all 10952
imp 10953 89
imp 10954 89
all 10955
imp 10956 89
imp 8682 10957
imp 10958 89
imp 10937 10959
imp 10960 89
imp 3302 1443
imp 5268 10962
imp 5244 10963
imp 10961 10964
all 10965
all 10966
all 10967
all 10968
= 8783 583
imp 10970 89
all 10971
imp 10972 89
imp 10973 1102
= 1104 1148
imp 10975 89
all 10976
imp 10977 89
= 1109 3002
imp 8831 1193
imp 10980 89
imp 10981 89
imp 10979 10982
imp 10983 89
imp 10984 89
all 10985
imp 10986 89
imp 10987 89
all 10988
imp 10989 89
imp 10990 89
all 10991
imp 10992 89
imp 10993 89
all 10994
imp 10995 89
imp 10978 10996
imp 10997 89
imp 10974 10998
imp 10999 89
= 1033 1119
imp 5342 1444
imp 11001 11002
imp 11000 11003
all 11004
all 11005
all 11006
all 11007
all 11008
spec 1453 590 3086
spec 11009 583 11010
spec 10969 127 11011
spec 10936 634 11012
spec 10928 17 11013
spec 10919 5 11014
spec 10910 9484 11015
mp 10901 11016 3086
= 10902 1
subst 10639 10297 10306 10425 10423
= 10902 2451
refl 10878
law 11021
subst 11020 634 10430 10478 11022
subst 11018 10434 10306 10449 11023
subst 11018 10306 10297 11019 11024
subst 11018 10297 590 3086 11025
mp 10879 11017 11026
mp 1796 11027 3086
mp 1820 11028 3086
mp 9515 11029 10610
refl 10616
law 11031
subst 10877 10616 17 11030 11032
* 844 1
+ 10633 11034
= 11035 10635
= 1 10626
= 10297 590
imp 7276 4392
imp 7307 4399
imp 11040 89
imp 11041 89
imp 5201 11042
imp 11043 89
imp 11044 89
imp 7283 11045
imp 11046 89
imp 11047 89
all 11048
imp 11049 89
imp 11050 89
all 11051
imp 11052 89
imp 11053 89
all 11054
imp 11055 89
imp 11056 89
all 11057
imp 11058 89
imp 7281 11059
imp 11060 89
imp 11039 11061
imp 11062 89
= 5234 903
imp 11064 89
all 11065
imp 11066 89
imp 11067 1102
= 5167 794
imp 11069 89
all 11070
imp 11071 89
= 9638 1156
imp 9663 1190
imp 11074 89
imp 11075 89
imp 5268 11076
imp 11077 89
imp 11078 89
imp 11073 11079
imp 11080 89
imp 11081 89
all 11082
imp 11083 89
imp 11084 89
all 11085
imp 11086 89
imp 11087 89
all 11088
imp 11089 89
imp 11090 89
all 11091
imp 11092 89
imp 11072 11093
imp 11094 89
imp 11068 11095
imp 11096 89
= 10299 761
* 9625 127
= 11099 112
imp 4351 11100
imp 9569 11101
imp 8457 11102
imp 11098 11103
imp 11097 11104
= 5308 1043
imp 11106 89
all 11107
imp 11108 89
imp 11109 8459
= 5234 894
imp 11111 89
all 11112
imp 11113 89
= 9764 1119
imp 9824 8466
imp 11116 89
imp 11117 89
imp 5342 11118
imp 11119 89
imp 11120 89
imp 11115 11121
imp 11122 89
imp 11123 89
all 11124
imp 11125 89
imp 11126 89
all 11127
imp 11128 89
imp 11129 89
all 11130
imp 11131 89
imp 11132 89
all 11133
imp 11134 89
imp 11114 11135
imp 11136 89
imp 11110 11137
imp 11138 89
+ 903 590
= 11140 794
= 1539 127
imp 4377 11142
imp 6576 11143
imp 8548 11144
imp 11141 11145
imp 11139 11146
all 11147
= 5382 1511
imp 11149 89
all 11150
imp 11151 89
imp 11152 8491
= 5308 1035
imp 11154 89
all 11155
imp 11156 89
= 9898 1148
imp 9958 8498
imp 11159 89
imp 11160 89
imp 5416 11161
imp 11162 89
imp 11163 89
imp 11158 11164
imp 11165 89
imp 11166 89
all 11167
imp 11168 89
imp 11169 89
all 11170
imp 11171 89
imp 11172 89
all 11173
imp 11174 89
imp 11175 89
all 11176
imp 11177 89
imp 11157 11178
imp 11179 89
imp 11153 11180
imp 11181 89
+ 1043 761
= 11183 894
imp 10515 2354
imp 7208 11185
imp 1147 11186
imp 11184 11187
imp 11182 11188
all 11189
all 11190
= 5457 1476
imp 11192 89
all 11193
imp 11194 89
imp 11195 8556
= 5382 1156
imp 11197 89
all 11198
imp 11199 89
= 10007 1111
imp 10067 8563
imp 11202 89
imp 11203 89
imp 5503 11204
imp 11205 89
imp 11206 89
imp 11201 11207
imp 11208 89
imp 11209 89
all 11210
imp 11211 89
imp 11212 89
all 11213
imp 11214 89
imp 11215 89
all 11216
imp 11217 89
imp 11218 89
all 11219
imp 11220 89
imp 11200 11221
imp 11222 89
imp 11196 11223
imp 11224 89
imp 999 4395
imp 7307 11226
imp 5201 11227
imp 7283 11228
imp 11225 11229
all 11230
all 11231
all 11232
= 8671 1157
imp 11234 89
all 11235
imp 11236 89
imp 11237 1102
= 5457 1119
imp 11239 89
all 11240
imp 11241 89
= 10116 2904
imp 8720 10179
imp 11244 89
imp 11245 89
imp 11243 11246
imp 11247 89
imp 11248 89
all 11249
imp 11250 89
imp 11251 89
all 11252
imp 11253 89
imp 11254 89
all 11255
imp 11256 89
imp 11257 89
all 11258
imp 11259 89
imp 11242 11260
imp 11261 89
imp 11238 11262
imp 11263 89
imp 9663 1443
imp 5268 11265
imp 11073 11266
imp 11264 11267
all 11268
all 11269
all 11270
all 11271
spec 11009 844 11010
spec 11272 112 11273
spec 11233 435 11274
spec 11191 17 11275
spec 11148 973 11276
spec 11105 1 11277
mp 11063 11278 3086
mp 11038 11279 3086
mp 1796 11280 3086
mp 9542 11281 10578
mp 8257 11282 3086
refl 10619
law 11284
subst 11037 10619 17 11283 11285
subst 11036 17 10619 11286 10868
subst 10876 17 10616 11033 11287
subst 10629 10632 9487 10873 11288
* 5 112
* 1 11290
* 112 435
* 5 11292
* 1 11293
* 435 583
* 112 11295
* 5 11296
* 1 11297
* 5 10680
* 1 11299
* 5 127
* 1 11301
* 127 435
* 5 11303
* 1 11304
* 127 11295
* 5 11306
* 1 11307
* 127 583
* 5 11309
* 1 11310
+ 11308 11311
+ 11305 11312
+ 11302 11313
+ 11300 11314
+ 11298 11315
+ 11294 11316
+ 11291 11317
= 1 10628
+ 11298 11300
+ 11294 11320
+ 11291 11321
+ 11314 11322
* 17 11295
* 5 11324
* 583 590
* 435 11326
* 17 11327
* 5 11328
* 435 590
* 17 11330
* 5 11331
+ 11329 11332
+ 11325 11333
+ 8352 11334
* 17 127
* 5 11336
* 17 11309
* 5 11338
* 127 11326
* 17 11340
* 5 11341
* 127 590
* 17 11343
* 5 11344
+ 11342 11345
+ 11339 11346
+ 11337 11347
+ 11335 11348
= 11349 1
+ 11300 11313
+ 11298 11351
+ 11294 11352
+ 11291 11353
+ 11302 11354
+ 11345 11334
+ 11342 11356
+ 11339 11357
+ 11337 11358
+ 8352 11359
= 11360 1
+ 11302 11353
+ 11291 11362
+ 8352 11358
+ 11337 11364
+ 11337 1
= 11365 11366
= 11364 1
+ 11302 11352
+ 11294 11369
+ 8352 11357
+ 11339 11371
+ 11339 1
= 11372 11373
= 11371 1
+ 11302 11351
+ 11298 11376
+ 8352 11356
+ 11342 11378
+ 11342 1
= 11379 11380
+ 11345 1
+ 8352 11382
+ 8352 1
+ 11345 11384
= 11383 11385
* 17 10680
+ 11387 8
+ 11387 1
+ 5 11389
= 11388 11390
all 11391
spec 34 11302 3086
spec 11392 11300 11393
spec 11386 11313 11394
refl 11377
law 11396
subst 11381 11376 11315 11395 11397
+ 8352 11380
+ 11342 11384
= 11399 11400
spec 11392 11298 11393
spec 11401 11351 11402
subst 11375 11377 11316 11398 11403
refl 11370
law 11405
subst 11374 11369 11316 11404 11406
+ 8352 11373
+ 11339 11384
= 11408 11409
spec 11392 11294 11393
spec 11410 11352 11411
subst 11368 11370 11317 11407 11412
refl 11363
law 11414
subst 11367 11362 11317 11413 11415
+ 8352 11366
+ 11337 11384
= 11417 11418
spec 11392 11291 11393
spec 11419 11353 11420
subst 11361 11363 11318 11416 11421
+ 11313 11322
+ 11302 11423
+ 11334 11348
+ 8352 11425
= 11426 11384
= 11425 1
+ 11300 11312
+ 11298 11429
+ 11294 11430
+ 11291 11431
+ 11305 11432
+ 11345 11333
+ 11342 11434
+ 11339 11435
+ 11337 11436
+ 11325 11437
= 11438 1
+ 11305 11431
+ 11291 11440
+ 11325 11436
+ 11337 11442
= 11443 11366
= 11442 1
+ 11305 11430
+ 11294 11446
+ 11325 11435
+ 11339 11448
= 11449 11373
= 11448 1
+ 11305 11429
+ 11298 11452
+ 11325 11434
+ 11342 11454
= 11455 11380
+ 11325 11382
+ 11325 1
+ 11345 11458
= 11457 11459
* 112 11326
* 17 11461
+ 11462 8
+ 11462 1
+ 5 11464
= 11463 11465
all 11466
spec 34 11305 3086
spec 11467 11300 11468
spec 11460 11312 11469
refl 11453
law 11471
subst 11456 11452 11351 11470 11472
+ 11325 11380
+ 11342 11458
= 11474 11475
spec 11467 11298 11468
spec 11476 11429 11477
subst 11451 11453 11352 11473 11478
refl 11447
law 11480
subst 11450 11446 11352 11479 11481
+ 11325 11373
+ 11339 11458
= 11483 11484
spec 11467 11294 11468
spec 11485 11430 11486
subst 11445 11447 11353 11482 11487
refl 11441
law 11489
subst 11444 11440 11353 11488 11490
+ 11325 11366
+ 11337 11458
= 11492 11493
spec 11467 11291 11468
spec 11494 11431 11495
subst 11439 11441 11354 11491 11496
+ 11312 11322
+ 11305 11498
+ 11333 11348
+ 11325 11500
= 11501 11458
= 11500 1
+ 11300 11311
+ 11298 11504
+ 11294 11505
+ 11291 11506
+ 11308 11507
+ 11345 11332
+ 11342 11509
+ 11339 11510
+ 11337 11511
+ 11329 11512
= 11513 1
+ 11308 11506
+ 11291 11515
+ 11329 11511
+ 11337 11517
= 11518 11366
= 11517 1
+ 11308 11505
+ 11294 11521
+ 11329 11510
+ 11339 11523
= 11524 11373
= 11523 1
+ 11308 11504
+ 11298 11527
+ 11329 11509
+ 11342 11529
= 11530 11380
+ 11329 11382
+ 11329 1
+ 11345 11533
= 11532 11534
* 590 761
* 583 11536
* 112 11537
* 17 11538
+ 11539 8
+ 11539 1
+ 5 11541
= 11540 11542
all 11543
spec 34 11308 3086
spec 11544 11300 11545
spec 11535 11311 11546
refl 11528
law 11548
subst 11531 11527 11429 11547 11549
+ 11329 11380
+ 11342 11533
= 11551 11552
spec 11544 11298 11545
spec 11553 11504 11554
subst 11526 11528 11430 11550 11555
refl 11522
law 11557
subst 11525 11521 11430 11556 11558
+ 11329 11373
+ 11339 11533
= 11560 11561
spec 11544 11294 11545
spec 11562 11505 11563
subst 11520 11522 11431 11559 11564
refl 11516
law 11566
subst 11519 11515 11431 11565 11567
+ 11329 11366
+ 11337 11533
= 11569 11570
spec 11544 11291 11545
spec 11571 11506 11572
subst 11514 11516 11432 11568 11573
+ 11311 11322
+ 11308 11575
+ 11332 11348
+ 11329 11577
= 11578 11533
= 11577 1
+ 11311 11321
+ 11291 11581
+ 11332 11347
+ 11337 11583
= 11584 11366
= 11583 1
+ 11311 11320
+ 11294 11587
+ 11332 11346
+ 11339 11589
= 11590 11373
= 11589 1
+ 11311 11300
+ 11298 11593
+ 11332 11345
+ 11342 11595
= 11596 11380
+ 11332 1
+ 1 11332
= 11598 11599
spec 15 11311 3086
spec 11600 11300 11601
refl 11594
law 11603
subst 11597 11593 11504 11602 11604
+ 11332 11380
+ 11342 11598
= 11606 11607
* 583 761
* 112 11609
* 17 11610
+ 11611 8
+ 11611 1
+ 5 11613
= 11612 11614
all 11615
spec 34 11311 3086
spec 11616 11298 11617
spec 11608 11300 11618
subst 11592 11594 11505 11605 11619
refl 11588
law 11621
subst 11591 11587 11505 11620 11622
+ 11332 11373
+ 11339 11598
= 11624 11625
spec 11616 11294 11617
spec 11626 11320 11627
subst 11586 11588 11506 11623 11628
refl 11582
law 11630
subst 11585 11581 11506 11629 11631
+ 11332 11366
+ 11337 11598
= 11633 11634
spec 11616 11291 11617
spec 11635 11321 11636
subst 11580 11582 11507 11632 11637
refl 11576
law 11639
subst 11579 11575 11507 11638 11640
+ 11333 1
+ 11329 11598
= 11642 11643
+ 11539 5
+ 11645 1
= 11646 11540
all 11647
spec 23 11308 3086
spec 11648 11311 11649
spec 11644 11322 11650
subst 11503 11576 11508 11641 11651
subst 11503 11508 11432 11574 11652
refl 11499
law 11654
subst 11502 11498 11432 11653 11655
+ 11334 1
+ 11325 11642
= 11657 11658
+ 11462 5
+ 11660 1
= 11661 11463
all 11662
spec 23 11305 3086
spec 11663 11312 11664
spec 11659 11322 11665
subst 11428 11499 11433 11656 11666
subst 11428 11433 11354 11497 11667
refl 11424
law 11669
subst 11427 11423 11354 11668 11670
+ 11335 1
+ 8352 11657
= 11672 11673
+ 11387 5
+ 11675 1
= 11676 11388
all 11677
spec 23 11302 3086
spec 11678 11313 11679
spec 11674 11322 11680
subst 11350 11424 11355 11671 11681
subst 11350 11355 11318 11422 11682
+ 11314 10620
+ 11335 10627
= 11685 11672
= 10627 1
+ 11291 11300
* 10430 11688
+ 11337 11345
* 10321 11690
= 11691 1
+ 11294 11298
+ 11688 11693
+ 11339 11342
+ 11690 11695
= 11696 1
+ 11300 11693
+ 11291 11698
+ 11345 11695
+ 11337 11700
= 11701 11366
= 11700 1
+ 11300 11298
+ 11294 11704
+ 11345 11342
+ 11339 11706
= 11707 11373
+ 1 11345
= 11382 11709
spec 15 11300 3086
spec 11710 11298 11711
refl 11705
law 11713
subst 11708 11704 11320 11712 11714
+ 11345 11373
+ 11339 11382
= 11716 11717
* 435 761
* 112 11719
* 17 11720
+ 11721 8
+ 11721 1
+ 5 11723
= 11722 11724
all 11725
spec 34 11300 3086
spec 11726 11294 11727
spec 11718 11298 11728
subst 11703 11705 11321 11715 11729
refl 11699
law 11731
subst 11702 11698 11321 11730 11732
+ 11690 1
+ 11337 11382
= 11734 11735
* 17 11292
+ 11737 5
+ 11738 1
+ 11737 8
= 11739 11740
all 11741
spec 23 11291 3086
spec 11742 11300 11743
spec 11736 11693 11744
subst 11697 11699 11322 11733 11745
* 51 11688
* 435 11688
+ 11747 11748
* 51 11690
* 583 11690
+ 11750 11751
= 11752 1
+ 11688 11748
+ 11690 11751
= 11755 11734
= 11751 1
* 435 11291
* 435 11300
+ 11758 11759
* 583 11337
* 583 11345
+ 11761 11762
= 11763 1
+ 11294 11759
+ 11339 11762
= 11766 11373
= 11762 1
* 435 11299
* 1 11769
* 583 11344
* 5 11771
= 11772 59
= 11771 1
* 435 10680
* 5 11775
* 583 11343
* 17 11777
= 11778 70
= 11777 1
* 11292 583
* 11309 1
* 127 8340
= 11782 11783
* 8386 1
* 435 59
= 11785 11786
all 11787
spec 86 112 3086
spec 11788 435 11789
spec 11784 583 11790
* 435 112
* 11792 583
* 583 127
* 11794 590
= 11795 9155
spec 8367 112 8368
refl 11793
law 11798
subst 11796 11792 11292 11797 11799
= 1 11795
* 11794 1
* 583 4389
= 11802 11803
spec 8404 112 8405
spec 11804 583 11805
subst 11801 11793 11775 11806 11799
subst 11780 11793 11781 11800 11807
subst 11780 11781 11296 11791 11808
refl 11776
law 11810
subst 11779 11775 11296 11809 11811
* 8373 10680
spec 8378 10680 8384
* 8386 10680
* 8388 11343
* 1 11343
= 11816 11817
refl 11815
law 11819
subst 11818 8386 8373 8392 11820
= 1 11816
spec 8399 10680 8406
subst 11822 11815 11769 11823 11820
subst 11774 11815 11813 11821 11824
subst 11774 11813 11776 11814 11825
subst 11774 11776 11297 11812 11826
refl 11770
law 11828
subst 11773 11769 11297 11827 11829
* 1 435
* 11831 11299
* 9175 1
* 5 8340
= 11833 11834
spec 86 1 3086
spec 85 435 11836
spec 11835 11299 11837
* 435 1
* 11839 11299
* 9183 11344
* 1 11344
= 11841 11842
spec 8367 1 8368
refl 11840
law 11845
subst 11843 11839 11831 11844 11846
= 1 11841
* 9183 1
* 583 59
= 11849 11850
spec 8404 1 8405
spec 11851 11299 11852
subst 11848 11840 11759 11853 11846
subst 11768 11840 11832 11847 11854
subst 11768 11832 11770 11838 11855
subst 11768 11770 11298 11830 11856
refl 11765
law 11858
subst 11767 11759 11298 11857 11859
+ 1 11762
= 11763 11861
= 11761 1
* 435 11290
* 1 11864
* 583 11336
* 5 11866
= 11867 59
= 11866 1
* 5 11792
* 17 11794
= 11871 70
refl 11870
law 11873
subst 11872 11792 11292 11797 11874
* 8373 112
spec 8378 112 8384
* 8386 112
* 8388 127
* 1 127
= 11879 11880
refl 11878
law 11882
subst 11881 8386 8373 8392 11883
= 1 11879
spec 8399 112 8406
subst 11885 11878 11864 11886 11883
subst 11869 11878 11876 11884 11887
subst 11869 11876 11870 11877 11888
subst 11869 11870 11293 11875 11889
refl 11865
law 11891
subst 11868 11864 11293 11890 11892
* 11831 11290
spec 11835 11290 11837
* 11839 11290
* 9183 11336
* 1 11336
= 11897 11898
refl 11896
law 11900
subst 11899 11839 11831 11844 11901
= 1 11897
spec 11851 11290 11852
subst 11903 11896 11758 11904 11901
subst 11863 11896 11894 11902 11905
subst 11863 11894 11865 11895 11906
subst 11863 11865 11294 11893 11907
refl 11760
law 11909
subst 11862 11758 11294 11908 11910
subst 11764 11765 11693 11860 11911
* 583 11366
+ 11761 8340
= 11913 11914
* 590 8
+ 8400 8339
= 11916 11917
all 11918
spec 74 435 3086
spec 11919 11291 11920
spec 11915 11300 11921
subst 11757 11760 11693 11912 11922
refl 11754
law 11924
subst 11756 11748 11693 11923 11925
+ 1 11751
= 11752 11927
= 11750 1
* 51 11291
* 51 11300
+ 11930 11931
* 51 11337
* 51 11345
+ 11933 11934
= 11935 1
+ 11291 11931
+ 11337 11934
= 11938 11366
spec 56 11300 3086
refl 11937
law 11941
subst 11939 11931 11300 11940 11942
+ 1 11934
= 11935 11944
spec 56 11291 3086
refl 11932
law 11947
subst 11945 11930 11291 11946 11948
subst 11936 11937 11688 11943 11949
* 51 11366
+ 11933 55
= 11951 11952
* 51 8
+ 233 55
= 11954 11955
all 11956
spec 74 51 3086
spec 11957 11291 11958
spec 11953 11300 11959
subst 11929 11932 11688 11950 11960
refl 11749
law 11962
subst 11928 11747 11688 11961 11963
subst 11753 11754 11694 11926 11964
spec 10824 11688 10825
subst 11692 11749 11694 11965 11966
subst 11692 11694 11322 11746 11967
* 10430 10619
* 10321 10626
= 11970 10822
= 10626 1
* 1 9175
+ 64 11973
* 11974 112
* 5 9177
+ 8356 11976
* 11977 127
= 11978 1
* 64 112
* 11973 112
+ 11980 11981
* 8356 127
* 11976 127
+ 11983 11984
= 11985 1
+ 11291 11981
+ 11337 11984
= 11988 11366
= 11984 1
* 9175 112
* 1 11991
* 9177 127
* 5 11993
= 11994 59
= 11993 1
* 5 8363
* 590 127
* 17 11998
= 11999 70
spec 9169 112 9170
refl 11997
law 12002
subst 12000 8363 10680 12001 12003
spec 9180 112 9181
subst 11996 11997 11299 12004 12005
refl 11992
law 12007
subst 11995 11991 11299 12006 12008
* 11976 1
* 5 9178
= 12010 12011
spec 85 9175 11836
spec 12012 112 12013
subst 11990 11992 11300 12009 12014
refl 11987
law 12016
subst 11989 11981 11300 12015 12017
+ 1 11984
= 11985 12019
* 8356 1
* 5 70
= 12021 12022
spec 85 5 11836
spec 12023 112 12024
refl 11982
law 12026
subst 12020 11980 11291 12025 12027
subst 11986 11987 11688 12018 12028
* 11977 1
+ 12021 12010
= 12030 12031
+ 8358 5
* 12033 1
+ 8422 59
= 12034 12035
all 12036
spec 80 64 3086
spec 12037 11973 12038
spec 12032 112 12039
subst 11979 11982 11688 12029 12040
= 10626 11880
= 10625 1
+ 5 9175
* 12044 1
+ 17 9177
* 12046 5
= 12047 1
+ 59 11833
* 9177 5
+ 69 12050
= 12051 1
+ 64 11833
+ 8356 12050
+ 8356 1
= 12054 12055
= 12050 1
* 5 8366
* 5 590
* 17 12059
= 12060 1
* 64 583
spec 12023 583 12024
* 69 590
= 12064 9155
* 1 17
= 70 12066
spec 66 5 3086
spec 12067 1 12068
refl 2353
law 12070
subst 12065 59 64 12069 12071
= 1 12064
spec 8382 1 8383
spec 84 583 12074
subst 12073 2353 12058 12075 12071
subst 12061 2353 12062 12072 12076
subst 12061 12062 11973 12063 12077
* 17 8400
= 12079 70
spec 9169 1 9170
refl 11834
law 12082
subst 12080 8340 8366 12081 12083
spec 9180 1 9181
subst 12057 11834 12058 12084 12085
subst 12057 12058 11973 12078 12086
refl 12053
law 12088
subst 12056 11833 11973 12087 12089
+ 1 12050
= 12051 12091
refl 12049
law 12093
subst 12092 59 64 12069 12094
subst 12052 12053 11974 12090 12095
* 12046 1
+ 70 9178
= 12097 12098
* 135 1
+ 324 59
= 12100 12101
all 12102
spec 80 5 3086
spec 12103 9175 12104
spec 12099 1 12105
subst 12048 12049 11974 12096 12106
= 10625 64
= 9487 1
* 10321 5
* 10384 17
= 12111 1
+ 233 9183
+ 10656 9185
= 12114 1
+ 5 9183
+ 17 9185
= 12117 25
refl 12116
law 12119
subst 12118 9183 9175 9188 12120
+ 1 9185
= 12114 12122
spec 56 5 3086
refl 12113
law 12125
subst 12123 233 5 12124 12126
subst 12115 12116 12044 12121 12127
spec 10858 5 10859
subst 12112 12113 12044 12128 12129
= 9487 12066
refl 973
law 12132
subst 12131 844 10321 10421 12133
subst 12109 12110 12044 12130 12134
refl 10618
law 12136
subst 12108 973 12044 12135 12137
subst 12043 12045 11974 12107 12138
subst 12042 10618 11974 12139 11285
subst 11972 11975 11688 12041 12140
refl 11969
law 12142
subst 11971 10619 11688 12141 12143
* 1 10626
= 10627 12145
refl 10620
law 12147
subst 12146 634 10430 10478 12148
subst 11687 11969 11689 12144 12149
subst 11687 11689 11322 11968 12150
refl 11684
law 12152
subst 11686 10620 11322 12151 12153
+ 1 10627
= 10628 12155
= 10624 1
+ 11302 11305
* 10321 12158
+ 8352 11325
* 10384 12160
= 12161 1
+ 12158 11312
+ 12160 1
+ 8352 11458
= 12164 12165
spec 11678 11305 11679
spec 12166 11312 12167
* 51 12158
* 583 12158
+ 12169 12170
* 51 12160
* 590 12160
+ 12172 12173
= 12174 1
+ 12158 12170
+ 12160 12173
= 12177 12164
= 12173 1
+ 11311 11308
spec 11600 11308 11601
* 583 11302
* 583 11305
+ 12182 12183
* 590 8352
* 590 11325
+ 12185 12186
= 12187 1
+ 11311 12183
+ 11332 12186
= 12190 11598
= 12186 1
* 583 11304
* 1 12193
* 590 11324
* 5 12195
= 12196 59
= 12195 1
* 583 11303
* 5 12199
* 590 11295
* 17 12201
= 12202 70
= 12201 1
* 583 435
* 127 12205
* 590 583
* 435 12207
= 12208 11839
spec 9169 435 9170
refl 12206
law 12211
subst 12209 12205 11295 12210 12212
* 11309 435
* 11330 1
* 435 8339
= 12215 12216
all 11851
spec 86 127 3086
spec 12218 583 12219
spec 12217 435 12220
* 11794 435
* 590 435
* 12223 583
= 12224 8366
spec 9169 127 9170
refl 12222
law 12227
subst 12225 11794 11309 12226 12228
= 1 12224
* 12223 1
* 590 11839
= 12231 12232
spec 9200 127 9201
spec 12233 435 12234
subst 12230 12222 12199 12235 12228
subst 12204 12222 12214 12229 12236
subst 12204 12214 12206 12221 12237
subst 12204 12206 11306 12213 12238
refl 12200
law 12240
subst 12203 12199 11306 12239 12241
* 9175 11303
spec 9180 11303 9181
* 9183 11303
* 9185 11295
* 1 11295
= 12246 12247
refl 12245
law 12249
subst 12248 9183 9175 9188 12250
= 1 12246
spec 9195 11303 9202
subst 12252 12245 12193 12253 12250
subst 12198 12245 12243 12251 12254
subst 12198 12243 12200 12244 12255
subst 12198 12200 11307 12242 12256
refl 12194
law 12258
subst 12197 12193 11307 12257 12259
* 8366 11304
* 12059 1
* 5 8339
= 12262 12263
spec 85 583 11836
spec 12264 11304 12265
* 8340 11304
* 8400 11324
* 1 11324
= 12268 12269
refl 12267
law 12271
subst 12270 8340 8366 12081 12272
= 1 12268
spec 9200 1 9201
spec 8403 11304 12275
subst 12274 12267 12183 12276 12272
subst 12192 12267 12261 12273 12277
subst 12192 12261 12194 12266 12278
subst 12192 12194 11308 12260 12279
refl 12189
law 12281
subst 12191 12183 11308 12280 12282
+ 1 12186
= 12187 12284
= 12185 1
* 583 11301
* 1 12287
* 590 8351
* 5 12289
= 12290 59
= 12289 1
* 5 11794
* 17 12223
= 12294 70
refl 12293
law 12296
subst 12295 11794 11309 12226 12297
* 9175 127
spec 9180 127 9181
* 9183 127
* 9185 435
= 12302 11831
refl 12301
law 12304
subst 12303 9183 9175 9188 12305
= 1 12302
spec 9195 127 9202
subst 12307 12301 12287 12308 12305
subst 12292 12301 12299 12306 12309
subst 12292 12299 12293 12300 12310
subst 12292 12293 11310 12298 12311
refl 12288
law 12313
subst 12291 12287 11310 12312 12314
* 8366 11301
spec 12264 11301 12265
* 8340 11301
* 8400 8351
* 1 8351
= 12319 12320
refl 12318
law 12322
subst 12321 8340 8366 12081 12323
= 1 12319
spec 8403 11301 12275
subst 12325 12318 12182 12326 12323
subst 12286 12318 12316 12324 12327
subst 12286 12316 12288 12317 12328
subst 12286 12288 11311 12315 12329
refl 12184
law 12331
subst 12285 12182 11311 12330 12332
subst 12188 12189 12180 12283 12333
* 590 11384
+ 12185 8339
= 12335 12336
* 761 8
* 761 1
+ 9196 12339
= 12338 12340
all 12341
spec 74 583 3086
spec 12342 11302 12343
spec 12337 11305 12344
subst 12179 12184 12180 12334 12345
subst 12179 12180 11312 12181 12346
refl 12176
law 12348
subst 12178 12170 11312 12347 12349
+ 1 12173
= 12174 12351
= 12172 1
* 51 11302
* 51 11305
+ 12354 12355
* 51 8352
* 51 11325
+ 12357 12358
= 12359 1
+ 11302 12355
+ 8352 12358
= 12362 11384
spec 56 11305 3086
refl 12361
law 12365
subst 12363 12355 11305 12364 12366
+ 1 12358
= 12359 12368
spec 56 11302 3086
refl 12356
law 12371
subst 12369 12354 11302 12370 12372
subst 12360 12361 12158 12367 12373
* 51 11384
+ 12357 55
= 12375 12376
spec 11957 11302 11958
spec 12377 11305 12378
subst 12353 12356 12158 12374 12379
refl 12171
law 12381
subst 12352 12169 12158 12380 12382
subst 12175 12176 12163 12350 12383
spec 10858 12158 10859
subst 12162 12171 12163 12384 12385
subst 12162 12163 11314 12168 12386
* 10321 10616
* 10384 10623
= 12389 10856
= 10623 1
* 1 8373
+ 64 12392
* 12393 127
+ 8356 9151
* 12395 435
= 12396 1
* 64 127
* 12392 127
+ 12398 12399
* 9151 435
+ 8421 12401
= 12402 1
+ 11302 12399
+ 8352 12401
= 12405 11384
= 12401 1
* 8373 127
* 1 12408
* 8375 435
* 5 12410
= 12411 59
= 12410 1
* 435 127
* 5 12414
* 17 12205
= 12416 70
spec 8367 127 8368
refl 12415
law 12419
subst 12417 12414 11303 12418 12420
spec 8378 127 8384
subst 12413 12415 11304 12421 12422
refl 12409
law 12424
subst 12412 12408 11304 12423 12425
* 9151 1
* 5 8376
= 12427 12428
spec 85 8373 11836
spec 12429 127 12430
subst 12407 12409 11305 12426 12431
refl 12404
law 12433
subst 12406 12399 11305 12432 12434
+ 1 12401
= 12402 12436
spec 12023 127 12024
refl 12400
law 12439
subst 12437 12398 11302 12438 12440
subst 12403 12404 12158 12435 12441
* 12395 1
+ 12021 12427
= 12443 12444
spec 12037 12392 12038
spec 12445 127 12446
subst 12397 12400 12158 12442 12447
= 10623 11831
= 10622 1
+ 1 11831
* 5 12451
* 17 12044
= 12453 1
* 5 11831
+ 59 12455
* 17 9175
+ 69 12457
= 12458 1
+ 64 12455
+ 8356 12457
= 12461 12055
= 12457 1
* 64 435
spec 12023 435 12024
= 8344 8366
refl 1539
law 12467
subst 12466 59 64 12069 12468
= 1 8344
spec 84 435 12074
subst 12470 1539 12455 12471 12468
subst 12463 1539 12464 12469 12472
subst 12463 12464 12392 12465 12473
refl 12460
law 12475
subst 12462 12455 12392 12474 12476
+ 1 12457
= 12458 12478
refl 12456
law 12480
subst 12479 59 64 12069 12481
subst 12459 12460 12393 12477 12482
* 112 8
+ 148 324
= 12484 12485
all 12486
spec 74 5 3086
spec 12487 1 12488
spec 72 11831 12489
subst 12454 12456 12393 12483 12490
= 10622 70
= 973 1
* 10430 1
= 12110 1
+ 55 11839
= 12113 1
+ 1 11839
= 12116 8
refl 12498
law 12500
subst 12499 11839 11831 11844 12501
+ 1 9183
= 12113 12503
spec 56 1 3086
refl 12496
law 12506
subst 12504 55 1 12505 12507
subst 12497 12498 12451 12502 12508
spec 10824 1 10825
subst 12495 12496 12451 12509 12510
= 973 64
refl 9484
law 12513
subst 12512 634 10430 10478 12514
subst 12493 12494 12451 12511 12515
refl 10615
law 12517
subst 12492 9484 12451 12516 12518
subst 12450 12452 12393 12491 12519
subst 12449 10615 12393 12520 11032
subst 12391 12394 12158 12448 12521
refl 12388
law 12523
subst 12390 10616 12158 12522 12524
* 1 10623
= 10624 12526
refl 10617
law 12528
subst 12527 844 10321 10421 12529
subst 12157 12388 12159 12525 12530
subst 12157 12159 11314 12387 12531
refl 10621
law 12533
subst 12156 10617 11314 12532 12534
subst 10629 11684 11323 12154 12535
subst 10629 11323 11318 11683 12536
subst 11319 10621 11318 12537 12534
* 5 11295
* 1 12539
+ 12540 11973
+ 12392 12541
+ 64 12542
+ 112 127
* 12543 12544
* 17 11326
* 5 12546
+ 12547 11976
+ 9151 12548
+ 8356 12549
+ 127 435
* 12550 12551
= 12552 1
+ 11291 11302
+ 12554 11353
+ 11337 8352
+ 12556 11358
= 12557 1
+ 12556 1
= 12559 11418
spec 11742 11302 11743
spec 12560 11353 12561
subst 12558 11363 11318 11416 12562
* 64 12544
* 12542 12544
+ 12564 12565
* 8356 12551
* 12549 12551
+ 12567 12568
= 12569 1
+ 12554 12565
+ 12556 12568
= 12572 12559
= 12568 1
+ 11294 11305
+ 12575 11430
+ 11339 11325
+ 12577 11435
= 12578 1
+ 12577 1
= 12580 11484
* 112 11330
* 17 12582
+ 12583 5
+ 12584 1
+ 12583 8
= 12585 12586
all 12587
spec 23 11294 3086
spec 12588 11305 12589
spec 12581 11430 12590
subst 12579 11447 11353 11482 12591
* 12392 12544
* 12541 12544
+ 12593 12594
* 9151 12551
* 12548 12551
+ 12596 12597
= 12598 1
+ 12575 12594
+ 12577 12597
= 12601 12580
= 12597 1
+ 11298 11308
+ 12604 11504
+ 11342 11329
+ 12606 11509
= 12607 1
+ 12606 1
= 12609 11552
* 435 11536
* 112 12611
* 17 12612
+ 12613 5
+ 12614 1
+ 12613 8
= 12615 12616
all 12617
spec 23 11298 3086
spec 12618 11308 12619
spec 12610 11504 12620
subst 12608 11528 11430 11550 12621
* 12540 12544
* 11973 12544
+ 12623 12624
* 12547 12551
* 11976 12551
+ 12626 12627
= 12628 1
+ 12604 12624
+ 12606 12627
= 12631 12609
= 12627 1
* 11973 127
+ 11981 12634
* 11976 435
+ 11984 12636
= 12637 1
+ 11300 12634
+ 11345 12636
= 12640 11382
= 12636 1
* 1 12299
* 9177 435
* 5 12644
= 12645 59
= 12644 1
subst 12647 12293 11310 12298 12300
refl 12643
law 12649
subst 12646 12299 11310 12648 12650
spec 12012 127 12013
subst 12642 12643 11311 12651 12652
refl 12639
law 12654
subst 12641 12634 11311 12653 12655
+ 1 12636
= 12637 12657
refl 12635
law 12659
subst 12658 11981 11300 12015 12660
subst 12638 12639 11504 12656 12661
* 11976 128
+ 11984 12010
= 12663 12664
* 112 761
* 17 12666
* 12667 8
* 12667 5
* 12667 1
+ 12669 12670
= 12668 12671
all 12672
spec 74 11973 3086
spec 12673 112 12674
spec 12665 127 12675
subst 12633 12635 11504 12662 12676
refl 12630
law 12678
subst 12632 12624 11504 12677 12679
+ 1 12627
= 12628 12681
= 12626 1
* 12540 112
* 12540 127
+ 12684 12685
* 12547 127
* 12547 435
+ 12687 12688
= 12689 1
+ 11298 12685
+ 11342 12688
= 12692 11380
= 12688 1
* 12539 127
* 1 12695
* 12546 435
* 5 12697
= 12698 59
= 12697 1
* 11295 127
* 5 12701
* 11326 435
* 17 12703
= 12704 70
= 12703 1
* 435 11309
* 583 11330
= 12708 1
* 11303 583
* 11295 1
* 435 8340
= 12711 12712
spec 12218 435 12219
spec 12713 583 12714
* 12414 583
* 12205 590
= 12717 9155
refl 12716
law 12719
subst 12718 12414 11303 12418 12720
= 1 12717
* 12205 1
* 583 11839
= 12723 12724
spec 8404 127 8405
spec 12725 583 12726
subst 12722 12716 12707 12727 12720
subst 12709 12716 12710 12721 12728
subst 12709 12710 11306 12715 12729
* 435 11794
* 583 12223
= 12732 8340
refl 12731
law 12734
subst 12733 11794 11309 12226 12735
* 11326 1
* 583 8339
= 12737 12738
spec 8404 583 8405
spec 12739 127 12740
subst 12706 12731 12707 12736 12741
subst 12706 12707 11306 12730 12742
refl 12702
law 12744
subst 12705 12701 11306 12743 12745
* 12546 1
* 17 12737
= 12747 12748
spec 8382 11295 8383
spec 12749 127 12750
subst 12700 12702 11307 12746 12751
refl 12696
law 12753
subst 12699 12695 11307 12752 12754
* 12547 1
* 5 12747
= 12756 12757
spec 85 12539 11836
spec 12758 127 12759
subst 12694 12696 11308 12755 12760
refl 12691
law 12762
subst 12693 12685 11308 12761 12763
+ 1 12688
= 12689 12765
= 12687 1
* 12539 112
* 1 12768
* 12546 127
* 5 12770
= 12771 59
= 12770 1
* 11295 112
* 5 12774
* 11326 127
* 17 12776
= 12777 70
= 12776 1
* 435 8363
* 583 11998
= 12781 8340
refl 12780
law 12783
subst 12782 8363 10680 12001 12784
spec 12739 112 12740
subst 12779 12780 11775 12785 12786
subst 12779 11775 11296 11809 12787
refl 12775
law 12789
subst 12778 12774 11296 12788 12790
spec 12749 112 12750
subst 12773 12775 11297 12791 12792
refl 12769
law 12794
subst 12772 12768 11297 12793 12795
spec 12758 112 12759
subst 12767 12769 11298 12796 12797
refl 12686
law 12799
subst 12766 12684 11298 12798 12800
subst 12690 12691 12604 12764 12801
* 12547 128
+ 12687 12756
= 12803 12804
* 112 11536
* 17 12806
* 12807 8
* 12807 5
* 12807 1
+ 12809 12810
= 12808 12811
all 12812
spec 74 12540 3086
spec 12813 112 12814
spec 12805 127 12815
subst 12683 12686 12604 12802 12816
refl 12625
law 12818
subst 12682 12623 12604 12817 12819
subst 12629 12630 12605 12680 12820
* 12548 1
+ 12756 12010
= 12822 12823
+ 12807 5
* 12825 1
+ 12810 59
= 12826 12827
all 12828
spec 80 12540 3086
spec 12829 11973 12830
spec 12824 12544 12831
subst 12603 12625 12605 12821 12832
subst 12603 12605 11430 12622 12833
refl 12600
law 12835
subst 12602 12594 11430 12834 12836
+ 1 12597
= 12598 12838
= 12596 1
* 12392 112
+ 12841 12399
* 9151 127
+ 12843 12401
= 12844 1
+ 11294 12399
+ 11339 12401
= 12847 11373
refl 12846
law 12849
subst 12848 12399 11305 12432 12850
= 12844 12436
= 12843 1
* 1 11876
* 8375 127
* 5 12855
= 12856 59
= 12855 1
subst 12858 11870 11293 11875 11877
refl 12854
law 12860
subst 12857 11876 11293 12859 12861
spec 12429 112 12430
subst 12853 12854 11294 12862 12863
refl 12842
law 12865
subst 12852 12841 11294 12864 12866
subst 12845 12846 12575 12851 12867
* 9151 128
+ 12843 12427
= 12869 12870
* 17 10749
* 12872 8
* 12872 5
* 12872 1
+ 12874 12875
= 12873 12876
all 12877
spec 74 12392 3086
spec 12878 112 12879
spec 12871 127 12880
subst 12840 12842 12575 12868 12881
refl 12595
law 12883
subst 12839 12593 12575 12882 12884
subst 12599 12600 12576 12837 12885
* 12549 1
+ 12427 12822
= 12887 12888
+ 12872 5
* 12890 1
+ 12875 59
= 12891 12892
all 12893
spec 80 12392 3086
spec 12894 12541 12895
spec 12889 12544 12896
subst 12574 12595 12576 12886 12897
subst 12574 12576 11353 12592 12898
refl 12571
law 12900
subst 12573 12565 11353 12899 12901
+ 1 12568
= 12569 12903
= 12567 1
+ 11980 12398
+ 11983 8421
= 12907 1
+ 11291 12398
+ 11337 8421
= 12910 11366
refl 12909
law 12912
subst 12911 12398 11302 12438 12913
+ 1 8421
= 12907 12915
refl 12906
law 12917
subst 12916 11980 11291 12025 12918
subst 12908 12909 12554 12914 12919
* 8356 128
+ 11983 12021
= 12921 12922
* 8358 8
* 8358 5
+ 12925 8422
= 12924 12926
all 12927
spec 74 64 3086
spec 12928 112 12929
spec 12923 127 12930
subst 12905 12906 12554 12920 12931
refl 12566
law 12933
subst 12904 12564 12554 12932 12934
subst 12570 12571 12555 12902 12935
* 12550 1
+ 12021 12887
= 12937 12938
spec 12037 12542 12038
spec 12939 12544 12940
subst 12553 12566 12555 12936 12941
subst 12553 12555 11318 12563 12942
* 12543 892
* 12550 1686
= 12945 12937
+ 1 435
= 2145 12947
spec 15 127 3086
spec 12948 112 12949
refl 12944
law 12951
subst 12946 892 12544 12950 12952
* 1 1686
= 10613 12954
= 10612 1
* 12044 12451
* 12046 12044
= 12958 1
+ 12393 12541
+ 12395 1
+ 9151 1
+ 8356 12962
= 12961 12963
+ 12033 1
+ 8358 8
= 12965 12966
all 12967
spec 23 64 3086
spec 12968 12392 12969
spec 12964 12541 12970
* 9175 12451
+ 12452 12972
* 9177 12044
+ 12453 12974
= 12975 1
+ 12393 12972
+ 12395 12974
= 12978 12961
= 12974 1
+ 11973 12540
+ 11976 1
+ 1 11976
= 12982 12983
spec 15 11973 3086
spec 12984 12540 12985
* 9175 11831
+ 11833 12987
* 9177 9175
+ 12050 12989
= 12990 1
+ 11973 12987
+ 11976 12989
= 12993 12982
= 12989 1
* 5 12247
* 5 11326
* 17 12997
= 12998 1
* 64 11295
spec 12023 11295 12024
* 59 11295
* 69 11326
* 1 11326
= 13003 13004
refl 13002
law 13006
subst 13005 59 64 12069 13007
= 1 13003
spec 84 11295 12074
subst 13009 13002 12996 13010 13007
subst 12999 13002 13000 13008 13011
subst 12999 13000 12540 13001 13012
* 583 11831
* 5 13014
* 590 9175
* 17 13016
= 13017 70
= 13016 1
* 1 12205
* 5 12207
= 13021 59
refl 13020
law 13023
subst 13022 12205 11295 12210 13024
* 8366 435
spec 12264 435 12265
* 8340 435
* 8400 583
= 13029 8366
refl 13028
law 13031
subst 13030 8340 8366 12081 13032
= 1 13029
spec 8403 435 12275
subst 13034 13028 13014 13035 13032
subst 13019 13028 13026 13033 13036
subst 13019 13026 13020 13027 13037
subst 13019 13020 12247 13025 13038
refl 13015
law 13040
subst 13018 13014 12247 13039 13041
spec 9180 11831 9181
subst 12995 13015 12996 13042 13043
subst 12995 12996 12540 13013 13044
refl 12992
law 13046
subst 12994 12987 12540 13045 13047
+ 1 12989
= 12990 13049
refl 12988
law 13051
subst 13050 11833 11973 12087 13052
subst 12991 12992 12981 13048 13053
* 9177 8
+ 12050 9178
= 13055 13056
* 12666 8
* 12666 5
* 12666 1
+ 13059 13060
= 13058 13061
all 13062
spec 74 9175 3086
spec 13063 1 13064
spec 13057 11831 13065
subst 12980 12988 12981 13054 13066
subst 12980 12981 12541 12986 13067
refl 12977
law 13069
subst 12979 12972 12541 13068 13070
+ 1 12974
= 12975 13072
refl 12973
law 13074
subst 13073 12452 12393 12491 13075
subst 12976 12977 12960 13071 13076
spec 12099 12451 12105
subst 12959 12973 12960 13077 13078
subst 12959 12960 12543 12971 13079
* 12044 9484
* 12046 973
= 13082 12097
refl 13081
law 13084
subst 13083 9484 12451 12516 13085
* 1 973
= 10612 13087
refl 9485
law 13089
subst 13088 973 12044 12135 13090
subst 12956 13081 12957 13086 13091
subst 12956 12957 12543 13080 13092
refl 9486
law 13094
subst 12955 9485 12543 13093 13095
subst 10614 12944 12545 12953 13096
subst 10614 12545 11318 12943 13097
subst 10614 11318 10621 12538 13098
subst 10614 10621 9487 11289 13099
mp 9488 10611 13100
mp 9483 3086 13101
intro 13102
gen 13103
mp 8259 8260 13104
intro 13105
dne 13106
mp 9452 3086 13107
intro 13108
gen 13109
mp 8259 8260 13110
intro 13111
dne 13112
mp 9421 3086 13113
intro 13114
gen 13115
mp 8259 8260 13116
intro 13117
dne 13118
intro 13119
intro 13120
intro 13121
gen 13122
gen 13123
gen 13124
gen 13125
gen 13126
mp 1724 9396 13127
intro 13128
mp 1211 3086 3086
intro 13130
intro 13131
mp 1213 3086 13132
intro 13133
dne 13134
spec 1106 112 3086
mp 1034 13136 3086
intro 13137
mp 1108 13135 13138
= 8348 112
= 8349 127
* 4301 590
= 13142 435
* 12414 761
= 13144 583
* 12205 794
= 13146 1
= 1 590
= 5234 1122
imp 13149 89
all 13150
imp 13151 89
+ 1127 794
= 17 13153
imp 13154 89
all 13155
imp 13156 89
imp 13157 89
imp 13152 13158
imp 13159 89
imp 13160 89
imp 1118 13161
imp 13162 89
imp 13163 89
imp 247 13164
imp 13165 89
imp 13166 89
all 13167
imp 13168 89
imp 13169 89
all 13170
imp 13171 89
= 5308 3277
imp 13173 89
all 13174
imp 13175 89
+ 3282 894
= 17 13177
imp 13178 89
all 13179
imp 13180 89
imp 13181 89
imp 13176 13182
imp 13183 89
imp 13184 89
imp 3274 13185
imp 13186 89
imp 13187 89
imp 247 13188
imp 13189 89
imp 13190 89
all 13191
imp 13192 89
imp 13193 89
all 13194
imp 13195 89
= 736 3277
imp 13197 89
all 13198
imp 13199 89
+ 3282 112
= 17 13201
imp 13202 89
all 13203
imp 13204 89
imp 13205 89
imp 13200 13206
imp 13207 89
imp 13208 89
imp 3274 13209
imp 13210 89
imp 13211 89
imp 247 13212
imp 13213 89
imp 13214 89
all 13215
imp 13216 89
imp 13217 89
all 13218
imp 13219 89
= 590 1
imp 13220 13221
imp 13196 13222
= 736 3914
imp 13224 89
all 13225
imp 13226 89
+ 3919 112
= 17 13228
imp 13229 89
all 13230
imp 13231 89
imp 13232 89
imp 13227 13233
imp 13234 89
imp 13235 89
imp 3911 13236
imp 13237 89
imp 13238 89
imp 247 13239
imp 13240 89
imp 13241 89
all 13242
imp 13243 89
imp 13244 89
all 13245
imp 13246 89
imp 13247 104
imp 3939 13248
all 13249
spec 1441 894 3086
spec 13250 583 13251
spec 13223 17 13252
mp 13172 13253 3086
mp 1147 13254 3086
refl 583
law 13256
subst 13148 583 17 13255 13257
* 11831 794
= 13259 112
= 1 583
= 5167 1159
imp 13262 89
all 13263
imp 13264 89
+ 1164 761
= 17 13266
imp 13267 89
all 13268
imp 13269 89
imp 13270 89
imp 13265 13271
imp 13272 89
imp 13273 89
imp 1155 13274
imp 13275 89
imp 13276 89
imp 247 13277
imp 13278 89
imp 13279 89
all 13280
imp 13281 89
imp 13282 89
all 13283
imp 13284 89
= 736 1122
imp 13286 89
all 13287
imp 13288 89
+ 1127 112
= 17 13290
imp 13291 89
all 13292
imp 13293 89
imp 13294 89
imp 13289 13295
imp 13296 89
imp 13297 89
imp 1118 13298
imp 13299 89
imp 13300 89
imp 247 13301
imp 13302 89
imp 13303 89
all 13304
imp 13305 89
imp 13306 89
all 13307
imp 13308 89
= 583 1
imp 13309 13310
imp 13172 13311
imp 13220 104
imp 3302 13313
all 13314
spec 1441 794 3086
spec 13315 435 13316
spec 13312 5 13317
mp 13285 13318 3086
mp 1184 13319 3086
refl 435
law 13321
subst 13261 435 5 13320 13322
* 70 794
= 13324 112
= 1 435
= 1097 1513
imp 13327 89
all 13328
imp 13329 89
+ 1518 590
= 17 13331
imp 13332 89
all 13333
imp 13334 89
imp 13335 89
imp 13330 13336
imp 13337 89
imp 13338 89
imp 1510 13339
imp 13340 89
imp 13341 89
imp 247 13342
imp 13343 89
imp 13344 89
all 13345
imp 13346 89
imp 13347 89
all 13348
imp 13349 89
= 5167 1478
imp 13351 89
all 13352
imp 13353 89
+ 1483 761
= 17 13355
imp 13356 89
all 13357
imp 13358 89
imp 13359 89
imp 13354 13360
imp 13361 89
imp 13362 89
imp 1475 13363
imp 13364 89
imp 13365 89
imp 247 13366
imp 13367 89
imp 13368 89
all 13369
imp 13370 89
imp 13371 89
all 13372
imp 13373 89
imp 10515 4300
imp 13374 13375
= 736 1159
imp 13377 89
all 13378
imp 13379 89
+ 1164 112
= 17 13381
imp 13382 89
all 13383
imp 13384 89
imp 13385 89
imp 13380 13386
imp 13387 89
imp 13388 89
imp 1155 13389
imp 13390 89
imp 13391 89
imp 247 13392
imp 13393 89
imp 13394 89
all 13395
imp 13396 89
imp 13397 89
all 13398
imp 13399 89
imp 13400 104
imp 1184 13401
all 13402
spec 1441 590 3086
spec 13403 127 13404
spec 13376 1 13405
mp 13350 13406 3086
imp 582 286
all 13408
all 13409
* 369 5
s 13411
= 633 13412
imp 13413 89
all 13414
imp 13415 89
* 1 13412
+ 13417 127
= 17 13418
imp 13419 89
all 13420
imp 13421 89
imp 13422 89
imp 13416 13423
imp 13424 89
imp 13425 89
imp 13410 13426
imp 13427 89
imp 13428 89
imp 247 13429
imp 13430 89
imp 13431 89
all 13432
imp 13433 89
imp 13434 89
all 13435
imp 13436 89
+ 794 590
= 1109 13438
+ 1 761
= 3494 13440
= 127 761
imp 13441 13442
= 12947 13
= 435 5
imp 13444 13445
all 13446
spec 46 112 3086
spec 13447 590 13448
spec 13443 794 13449
= 3816 1
+ 894 761
= 1 13452
refl 13438
law 13454
subst 13453 13438 894 3086 13455
subst 13451 894 13438 13456 3086
mp 13439 13450 13457
subst 13437 112 590 13458 3086
mp 4377 13407 13459
refl 127
law 13461
subst 13326 127 1 13460 13462
subst 13325 1 127 13463 3086
subst 13260 5 435 13323 13464
subst 13147 17 583 13258 13465
intro 13466
mp 1186 3086 3086
intro 13468
intro 13469
mp 1188 3086 13470
intro 13471
dne 13472
mp 1186 13467 13473
intro 13474
mp 999 3086 3086
intro 13476
intro 13477
mp 1188 3086 13478
intro 13479
dne 13480
mp 999 13475 13481
intro 13482
mp 1189 3086 3086
intro 13484
intro 13485
mp 1191 3086 13486
intro 13487
dne 13488
mp 1189 13483 13489
intro 13490
mp 1184 3086 3086
intro 13492
intro 13493
mp 1191 3086 13494
intro 13495
dne 13496
mp 1184 13491 13497
intro 13498
mp 1192 3086 3086
intro 13500
intro 13501
mp 1194 3086 13502
intro 13503
dne 13504
mp 1192 13499 13505
intro 13506
mp 1147 3086 3086
intro 13508
intro 13509
mp 1194 3086 13510
intro 13511
dne 13512
mp 1147 13507 13513
intro 13514
mp 1195 3086 3086
intro 13516
intro 13517
mp 1197 3086 13518
intro 13519
dne 13520
mp 1195 13515 13521
intro 13522
mp 1110 3086 3086
intro 13524
intro 13525
mp 1197 3086 13526
intro 13527
dne 13528
mp 1110 13523 13529
intro 13530
mp 1198 13531 3086
mp 13145 3086 13532
intro 13533
gen 13534
mp 1200 3086 13535
intro 13536
dne 13537
mp 13143 3086 13538
intro 13539
gen 13540
mp 1203 3086 13541
intro 13542
dne 13543
mp 13141 3086 13544
intro 13545
gen 13546
mp 1206 3086 13547
intro 13548
dne 13549
mp 13140 3086 13550
intro 13551
gen 13552
mp 1209 13139 13553
intro 13554
dne 13555
intro 13556
intro 13557
intro 13558
intro 13559
intro 13560
gen 13561
gen 13562
gen 13563
gen 13564
gen 13565
gen 13566
gen 13567
mp 1454 13129 13568
intro 13569
= 633 9305
imp 13571 89
all 13572
imp 13573 89
+ 9310 127
= 17 13575
imp 13576 89
all 13577
imp 13578 89
imp 13579 89
imp 13574 13580
imp 13581 89
imp 13582 89
imp 9303 13583
imp 13584 89
imp 13585 89
imp 247 13586
imp 13587 89
imp 13588 89
all 13589
imp 13590 89
imp 13591 89
all 13592
imp 13593 89
imp 9330 104
imp 13594 13595
all 13596
all 13597
imp 1441 13598
all 13599
imp 1341 104
imp 1282 13601
all 13602
all 13603
ind 1441
spec 1343 5 3086
mp 1282 13606 3086
subst 2888 51 1 9291 13607
intro 13608
intro 13609
gen 13610
gen 13611
mp 13604 13605 13612
= 17 374
imp 13614 89
imp 999 13615
imp 13616 89
imp 13617 89
all 13618
= 169 903
imp 13620 89
all 13621
imp 13622 89
imp 13623 286
all 13624
all 13625
* 6241 5
s 13627
= 736 13628
imp 13629 89
all 13630
imp 13631 89
* 1 13628
+ 13633 112
= 17 13634
imp 13635 89
all 13636
imp 13637 89
imp 13638 89
imp 13632 13639
imp 13640 89
imp 13641 89
imp 13626 13642
imp 13643 89
imp 13644 89
imp 247 13645
imp 13646 89
imp 13647 89
all 13648
imp 13649 89
imp 13650 89
all 13651
imp 13652 89
= 5 642
imp 13654 89
imp 8309 13655
imp 13656 89
imp 13657 89
all 13658
imp 13659 89
imp 13653 13660
spec 1412 17 3086
spec 13661 5 13662
mp 13594 13663 3086
= 17 642
imp 13665 89
imp 8309 13666
imp 13667 89
imp 13668 89
all 13669
= 633 13628
imp 13671 89
all 13672
imp 13673 89
+ 13633 127
= 17 13675
imp 13676 89
all 13677
imp 13678 89
imp 13679 89
imp 13674 13680
imp 13681 89
imp 13682 89
imp 13626 13683
imp 13684 89
imp 13685 89
imp 247 13686
imp 13687 89
imp 13688 89
all 13689
imp 13690 89
imp 13691 89
all 13692
imp 13693 89
= 169 1043
imp 13695 89
all 13696
imp 13697 89
imp 13698 286
all 13699
all 13700
* 6601 5
s 13702
= 736 13703
imp 13704 89
all 13705
imp 13706 89
* 1 13703
+ 13708 112
= 17 13709
imp 13710 89
all 13711
imp 13712 89
imp 13713 89
imp 13707 13714
imp 13715 89
imp 13716 89
imp 13701 13717
imp 13718 89
imp 13719 89
imp 247 13720
imp 13721 89
imp 13722 89
all 13723
imp 13724 89
imp 13725 89
all 13726
imp 13727 89
= 5 9484
imp 13729 89
imp 8257 13730
imp 13731 89
imp 13732 89
all 13733
imp 13734 89
imp 13728 13735
spec 1412 112 3086
spec 13736 5 13737
mp 13694 13738 3086
= 10631 1
mp 13665 3086 3086
intro 13741
intro 13742
mp 13667 3086 13743
intro 13744
dne 13745
subst 5166 17 642 13746 5582
= 10631 9484
imp 8257 2888
imp 930 13749
imp 4351 104
imp 1820 13751
all 13752
spec 13753 5 3086
spec 13750 1 13754
= 112 639
imp 13756 89
imp 965 13757
intro 3727
intro 13759
mp 13758 3086 13760
intro 13761
dne 13762
mp 965 13755 13763
mp 8309 3086 3086
intro 13765
intro 13766
mp 13667 3086 13767
intro 13768
dne 13769
mp 8309 13764 13770
refl 639
law 13772
subst 13748 5 1 13771 13773
subst 13740 642 17 13747 13774
mp 13756 3086 3086
intro 13776
intro 13777
mp 13758 3086 13778
intro 13779
dne 13780
subst 5165 639 17 13775 13781
mp 5164 3086 13782
intro 13783
gen 13784
mp 13670 13739 13785
intro 13786
dne 13787
mp 37 3086 13788
intro 13789
gen 13790
mp 13619 13664 13791
intro 13792
dne 13793
intro 13794
intro 13795
gen 13796
gen 13797
intro 13798
gen 13799
mp 13600 13613 13800
mp 1442 13570 13801
intro 13802
imp 13619 89
= 112 642
imp 13805 89
imp 8309 13806
imp 13807 89
imp 13808 89
all 13809
imp 13810 89
s 10631
= 7 13812
imp 13813 89
all 13814
imp 13815 89
* 1 13812
+ 13817 5
= 112 13818
imp 13819 89
all 13820
imp 13821 89
imp 13822 89
imp 13816 13823
imp 13824 89
imp 13825 89
all 13826
= 435 259
imp 13828 89
all 13829
imp 13830 89
imp 13831 89
imp 257 13832
imp 13833 89
imp 13834 89
all 13835
imp 13836 89
all 13837
spec 406 5 3086
spec 13838 1 13839
spec 404 112 13840
= 127 9484
imp 13842 89
imp 8257 13843
imp 13844 89
imp 13845 89
all 13846
imp 13847 89
spec 13846 1 3086
= 127 240
imp 13850 89
all 13851
imp 13852 89
imp 13853 89
imp 238 13854
imp 13855 89
= 583 259
imp 13857 89
all 13858
imp 13859 89
imp 13860 89
imp 257 13861
imp 13862 89
= 583 278
imp 13864 89
all 13865
imp 13866 89
imp 13867 89
imp 276 13868
imp 13869 89
imp 13863 13870
imp 969 13871
all 13872
all 13873
= 169 974
imp 13875 89
all 13876
imp 13877 89
+ 979 17
= 127 13879
imp 13880 89
all 13881
imp 13882 89
imp 13883 89
imp 13878 13884
imp 13885 89
imp 13886 89
imp 13874 13887
imp 13888 89
imp 13889 89
imp 13856 13890
imp 13891 89
imp 13892 89
all 13893
imp 13894 89
spec 8307 17 3086
s 10656
= 232 13897
imp 13898 89
all 13899
imp 13900 89
* 1 13897
+ 13902 51
= 112 13903
imp 13904 89
all 13905
imp 13906 89
imp 13907 89
imp 13901 13908
imp 13909 89
* 270 127
s 13911
= 269 13912
imp 13913 89
all 13914
imp 13915 89
* 1 13912
+ 13917 267
= 435 13918
imp 13919 89
all 13920
imp 13921 89
imp 13922 89
imp 13916 13923
imp 13924 89
imp 818 13925
imp 1372 13926
all 13927
all 13928
imp 13929 13826
imp 13930 89
imp 13931 89
imp 13910 13932
imp 13933 89
spec 13893 5 3086
mp 13910 3086 3086
= 7 455
imp 13937 89
all 13938
imp 13939 89
* 1 455
+ 13941 5
= 583 13942
imp 13943 89
all 13944
imp 13945 89
imp 13946 89
imp 13940 13947
imp 13948 89
+ 13412 1
* 5842 435
s 13951
= 13950 13952
imp 13953 89
all 13954
imp 13955 89
* 1 13952
+ 13957 13411
= 583 13958
imp 13959 89
all 13960
imp 13961 89
imp 13962 89
imp 13956 13963
imp 13964 89
imp 13949 13965
imp 6747 13966
* 270 583
s 13968
= 269 13969
imp 13970 89
all 13971
imp 13972 89
* 1 13969
+ 13974 267
= 590 13975
imp 13976 89
all 13977
imp 13978 89
imp 13979 89
imp 13973 13980
imp 13981 89
imp 599 13982
imp 13698 13983
all 13984
spec 13985 5 3086
spec 13967 1 13986
= 2451 938
imp 13988 89
all 13989
imp 13990 89
= 736 5
imp 13992 89
all 13993
imp 13994 89
imp 3265 13995
imp 6714 13996
imp 108 6959
imp 6082 13998
all 13999
spec 125 6 3086
spec 14000 583 14001
spec 13997 844 14002
mp 1372 14003 3086
spec 102 583 3086
mp 13991 14004 14005
mp 9300 13987 14006
mp 818 14007 3086
intro 14008
intro 14009
gen 14010
gen 14011
mp 13929 3086 14012
mp 13825 14013 3086
intro 14014
mp 13931 13936 14015
intro 14016
mp 13934 13935 14017
intro 14018
mp 13895 13896 14019
intro 14020
mp 8309 3086 14021
+ 1377 1
* 1643 17
s 14024
= 14023 14025
imp 14026 89
all 14027
imp 14028 89
* 1 14025
+ 14030 1376
= 112 14031
imp 14032 89
all 14033
imp 14034 89
imp 14035 89
imp 14029 14036
imp 14037 89
= 633 14025
imp 14039 89
all 14040
imp 14041 89
+ 14030 127
= 112 14043
imp 14044 89
all 14045
imp 14046 89
imp 14047 89
imp 14042 14048
imp 14049 89
* 6241 112
s 14051
= 902 14052
imp 14053 89
all 14054
imp 14055 89
* 1 14052
+ 14057 435
= 127 14058
imp 14059 89
all 14060
imp 14061 89
imp 14062 89
imp 14056 14063
imp 14064 89
= 7 14052
imp 14066 89
all 14067
imp 14068 89
+ 14057 5
= 127 14070
imp 14071 89
all 14072
imp 14073 89
imp 14074 89
imp 14069 14075
imp 14076 89
imp 14077 5165
imp 14065 14078
* 6601 127
s 14080
= 169 14081
imp 14082 89
all 14083
imp 14084 89
* 1 14081
+ 14086 17
= 435 14087
imp 14088 89
all 14089
imp 14090 89
imp 14091 89
imp 14085 14092
imp 14093 89
= 7 14081
imp 14095 89
all 14096
imp 14097 89
+ 14086 5
= 435 14099
imp 14100 89
all 14101
imp 14102 89
imp 14103 89
imp 14098 14104
imp 14105 89
imp 14106 104
imp 14094 14107
all 14108
= 169 455
imp 14110 89
all 14111
imp 14112 89
+ 13941 17
= 583 14114
imp 14115 89
all 14116
imp 14117 89
imp 14118 89
imp 14113 14119
imp 14120 89
imp 13949 104
imp 14121 14122
all 14123
all 14124
= 590 533
imp 14126 89
all 14127
imp 14128 89
imp 14129 89
imp 531 14130
imp 14131 89
= 590 688
imp 14133 89
all 14134
imp 14135 89
imp 14136 89
imp 687 14137
imp 14138 89
imp 14139 104
imp 14132 14140
all 14141
all 14142
all 14143
spec 701 17 3086
spec 14144 5 14145
spec 14125 632 14146
spec 14109 112 14147
spec 14079 642 14148
mp 14050 14149 3086
= 902 634
imp 14151 89
all 14152
imp 14153 89
= 2139 844
imp 14155 89
all 14156
imp 14157 89
s 10634
= 7 14159
imp 14160 89
all 14161
imp 14162 89
* 1 14159
+ 14164 5
= 127 14165
imp 14166 89
all 14167
imp 14168 89
imp 14169 89
imp 14163 14170
imp 14171 89
+ 974 1
= 14173 14052
imp 14174 89
all 14175
imp 14176 89
+ 14057 973
= 127 14178
imp 14179 89
all 14180
imp 14181 89
imp 14182 89
imp 14177 14183
imp 14184 89
imp 14172 14185
imp 14158 14186
imp 9300 13926
all 14188
spec 14189 127 3086
spec 14187 1 14190
spec 92 632 3086
mp 14154 14191 14192
mp 13825 14193 3086
mp 14038 14150 14194
mp 13805 14022 14195
intro 14196
mp 13808 13849 14197
intro 14198
mp 13848 3086 14199
intro 14200
gen 14201
mp 13827 13841 14202
intro 14203
dne 14204
intro 14205
mp 1356 3086 3086
intro 14207
intro 14208
mp 1358 3086 14209
intro 14210
dne 14211
mp 1356 14206 14212
intro 14213
mp 851 3086 3086
intro 14215
intro 14216
mp 1358 3086 14217
intro 14218
dne 14219
mp 851 14214 14220
intro 14221
mp 1359 3086 3086
intro 14223
intro 14224
mp 1361 3086 14225
intro 14226
dne 14227
mp 1359 14222 14228
intro 14229
mp 247 3086 3086
intro 14231
intro 14232
mp 1361 3086 14233
intro 14234
dne 14235
mp 247 14230 14236
intro 14237
mp 1362 14238 3086
mp 13811 3086 14239
intro 14240
gen 14241
mp 1364 3086 14242
intro 14243
dne 14244
mp 13804 3086 14245
intro 14246
gen 14247
mp 1367 3086 14248
intro 14249
dne 14250
intro 14251
gen 14252
gen 14253
mp 1413 13803 14254
intro 14255
= 5 51
= 17 51
= 633 13897
imp 14259 89
all 14260
imp 14261 89
+ 13902 127
= 112 14263
imp 14264 89
all 14265
imp 14266 89
imp 14267 89
imp 14262 14268
imp 14269 89
= 7 13897
imp 14271 89
all 14272
imp 14273 89
+ 13902 5
= 112 14275
imp 14276 89
all 14277
imp 14278 89
imp 14279 89
imp 14274 14280
imp 14281 89
imp 14282 4614
imp 14270 14283
s 10659
= 169 14285
imp 14286 89
all 14287
imp 14288 89
* 1 14285
+ 14290 17
= 127 14291
imp 14292 89
all 14293
imp 14294 89
imp 14295 89
imp 14289 14296
imp 14297 89
= 7 14285
imp 14299 89
all 14300
imp 14301 89
+ 14290 5
= 127 14303
imp 14304 89
all 14305
imp 14306 89
imp 14307 89
imp 14302 14308
imp 14309 89
imp 14310 104
imp 14298 14311
all 14312
= 583 533
imp 14314 89
all 14315
imp 14316 89
imp 14317 89
imp 531 14318
imp 14319 89
= 583 688
imp 14321 89
all 14322
imp 14323 89
imp 14324 89
imp 687 14325
imp 14326 89
imp 14327 104
imp 14320 14328
all 14329
all 14330
all 14331
spec 701 5 3086
spec 14332 1 14333
spec 699 0 14334
spec 14313 17 14335
spec 14284 51 14336
mp 1329 14337 3086
mp 247 14338 3086
intro 14339
mp 1329 3086 3086
intro 14341
intro 14342
mp 1331 3086 14343
intro 14344
dne 14345
mp 1329 14340 14346
intro 14347
mp 289 3086 3086
intro 14349
intro 14350
mp 1331 3086 14351
intro 14352
dne 14353
mp 289 14348 14354
intro 14355
mp 1332 3086 3086
intro 14357
intro 14358
mp 1334 3086 14359
intro 14360
dne 14361
mp 1332 14356 14362
intro 14363
mp 1334 3086 14233
intro 14365
dne 14366
mp 247 14364 14367
intro 14368
mp 1335 14369 3086
mp 14258 3086 14370
intro 14371
gen 14372
mp 1337 3086 14373
intro 14374
dne 14375
mp 14257 3086 14376
intro 14377
gen 14378
mp 1340 3086 14379
intro 14380
dne 14381
intro 14382
gen 14383
mp 1344 14256 14384
intro 14385
imp 204 89
spec 630 1 3086
spec 629 5 14388
mp 14387 14389 3086
mp 186 3086 14390
intro 14391
dne 14392
intro 14393
gen 14394
gen 14395
mp 1317 14386 14396
intro 14397
imp 251 1231
= 2 17
imp 14400 89
all 14401
imp 14402 89
= 1233 435
imp 930 1291
imp 14405 89
imp 14406 89
imp 14404 14407
imp 14408 89
imp 14409 89
all 14410
imp 14411 89
imp 14412 89
all 14413
imp 14414 89
imp 14415 89
all 14416
imp 14417 89
imp 14418 89
all 14419
imp 14420 89
imp 14403 14421
imp 14422 89
imp 14399 14423
imp 14424 89
* 55 51
= 14426 1
+ 0 5
= 14428 5
+ 0 17
= 14430 17
= 14426 5
= 736 0
imp 14433 89
all 14434
imp 14435 89
imp 14436 1231
= 2 112
imp 14438 89
all 14439
imp 14440 89
= 1233 583
imp 1070 1291
imp 14443 89
imp 14444 89
imp 14442 14445
imp 14446 89
imp 14447 89
all 14448
imp 14449 89
imp 14450 89
all 14451
imp 14452 89
imp 14453 89
all 14454
imp 14455 89
imp 14456 89
all 14457
imp 14458 89
imp 14441 14459
imp 14460 89
imp 14437 14461
imp 14462 89
imp 14432 14463
imp 1402 14464
imp 301 14465
imp 1437 14466
imp 14431 14467
= 1233 112
= 633 0
imp 14470 89
all 14471
imp 14472 89
imp 14473 1231
= 2 127
imp 14475 89
all 14476
imp 14477 89
= 1233 590
imp 1796 1291
imp 14480 89
imp 14481 89
imp 14479 14482
imp 14483 89
imp 14484 89
all 14485
imp 14486 89
imp 14487 89
all 14488
imp 14489 89
imp 14490 89
all 14491
imp 14492 89
imp 14493 89
all 14494
imp 14495 89
imp 14478 14496
imp 14497 89
imp 14474 14498
imp 14499 89
imp 1284 14500
imp 999 14501
imp 1282 14502
imp 8010 14503
imp 14469 14504
all 14505
+ 0 127
= 14507 127
= 902 0
imp 14509 89
all 14510
imp 14511 89
imp 14512 1231
= 2 435
imp 14514 89
all 14515
imp 14516 89
= 1233 761
imp 1503 1291
imp 14519 89
imp 14520 89
imp 14518 14521
imp 14522 89
imp 14523 89
all 14524
imp 14525 89
imp 14526 89
all 14527
imp 14528 89
imp 14529 89
all 14530
imp 14531 89
imp 14532 89
all 14533
imp 14534 89
imp 14517 14535
imp 14536 89
imp 14513 14537
imp 14538 89
imp 1284 14539
imp 8309 14540
imp 1282 14541
imp 1258 14542
imp 14508 14543
all 14544
all 14545
= 2139 0
imp 14547 89
all 14548
imp 14549 89
imp 14550 1231
= 2 583
imp 14552 89
all 14553
imp 14554 89
= 1233 794
imp 2175 1291
imp 14557 89
imp 14558 89
imp 14556 14559
imp 14560 89
imp 14561 89
all 14562
imp 14563 89
imp 14564 89
all 14565
imp 14566 89
imp 14567 89
all 14568
imp 14569 89
imp 14570 89
all 14571
imp 14572 89
imp 14555 14573
imp 14574 89
imp 14551 14575
imp 14576 89
imp 1284 14577
imp 999 14578
imp 1282 14579
imp 930 14580
imp 14404 14581
all 14582
all 14583
all 14584
= 1097 0
imp 14586 89
all 14587
imp 14588 89
imp 14589 1102
= 2 590
imp 14591 89
all 14592
imp 14593 89
= 1233 894
imp 1282 1190
imp 14596 89
imp 14597 89
imp 1147 14598
imp 14599 89
imp 14600 89
imp 14595 14601
imp 14602 89
imp 14603 89
all 14604
imp 14605 89
imp 14606 89
all 14607
imp 14608 89
imp 14609 89
all 14610
imp 14611 89
imp 14612 89
all 14613
imp 14614 89
imp 14594 14615
imp 14616 89
imp 14590 14617
imp 14618 89
imp 1096 14619
imp 999 14620
imp 1282 14621
imp 1070 14622
imp 14442 14623
all 14624
all 14625
all 14626
all 14627
spec 8201 0 8202
spec 14628 51 14629
spec 14585 5 14630
spec 14546 1 14631
spec 14506 51 14632
spec 14468 1 14633
spec 3 5 3086
mp 14429 14634 14635
mp 843 14636 3086
mp 301 14637 3086
mp 843 14638 3086
* 233 51
= 14640 1
= 14640 52
refl 14426
law 14643
subst 14642 55 1 12505 14644
subst 14641 52 1 8218 14645
mp 14427 14639 14646
mp 14425 3086 14647
intro 14648
gen 14649
mp 887 7939 14650
intro 14651
dne 14652
gen 14653
mp 1313 14398 14654
intro 14655
spec 181 583 3086
= 5167 5
imp 14658 89
all 14659
imp 14660 89
imp 2455 14661
imp 5171 14662
= 5234 17
imp 14664 89
all 14665
imp 14666 89
= 5234 5
imp 14668 89
all 14669
imp 14670 89
imp 108 14671
imp 14667 14672
all 14673
spec 125 844 3086
spec 14674 435 14675
spec 14663 583 14676
mp 1101 14677 3086
mp 1108 14678 13138
mp 8121 14657 14679
intro 14680
dne 14681
intro 14682
mp 1103 3086 14683
+ 761 583
= 14685 794
imp 4351 4396
imp 14687 89
imp 14688 89
imp 2199 14689
imp 14690 89
imp 14691 89
imp 2175 14692
imp 14693 89
imp 14694 89
imp 14686 14695
imp 14696 89
imp 14697 89
all 14698
imp 14699 89
imp 14700 89
all 14701
imp 14702 89
imp 14703 89
all 14704
imp 14705 89
spec 1208 112 3086
+ 590 435
= 14708 761
= 1097 1478
imp 14710 89
all 14711
imp 14712 89
+ 1483 590
= 17 14714
imp 14715 89
all 14716
imp 14717 89
imp 14718 89
imp 14713 14719
imp 14720 89
imp 14721 89
imp 1475 14722
imp 14723 89
imp 14724 89
imp 247 14725
imp 14726 89
imp 14727 89
all 14728
imp 14729 89
imp 14730 89
all 14731
imp 14732 89
imp 10913 89
imp 8257 14734
imp 14735 89
imp 14736 89
imp 1538 14737
imp 14738 89
imp 14739 89
imp 14733 14740
imp 14741 89
imp 14742 89
imp 14709 14743
imp 14744 89
imp 14745 89
all 14746
imp 14747 89
imp 14748 89
all 14749
imp 14750 89
spec 14704 17 3086
= 6482 590
= 2139 1513
imp 14754 89
all 14755
imp 14756 89
+ 1518 583
= 17 14758
imp 14759 89
all 14760
imp 14761 89
imp 14762 89
imp 14757 14763
imp 14764 89
imp 14765 89
imp 1510 14766
imp 14767 89
imp 14768 89
imp 247 14769
imp 14770 89
imp 14771 89
all 14772
imp 14773 89
imp 14774 89
all 14775
imp 14776 89
imp 10905 89
imp 8309 14778
imp 14779 89
imp 14780 89
imp 1070 14781
imp 14782 89
imp 14783 89
imp 14777 14784
imp 14785 89
imp 14786 89
imp 14753 14787
imp 14788 89
imp 14789 89
all 14790
imp 14791 89
spec 14749 5 3086
spec 14790 1 3086
mp 1034 3086 3086
mp 1070 3086 3086
mp 1096 13476 3086
intro 14797
mp 1617 4535 14798
intro 14799
mp 1734 14796 14800
intro 14801
mp 1737 14795 14802
intro 14803
mp 1740 14794 14804
intro 14805
mp 14792 14793 14806
intro 14807
mp 14751 14752 14808
intro 14809
mp 14706 14707 14810
intro 14811
intro 14812
mp 1211 14684 14813
intro 14814
intro 14815
intro 14816
intro 14817
intro 14818
intro 14819
gen 14820
gen 14821
gen 14822
gen 14823
gen 14824
gen 14825
gen 14826
mp 1226 14656 14827
intro 14828
mp 891 3086 5112
spec 181 5 3086
imp 108 13995
imp 1731 14832
spec 14000 1 14001
spec 14833 5 14834
mp 186 14835 3086
mp 204 14836 3086
mp 7943 14831 14837
intro 14838
dne 14839
intro 14840
mp 1026 14830 14841
intro 14842
intro 14843
gen 14844
gen 14845
mp 1032 14829 14846
intro 14847
imp 1368 89
all 14849
imp 14850 89
imp 888 14851
all 14852
imp 1341 89
all 14854
imp 14855 89
ind 888
spec 14854 51 3086
mp 301 14858 3086
intro 14859
mp 14856 14857 14860
imp 9330 89
all 14862
imp 14863 89
spec 14862 58 3086
* 634 112
s 14866
+ 14867 1
= 14868 9305
imp 14869 89
all 14870
imp 14871 89
+ 9310 14866
= 17 14873
imp 14874 89
all 14875
imp 14876 89
imp 14877 89
imp 14872 14878
imp 14879 89
imp 14880 89
imp 9303 14881
imp 14882 89
imp 14883 89
imp 247 14884
imp 14885 89
imp 14886 89
all 14887
imp 14888 89
imp 14889 89
all 14890
imp 14891 89
imp 1402 14892
spec 884 5 3086
spec 14893 1 14894
mp 843 14895 3086
mp 882 14865 14896
intro 14897
mp 14864 3086 14898
intro 14899
gen 14900
mp 887 3086 14901
intro 14902
dne 14903
intro 14904
gen 14905
mp 14853 14861 14906
mp 889 14848 14907
intro 14908
* 634 127
s 14910
+ 14911 1
= 14912 9305
imp 14913 89
all 14914
imp 14915 89
+ 9310 14910
= 17 14917
imp 14918 89
all 14919
imp 14920 89
imp 14921 89
imp 14916 14922
imp 14923 89
imp 14924 89
imp 9303 14925
imp 14926 89
imp 14927 89
imp 247 14928
imp 14929 89
imp 14930 89
all 14931
imp 14932 89
imp 14933 89
all 14934
imp 14935 89
* 844 435
s 14937
+ 14938 1
= 14939 13628
imp 14940 89
all 14941
imp 14942 89
+ 13633 14937
= 17 14944
imp 14945 89
all 14946
imp 14947 89
imp 14948 89
imp 14943 14949
imp 14950 89
imp 14951 89
imp 13626 14952
imp 14953 89
imp 14954 89
imp 247 14955
imp 14956 89
imp 14957 89
all 14958
imp 14959 89
imp 14960 89
all 14961
imp 14962 89
= 7 452
imp 14964 89
all 14965
imp 14966 89
* 1 452
+ 14968 5
= 583 14969
imp 14970 89
all 14971
imp 14972 89
imp 14973 89
imp 14967 14974
imp 14975 89
imp 14976 266
imp 13623 14977
all 14978
all 14979
imp 14980 89
imp 14951 14981
imp 14982 89
imp 14983 89
all 14984
imp 14985 89
imp 14986 89
all 14987
imp 599 266
imp 13698 14989
all 14990
all 14991
imp 14992 89
imp 13716 14993
imp 14994 89
imp 14995 89
all 14996
imp 14997 89
imp 14998 89
all 14999
imp 15000 89
* 369 17
= 794 763
imp 15003 89
all 15004
imp 15005 89
imp 15006 89
imp 760 15007
imp 15008 89
imp 15009 266
imp 754 15010
all 15011
all 15012
imp 15013 89
imp 750 15014
imp 15015 89
imp 15016 89
all 15017
imp 15018 89
imp 15019 89
all 15020
imp 15021 89
all 15022
all 15023
spec 786 5 3086
spec 15024 1 15025
spec 784 369 15026
spec 15001 15002 15027
* 938 583
s 15029
+ 15030 1
= 15031 13703
imp 15032 89
all 15033
imp 15034 89
+ 13708 15029
= 17 15036
imp 15037 89
all 15038
imp 15039 89
imp 15040 89
imp 15035 15041
imp 15042 89
imp 15043 89
imp 13701 15044
imp 15045 89
imp 15046 89
imp 247 15047
imp 15048 89
imp 15049 89
all 15050
imp 15051 89
imp 15052 89
all 15053
imp 15054 89
* 903 590
s 15056
+ 15057 1
= 15058 6857
imp 15059 89
all 15060
imp 15061 89
+ 6862 15056
= 17 15063
imp 15064 89
all 15065
imp 15066 89
imp 15067 89
imp 15062 15068
imp 15069 89
imp 15070 89
imp 6855 15071
imp 15072 89
imp 15073 89
imp 247 15074
imp 15075 89
imp 15076 89
all 15077
imp 15078 89
imp 15079 89
all 15080
imp 15081 89
= 112 240
imp 15083 89
all 15084
imp 15085 89
imp 15086 89
imp 238 15087
imp 15088 89
= 435 278
imp 15090 89
all 15091
imp 15092 89
imp 15093 89
imp 276 15094
imp 15095 89
imp 13834 15096
imp 13698 15097
all 15098
all 15099
= 112 15036
imp 15101 89
all 15102
imp 15103 89
imp 15104 89
imp 15035 15105
imp 15106 89
imp 15107 89
imp 15100 15108
imp 15109 89
imp 15110 89
imp 15089 15111
imp 15112 89
imp 15113 89
all 15114
imp 15115 89
spec 15080 5 3086
spec 15114 1 3086
= 232 14285
imp 15119 89
all 15120
imp 15121 89
+ 14290 51
= 127 15123
imp 15124 89
all 15125
imp 15126 89
imp 15127 89
imp 15122 15128
imp 15129 89
= 302 844
imp 15131 89
all 15132
imp 15133 89
= 302 938
imp 15135 89
all 15136
imp 15137 89
* 51 127
s 15139
= 7 15140
imp 15141 89
all 15142
imp 15143 89
* 1 15140
+ 15145 5
= 435 15146
imp 15147 89
all 15148
imp 15149 89
imp 15150 89
imp 15144 15151
imp 15152 89
imp 15153 14282
imp 15138 15154
spec 14979 0 3086
spec 15155 51 15156
spec 306 435 3086
mp 15134 15157 15158
mp 15130 15159 3086
mp 247 3086 15160
= 5 590
imp 15162 89
* 270 435
s 15164
= 269 15165
imp 15166 89
all 15167
imp 15168 89
* 1 15165
+ 15170 267
= 583 15171
imp 15172 89
all 15173
imp 15174 89
imp 15175 89
imp 15169 15176
imp 15177 89
= 6838 903
imp 15179 89
all 15180
imp 15181 89
= 5843 1043
imp 15183 89
all 15184
imp 15185 89
* 5842 583
s 15187
= 7 15188
imp 15189 89
all 15190
imp 15191 89
* 1 15188
+ 15193 5
= 590 15194
imp 15195 89
all 15196
imp 15197 89
imp 15198 89
imp 15192 15199
imp 15200 89
* 5842 127
s 15202
= 7 15203
imp 15204 89
all 15205
imp 15206 89
* 1 15203
+ 15208 5
= 435 15209
imp 15210 89
all 15211
imp 15212 89
imp 15213 89
imp 15207 15214
imp 15215 89
imp 15201 15216
imp 15186 15217
imp 770 14976
imp 6852 15219
all 15220
spec 15221 6 3086
spec 15218 58 15222
= 5843 6
imp 15224 89
all 15225
imp 15226 89
imp 13995 15227
spec 175 6 3086
spec 15228 590 15229
mp 969 15230 3086
mp 15182 15223 15231
= 736 794
imp 15233 89
all 15234
imp 15235 89
* 369 583
s 15237
= 7 15238
imp 15239 89
all 15240
imp 15241 89
* 1 15238
+ 15243 5
= 590 15244
imp 15245 89
all 15246
imp 15247 89
imp 15248 89
imp 15242 15249
imp 15250 89
= 13950 15188
imp 15252 89
all 15253
imp 15254 89
+ 15193 13411
= 590 15256
imp 15257 89
all 15258
imp 15259 89
imp 15260 89
imp 15255 15261
imp 15262 89
imp 15251 15263
imp 15236 15264
* 270 590
s 15266
= 269 15267
imp 15268 89
all 15269
imp 15270 89
* 1 15267
+ 15272 267
= 761 15273
imp 15274 89
all 15275
imp 15276 89
imp 15277 89
imp 15271 15278
imp 15279 89
imp 770 15280
imp 898 15281
all 15282
spec 15283 5 3086
spec 15265 1 15284
mp 969 15285 3086
all 15221
imp 1917 804
all 15288
all 15289
= 736 1043
imp 15291 89
all 15292
imp 15293 89
imp 695 15251
imp 15294 15295
imp 15290 15296
* 168 794
s 15298
= 7 15299
imp 15300 89
all 15301
imp 15302 89
* 1 15299
+ 15304 5
= 894 15305
imp 15306 89
all 15307
imp 15308 89
imp 15309 89
imp 15303 15310
imp 15311 89
imp 15312 770
imp 1583 15313
all 15314
all 15315
imp 14976 770
imp 6852 15317
imp 15316 15318
all 15319
* 168 894
s 15321
= 7 15322
imp 15323 89
all 15324
imp 15325 89
* 1 15322
+ 15327 5
= 1035 15328
imp 15329 89
all 15330
imp 15331 89
imp 15332 89
imp 15326 15333
imp 15334 89
imp 15335 803
imp 582 15336
all 15337
all 15338
imp 599 803
imp 811 15340
imp 15339 15341
all 15342
all 15343
* 168 1035
s 15345
= 7 15346
imp 15347 89
all 15348
imp 15349 89
* 1 15346
+ 15351 5
= 1156 15352
imp 15353 89
all 15354
imp 15355 89
imp 15356 89
imp 15350 15357
imp 15358 89
= 894 592
imp 15360 89
all 15361
imp 15362 89
imp 15363 89
imp 589 15364
imp 15365 89
imp 15359 15366
imp 582 15367
all 15368
all 15369
= 761 714
imp 15371 89
all 15372
imp 15373 89
imp 15374 89
imp 712 15375
imp 15376 89
imp 15377 15312
imp 811 15378
imp 15370 15379
all 15380
all 15381
all 15382
* 168 1156
s 15384
= 7 15385
imp 15386 89
all 15387
imp 15388 89
* 1 15385
+ 15390 5
= 1119 15391
imp 15392 89
all 15393
imp 15394 89
imp 15395 89
imp 15389 15396
imp 15397 89
imp 15398 599
imp 582 15399
all 15400
all 15401
imp 818 15335
imp 811 15403
imp 15402 15404
all 15405
all 15406
all 15407
all 15408
= 1148 796
imp 15410 89
all 15411
imp 15412 89
imp 15413 89
imp 793 15414
imp 15415 89
imp 15416 599
imp 582 15417
all 15418
all 15419
= 1156 592
imp 15421 89
all 15422
imp 15423 89
imp 15424 89
imp 589 15425
imp 15426 89
imp 818 15427
imp 811 15428
imp 15420 15429
all 15430
all 15431
all 15432
all 15433
all 15434
spec 827 435 3086
spec 15435 127 15436
spec 15409 112 15437
spec 15383 17 15438
spec 15344 938 15439
spec 15320 5 15440
spec 15297 1 15441
mp 15287 15442 3086
mp 13623 15443 3086
mp 266 15444 3086
mp 14976 15286 15445
mp 15178 15232 15446
intro 15447
= 25 761
imp 15449 89
all 15450
imp 15451 89
imp 2888 89
imp 15453 13995
imp 121 15454
spec 210 5 3086
spec 15455 590 15456
= 736 6
imp 15458 89
all 15459
imp 15460 89
imp 15461 121
spec 338 5 3086
spec 15462 590 15463
mp 13623 15464 3086
mp 15452 15457 15465
mp 15163 15466 3086
mp 969 15448 15467
mp 285 3086 15468
intro 15469
* 6 17
s 15471
+ 15472 1
s 6
* 15474 127
s 15475
= 15473 15476
imp 15477 89
all 15478
imp 15479 89
* 1 15476
+ 15481 15471
= 435 15482
imp 15483 89
all 15484
imp 15485 89
imp 15486 89
imp 15480 15487
imp 15488 89
subst 4303 5 590 3086 4387
+ 1045 1
* 1921 127
s 15492
= 15491 15493
imp 15494 89
all 15495
imp 15496 89
* 1 15493
+ 15498 1044
= 435 15499
imp 15500 89
all 15501
imp 15502 89
imp 15503 89
imp 15497 15504
imp 15505 89
= 7 9490
imp 15507 89
all 15508
imp 15509 89
* 1 9490
+ 15511 5
= 127 15512
imp 15513 89
all 15514
imp 15515 89
imp 15516 89
imp 15510 15517
imp 15518 89
= 1097 9490
imp 15520 89
all 15521
imp 15522 89
+ 15511 590
= 127 15524
imp 15525 89
all 15526
imp 15527 89
imp 15528 89
imp 15523 15529
imp 15530 89
= 5167 9517
imp 15532 89
all 15533
imp 15534 89
* 1 9517
+ 15536 761
= 435 15537
imp 15538 89
all 15539
imp 15540 89
imp 15541 89
imp 15535 15542
imp 15543 89
= 7 9517
imp 15545 89
all 15546
imp 15547 89
+ 15536 5
= 435 15549
imp 15550 89
all 15551
imp 15552 89
imp 15553 89
imp 15548 15554
imp 15555 89
imp 15556 13221
imp 15544 15557
= 169 9544
imp 15559 89
all 15560
imp 15561 89
* 1 9544
+ 15563 17
= 583 15564
imp 15565 89
all 15566
imp 15567 89
imp 15568 89
imp 15562 15569
imp 15570 89
= 7 9544
imp 15572 89
all 15573
imp 15574 89
+ 15563 5
= 583 15576
imp 15577 89
all 15578
imp 15579 89
imp 15580 89
imp 15575 15581
imp 15582 89
imp 15583 104
imp 15571 15584
all 15585
= 169 15238
imp 15587 89
all 15588
imp 15589 89
+ 15243 17
= 590 15591
imp 15592 89
all 15593
imp 15594 89
imp 15595 89
imp 15590 15596
imp 15597 89
imp 15251 104
imp 15598 15599
all 15600
all 15601
= 761 533
imp 15603 89
all 15604
imp 15605 89
imp 15606 89
imp 531 15607
imp 15608 89
= 761 688
imp 15610 89
all 15611
imp 15612 89
imp 15613 89
imp 687 15614
imp 15615 89
imp 15616 104
imp 15609 15617
all 15618
all 15619
all 15620
spec 701 112 3086
spec 15621 17 15622
spec 15602 590 15623
spec 15586 583 15624
spec 15558 1 15625
* 903 435
s 15627
= 1097 15628
imp 15629 89
all 15630
imp 15631 89
* 1 15628
+ 15633 590
= 583 15634
imp 15635 89
all 15636
imp 15637 89
imp 15638 89
imp 15632 15639
imp 15640 89
= 5167 903
imp 15642 89
all 15643
imp 15644 89
= 5234 1043
imp 15646 89
all 15647
imp 15648 89
* 1043 583
s 15650
= 7 15651
imp 15652 89
all 15653
imp 15654 89
* 1 15651
+ 15656 5
= 590 15657
imp 15658 89
all 15659
imp 15660 89
imp 15661 89
imp 15655 15662
imp 15663 89
imp 15664 15556
imp 15649 15665
spec 15221 590 3086
spec 15666 583 15667
spec 92 938 3086
mp 15645 15668 15669
mp 15641 15670 3086
mp 15531 15626 15671
= 169 496
imp 15673 89
all 15674
imp 15675 89
* 1 496
+ 15677 17
= 435 15678
imp 15679 89
all 15680
imp 15681 89
imp 15682 89
imp 15676 15683
imp 15684 89
subst 15685 5 590 3086 3086
mp 15519 15672 15686
subst 15506 583 1 15687 3086
subst 15489 590 5 15490 15688
mp 285 3086 15689
intro 15690
mp 15163 15470 15691
intro 15692
dne 15693
intro 15694
intro 15695
gen 15696
gen 15697
mp 13626 3086 15698
mp 14951 15699 3086
intro 15700
mp 14954 15161 15701
intro 15702
mp 14957 15118 15703
intro 15704
mp 15116 15117 15705
intro 15706
intro 15707
mp 14980 3086 3086
intro 15709
intro 15710
mp 14982 3086 15711
intro 15712
dne 15713
mp 14980 15708 15714
intro 15715
mp 14951 3086 3086
intro 15717
intro 15718
mp 14982 3086 15719
intro 15720
dne 15721
mp 14951 15716 15722
intro 15723
mp 14983 15724 3086
mp 15082 3086 15725
intro 15726
gen 15727
mp 14985 3086 15728
intro 15729
dne 15730
mp 15055 3086 15731
intro 15732
gen 15733
mp 14988 15028 15734
intro 15735
dne 15736
intro 15737
mp 750 3086 3086
intro 15739
intro 15740
mp 833 3086 15741
intro 15742
dne 15743
mp 750 15738 15744
intro 15745
mp 831 3086 3086
intro 15747
intro 15748
mp 833 3086 15749
intro 15750
dne 15751
mp 831 15746 15752
intro 15753
mp 834 3086 3086
intro 15755
intro 15756
mp 836 3086 15757
intro 15758
dne 15759
mp 834 15754 15760
intro 15761
mp 836 3086 14233
intro 15763
dne 15764
mp 247 15762 15765
intro 15766
mp 837 15767 3086
mp 14963 3086 15768
intro 15769
gen 15770
mp 839 3086 15771
intro 15772
dne 15773
mp 14936 3086 15774
intro 15775
gen 15776
mp 842 3086 15777
intro 15778
dne 15779
intro 15780
gen 15781
gen 15782
mp 885 14909 15783
intro 15784
* 369 590
s 15786
= 7 15787
imp 15788 89
all 15789
imp 15790 89
* 1 15787
+ 15792 5
= 761 15793
imp 15794 89
all 15795
imp 15796 89
imp 15797 89
imp 15791 15798
imp 15799 89
imp 15800 89
all 15801
imp 803 89
all 15803
imp 15804 89
= 894 259
imp 15806 89
all 15807
imp 15808 89
imp 15809 89
imp 257 15810
imp 15811 89
imp 15812 89
all 15813
imp 15814 89
all 15815
spec 406 583 3086
spec 15816 435 15817
spec 15805 5 15818
= 169 15787
imp 15820 89
all 15821
imp 15822 89
+ 15792 17
= 761 15824
imp 15825 89
all 15826
imp 15827 89
imp 15828 89
imp 15823 15829
imp 15830 89
* 632 761
s 15832
= 7 15833
imp 15834 89
all 15835
imp 15836 89
* 1 15833
+ 15838 5
= 794 15839
imp 15840 89
all 15841
imp 15842 89
imp 15843 89
imp 15837 15844
imp 15845 89
* 632 583
s 15847
= 169 15848
imp 15849 89
all 15850
imp 15851 89
* 1 15848
+ 15853 17
= 590 15854
imp 15855 89
all 15856
imp 15857 89
imp 15858 89
imp 15852 15859
imp 15860 89
= 7 15848
imp 15862 89
all 15863
imp 15864 89
+ 15853 5
= 590 15866
imp 15867 89
all 15868
imp 15869 89
imp 15870 89
imp 15865 15871
imp 15872 89
imp 15873 104
imp 15861 15874
* 634 590
s 15876
= 169 15877
imp 15878 89
all 15879
imp 15880 89
* 1 15877
+ 15882 17
= 761 15883
imp 15884 89
all 15885
imp 15886 89
imp 15887 89
imp 15881 15888
imp 15889 89
= 7 15877
imp 15891 89
all 15892
imp 15893 89
+ 15882 5
= 761 15895
imp 15896 89
all 15897
imp 15898 89
imp 15899 89
imp 15894 15900
imp 15901 89
imp 15902 104
imp 15890 15903
all 15904
* 369 761
s 15906
= 169 15907
imp 15908 89
all 15909
imp 15910 89
* 1 15907
+ 15912 17
= 794 15913
imp 15914 89
all 15915
imp 15916 89
imp 15917 89
imp 15911 15918
imp 15919 89
= 7 15907
imp 15921 89
all 15922
imp 15923 89
+ 15912 5
= 794 15925
imp 15926 89
all 15927
imp 15928 89
imp 15929 89
imp 15924 15930
imp 15931 89
imp 15932 104
imp 15920 15933
all 15934
all 15935
= 894 533
imp 15937 89
all 15938
imp 15939 89
imp 15940 89
imp 531 15941
imp 15942 89
= 894 688
imp 15944 89
all 15945
imp 15946 89
imp 15947 89
imp 687 15948
imp 15949 89
imp 15950 104
imp 15943 15951
all 15952
all 15953
all 15954
spec 701 435 3086
spec 15955 127 15956
spec 15936 17 15957
spec 15905 1 15958
spec 15875 5 15959
imp 15846 15873
imp 1577 15961
imp 754 15313
all 15963
spec 15964 17 3086
spec 15962 1 15965
mp 1911 15966 3086
mp 15800 15967 3086
mp 13949 15960 15968
mp 14121 15969 3086
subst 15846 1 5 15970 3086
mp 15831 3086 15971
intro 15972
gen 15973
mp 15802 15819 15974
intro 15975
dne 15976
intro 15977
intro 15978
intro 15979
gen 15980
gen 15981
gen 15982
gen 15983
gen 15984
gen 15985
gen 15986
mp 828 15785 15987
intro 15988
imp 434 354
imp 315 15990
all 15991
+ 435 17
+ 15993 1
= 15994 5
imp 15995 89
all 15996
imp 15997 89
imp 15998 89
imp 15992 15999
imp 16000 89
imp 16001 89
imp 315 16002
imp 16003 89
imp 16004 89
all 16005
+ 1771 1
= 16007 5
imp 16008 89
all 16009
imp 16010 89
imp 16011 89
imp 357 16012
imp 16013 89
imp 16014 89
imp 315 16015
imp 16016 89
imp 16017 89
all 16018
imp 16019 89
spec 367 113 3086
spec 16020 5 16021
imp 803 266
imp 1372 16023
all 16024
all 16025
imp 16026 89
imp 1425 16027
imp 16028 89
imp 16029 89
all 16030
imp 16031 89
imp 16032 89
all 16033
imp 16034 89
imp 770 721
imp 754 16036
all 16037
all 16038
imp 16039 89
all 16040
imp 4917 354
imp 315 16042
all 16043
imp 803 721
imp 1372 16045
all 16046
all 16047
imp 16048 89
all 16049
imp 16050 89
imp 2607 16051
imp 16044 16052
imp 315 16053
imp 15312 721
imp 582 16055
all 16056
all 16057
imp 16058 89
all 16059
imp 16060 89
imp 2455 16061
imp 357 16062
imp 315 16063
all 16064
= 1035 592
imp 16066 89
all 16067
imp 16068 89
imp 16069 89
imp 589 16070
imp 16071 89
imp 16072 721
imp 582 16073
all 16074
all 16075
imp 16076 89
all 16077
imp 16078 89
imp 3265 16079
imp 357 16080
imp 315 16081
all 16082
all 16083
spec 734 127 3086
spec 16084 112 16085
spec 16065 17 16086
spec 16054 1 16087
mp 315 16088 3086
mp 15992 16089 3086
= 2145 15993
imp 16091 89
all 16092
imp 16093 89
= 1104 1771
imp 16095 89
all 16096
imp 16097 89
imp 16011 2607
imp 16098 16099
= 2451 17
imp 16101 89
all 16102
imp 16103 89
imp 108 2455
imp 16104 16105
all 16106
spec 125 127 3086
spec 16107 10791 16108
spec 16100 1 16109
= 10791 10791
spec 16092 5 3086
refl 10791
law 16113
mp 16111 16112 16114
intro 16115
mp 16094 16110 16116
mp 15998 16117 3086
mp 2546 16090 16118
imp 15312 266
imp 969 16120
all 16121
all 16122
imp 16123 89
imp 7998 16124
imp 16125 89
imp 16126 89
all 16127
imp 16128 89
imp 16129 89
all 16130
imp 16131 89
= 633 14867
imp 16133 89
all 16134
imp 16135 89
* 1 14867
+ 16137 127
= 5 16138
imp 16139 89
all 16140
imp 16141 89
imp 16142 89
imp 16136 16143
imp 16144 89
= 127 14969
imp 16146 89
all 16147
imp 16148 89
imp 16149 89
imp 14967 16150
imp 16151 89
= 112 14969
imp 16153 89
all 16154
imp 16155 89
imp 16156 89
imp 14967 16157
imp 16158 89
imp 16152 16159
imp 1372 16160
all 16161
all 16162
imp 16163 89
imp 16145 16164
imp 16165 89
imp 16166 89
all 16167
imp 4917 487
imp 315 16169
all 16170
= 8 583
imp 16172 89
all 16173
imp 16174 89
imp 16175 568
imp 315 16176
all 16177
* 844 127
s 16179
= 169 16180
imp 16181 89
all 16182
imp 16183 89
* 1 16180
+ 16185 17
= 5 16186
imp 16187 89
all 16188
imp 16189 89
imp 16190 89
imp 16184 16191
imp 16192 89
= 435 592
imp 16194 89
all 16195
imp 16196 89
imp 16197 89
imp 589 16198
imp 16199 89
imp 16200 606
imp 969 16201
all 16202
all 16203
imp 16204 89
imp 16193 16205
imp 16206 89
imp 16207 89
all 16208
imp 16209 89
imp 350 16210
imp 16178 16211
imp 564 16212
imp 350 439
imp 315 16214
all 16215
= 5 14114
imp 16217 89
all 16218
imp 16219 89
imp 16220 89
imp 14113 16221
imp 16222 89
= 583 763
imp 16224 89
all 16225
imp 16226 89
imp 16227 89
imp 760 16228
imp 16229 89
= 112 763
imp 16231 89
all 16232
imp 16233 89
imp 16234 89
imp 760 16235
imp 16236 89
imp 16230 16237
imp 582 16238
all 16239
all 16240
imp 16241 89
imp 16223 16242
imp 16243 89
imp 16244 89
all 16245
imp 16246 89
imp 434 16247
imp 16216 16248
imp 430 16249
all 16250
spec 622 1 3086
spec 621 5 16252
spec 16251 112 16253
spec 16213 17 16254
mp 311 16255 3086
mp 16171 16256 3086
= 16007 17
imp 16258 89
all 16259
imp 16260 89
= 113 1771
imp 16262 89
all 16263
imp 16264 89
= 128 7116
imp 16266 89
all 16267
imp 16268 89
+ 7116 1
= 16270 5
imp 16271 89
all 16272
imp 16273 89
imp 16274 706
imp 16269 16275
imp 108 2546
imp 3542 16277
all 16278
spec 125 17 3086
spec 16279 15993 16280
spec 16276 5 16281
+ 17 435
= 16283 15993
spec 16263 435 3086
= 113 3513
spec 15 17 3086
spec 16286 435 16287
mp 16284 16285 16288
intro 16289
mp 16265 16282 16290
mp 16261 16291 3086
mp 117 16257 16292
= 2139 940
imp 16294 89
all 16295
imp 16296 89
+ 945 583
= 17 16298
imp 16299 89
all 16300
imp 16301 89
imp 16302 89
imp 16297 16303
imp 16304 89
imp 15335 266
imp 934 16306
all 16307
all 16308
imp 16309 89
imp 16305 16310
imp 16311 89
imp 16312 89
all 16313
imp 16314 89
imp 16315 89
all 16316
imp 16317 89
spec 16316 1 3086
imp 803 16159
imp 1372 16320
all 16321
all 16322
imp 16323 89
imp 16145 16324
imp 16325 89
spec 16127 17 3086
mp 16145 3086 3086
= 435 15244
imp 16329 89
all 16330
imp 16331 89
imp 16332 89
imp 15242 16333
imp 16334 89
= 127 15244
imp 16336 89
all 16337
imp 16338 89
imp 16339 89
imp 15242 16340
imp 16341 89
imp 16335 16342
imp 6714 16343
= 435 763
imp 16345 89
all 16346
imp 16347 89
imp 16348 89
imp 760 16349
imp 16350 89
imp 16230 16351
imp 934 16352
all 16353
spec 16354 5 3086
spec 16344 1 16355
mp 1372 16356 3086
* 369 794
s 16358
= 7 16359
imp 16360 89
all 16361
imp 16362 89
* 1 16359
+ 16364 5
= 894 16365
imp 16366 89
all 16367
imp 16368 89
imp 16369 89
imp 16363 16370
imp 16371 89
imp 16372 16335
imp 6714 16373
imp 15335 16230
imp 934 16375
all 16376
spec 16377 5 3086
spec 16374 1 16378
mp 1372 16379 3086
mp 803 16380 3086
mp 16152 16357 16381
intro 16382
intro 16383
gen 16384
gen 16385
mp 16323 16328 16386
intro 16387
mp 16326 16327 16388
intro 16389
mp 16129 16319 16390
intro 16391
intro 16392
mp 16163 3086 3086
intro 16394
intro 16395
mp 16165 3086 16396
intro 16397
dne 16398
mp 16163 16393 16399
intro 16400
intro 16328
intro 16402
mp 16165 3086 16403
intro 16404
dne 16405
mp 16145 16401 16406
intro 16407
mp 16166 16408 3086
mp 16318 3086 16409
intro 16410
gen 16411
mp 16168 16293 16412
intro 16413
dne 16414
mp 16132 3086 16415
intro 16416
gen 16417
mp 16041 16119 16418
intro 16419
dne 16420
intro 16421
mp 15998 3086 3086
intro 16423
intro 16424
mp 16000 3086 16425
intro 16426
dne 16427
mp 15998 16422 16428
intro 16429
mp 15992 3086 3086
intro 16431
intro 16432
mp 16000 3086 16433
intro 16434
dne 16435
mp 15992 16430 16436
intro 16437
mp 16001 3086 3086
intro 16439
intro 16440
mp 16003 3086 16441
intro 16442
dne 16443
mp 16001 16438 16444
intro 16445
mp 315 3086 3086
intro 16447
intro 16448
mp 16003 3086 16449
intro 16450
dne 16451
mp 315 16446 16452
intro 16453
mp 16004 16454 3086
mp 16035 3086 16455
intro 16456
gen 16457
mp 16006 16022 16458
intro 16459
dne 16460
gen 16461
gen 16462
gen 16463
gen 16464
mp 787 15989 16465
intro 16466
imp 770 16159
imp 4778 16468
all 16469
all 16470
imp 16471 89
all 16472
imp 16473 89
imp 350 16474
all 16475
spec 16475 5 3086
spec 92 5 3086
mp 7948 16477 16478
intro 16479
= 169 632
imp 16481 89
all 16482
imp 16483 89
imp 16484 16468
all 16485
all 16486
imp 16487 89
all 16488
imp 16489 89
imp 494 16490
imp 16475 16491
all 16492
imp 251 722
all 16494
all 16495
imp 16496 89
all 16497
imp 16498 89
imp 14403 16499
ind 16475
= 0 259
imp 16502 89
all 16503
imp 16504 89
imp 16505 89
imp 257 16506
imp 16507 89
imp 14976 16508
imp 251 16509
all 16510
all 16511
spec 16497 0 3086
imp 97 13995
imp 14436 16514
spec 14000 0 14001
spec 16515 5 16516
mp 251 16517 3086
spec 97 5 3086
mp 14403 16518 16519
mp 7943 14831 16520
intro 16521
dne 16522
intro 16523
intro 16524
gen 16525
gen 16526
mp 16512 16513 16527
intro 16528
intro 16529
mp 16500 16501 16530
mp 350 3086 3086
= 169 634
imp 16533 89
all 16534
imp 16535 89
imp 803 606
imp 16536 16537
all 16538
all 16539
imp 16540 89
all 16541
imp 16542 89
imp 15251 89
all 16544
imp 770 89
all 16546
imp 16547 89
= 794 259
imp 16549 89
all 16550
imp 16551 89
imp 16552 89
imp 257 16553
imp 16554 89
imp 16555 89
all 16556
imp 16557 89
all 16558
spec 406 435 3086
spec 16559 127 16560
spec 16548 5 16561
imp 15312 16237
imp 848 16563
all 16564
all 16565
imp 16566 89
all 16567
imp 16568 89
* 632 435
s 16570
= 169 16571
imp 16572 89
all 16573
imp 16574 89
* 1 16571
+ 16576 17
= 5 16577
imp 16578 89
all 16579
imp 16580 89
imp 16581 89
imp 16575 16582
imp 16583 89
imp 16351 16237
imp 754 16585
all 16586
all 16587
imp 16588 89
imp 16584 16589
imp 16590 89
imp 16591 89
all 16592
= 302 435
imp 16594 89
all 16595
imp 16596 89
= 59 583
imp 16598 89
all 16599
imp 16600 89
imp 4917 16601
imp 315 16602
all 16603
* 634 583
s 16605
= 169 16606
imp 16607 89
all 16608
imp 16609 89
* 1 16606
+ 16611 17
= 5 16612
imp 16613 89
all 16614
imp 16615 89
imp 16616 89
imp 16610 16617
imp 16618 89
= 583 796
imp 16620 89
all 16621
imp 16622 89
imp 16623 89
imp 793 16624
imp 16625 89
= 112 796
imp 16627 89
all 16628
imp 16629 89
imp 16630 89
imp 793 16631
imp 16632 89
imp 16626 16633
imp 1372 16634
all 16635
all 16636
imp 16637 89
imp 16619 16638
imp 16639 89
imp 16640 89
all 16641
imp 16642 89
imp 4917 16643
imp 16604 16644
imp 16597 16645
= 302 583
imp 16647 89
all 16648
imp 16649 89
= 59 590
imp 16651 89
all 16652
imp 16653 89
imp 350 16654
imp 315 16655
all 16656
= 5 15824
imp 16658 89
all 16659
imp 16660 89
imp 16661 89
imp 15823 16662
imp 16663 89
= 590 15305
imp 16665 89
all 16666
imp 16667 89
imp 16668 89
imp 15303 16669
imp 16670 89
= 112 15305
imp 16672 89
all 16673
imp 16674 89
imp 16675 89
imp 15303 16676
imp 16677 89
imp 16671 16678
imp 582 16679
all 16680
all 16681
imp 16682 89
imp 16664 16683
imp 16684 89
imp 16685 89
all 16686
imp 16687 89
imp 16175 16688
imp 16657 16689
imp 16650 16690
all 16691
= 761 592
imp 16693 89
all 16694
imp 16695 89
imp 16696 89
imp 589 16697
imp 16698 89
imp 16699 606
imp 582 16700
all 16701
all 16702
imp 16703 89
imp 578 16704
imp 16705 89
imp 16706 89
all 16707
imp 16708 89
imp 350 16709
imp 571 16710
imp 564 16711
all 16712
all 16713
spec 622 5 3086
spec 16714 112 16715
spec 16692 17 16716
spec 16646 1 16717
mp 430 16718 3086
= 8 590
imp 16720 89
all 16721
imp 16722 89
imp 16723 16601
imp 315 16724
spec 16725 1 3086
mp 315 16726 3086
imp 2546 108
imp 3537 16728
spec 125 1 3086
spec 124 112 16730
spec 16729 435 16731
mp 434 16732 3086
mp 6422 16733 3086
mp 16175 16727 16734
intro 16735
intro 16736
gen 16737
mp 442 16719 16738
= 2451 127
imp 16740 89
all 16741
imp 16742 89
imp 3265 108
imp 15452 16744
spec 124 583 16730
spec 16745 112 16746
* 632 590
s 16748
= 7 16749
imp 16750 89
all 16751
imp 16752 89
* 1 16749
+ 16754 5
= 761 16755
imp 16756 89
all 16757
imp 16758 89
imp 16759 89
imp 16753 16760
imp 16761 89
= 8 761
imp 16763 89
all 16764
imp 16765 89
imp 16762 16766
= 8 794
imp 16768 89
all 16769
imp 16770 89
imp 803 16771
all 16772
= 8 894
imp 16774 89
all 16775
imp 16776 89
imp 15812 16777
all 16778
all 16779
spec 627 583 3086
spec 16780 435 16781
spec 16773 17 16782
spec 16767 1 16783
mp 15251 16784 3086
mp 16723 16747 16785
mp 16743 16786 3086
mp 434 16739 16787
imp 15335 16633
imp 9300 16789
all 16790
all 16791
imp 16792 89
all 16793
imp 16794 89
spec 16793 1 3086
= 5 435
imp 16797 89
= 583 15925
imp 16799 89
all 16800
imp 16801 89
imp 16802 89
imp 15924 16803
imp 16804 89
= 127 15925
imp 16806 89
all 16807
imp 16808 89
imp 16809 89
imp 15924 16810
imp 16811 89
imp 16805 16812
imp 3360 16813
= 435 15305
imp 16815 89
all 16816
imp 16817 89
imp 16818 89
imp 15303 16819
imp 16820 89
imp 16671 16821
imp 969 16822
all 16823
spec 16824 5 3086
spec 16814 1 16825
mp 754 16826 3086
* 369 894
s 16828
= 7 16829
imp 16830 89
all 16831
imp 16832 89
* 1 16829
+ 16834 5
= 1035 16835
imp 16836 89
all 16837
imp 16838 89
imp 16839 89
imp 16833 16840
imp 16841 89
imp 16842 16805
imp 3360 16843
imp 15359 16671
imp 969 16845
all 16846
spec 16847 5 3086
spec 16844 1 16848
mp 754 16849 3086
mp 15312 16850 3086
mp 16351 16827 16851
intro 16852
spec 15455 435 15456
spec 15462 435 15463
mp 848 16855 3086
mp 6214 16854 16856
mp 16798 16857 3086
mp 754 16853 16858
mp 16237 3086 16859
intro 16860
* 6 761
s 16862
= 169 16863
imp 16864 89
all 16865
imp 16866 89
* 1 16863
+ 16868 17
= 127 16869
imp 16870 89
all 16871
imp 16872 89
imp 16873 89
imp 16867 16874
imp 16875 89
subst 4303 5 435 3086 4387
* 844 794
s 16878
= 7 16879
imp 16880 89
all 16881
imp 16882 89
* 1 16879
+ 16884 5
= 894 16885
imp 16886 89
all 16887
imp 16888 89
imp 16889 89
imp 16883 16890
imp 16891 89
* 938 761
s 16893
= 7 16894
imp 16895 89
all 16896
imp 16897 89
* 1 16894
+ 16899 5
= 127 16900
imp 16901 89
all 16902
imp 16903 89
imp 16904 89
imp 16898 16905
imp 16906 89
= 633 16879
imp 16908 89
all 16909
imp 16910 89
+ 16884 127
= 894 16912
imp 16913 89
all 16914
imp 16915 89
imp 16916 89
imp 16911 16917
imp 16918 89
* 938 894
s 16920
= 902 16921
imp 16922 89
all 16923
imp 16924 89
* 1 16921
+ 16926 435
= 1035 16927
imp 16928 89
all 16929
imp 16930 89
imp 16931 89
imp 16925 16932
imp 16933 89
= 7 16921
imp 16935 89
all 16936
imp 16937 89
+ 16926 5
= 1035 16939
imp 16940 89
all 16941
imp 16942 89
imp 16943 89
imp 16938 16944
imp 16945 89
imp 16946 5165
imp 16934 16947
* 903 1035
s 16949
= 169 16950
imp 16951 89
all 16952
imp 16953 89
* 1 16950
+ 16955 17
= 1156 16956
imp 16957 89
all 16958
imp 16959 89
imp 16960 89
imp 16954 16961
imp 16962 89
= 7 16950
imp 16964 89
all 16965
imp 16966 89
+ 16955 5
= 1156 16968
imp 16969 89
all 16970
imp 16971 89
imp 16972 89
imp 16967 16973
imp 16974 89
imp 16975 104
imp 16963 16976
all 16977
* 369 1156
s 16979
= 169 16980
imp 16981 89
all 16982
imp 16983 89
* 1 16980
+ 16985 17
= 1119 16986
imp 16987 89
all 16988
imp 16989 89
imp 16990 89
imp 16984 16991
imp 16992 89
= 7 16980
imp 16994 89
all 16995
imp 16996 89
+ 16985 5
= 1119 16998
imp 16999 89
all 17000
imp 17001 89
imp 17002 89
imp 16997 17003
imp 17004 89
imp 17005 104
imp 16993 17006
all 17007
all 17008
= 1148 533
imp 17010 89
all 17011
imp 17012 89
imp 17013 89
imp 531 17014
imp 17015 89
= 1148 688
imp 17017 89
all 17018
imp 17019 89
imp 17020 89
imp 687 17021
imp 17022 89
imp 17023 104
imp 17016 17024
all 17025
all 17026
all 17027
spec 701 794 3086
spec 17028 761 17029
spec 17009 435 17030
spec 16978 112 17031
spec 16948 1 17032
mp 16919 17033 3086
mp 16892 17034 3086
subst 16907 112 1 17035 3086
intro 17036
* 6 894
s 17038
= 169 17039
imp 17040 89
all 17041
imp 17042 89
* 1 17039
+ 17044 17
= 1035 17045
imp 17046 89
all 17047
imp 17048 89
imp 17049 89
imp 17043 17050
imp 17051 89
subst 13261 435 5 16877 13322
subst 17052 5 435 17053 3086
mp 16892 17037 17054
subst 16876 435 5 16877 17055
mp 16237 3086 17056
intro 17057
mp 16798 16861 17058
intro 17059
dne 17060
intro 17061
intro 17062
gen 17063
gen 17064
mp 16566 16796 17065
intro 17066
intro 17067
mp 16588 3086 3086
intro 17069
intro 17070
mp 16590 3086 17071
intro 17072
dne 17073
mp 16588 17068 17074
intro 17075
mp 16584 3086 3086
intro 17077
intro 17078
mp 16590 3086 17079
intro 17080
dne 17081
mp 16584 17076 17082
intro 17083
mp 16591 17084 3086
mp 16795 3086 17085
intro 17086
gen 17087
mp 16593 16788 17088
intro 17089
dne 17090
mp 16569 3086 17091
intro 17092
gen 17093
mp 16545 16562 17094
intro 17095
dne 17096
mp 16543 3086 17097
intro 17098
gen 17099
mp 16473 16532 17100
intro 17101
dne 17102
intro 17103
= 25 168
imp 17105 89
all 17106
imp 17107 89
imp 186 108
imp 17108 17109
spec 124 193 16730
spec 17110 17 17111
spec 102 1 3086
mp 102 17112 17113
mp 494 17114 3086
mp 350 17104 17115
intro 17116
intro 17117
gen 17118
mp 16493 16531 17119
mp 16476 16480 17120
intro 17121
intro 17122
intro 17123
gen 17124
gen 17125
gen 17126
gen 17127
mp 735 16467 17128
intro 17129
+ 541 5
= 17131 435
imp 17132 89
all 17133
imp 17134 89
imp 17135 89
imp 687 17136
imp 17137 89
+ 541 17
= 17139 435
imp 17140 89
all 17141
imp 17142 89
imp 17143 89
imp 531 17144
imp 17145 89
= 736 16571
imp 17147 89
all 17148
imp 17149 89
* 16571 1
+ 17151 112
= 17152 583
imp 17153 89
all 17154
imp 17155 89
imp 17156 89
imp 17150 17157
imp 17158 89
= 7 16571
imp 17160 89
all 17161
imp 17162 89
+ 17151 5
= 17164 583
imp 17165 89
all 17166
imp 17167 89
imp 17168 89
imp 17163 17169
imp 17170 89
imp 17171 2888
imp 17159 17172
* 16606 1
+ 17174 17
= 17175 590
imp 17176 89
all 17177
imp 17178 89
imp 17179 89
imp 16610 17180
imp 17181 89
= 7 16606
imp 17183 89
all 17184
imp 17185 89
+ 17174 5
= 17187 590
imp 17188 89
all 17189
imp 17190 89
imp 17191 89
imp 17186 17192
imp 17193 89
imp 17194 104
imp 17182 17195
all 17196
= 658 761
imp 17198 89
all 17199
imp 17200 89
imp 17201 89
imp 657 17202
imp 17203 89
= 375 761
imp 17205 89
all 17206
imp 17207 89
imp 17208 89
imp 373 17209
imp 17210 89
imp 17211 104
imp 17204 17212
all 17213
all 17214
spec 677 127 3086
spec 17215 252 17216
spec 17197 5 17217
spec 17173 1 17218
+ 16576 5
= 583 17220
imp 17221 89
all 17222
imp 17223 89
imp 17224 89
imp 17163 17225
imp 17226 89
imp 17227 17171
* 585 1
+ 17229 5
= 17230 590
imp 17231 89
all 17232
imp 17233 89
imp 17234 89
imp 589 17235
imp 17236 89
imp 599 17237
all 17238
= 761 259
imp 17240 89
all 17241
imp 17242 89
imp 17243 89
imp 257 17244
imp 17245 89
= 389 761
imp 17247 89
all 17248
imp 17249 89
imp 17250 89
imp 257 17251
imp 17252 89
imp 17246 17253
all 17254
all 17255
spec 682 127 3086
spec 17256 112 17257
spec 17239 17 17258
spec 17228 5 17259
mp 540 17260 3086
mp 17146 17219 17261
spec 17228 1 17259
mp 695 17263 3086
mp 17138 17262 17264
intro 17265
intro 17266
gen 17267
gen 17268
gen 17269
gen 17270
gen 17271
mp 702 17130 17272
intro 17273
mp 257 3086 3086
intro 17275
intro 17276
mp 265 3086 17277
intro 17278
dne 17279
mp 257 3086 17280
mp 263 3086 3086
intro 17282
intro 17283
mp 265 3086 17284
intro 17285
dne 17286
spec 17141 1 3086
* 499 5
+ 17289 17
= 17290 1
subst 13326 127 259 3086 13462
= 17290 42
= 541 532
spec 66 253 3086
spec 17294 1 17295
refl 389
law 17297
subst 17293 388 258 17296 17298
subst 17291 259 127 17292 17299
mp 390 17288 17300
intro 17301
mp 17143 3086 17302
intro 17303
gen 17304
mp 262 17287 17305
intro 17306
dne 17307
mp 393 17281 17308
intro 17309
intro 17310
gen 17311
gen 17312
gen 17313
gen 17314
mp 683 17274 17315
intro 17316
imp 644 89
all 17318
+ 639 17
= 640 17320
= 3494 3513
imp 17322 8261
spec 13447 17 13448
spec 17323 639 17324
+ 10631 127
= 17326 1
+ 9484 112
+ 10631 112
= 17328 17329
imp 350 2888
imp 121 17331
spec 214 5 3086
spec 17332 1 17333
= 736 634
imp 17335 89
all 17336
imp 17337 89
+ 1376 112
= 17339 583
+ 9484 127
= 17341 583
imp 17342 204
imp 17340 17343
imp 6480 17344
+ 973 127
= 17346 590
+ 11034 435
= 17348 590
imp 17349 204
imp 17347 17350
imp 6611 17351
all 17352
= 2139 903
imp 17354 89
all 17355
imp 17356 89
+ 939 435
= 17358 761
+ 10874 17
= 17360 761
imp 17361 204
imp 17359 17362
imp 17357 17363
all 17364
all 17365
+ 904 112
= 17367 794
* 903 1
+ 17369 17
= 17370 794
imp 17371 204
imp 17368 17372
imp 7443 17373
all 17374
all 17375
all 17376
= 640 894
= 643 894
imp 17379 204
imp 17378 17380
imp 638 17381
all 17382
all 17383
all 17384
all 17385
spec 652 435 3086
spec 17386 127 17387
spec 17377 17 17388
spec 17366 112 17389
spec 17353 1 17390
spec 17345 5 17391
mp 17338 17392 3086
mp 644 17393 3086
mp 641 17394 3086
mp 108 17334 17395
= 17326 583
= 17328 583
imp 17398 350
imp 17397 17399
imp 7114 17400
+ 973 435
= 17402 590
+ 11034 127
= 17404 590
imp 17405 204
imp 17403 17406
imp 7241 17407
all 17408
+ 939 583
= 17410 761
imp 17411 17362
imp 7340 17412
all 17413
all 17414
spec 17377 112 17388
spec 17415 17 17416
spec 17409 5 17417
spec 17401 1 17418
mp 638 17419 3086
mp 641 17420 3086
mp 644 17421 3086
mp 204 17396 17422
subst 4303 5 1 17423 4387
subst 4391 1 5 17424 4503
refl 17320
law 17426
subst 17330 5 1 17425 17427
= 1 17339
refl 643
law 17430
subst 17429 643 435 3086 17431
subst 13310 643 17320 17428 17432
subst 17327 435 17320 17433 3086
mp 17321 17325 17434
mp 5164 3086 17435
intro 17436
gen 17437
mp 17319 3086 17438
intro 17439
dne 17440
mp 37 3086 17441
intro 17442
gen 17443
mp 661 3086 17444
intro 17445
dne 17446
intro 17447
mp 669 3086 3086
intro 17449
intro 17450
mp 671 3086 17451
intro 17452
dne 17453
mp 669 17448 17454
intro 17455
mp 373 3086 3086
intro 17457
intro 17458
mp 671 3086 17459
intro 17460
dne 17461
mp 373 17456 17462
intro 17463
mp 672 17464 3086
intro 17465
mp 662 3086 3086
intro 17467
intro 17468
mp 664 3086 17469
intro 17470
dne 17471
mp 662 17466 17472
intro 17473
mp 657 3086 3086
intro 17475
intro 17476
mp 664 3086 17477
intro 17478
dne 17479
mp 657 17474 17480
intro 17481
mp 665 17482 3086
intro 17483
intro 17484
gen 17485
gen 17486
gen 17487
gen 17488
mp 678 17317 17489
intro 17490
s 17326
+ 17492 1
= 17493 17326
imp 17494 89
all 17495
imp 17496 89
spec 181 640 3086
+ 17339 1
= 17499 17326
imp 17500 89
all 17501
imp 17502 89
= 17493 17339
imp 17504 89
all 17505
imp 17506 89
+ 10634 435
s 17508
+ 17509 1
+ 10630 127
= 17510 17511
imp 17512 89
all 17513
imp 17514 89
+ 17511 1
= 17516 5
imp 17517 89
all 17518
imp 17519 89
= 17510 5
imp 17521 89
all 17522
imp 17523 89
imp 17520 17524
imp 17515 17525
* 938 127
+ 17527 583
s 17528
+ 17529 1
= 17530 17
imp 17531 89
all 17532
imp 17533 89
= 17530 5
imp 17535 89
all 17536
imp 17537 89
imp 108 17538
imp 17534 17539
all 17540
s 640
spec 125 17542 3086
spec 17541 643 17543
spec 17526 640 17544
+ 10631 634
+ 17546 1
= 17547 17339
imp 17548 89
all 17549
imp 17550 89
= 17493 17546
imp 17552 89
all 17553
imp 17554 89
+ 10634 844
= 17510 17556
imp 17557 89
all 17558
imp 17559 89
+ 17556 1
= 17561 5
imp 17562 89
all 17563
imp 17564 89
imp 17565 17524
imp 17560 17566
+ 639 632
spec 17541 17568 17543
spec 17567 643 17569
+ 10631 632
+ 17571 1
= 17572 17546
imp 17573 89
all 17574
imp 17575 89
= 17493 17571
imp 17577 89
all 17578
imp 17579 89
+ 10634 634
= 17510 17581
imp 17582 89
all 17583
imp 17584 89
+ 17581 1
= 17586 5
imp 17587 89
all 17588
imp 17589 89
imp 17590 17524
imp 17585 17591
+ 639 369
spec 17541 17593 17543
spec 17592 17568 17594
= 17542 17593
= 17492 1
imp 17597 17524
spec 110 17542 3086
spec 17598 17593 17599
= 1 17571
addS 639 112
law 17602
refl 17593
law 17604
subst 17601 17593 17542 17603 17605
mp 17596 17600 17606
mp 17580 17595 17607
+ 10631 1
= 17609 10631
imp 17610 89
all 17611
imp 17612 89
+ 10634 1
= 17614 10634
imp 17615 89
all 17616
imp 17617 89
+ 10634 5
= 17586 17619
imp 17620 89
all 17621
imp 17622 89
imp 6967 17623
imp 17618 17624
+ 17527 1
= 17626 17527
imp 17627 89
all 17628
imp 17629 89
+ 17527 17
+ 17631 1
+ 17527 5
= 17632 17633
imp 17634 89
all 17635
imp 17636 89
imp 108 17637
imp 17630 17638
all 17639
+ 15627 1
= 17641 112
imp 17642 89
all 17643
imp 17644 89
+ 15627 17
+ 17646 1
= 17647 135
imp 17648 89
all 17649
imp 17650 89
imp 108 17651
imp 17645 17652
all 17653
all 17654
spec 144 639 3086
spec 17655 639 17656
spec 17640 369 17657
spec 17625 632 17658
spec 92 639 3086
mp 17613 17659 17660
mp 638 17661 3086
mp 17576 17608 17662
mp 17555 17570 17663
+ 1376 1
= 17665 17339
imp 17666 89
all 17667
imp 17668 89
= 17547 1376
imp 17670 89
all 17671
imp 17672 89
= 17561 10630
imp 17674 89
all 17675
imp 17676 89
+ 10630 1
= 17678 5
imp 17679 89
all 17680
imp 17681 89
imp 17682 17565
imp 17677 17683
+ 17527 938
+ 17685 1
= 17686 17
imp 17687 89
all 17688
imp 17689 89
= 17686 5
imp 17691 89
all 17692
imp 17693 89
imp 108 17694
imp 17690 17695
all 17696
spec 125 17568 3086
spec 17697 642 17698
spec 17684 643 17699
* 634 168
+ 17701 1
= 17702 1376
imp 17703 89
all 17704
imp 17705 89
= 17547 17701
imp 17707 89
all 17708
imp 17709 89
* 844 369
= 17561 17711
imp 17712 89
all 17713
imp 17714 89
+ 17711 1
= 17716 5
imp 17717 89
all 17718
imp 17719 89
imp 17720 17565
imp 17715 17721
* 632 6
spec 17697 17723 17698
spec 17722 642 17724
= 17568 17723
= 17546 1
imp 17727 17565
spec 110 17568 3086
spec 17728 17723 17729
= 1 17701
mulS 632 5
law 17732
refl 17723
law 17734
subst 17731 17723 17568 17733 17735
mp 17726 17730 17736
mp 17710 17725 17737
= 17716 973
imp 17739 89
all 17740
imp 17741 89
imp 13995 17742
imp 14158 17743
= 1097 938
imp 17745 89
all 17746
imp 17747 89
+ 9487 1
= 17749 939
imp 17750 89
all 17751
imp 17752 89
imp 108 17753
imp 17748 17754
all 17755
* 903 17
+ 17757 1
= 17758 148
imp 17759 89
all 17760
imp 17761 89
imp 108 17762
imp 6678 17763
all 17764
all 17765
spec 157 632 3086
spec 17766 632 17767
spec 17756 6 17768
spec 17744 1 17769
mp 14154 17770 14192
mp 186 17771 3086
mp 17706 17738 17772
mp 17673 17700 17773
= 643 643
spec 17667 17 3086
mp 17775 17776 17431
intro 17777
mp 17669 17774 17778
mp 17551 17664 17779
mp 17507 17545 17780
= 643 640
= 17339 1
imp 17783 17520
spec 110 643 3086
spec 17784 640 17785
= 1 17326
refl 640
law 17788
subst 17787 640 435 3086 17789
subst 17783 435 640 17790 3086
mp 17782 17786 17791
mp 17503 17781 17792
mp 17497 17498 17793
intro 17794
mp 186 17795 14390
intro 17796
dne 17797
intro 17798
intro 17799
intro 17800
gen 17801
gen 17802
gen 17803
gen 17804
gen 17805
gen 17806
mp 653 17491 17807
intro 17808
imp 4391 89
spec 210 1 3086
spec 209 5 17811
mp 204 17812 5070
imp 2888 121
spec 110 5 3086
spec 17814 1 17815
subst 4391 1 5 3086 4503
mp 104 17816 17817
mp 108 3086 17818
intro 17819
mp 17810 17813 17820
intro 17821
gen 17822
gen 17823
mp 631 17809 17824
intro 17825
+ 5 258
= 17827 127
spec 3535 258 3086
* 5 499
+ 17 17830
= 17831 1
= 25 42
spec 15 5 3086
spec 17833 258 17834
subst 17832 259 127 17292 17835
mp 17828 17829 17836
intro 17837
mp 3537 3086 17838
intro 17839
gen 17840
mp 262 17287 17841
intro 17842
dne 17843
intro 17844
gen 17845
gen 17846
gen 17847
gen 17848
mp 628 17826 17849
intro 17850
* 6 435
s 17852
* 17853 1
* 16571 17
s 17855
= 17854 17856
imp 17857 89
all 17858
imp 17859 89
imp 2349 17860
all 17861
imp 17862 89
all 17863
imp 204 439
imp 315 17865
all 17866
* 6 583
s 17868
* 17869 1
* 15238 17
s 17871
= 17870 17872
imp 17873 89
all 17874
imp 17875 89
imp 494 17876
all 17877
imp 17878 89
all 17879
imp 17880 89
imp 17867 17881
imp 430 17882
spec 513 17 3086
spec 17883 5 17884
mp 564 17885 3086
mp 571 17886 3086
+ 16576 112
= 5 17888
imp 17889 89
all 17890
imp 17891 89
imp 17892 89
imp 17150 17893
imp 17894 89
imp 770 16237
imp 754 17896
all 17897
all 17898
imp 17899 89
imp 17895 17900
imp 17901 89
imp 17902 89
all 17903
imp 17904 89
s 17289
* 498 435
+ 17907 17
* 17906 17908
+ 435 17909
= 17910 533
imp 17911 89
all 17912
imp 17913 89
imp 17914 89
imp 531 17915
imp 17916 89
* 16606 112
s 17918
* 16605 590
+ 17920 127
* 17919 17921
+ 590 17922
= 17923 592
imp 17924 89
all 17925
imp 17926 89
imp 17927 89
imp 589 17928
imp 17929 89
imp 599 17930
imp 582 17931
all 17932
all 17933
imp 17934 89
imp 17917 17935
imp 17936 89
s 388
* 252 127
+ 17939 5
* 17938 17940
+ 127 17941
spec 17903 17942 3086
= 25 498
imp 17944 89
all 17945
imp 17946 89
imp 121 15461
spec 175 5 3086
spec 17948 252 17949
= 128 498
imp 17951 89
all 17952
imp 17953 89
imp 2546 121
imp 6391 17955
imp 108 706
imp 4783 17957
all 17958
spec 125 5 3086
spec 17959 112 17960
spec 17956 252 17961
mp 6087 17962 3086
+ 15139 1
= 17964 498
imp 17965 89
all 17966
imp 17967 89
= 128 15139
imp 17969 89
all 17970
imp 17971 89
* 51 435
= 2145 17973
imp 17974 89
all 17975
imp 17976 89
+ 17973 1
= 17978 5
imp 17979 89
all 17980
imp 17981 89
imp 17982 2546
imp 17977 17983
= 1104 17
imp 17985 89
all 17986
imp 17987 89
imp 108 2607
imp 17988 17989
all 17990
spec 125 112 3086
spec 17991 10659 17992
spec 17984 252 17993
= 112 10659
imp 5165 2546
spec 110 112 3086
spec 17996 10659 17997
= 1 15139
spec 56 112 3086
refl 10659
law 18001
subst 17999 10659 112 18000 18002
mp 17995 17998 18003
mp 17972 17994 18004
= 17978 639
imp 18006 89
all 18007
imp 18008 89
imp 2546 18009
imp 9350 18010
= 302 634
imp 18012 89
all 18013
imp 18014 89
+ 10656 1
= 18016 1376
imp 18017 89
all 18018
imp 18019 89
imp 108 18020
imp 18015 18021
all 18022
= 18016 148
imp 18024 89
all 18025
imp 18026 89
imp 108 18027
imp 564 18028
all 18029
all 18030
spec 157 51 3086
spec 18031 168 18032
spec 18023 112 18033
spec 18011 112 18034
mp 9346 18035 9359
spec 92 112 3086
mp 7611 18036 18037
mp 17968 18005 18038
mp 17954 17963 18039
mp 17947 17950 18040
mp 531 3086 18041
* 1 17940
+ 18043 127
* 18044 253
+ 18045 5
= 17942 18046
spec 17912 18044 3086
s 541
* 18049 17908
+ 435 18050
* 1 17908
+ 18052 435
* 18053 499
+ 18054 17
= 18051 18055
s 17151
* 16570 583
+ 18058 5
* 18057 18059
+ 583 18060
* 1 18059
+ 18062 583
* 18063 16571
+ 18064 5
= 18061 18065
all 18066
s 17174
* 16605 17
+ 18069 5
* 18068 18070
+ 17 18071
* 1 18070
+ 18073 17
* 18074 16606
+ 18075 5
= 18072 18076
all 18077
all 18078
spec 526 252 3086
spec 18079 127 18080
spec 18067 5 18081
spec 18056 1 18082
mp 18047 18048 18083
intro 18084
mp 17914 18042 18085
intro 18086
mp 17917 3086 18087
= 17229 17922
imp 18089 89
all 18090
imp 18091 89
* 15787 1
= 18093 5
imp 18094 89
all 18095
imp 18096 89
+ 761 5
= 18098 15824
imp 18099 89
all 18100
imp 18101 89
imp 18102 89
imp 15823 18103
imp 18104 89
imp 18097 18105
imp 15831 18106
+ 18058 112
* 17856 18108
= 169 15833
imp 18110 89
all 18111
imp 18112 89
+ 15838 17
= 794 18114
imp 18115 89
all 18116
imp 18117 89
imp 18118 89
imp 18113 18119
imp 18120 89
* 15833 1
= 18122 5
imp 18123 89
all 18124
imp 18125 89
+ 794 5
= 18127 18114
imp 18128 89
all 18129
imp 18130 89
imp 18131 89
imp 18113 18132
imp 18133 89
imp 18126 18134
imp 18121 18135
all 18136
= 169 16359
imp 18138 89
all 18139
imp 18140 89
+ 16364 17
= 894 18142
imp 18143 89
all 18144
imp 18145 89
imp 18146 89
imp 18141 18147
imp 18148 89
* 16359 1
= 18150 5
imp 18151 89
all 18152
imp 18153 89
+ 894 5
= 18155 18142
imp 18156 89
all 18157
imp 18158 89
imp 18159 89
imp 18141 18160
imp 18161 89
imp 18154 18162
imp 18149 18163
all 18164
all 18165
= 1035 533
imp 18167 89
all 18168
imp 18169 89
imp 18170 89
imp 531 18171
imp 18172 89
+ 1035 5
= 18174 533
imp 18175 89
all 18176
imp 18177 89
imp 18178 89
imp 531 18179
imp 18180 89
imp 545 18181
imp 18173 18182
all 18183
all 18184
all 18185
spec 559 583 3086
spec 18186 435 18187
spec 18166 5 18188
spec 18137 1 18189
spec 18107 18109 18190
mp 599 18191 3086
= 17229 17919
imp 18193 89
all 18194
imp 18195 89
* 844 590
s 18197
* 18198 127
s 18199
= 18093 18200
imp 18201 89
all 18202
imp 18203 89
* 18200 5
= 18093 18205
imp 18206 89
all 18207
imp 18208 89
imp 18204 18209
= 18122 17
imp 18211 89
all 18212
imp 18213 89
= 18122 69
imp 18215 89
all 18216
imp 18217 89
imp 18214 18218
all 18219
spec 335 17853 3086
spec 18220 17856 18221
spec 18210 18108 18222
* 6 590
s 18224
* 18225 1
= 18226 18200
imp 18227 89
all 18228
imp 18229 89
imp 2602 18230
spec 18231 5 3086
mp 582 18232 3086
mp 18196 18223 18233
mp 18092 18192 18234
intro 18235
intro 18236
gen 18237
gen 18238
mp 17934 18088 18239
intro 18240
mp 17937 17943 18241
intro 18242
mp 17905 3086 18243
intro 18244
gen 18245
mp 17864 17887 18246
intro 18247
dne 18248
intro 18249
intro 18250
intro 18251
gen 18252
gen 18253
gen 18254
gen 18255
mp 623 17851 18256
intro 18257
mp 531 3086 3086
intro 18259
intro 18260
mp 539 3086 18261
intro 18262
dne 18263
mp 531 3086 18264
mp 537 3086 3086
intro 18266
intro 18267
mp 539 3086 18268
intro 18269
dne 18270
+ 583 17
= 18272 17888
imp 18273 89
all 18274
imp 18275 89
= 17151 17
imp 18277 89
all 18278
+ 16611 127
= 1467 18280
imp 18281 89
all 18282
imp 18283 89
* 8 16571
+ 18285 112
= 18272 18286
spec 18282 8 3086
* 18 16606
+ 18289 127
= 3513 18290
* 5 16571
+ 18292 112
subst 13148 583 18293 3086 13257
* 17 16606
+ 18295 127
+ 18296 1
= 18297 18290
* 16606 5
= 1 18299
refl 17151
law 18301
subst 18300 17151 17 3086 18302
subst 5166 17 17151 18303 5582
+ 18296 18299
= 18305 1
* 1 11303
+ 8373 112
+ 11304 18308
+ 5 18309
+ 11831 18310
+ 18307 18311
+ 1 18312
= 1 18290
= 18290 1
+ 11304 8373
+ 5 18316
+ 11831 18317
+ 18307 18318
+ 1 18319
+ 18320 112
+ 11324 8375
+ 17 18322
+ 9175 18323
+ 12539 18324
+ 5 18325
+ 18326 127
= 18327 1
+ 18319 112
+ 1 18329
+ 18325 127
+ 5 18331
= 18332 8
= 18331 1
+ 18318 112
+ 18307 18335
+ 18324 127
+ 12539 18337
+ 12539 1
= 18338 18339
= 18337 1
+ 18317 112
+ 11831 18342
+ 18323 127
+ 9175 18344
+ 9175 1
= 18345 18346
= 18344 1
+ 18316 112
+ 5 18349
+ 18322 127
+ 17 18351
= 18352 25
+ 18322 1
+ 8375 1
+ 11324 18355
= 18354 18356
+ 11461 5
+ 18358 1
+ 11461 8
= 18359 18360
all 18361
spec 23 11304 3086
spec 18362 8373 18363
spec 18357 112 18364
refl 18350
law 18366
subst 18353 18349 18309 18365 18367
+ 18323 1
+ 17 18354
= 18369 18370
+ 112 8
= 159 18372
all 18373
spec 23 5 3086
spec 18374 18316 18375
spec 18371 112 18376
subst 18348 18350 18310 18368 18377
refl 18343
law 18379
subst 18347 18342 18310 18378 18380
+ 18324 1
+ 9175 18369
= 18382 18383
+ 9177 5
+ 18385 1
+ 9177 8
= 18386 18387
all 18388
spec 23 11831 3086
spec 18389 18317 18390
spec 18384 112 18391
subst 18341 18343 18311 18381 18392
refl 18336
law 18394
subst 18340 18335 18311 18393 18395
+ 18325 1
+ 12539 18382
= 18397 18398
+ 12546 5
+ 18400 1
+ 12546 8
= 18401 18402
all 18403
spec 23 18307 3086
spec 18404 18318 18405
spec 18399 112 18406
subst 18334 18336 18312 18396 18407
refl 18330
law 18409
subst 18333 18329 18312 18408 18410
+ 18326 1
+ 5 18397
= 18412 18413
spec 23 1 3086
spec 22 18319 18415
spec 18414 112 18416
subst 18328 18330 18313 18411 18417
= 18290 3494
= 18289 1
+ 11303 435
+ 51 18421
* 13 18422
+ 5 17
+ 11295 583
+ 51 18425
* 18424 18426
= 18427 1
+ 18307 11831
+ 1 18429
+ 18430 18317
+ 12539 9175
+ 5 18432
+ 18433 18323
= 18434 1
+ 18429 18317
+ 1 18436
+ 18432 18323
+ 5 18438
= 18439 8
+ 18432 1
+ 12539 18346
= 18441 18442
spec 18404 11831 18405
spec 18443 18317 18444
refl 18437
law 18446
subst 18440 18436 18319 18445 18447
+ 18433 1
+ 5 18441
= 18449 18450
spec 22 18429 18415
spec 18451 18317 18452
subst 18435 18437 18320 18448 18453
* 1 18422
* 5 18422
+ 18455 18456
* 5 18426
* 17 18426
+ 18458 18459
= 18460 1
+ 18430 18456
+ 18433 18459
= 18463 18449
= 18459 1
* 5 18421
+ 8215 18466
* 17 51
* 17 18425
+ 18468 18469
= 18470 1
+ 5 18466
+ 17 18469
= 18473 25
+ 11295 1
* 17 18475
+ 11324 70
= 18476 18477
spec 12487 11303 12488
spec 18478 435 18479
refl 18472
law 18481
subst 18474 18466 18316 18480 18482
+ 1 18469
= 18470 18484
spec 53 5 3086
refl 18467
law 18487
subst 18485 8215 5 18486 18488
subst 18471 18472 18317 18483 18489
* 17 302
+ 18468 70
= 18491 18492
spec 12487 51 12488
spec 18493 18421 18494
subst 18465 18467 18317 18490 18495
refl 18462
law 18497
subst 18464 18456 18317 18496 18498
+ 1 18459
= 18460 18500
= 18458 1
* 1 18421
+ 52 18503
* 5 18425
+ 8215 18505
= 18506 1
+ 1 18503
+ 5 18505
= 18509 8
* 5 18475
+ 12539 59
= 18511 18512
spec 74 1 3086
spec 73 11303 18514
spec 18513 435 18515
refl 18508
law 18517
subst 18510 18503 18429 18516 18518
+ 1 18505
= 18506 18520
refl 18504
law 18522
subst 18521 52 1 8218 18523
subst 18507 18508 18430 18519 18524
* 5 302
+ 8215 59
= 18526 18527
spec 73 51 18514
spec 18528 18421 18529
subst 18502 18504 18430 18525 18530
refl 18457
law 18532
subst 18501 18455 18430 18531 18533
subst 18461 18462 18431 18499 18534
* 18424 1
+ 59 70
= 18536 18537
spec 80 1 3086
spec 79 5 18539
spec 18538 18422 18540
subst 18428 18457 18431 18535 18541
subst 18428 18431 18320 18454 18542
* 13 16571
* 18424 16606
= 18545 18536
= 16606 1
+ 18421 51
+ 18425 51
= 18549 1
+ 11303 10430
+ 11295 302
+ 51 18475
= 18552 18553
+ 11326 8
+ 11326 1
+ 5 18556
= 18555 18557
all 18558
spec 34 11303 3086
spec 18559 51 18560
spec 18554 435 18561
+ 11303 3180
+ 11295 3119
= 18564 18475
refl 18563
law 18566
subst 18565 3180 10430 10461 18567
+ 18425 1
+ 11295 1104
= 18569 18570
+ 11326 5
+ 18572 1
= 18573 18555
all 18574
spec 23 11303 3086
spec 18575 435 18576
spec 18571 51 18577
subst 18550 18563 18551 18568 18578
subst 18550 18551 18422 18562 18579
s 18421
= 1 18549
+ 18421 0
s 18583
+ 18425 0
s 18585
= 18586 193
add0 18421
law 18588
refl 18584
law 18590
subst 18587 18583 18421 18589 18591
addS 18421 0
law 18593
subst 18550 18584 18581 18592 18594
refl 18548
law 18596
subst 18582 18548 18581 18595 18597
= 16606 193
= 16605 1
* 3490 435
* 10430 583
= 18602 1
+ 435 11303
spec 10459 11303 10460
+ 17973 11303
* 51 583
+ 18607 11295
+ 1 11295
= 18608 18609
spec 56 435 3086
refl 18606
law 18612
subst 18610 17973 435 18611 18613
= 12494 12496
spec 10720 127 10721
spec 18615 435 18616
subst 18603 18606 18604 18614 18617
subst 18603 18604 18421 18605 18618
= 16605 8366
= 634 1
spec 12948 51 12949
= 1 3180
= 3180 1
s 8042
= 10465 193
add0 127
law 18627
refl 18625
law 18629
subst 18626 8042 127 18628 18630
addS 127 0
law 18632
subst 18624 18625 632 18631 18633
refl 3092
law 18635
subst 18623 3092 632 18634 18636
subst 18621 3092 3490 18622 18637
refl 16570
law 18639
subst 18620 632 3490 18638 18640
subst 18600 18601 18421 18619 18641
refl 16571
law 18643
subst 18599 16570 18421 18642 18644
subst 18547 18581 18548 18598 18645
subst 18547 18548 18422 18580 18646
refl 18544
law 18648
subst 18546 16571 18422 18647 18649
= 18289 16611
spec 17833 1 17834
refl 18285
law 18653
subst 18651 8 13 18652 18654
subst 18420 18544 18423 18650 18655
subst 18420 18423 18320 18543 18656
refl 18286
law 18658
subst 18419 18285 18320 18657 18659
subst 18315 18321 18313 18418 18660
subst 18314 18286 18313 18661 18659
+ 18310 18430
+ 8375 127
+ 11324 18664
+ 17 18665
+ 18666 18433
= 18667 1
+ 11831 18309
+ 18307 18669
+ 1 18670
+ 5 18671
+ 9175 18665
+ 12539 18673
+ 5 18674
+ 17 18675
= 18676 1
+ 5 18670
+ 1 18678
+ 17 18674
+ 5 18680
= 18681 8
= 18680 1
+ 5 18669
+ 18307 18684
+ 17 18673
+ 12539 18686
= 18687 18339
+ 17 18346
+ 9175 25
= 18689 18690
+ 5 113
= 18372 18692
all 18693
spec 34 5 3086
spec 18694 11831 18695
spec 18691 18309 18696
refl 18685
law 18698
subst 18688 18684 18311 18697 18699
+ 17 18339
+ 12539 25
= 18701 18702
spec 18694 18307 18695
spec 18703 18669 18704
subst 18683 18685 18312 18700 18705
refl 18679
law 18707
subst 18682 18678 18312 18706 18708
spec 18694 1 18695
spec 32 18670 18710
subst 18677 18679 18313 18709 18711
+ 18309 18430
+ 5 18713
+ 18665 18433
+ 17 18715
= 18716 25
= 18715 1
+ 11831 18308
+ 18307 18719
+ 1 18720
+ 11304 18721
+ 9175 18664
+ 12539 18723
+ 5 18724
+ 11324 18725
= 18726 1
+ 11304 18720
+ 1 18728
+ 11324 18724
+ 5 18730
= 18731 8
= 18730 1
+ 11304 18719
+ 18307 18734
+ 11324 18723
+ 12539 18736
= 18737 18339
+ 11324 18346
+ 11324 1
+ 9175 18740
= 18739 18741
+ 11461 1
+ 5 18743
= 18360 18744
all 18745
spec 34 11304 3086
spec 18746 11831 18747
spec 18742 18308 18748
refl 18735
law 18750
subst 18738 18734 18669 18749 18751
+ 11324 18339
+ 12539 18740
= 18753 18754
spec 18746 18307 18747
spec 18755 18719 18756
subst 18733 18735 18670 18752 18757
refl 18729
law 18759
subst 18732 18728 18670 18758 18760
+ 11324 8
+ 5 18740
= 18762 18763
spec 18746 1 18747
spec 18764 18720 18765
subst 18727 18729 18671 18761 18766
+ 18308 18430
+ 11304 18768
+ 18664 18433
+ 11324 18770
= 18771 18740
= 18770 1
+ 11831 112
+ 18307 18774
+ 1 18775
+ 8373 18776
+ 9175 127
+ 12539 18778
+ 5 18779
+ 8375 18780
= 18781 1
+ 8373 18775
+ 1 18783
+ 8375 18779
+ 5 18785
= 18786 8
= 18785 1
+ 8373 18774
+ 18307 18789
+ 8375 18778
+ 12539 18791
= 18792 18339
+ 8375 18346
+ 9175 18355
= 18794 18795
+ 10749 8
+ 5 10765
= 18797 18798
all 18799
spec 34 8373 3086
spec 18800 11831 18801
spec 18796 112 18802
refl 18790
law 18804
subst 18793 18789 18719 18803 18805
+ 8375 18339
+ 12539 18355
= 18807 18808
spec 18800 18307 18801
spec 18809 18774 18810
subst 18788 18790 18720 18806 18811
refl 18784
law 18813
subst 18787 18783 18720 18812 18814
+ 8375 8
+ 5 18355
= 18816 18817
spec 18800 1 18801
spec 18818 18775 18819
subst 18782 18784 18721 18815 18820
+ 112 18430
+ 8373 18822
+ 127 18433
+ 8375 18824
= 18825 18355
= 18824 1
+ 112 18429
+ 1 18828
+ 127 18432
+ 5 18830
= 18831 8
= 18830 1
+ 112 11831
+ 18307 18834
+ 127 9175
+ 12539 18836
= 18837 18339
spec 3495 11831 3496
refl 18835
law 18840
subst 18838 18834 18774 18839 18841
+ 127 18339
+ 12539 128
= 18843 18844
+ 435 8
+ 5 2145
= 18846 18847
all 18848
spec 34 112 3086
spec 18849 18307 18850
spec 18845 11831 18851
subst 18833 18835 18775 18842 18852
refl 18829
law 18854
subst 18832 18828 18775 18853 18855
+ 5 128
= 10793 18857
spec 18849 1 18850
spec 18858 18429 18859
subst 18827 18829 18776 18856 18860
refl 18823
law 18862
subst 18826 18822 18776 18861 18863
+ 18664 1
+ 8375 128
= 18865 18866
+ 10749 5
+ 18868 1
= 18869 18797
all 18870
spec 23 8373 3086
spec 18871 112 18872
spec 18867 18430 18873
subst 18773 18823 18777 18864 18874
subst 18773 18777 18721 18821 18875
refl 18769
law 18877
subst 18772 18768 18721 18876 18878
+ 18665 1
+ 11324 18865
= 18880 18881
spec 18362 18308 18363
spec 18882 18430 18883
subst 18718 18769 18722 18879 18884
subst 18718 18722 18671 18767 18885
refl 18714
law 18887
subst 18717 18713 18671 18886 18888
+ 18666 1
+ 17 18880
= 18890 18891
spec 18374 18309 18375
spec 18892 18430 18893
subst 18668 18714 18672 18889 18894
subst 18668 18672 18313 18712 18895
+ 18310 17151
+ 18666 18299
= 18898 18890
= 18299 1
* 18422 1
* 18426 5
= 18902 1
* 18421 1
+ 55 18904
* 18425 5
+ 233 18906
= 18907 1
+ 1 18904
+ 5 18906
= 18910 8
= 18906 1
* 11303 1
+ 18913 11839
* 11295 5
+ 18915 9183
= 18916 1
+ 18307 11839
+ 12539 9183
= 18919 18339
refl 18918
law 18921
subst 18920 11839 11831 11844 18922
= 18916 12503
= 18915 1
* 127 11831
* 435 9175
= 18927 1
* 11880 435
* 8373 1
* 5 11839
= 18930 18931
spec 85 127 11836
spec 18932 435 18933
* 4389 435
* 8386 583
= 18936 8366
= 11839 11831
spec 66 127 3086
spec 18938 1 18939
refl 18935
law 18941
subst 18937 4389 11880 18940 18942
= 1 18936
spec 12218 1 12219
spec 11787 435 18945
subst 18944 18935 18926 18946 18942
subst 18928 18935 18929 18943 18947
subst 18928 18929 18307 18934 18948
* 127 11839
* 435 9183
= 18951 11839
refl 18950
law 18953
subst 18952 11839 11831 11844 18954
spec 12713 1 12714
subst 18925 18950 18926 18955 18956
subst 18925 18926 18307 18949 18957
refl 18914
law 18959
subst 18924 18913 18307 18958 18960
subst 18917 18918 18429 18923 18961
* 18425 1
+ 12711 8340
= 18963 18964
* 18572 1
+ 12737 59
= 18966 18967
all 18968
spec 80 11303 3086
spec 18969 435 18970
spec 18965 1 18971
subst 18912 18914 18429 18962 18972
refl 18909
law 18974
subst 18911 18904 18429 18973 18975
+ 1 18906
= 18907 18977
refl 18905
law 18979
subst 18978 55 1 12505 18980
subst 18908 18909 18430 18976 18981
* 18426 1
+ 55 18963
= 18983 18984
spec 10720 18421 10721
spec 18985 1 18986
subst 18903 18905 18430 18982 18987
= 18299 64
subst 18989 16571 18422 18647 18302
subst 18900 18901 18430 18988 18990
refl 18897
law 18992
subst 18899 17151 18430 18991 18993
+ 1 18299
= 18305 18995
= 18296 1
= 18296 3494
= 18295 1
= 18295 70
refl 18292
law 19001
subst 19000 16571 18422 18647 19002
subst 18999 18456 18317 18496 19003
refl 18293
law 19005
subst 18998 18292 18317 19004 19006
subst 18997 18342 18310 18378 19007
+ 18293 17151
refl 19009
law 19010
subst 18996 18293 18310 19008 19011
subst 18306 18897 18663 18994 19012
subst 18306 18663 18313 18896 19013
subst 18306 18313 18286 18662 19014
subst 18298 17151 17 18304 19015
subst 18291 18293 583 18294 19016
mp 18287 18288 19017
intro 19018
mp 18284 3086 19019
intro 19020
gen 19021
mp 18279 3086 19022
intro 19023
dne 19024
mp 18276 3086 19025
intro 19026
gen 19027
mp 536 18271 19028
intro 19029
dne 19030
mp 550 18265 19031
intro 19032
intro 19033
intro 19034
gen 19035
gen 19036
gen 19037
gen 19038
gen 19039
mp 560 18258 19040
intro 19041
+ 4301 17
* 737 19043
+ 112 19044
= 19045 1
* 1 8358
* 112 112
* 17 19048
* 1 19049
+ 17 8358
+ 5 19051
+ 19050 19052
+ 19047 19053
+ 11291 19054
+ 64 19055
* 5 19043
+ 19057 112
* 19058 632
+ 19059 17
= 1 19060
= 19060 1
+ 19050 19051
+ 19047 19063
+ 11291 19064
+ 64 19065
+ 19066 5
* 112 127
* 5 19068
* 127 127
* 112 19070
* 5 19071
+ 112 19068
+ 19072 19073
+ 19069 19074
+ 11337 19075
+ 8356 19076
+ 19077 17
= 19078 1
+ 19065 5
+ 64 19080
+ 19076 17
+ 8356 19082
= 19083 12055
= 19082 1
+ 19064 5
+ 11291 19086
+ 19075 17
+ 11337 19088
= 19089 11366
= 19088 1
+ 19063 5
+ 19047 19092
+ 19074 17
+ 19069 19094
+ 19069 1
= 19095 19096
= 19094 1
+ 19051 5
+ 19050 19099
+ 19073 17
+ 19072 19101
+ 19072 1
= 19102 19103
= 19101 1
+ 5 8358
+ 17 19106
+ 112 25
+ 17 113
= 19108 19109
all 18858
spec 34 17 3086
spec 19111 5 19112
spec 19110 8358 19113
+ 17 12033
+ 19068 17
+ 112 19116
= 19117 113
+ 19068 1
+ 1 19068
= 19119 19120
spec 15 8358 3086
spec 19121 5 19122
refl 19115
law 19124
subst 19118 12033 19106 19123 19125
+ 19073 1
+ 112 19119
= 19127 19128
spec 10795 8358 10796
spec 19129 5 19130
subst 19105 19115 19107 19126 19131
subst 19105 19107 19052 19114 19132
refl 19100
law 19134
subst 19104 19099 19052 19133 19135
+ 19074 1
+ 19072 19127
= 19137 19138
* 435 435
* 127 19140
* 17 19141
+ 19142 5
+ 19143 1
+ 19142 8
= 19144 19145
all 19146
spec 23 19050 3086
spec 19147 19051 19148
spec 19139 5 19149
subst 19098 19100 19053 19136 19150
refl 19093
law 19152
subst 19097 19092 19053 19151 19153
+ 19075 1
+ 19069 19137
= 19155 19156
* 17 11303
+ 19158 5
+ 19159 1
+ 19158 8
= 19160 19161
all 19162
spec 23 19047 3086
spec 19163 19063 19164
spec 19157 5 19165
subst 19091 19093 19054 19154 19166
refl 19087
law 19168
subst 19090 19086 19054 19167 19169
+ 19076 1
+ 11337 19155
= 19171 19172
spec 11742 19064 11743
spec 19173 5 19174
subst 19085 19087 19055 19170 19175
refl 19081
law 19177
subst 19084 19080 19055 19176 19178
+ 19077 1
+ 8356 19171
= 19180 19181
spec 12968 19065 12969
spec 19182 5 19183
subst 19079 19081 19056 19179 19184
= 19060 42
= 19059 1
+ 19047 17
+ 64 19188
* 19189 3488
+ 19069 112
+ 8356 19191
* 19192 3490
= 19193 1
+ 64 11291
+ 19195 19064
+ 8356 11337
+ 19197 1
+ 8356 11366
= 19198 19199
spec 12968 11291 12969
spec 19200 19064 19201
* 64 3488
* 19188 3488
+ 19203 19204
* 8356 3490
* 19191 3490
+ 19206 19207
= 19208 1
+ 19195 19204
+ 19197 19207
= 19211 19198
= 19207 1
+ 19047 19050
+ 19214 19051
+ 19069 19072
+ 19216 1
+ 19069 19103
= 19217 19218
spec 19163 19050 19164
spec 19219 19051 19220
* 19047 3488
* 17 3488
+ 19222 19223
* 19069 3490
* 112 3490
+ 19225 19226
= 19227 1
+ 19214 19223
+ 19216 19226
= 19230 19217
= 19226 1
+ 18468 8358
* 112 51
+ 19234 19068
= 19235 19120
spec 53 17 3086
refl 19233
law 19238
subst 19236 18468 17 19237 19239
* 112 302
+ 19234 324
= 19241 19242
* 127 8
* 127 5
+ 19245 4389
= 19244 19246
all 19247
spec 74 17 3086
spec 19248 51 19249
spec 19243 112 19250
subst 19232 19233 19051 19240 19251
refl 19229
law 19253
subst 19231 19223 19051 19252 19254
+ 1 19226
= 19227 19256
= 19225 1
* 19047 51
* 19047 112
+ 19259 19260
* 19069 51
* 19069 127
+ 19262 19263
= 19264 1
+ 19047 19260
+ 19069 19263
= 19267 19096
= 19263 1
* 8358 112
* 1 19270
* 19068 127
* 5 19272
= 19273 59
* 19068 1
* 112 4389
= 19275 19276
* 19245 1
* 127 59
= 19278 19279
all 19280
spec 86 17 3086
spec 19281 112 19282
spec 19277 112 19283
refl 19271
law 19285
subst 19274 19270 19049 19284 19286
* 19069 1
* 5 19275
= 19288 19289
spec 85 8358 11836
spec 19290 112 19291
subst 19269 19271 19050 19287 19292
refl 19266
law 19294
subst 19268 19260 19050 19293 19295
+ 1 19263
= 19264 19297
spec 53 19047 3086
refl 19261
law 19300
subst 19298 19259 19047 19299 19301
subst 19265 19266 19214 19296 19302
* 19069 302
+ 19262 19288
= 19304 19305
* 19158 8
* 19158 5
* 19158 1
+ 19308 19309
= 19307 19310
all 19311
spec 74 19047 3086
spec 19312 51 19313
spec 19306 112 19314
subst 19258 19261 19214 19303 19315
refl 19224
law 19317
subst 19257 19222 19214 19316 19318
subst 19228 19229 19215 19255 19319
* 19191 1
+ 19288 324
= 19321 19322
* 19159 1
+ 19309 59
= 19324 19325
all 19326
spec 80 19047 3086
spec 19327 17 19328
spec 19323 3488 19329
subst 19213 19224 19215 19320 19330
subst 19213 19215 19064 19221 19331
refl 19210
law 19333
subst 19212 19204 19064 19332 19334
+ 1 19207
= 19208 19336
= 19206 1
* 64 51
+ 19339 11980
* 8356 51
+ 19341 11983
= 19342 1
+ 64 11980
+ 8356 11983
= 19345 12055
refl 19344
law 19347
subst 19346 11980 11291 12025 19348
+ 1 11983
= 19342 19350
spec 53 64 3086
refl 19340
law 19353
subst 19351 19339 64 19352 19354
subst 19343 19344 19195 19349 19355
* 8356 302
+ 19341 12021
= 19357 19358
spec 12928 51 12929
spec 19359 112 19360
subst 19338 19340 19195 19356 19361
refl 19205
law 19363
subst 19337 19203 19195 19362 19364
subst 19209 19210 19196 19335 19365
* 19192 1
+ 12021 19321
= 19367 19368
spec 12037 19188 12038
spec 19369 3488 19370
subst 19194 19205 19196 19366 19371
subst 19194 19196 19066 19202 19372
* 19189 369
* 19192 632
= 19375 19367
= 632 1
= 1 3092
= 3092 1
s 7985
= 18625 193
add0 112
law 19382
refl 19380
law 19384
subst 19381 7985 112 19383 19385
addS 112 0
law 19387
subst 19379 19380 369 19386 19388
refl 3099
law 19390
subst 19378 3099 369 19389 19391
subst 19377 3099 3488 3515 19392
refl 19374
law 19394
subst 19376 369 3488 19393 19395
* 1 632
= 19059 19397
= 19058 1
+ 64 19047
+ 19400 17
+ 8356 19069
+ 19402 1
+ 8356 19096
= 19403 19404
spec 12968 19047 12969
spec 19405 17 19406
= 19058 3513
= 19057 1
* 1 19106
* 5 25
+ 8356 59
= 19411 19412
spec 73 5 18514
spec 19413 8358 19414
= 19057 59
= 19043 1
= 19043 42
= 4389 11880
spec 66 112 3086
spec 19419 17 19420
refl 516
law 19422
subst 19418 419 8358 19421 19423
subst 19417 12033 19106 19123 19424
refl 519
law 19426
subst 19416 516 19106 19425 19427
subst 19409 19410 19400 19415 19428
refl 520
law 19430
subst 19408 519 19400 19429 19431
subst 19399 19401 19189 19407 19432
refl 521
law 19434
subst 19398 520 19189 19433 19435
subst 19187 19374 19190 19396 19436
subst 19187 19190 19066 19373 19437
refl 522
law 19439
subst 19186 521 19066 19438 19440
subst 19062 19067 19056 19185 19441
subst 19061 522 19056 19442 19440
+ 19050 19106
+ 19047 19444
+ 11291 19445
+ 64 19446
+ 17 19447
+ 17 19068
+ 19072 19449
+ 19069 19450
+ 11337 19451
+ 8356 19452
+ 112 19453
= 19454 1
+ 17 19446
+ 64 19456
+ 112 19452
+ 8356 19458
= 19459 12055
= 19458 1
+ 17 19445
+ 11291 19462
+ 112 19451
+ 11337 19464
= 19465 11366
= 19464 1
+ 17 19444
+ 19047 19468
+ 112 19450
+ 19069 19470
= 19471 19096
= 19470 1
+ 19050 19107
+ 112 19449
+ 19072 19475
= 19476 19103
refl 19474
law 19478
subst 19477 19107 19052 19114 19479
+ 112 19103
+ 19072 113
= 19481 19482
spec 19111 19050 19112
spec 19483 19106 19484
subst 19473 19474 19053 19480 19485
refl 19469
law 19487
subst 19472 19468 19053 19486 19488
+ 112 19096
+ 19069 113
= 19490 19491
spec 19111 19047 19112
spec 19492 19444 19493
subst 19467 19469 19054 19489 19494
refl 19463
law 19496
subst 19466 19462 19054 19495 19497
+ 112 11366
+ 11337 113
= 19499 19500
spec 19111 11291 19112
spec 19501 19445 19502
subst 19461 19463 19055 19498 19503
refl 19457
law 19505
subst 19460 19456 19055 19504 19506
+ 112 12055
+ 8356 113
= 19508 19509
spec 19111 64 19112
spec 19510 19446 19511
subst 19455 19457 19056 19507 19512
= 19045 113
= 19044 1
+ 1 8390
+ 51 19516
* 19517 19106
+ 5 11301
+ 51 19519
* 19520 19449
= 19521 1
+ 11291 19214
+ 64 19523
+ 19106 19524
+ 11337 19216
+ 8356 19526
+ 19449 19527
= 19528 1
+ 19050 8358
+ 19047 19530
+ 11291 19531
+ 64 19532
+ 5 19533
+ 19072 19068
+ 19069 19535
+ 11337 19536
+ 8356 19537
+ 17 19538
= 19539 1
+ 5 19532
+ 64 19541
+ 17 19537
+ 8356 19543
= 19544 12055
= 19543 1
+ 5 19531
+ 11291 19547
+ 17 19536
+ 11337 19549
= 19550 11366
= 19549 1
+ 5 19530
+ 19047 19553
+ 17 19535
+ 19069 19555
= 19556 19096
+ 17 19103
+ 19072 25
= 19558 19559
spec 18694 19050 18695
spec 19560 8358 19561
refl 19554
law 19563
subst 19557 19553 19444 19562 19564
+ 17 19096
+ 19069 25
= 19566 19567
spec 18694 19047 18695
spec 19568 19530 19569
subst 19552 19554 19445 19565 19570
refl 19548
law 19572
subst 19551 19547 19445 19571 19573
+ 17 11366
+ 11337 25
= 19575 19576
spec 18694 11291 18695
spec 19577 19531 19578
subst 19546 19548 19446 19574 19579
refl 19542
law 19581
subst 19545 19541 19446 19580 19582
+ 17 12055
+ 8356 25
= 19584 19585
spec 18694 64 18695
spec 19586 19532 19587
subst 19540 19542 19447 19583 19588
+ 8358 19524
+ 5 19590
+ 19068 19527
+ 17 19592
= 19593 25
= 19592 1
+ 8358 19523
+ 64 19596
+ 19068 19526
+ 8356 19598
= 19599 12055
= 19598 1
+ 8358 19214
+ 11291 19602
+ 19068 19216
+ 11337 19604
= 19605 11366
= 19604 1
+ 8358 19050
+ 19047 19608
+ 19068 19072
+ 19069 19610
= 19611 19096
spec 19121 19050 19122
refl 19609
law 19614
subst 19612 19608 19530 19613 19615
+ 19068 19096
+ 19069 19119
= 19617 19618
+ 11303 8
+ 11303 1
+ 5 19621
= 19620 19622
all 19623
spec 34 8358 3086
spec 19624 19047 19625
spec 19619 19050 19626
subst 19607 19609 19531 19616 19627
refl 19603
law 19629
subst 19606 19602 19531 19628 19630
+ 19068 11366
+ 11337 19119
= 19632 19633
spec 19624 11291 19625
spec 19634 19214 19635
subst 19601 19603 19532 19631 19636
refl 19597
law 19638
subst 19600 19596 19532 19637 19639
+ 19068 12055
+ 8356 19119
= 19641 19642
spec 19624 64 19625
spec 19643 19523 19644
subst 19595 19597 19533 19640 19645
refl 19591
law 19647
subst 19594 19590 19533 19646 19648
+ 19449 1
+ 17 19119
= 19650 19651
spec 18374 8358 18375
spec 19652 19524 19653
subst 19529 19591 19534 19649 19654
subst 19529 19534 19447 19589 19655
* 51 19106
* 19516 19106
+ 19657 19658
* 51 19449
* 19519 19449
+ 19660 19661
= 19662 1
+ 19106 19658
+ 19449 19661
= 19665 19650
= 19661 1
+ 11291 19050
+ 19400 19668
+ 11337 19072
+ 19402 19670
= 19671 1
+ 19047 19668
+ 64 19673
+ 19069 19670
+ 8356 19675
= 19676 12055
+ 19069 11366
+ 11337 19096
= 19678 19679
+ 19158 1
+ 5 19681
= 19161 19682
all 19683
spec 34 19047 3086
spec 19684 11291 19685
spec 19680 19050 19686
refl 19674
law 19688
subst 19677 19673 19523 19687 19689
spec 19405 19668 19406
subst 19672 19674 19524 19690 19691
* 8390 19106
+ 19410 19693
* 5 19449
* 11301 19449
+ 19695 19696
= 19697 1
+ 19400 19693
+ 19402 19696
= 19700 19403
= 19696 1
* 8390 5
* 8390 8358
+ 19703 19704
* 11301 17
* 11301 19068
+ 19706 19707
= 19708 1
+ 11291 19704
+ 11337 19707
= 19711 11366
= 19707 1
* 112 8358
* 1 19714
* 127 19068
* 5 19716
= 19717 59
= 19716 1
* 419 112
* 4301 127
= 19721 11880
refl 19720
law 19723
subst 19722 419 8358 19421 19724
= 1 19721
* 4301 1
* 127 324
= 19727 19728
spec 11788 17 11789
spec 19729 112 19730
subst 19726 19720 19714 19731 19724
subst 19719 19720 19270 19725 19732
subst 19719 19270 19049 19284 19733
refl 19715
law 19735
subst 19718 19714 19049 19734 19736
* 11301 1
* 5 4389
= 19738 19739
spec 85 112 11836
spec 19740 8358 19741
subst 19713 19715 19050 19737 19742
refl 19710
law 19744
subst 19712 19704 19050 19743 19745
+ 1 19707
= 19708 19747
= 19706 1
* 1 148
* 5 146
= 19751 59
spec 19419 5 19420
refl 19750
law 19754
subst 19752 148 11290 19753 19755
spec 19740 5 19741
subst 19749 19750 11291 19756 19757
refl 19705
law 19759
subst 19748 19703 11291 19758 19760
subst 19709 19710 19668 19746 19761
* 11301 25
+ 19706 19738
= 19763 19764
* 8351 8
* 8351 5
* 8351 1
+ 19767 19768
= 19766 19769
all 19770
spec 74 8390 3086
spec 19771 5 19772
spec 19765 8358 19773
subst 19702 19705 19668 19762 19774
refl 19699
law 19776
subst 19701 19693 19668 19775 19777
+ 1 19696
= 19697 19779
refl 19694
law 19781
subst 19780 19410 19400 19415 19782
subst 19698 19699 19669 19778 19783
* 19519 1
+ 59 19738
= 19785 19786
spec 79 8390 18539
spec 19787 19106 19788
subst 19667 19694 19669 19784 19789
subst 19667 19669 19524 19692 19790
refl 19664
law 19792
subst 19666 19658 19524 19791 19793
+ 1 19661
= 19662 19795
= 19660 1
* 51 8358
+ 233 19798
* 51 19068
+ 10656 19800
= 19801 1
+ 5 19798
+ 17 19800
= 19804 25
spec 56 8358 3086
refl 19803
law 19807
subst 19805 19798 8358 19806 19808
+ 1 19800
= 19801 19810
refl 19799
law 19812
subst 19811 233 5 12124 19813
subst 19802 19803 19106 19809 19814
* 51 25
+ 10656 55
= 19816 19817
spec 11957 5 11958
spec 19818 8358 19819
subst 19797 19799 19106 19815 19820
refl 19659
law 19822
subst 19796 19657 19106 19821 19823
subst 19663 19664 19525 19794 19824
* 19520 1
+ 55 19785
= 19826 19827
spec 10720 19516 10721
spec 19828 19106 19829
subst 19522 19659 19525 19825 19830
subst 19522 19525 19447 19656 19831
* 19517 516
* 19520 19043
= 19834 19826
refl 19833
law 19836
subst 19835 516 19106 19425 19837
* 1 19043
= 19044 19839
= 737 1
+ 19516 51
+ 19519 51
= 19843 1
+ 51 8390
+ 1 19845
+ 5 302
= 19847 3506
spec 34 1 3086
spec 33 51 19849
spec 19848 8390 19850
+ 8390 51
+ 1 19852
+ 11301 51
+ 5 19854
= 19855 8
+ 11301 1
+ 1 11301
= 19857 19858
spec 15 8390 3086
spec 19859 51 19860
refl 19853
law 19862
subst 19856 19852 19845 19861 19863
+ 19519 1
+ 5 19857
= 19865 19866
spec 22 8390 18415
spec 19867 51 19868
subst 19844 19853 19846 19864 19869
subst 19844 19846 19517 19851 19870
s 19516
= 1 19843
+ 19516 0
s 19874
+ 19519 0
s 19876
= 19877 193
add0 19516
law 19879
refl 19875
law 19881
subst 19878 19874 19516 19880 19882
addS 19516 0
law 19884
subst 19844 19875 19872 19883 19885
refl 19842
law 19887
subst 19873 19842 19872 19886 19888
= 737 193
= 639 1
* 3488 1
* 3490 5
= 19893 1
+ 55 324
+ 233 19245
= 19896 1
+ 1 324
+ 5 19245
= 19899 8
spec 19419 1 19420
refl 19898
law 19902
subst 19900 324 8390 19901 19903
+ 1 19245
= 19896 19905
refl 19895
law 19907
subst 19906 55 1 12505 19908
subst 19897 19898 19516 19904 19909
* 3490 1
+ 55 4389
= 19911 19912
spec 10720 112 10721
spec 19913 1 19914
subst 19894 19895 19516 19910 19915
= 639 64
refl 374
law 19918
subst 19917 369 3488 19393 19919
subst 19891 19892 19516 19916 19920
refl 515
law 19922
subst 19890 374 19516 19921 19923
subst 19841 19872 19842 19889 19924
subst 19841 19842 19517 19871 19925
refl 517
law 19927
subst 19840 515 19517 19926 19928
subst 19515 19833 19518 19838 19929
subst 19515 19518 19447 19832 19930
refl 518
law 19932
subst 19514 517 19447 19931 19933
subst 19046 19448 19056 19513 19934
subst 19046 19056 522 19443 19935
gen 19936
gen 19937
gen 19938
gen 19939
mp 527 19042 19940
intro 19941
imp 494 17860
all 19943
imp 19944 89
all 19945
imp 19946 89
imp 204 19947
all 19948
spec 19948 1 3086
spec 92 1 3086
mp 92 19950 19951
intro 19952
imp 373 17860
all 19954
imp 19955 89
all 19956
imp 19957 89
imp 450 19958
imp 19948 19959
all 19960
imp 1230 505
all 19962
imp 19963 89
all 19964
imp 19965 89
imp 97 19966
ind 19948
* 6 112
s 19969
* 19970 1
* 253 0
s 19972
= 19971 19973
imp 19974 89
all 19975
imp 19976 89
imp 1230 19977
all 19978
spec 19964 0 3086
spec 181 1 3086
imp 97 186
imp 251 19982
all 14833
spec 125 193 3086
spec 19984 0 19985
spec 19983 1 19986
mp 1230 19987 3086
mp 97 19988 5997
mp 180 19981 19989
intro 19990
dne 19991
intro 19992
gen 19993
mp 19979 19980 19994
intro 19995
intro 19996
mp 19967 19968 19997
spec 17110 5 17111
mp 102 19999 17113
mp 450 20000 3086
mp 204 3086 20001
* 16606 17
s 20003
= 17870 20004
imp 20005 89
all 20006
imp 20007 89
imp 7792 20008
all 20009
imp 20010 89
all 20011
imp 20012 89
* 455 5
= 20014 18057
imp 20015 89
all 20016
imp 20017 89
imp 20018 89
all 20019
* 585 5
= 20021 18068
imp 20022 89
all 20023
imp 20024 89
imp 20025 89
all 20026
imp 20027 89
imp 2349 20028
imp 7611 20029
imp 16604 20030
imp 16597 20031
imp 16175 16654
imp 315 20033
all 20034
* 756 5
s 18093
= 20036 20037
imp 20038 89
all 20039
imp 20040 89
imp 20041 89
all 20042
imp 20043 89
imp 450 20044
imp 3537 20045
imp 20035 20046
imp 16650 20047
all 20048
= 302 590
imp 20050 89
all 20051
imp 20052 89
= 59 761
imp 20054 89
all 20055
imp 20056 89
imp 434 20057
imp 315 20058
all 20059
* 789 5
* 15907 1
s 20062
= 20061 20063
imp 20064 89
all 20065
imp 20066 89
imp 20067 89
all 20068
imp 20069 89
imp 450 20070
imp 446 20071
imp 20060 20072
imp 20053 20073
all 20074
all 20075
spec 471 112 3086
spec 20076 17 20077
spec 20049 17 20078
spec 20032 5 20079
mp 430 20080 3086
mp 442 20081 3086
spec 92 17 3086
mp 7555 20082 20083
mp 811 20084 3086
= 7 634
imp 20086 89
all 20087
imp 20088 89
* 18198 17
s 20090
= 18226 20091
imp 20092 89
all 20093
imp 20094 89
imp 20089 20095
all 20096
imp 20097 89
all 20098
imp 20099 89
= 7 844
imp 20101 89
all 20102
imp 20103 89
* 16863 1
* 16894 17
s 20106
= 20105 20107
imp 20108 89
all 20109
imp 20110 89
imp 20104 20111
all 20112
imp 20113 89
all 20114
imp 20115 89
* 127 20091
+ 20117 17
* 18198 20118
s 20119
= 18226 20120
imp 20121 89
all 20122
imp 20123 89
imp 20089 20124
all 20125
* 17 18057
+ 20127 1
spec 20114 20128 3086
* 789 1
= 20130 5
imp 20131 89
all 20132
imp 20133 89
s 18299
* 17919 20135
* 112 20135
+ 20137 5
* 16606 20138
s 20139
= 1 20120
* 18198 1
s 20142
* 127 20143
+ 20144 1
* 18198 20145
s 20146
* 18200 20143
= 20147 20148
* 16894 1
s 20150
* 5 20151
+ 20152 1
* 16894 20153
s 20154
* 16894 5
s 20156
* 20157 20151
= 20155 20158
all 20159
spec 482 16606 3086
spec 20160 112 20161
spec 20149 5 20162
refl 20140
law 20164
subst 20141 20140 20136 20163 20165
imp 6379 89
* 18200 20091
= 18226 20168
imp 20169 89
all 20170
imp 20171 89
* 16894 435
s 20173
= 20130 20174
imp 20175 89
all 20176
imp 20177 89
* 20174 5
= 20130 20179
imp 20180 89
all 20181
imp 20182 89
imp 20178 20183
= 18150 17
imp 20185 89
all 20186
imp 20187 89
= 18150 69
imp 20189 89
all 20190
imp 20191 89
imp 20188 20192
all 20193
* 193 583
s 20195
spec 335 20196 3086
spec 20194 17919 20197
spec 20184 20135 20198
= 20105 20174
imp 20200 89
all 20201
imp 20202 89
imp 2602 20203
spec 20204 1 3086
spec 209 127 17811
spec 338 1 3086
spec 337 127 20207
mp 20089 20208 3086
mp 4917 20206 20209
mp 20167 20210 3086
mp 2541 20205 20211
mp 18230 20199 20212
mp 20172 3086 20213
intro 20214
* 16894 112
s 20216
* 20174 20217
= 20105 20218
imp 20219 89
all 20220
imp 20221 89
subst 4391 1 127 3086 4503
* 844 761
s 20224
* 20225 1
= 20226 5
imp 20227 89
all 20228
imp 20229 89
* 20135 17919
= 1 20168
* 18200 1
* 1 18200
= 20233 20234
spec 66 17919 3086
spec 20235 20135 20236
refl 20136
law 20238
subst 20232 20136 20231 20237 20239
* 15877 1
= 20241 20091
imp 20242 89
all 20243
imp 20244 89
= 20226 20217
imp 20246 89
all 20247
imp 20248 89
* 20217 5
= 20226 20250
imp 20251 89
all 20252
imp 20253 89
imp 20249 20254
* 938 794
s 20256
* 20257 1
= 20258 17
imp 20259 89
all 20260
imp 20261 89
= 20258 69
imp 20263 89
all 20264
imp 20265 89
imp 20262 20266
all 20267
spec 335 15848 3086
spec 20268 20135 20269
spec 20255 17919 20270
* 15848 17
= 20272 20135
spec 20243 17 3086
mp 20273 20274 3086
intro 20275
mp 20245 20271 20276
subst 20230 20231 20136 20240 20277
subst 20222 127 1 20223 20278
mp 20172 3086 20279
intro 20280
mp 20167 20215 20281
intro 20282
dne 20283
subst 20134 20136 20140 20166 20284
intro 20285
gen 20286
mp 20126 20129 20287
intro 20288
mp 20116 3086 20289
intro 20290
gen 20291
mp 20017 3086 20292
intro 20293
dne 20294
mp 20100 3086 20295
intro 20296
gen 20297
mp 20020 20085 20298
intro 20299
dne 20300
mp 20013 3086 20301
intro 20302
gen 20303
mp 19946 20002 20304
intro 20305
dne 20306
intro 20307
intro 20308
gen 20309
mp 19961 19998 20310
mp 19949 19953 20311
intro 20312
intro 20313
gen 20314
gen 20315
mp 514 19942 20316
intro 20317
s 148
* 17 20319
+ 20320 5
* 112 20321
s 20322
= 20323 1
* 17 17
* 5 20325
* 1 20326
+ 12066 8356
+ 20327 20328
+ 51 20329
s 419
* 20331 20319
= 1 20332
= 20332 1
+ 51 8356
+ 51 12066
* 20335 20336
+ 51 8358
+ 51 11290
* 20338 20339
= 20340 1
+ 20327 8356
+ 20336 20342
* 5 19049
+ 20344 8358
+ 20339 20345
= 20346 1
+ 12066 20342
+ 51 20348
+ 11290 20345
+ 51 20350
= 20351 302
+ 20344 1
+ 11290 20353
+ 11290 1
+ 20344 20355
= 20354 20356
+ 11336 8
+ 11336 1
+ 5 20359
= 20358 20360
all 20361
spec 34 12066 3086
spec 20362 20327 20363
spec 20357 8356 20364
refl 20349
law 20366
subst 20352 20348 20329 20365 20367
+ 20339 1
+ 51 20355
= 20369 20370
spec 3508 12066 3509
spec 20371 20342 20372
subst 20347 20349 20330 20368 20373
* 51 20336
* 8356 20336
+ 20375 20376
* 51 20339
* 8358 20339
+ 20378 20379
= 20380 1
+ 20336 20376
+ 20339 20379
= 20383 20369
= 20379 1
+ 8356 20327
+ 8358 1
+ 1 8358
= 20387 20388
spec 15 8356 3086
spec 20389 20327 20390
* 8356 12066
+ 19341 20392
* 8358 51
* 8358 11290
+ 20394 20395
= 20396 1
+ 8356 20392
+ 8358 20395
= 20399 20387
= 20395 1
* 1 20325
* 5 20402
* 5 19048
* 17 20404
= 20405 1
* 64 20325
spec 12023 20325 12024
* 59 20325
* 69 19048
* 1 19048
= 20410 20411
refl 20409
law 20413
subst 20412 59 64 12069 20414
= 1 20410
spec 84 20325 12074
subst 20416 20409 20403 20417 20414
subst 20406 20409 20407 20415 20418
subst 20406 20407 20327 20408 20419
* 17 12066
* 5 20421
* 112 11290
* 17 20423
= 20424 70
= 20423 1
* 12066 17
* 11290 1
* 5 324
= 20428 20429
spec 85 17 11836
spec 20430 17 20431
* 70 17
* 148 112
= 20434 8390
spec 8413 1 8414
refl 20433
law 20437
subst 20435 70 12066 20436 20438
= 1 20434
spec 19281 1 19282
spec 8381 17 20441
subst 20440 20433 20421 20442 20438
subst 20426 20433 20427 20439 20443
subst 20426 20427 20402 20432 20444
refl 20422
law 20446
subst 20425 20421 20402 20445 20447
spec 8424 12066 8425
subst 20401 20422 20403 20448 20449
subst 20401 20403 20327 20420 20450
refl 20398
law 20452
subst 20400 20392 20327 20451 20453
+ 1 20395
= 20396 20455
spec 53 8356 3086
refl 20393
law 20458
subst 20456 19341 8356 20457 20459
subst 20397 20398 20386 20454 20460
* 8358 302
+ 20394 8422
= 20462 20463
* 19068 8
* 19068 5
+ 20466 19275
= 20465 20467
all 20468
spec 74 8356 3086
spec 20469 51 20470
spec 20464 12066 20471
subst 20385 20393 20386 20461 20472
subst 20385 20386 20342 20391 20473
refl 20382
law 20475
subst 20384 20376 20342 20474 20476
+ 1 20379
= 20380 20478
= 20378 1
* 51 51
* 51 12066
+ 20481 20482
* 51 11290
+ 20481 20484
= 20485 1
+ 51 20482
+ 51 20484
= 20488 302
spec 56 12066 3086
refl 20487
law 20491
subst 20489 20482 12066 20490 20492
+ 1 20484
= 20485 20494
spec 56 51 3086
refl 20483
law 20497
subst 20495 20481 51 20496 20498
subst 20486 20487 20336 20493 20499
* 51 302
+ 20481 55
= 20501 20502
spec 11957 51 11958
spec 20503 12066 20504
subst 20480 20483 20336 20500 20505
refl 20377
law 20507
subst 20479 20375 20336 20506 20508
subst 20381 20382 20343 20477 20509
* 20338 1
+ 55 8422
= 20511 20512
spec 10720 8356 10721
spec 20513 20336 20514
subst 20341 20377 20343 20510 20515
subst 20341 20343 20330 20374 20516
* 20335 473
* 20338 20319
= 20519 20511
= 20319 1
+ 12066 51
+ 1 11290
= 20355 20523
spec 15 12066 3086
spec 20524 51 20525
s 12066
+ 11290 51
= 1 20528
= 20528 1
+ 12066 0
s 20531
+ 11290 0
s 20533
= 20534 193
add0 12066
law 20536
refl 20532
law 20538
subst 20535 20531 12066 20537 20539
addS 12066 0
law 20541
subst 20530 20532 20527 20540 20542
refl 20522
law 20544
subst 20529 20522 20527 20543 20545
= 20319 193
refl 473
law 20548
subst 20547 70 12066 20436 20549
subst 20521 20527 20522 20546 20550
subst 20521 20522 20336 20526 20551
refl 20518
law 20553
subst 20520 473 20336 20552 20554
* 1 20319
= 20332 20556
= 20331 1
+ 8356 51
spec 20389 51 20390
s 8356
+ 8358 51
= 1 20562
= 20562 1
+ 8356 0
s 20565
+ 8358 0
s 20567
= 20568 193
add0 8356
law 20570
refl 20566
law 20572
subst 20569 20565 8356 20571 20573
addS 8356 0
law 20575
subst 20564 20566 20561 20574 20576
refl 20559
law 20578
subst 20563 20559 20561 20577 20579
= 20331 193
refl 478
law 20582
subst 20581 69 8356 8415 20583
subst 20558 20561 20559 20580 20584
subst 20558 20559 20335 20560 20585
refl 479
law 20587
subst 20557 478 20335 20586 20588
subst 20334 20518 20337 20555 20589
subst 20334 20337 20330 20517 20590
subst 20333 479 20330 20591 20588
+ 20329 51
+ 11290 8358
+ 20344 20594
+ 20595 51
= 20596 1
+ 51 20328
+ 20327 20598
+ 20344 302
+ 51 20353
= 20600 20601
* 17 19071
+ 20603 8
+ 20603 1
+ 5 20605
= 20604 20606
all 20607
spec 34 20327 3086
spec 20608 51 20609
spec 20602 20328 20610
+ 20328 51
+ 20327 20612
+ 20594 51
+ 20344 20614
= 20615 20353
= 20614 1
+ 12066 20335
+ 11290 302
= 20619 20370
spec 20362 51 20363
spec 20620 8356 20621
+ 12066 20559
+ 11290 20562
= 20624 20355
refl 20623
law 20626
subst 20625 20559 20335 20560 20627
+ 20594 1
+ 11290 20387
= 20629 20630
+ 11336 5
+ 20632 1
= 20633 20358
all 20634
spec 23 12066 3086
spec 20635 8356 20636
spec 20631 51 20637
subst 20617 20623 20618 20628 20638
subst 20617 20618 20598 20622 20639
refl 20613
law 20641
subst 20616 20612 20598 20640 20642
+ 20595 1
+ 20344 20629
= 20644 20645
+ 20603 5
+ 20647 1
= 20648 20604
all 20649
spec 23 20327 3086
spec 20650 20328 20651
spec 20646 51 20652
subst 20597 20613 20599 20643 20653
subst 20597 20599 20330 20611 20654
s 20329
= 1 20596
+ 20329 0
s 20658
+ 20595 0
s 20660
= 20661 193
add0 20329
law 20663
refl 20659
law 20665
subst 20662 20658 20329 20664 20666
addS 20329 0
law 20668
subst 20597 20659 20656 20667 20669
refl 20593
law 20671
subst 20657 20593 20656 20670 20672
= 20323 193
= 20322 1
* 1 8356
+ 20676 5
+ 1 20677
* 17 20678
* 5 8358
+ 20680 17
+ 5 20681
* 112 20682
= 20683 1
* 17 20677
+ 70 20685
* 112 20681
+ 148 20687
= 20688 1
+ 12066 20685
+ 11290 20687
= 20691 20355
= 20687 1
* 17 20676
+ 20694 69
* 112 20680
+ 20696 419
= 20697 1
+ 20327 69
+ 20344 419
= 20700 20353
refl 20699
law 20702
subst 20701 69 8356 8415 20703
+ 1 419
= 20697 20705
= 20696 1
* 17 8356
* 1 20708
* 5 19714
= 20710 59
= 19714 1
* 8356 17
spec 8424 17 8425
* 69 17
= 19720 8390
refl 20715
law 20717
subst 20716 69 8356 8415 20718
= 1 19720
* 419 1
* 112 70
= 20721 20722
spec 19281 5 19282
spec 20723 17 20724
subst 20720 20715 20708 20725 20718
subst 20712 20715 20713 20719 20726
subst 20712 20713 20326 20714 20727
refl 20709
law 20729
subst 20711 20708 20326 20728 20730
* 12066 8356
spec 20430 8356 20431
* 70 8356
* 148 8358
= 20735 19047
refl 20734
law 20737
subst 20736 70 12066 20436 20738
= 1 20735
spec 8381 8356 20441
subst 20740 20734 20694 20741 20738
subst 20707 20734 20732 20739 20742
subst 20707 20732 20709 20733 20743
subst 20707 20709 20327 20731 20744
refl 20695
law 20746
subst 20706 20694 20327 20745 20747
subst 20698 20699 20342 20704 20748
+ 20680 1
* 112 20750
+ 20696 324
= 20751 20752
spec 19248 20676 19249
spec 20753 5 20754
subst 20693 20695 20342 20749 20755
refl 20690
law 20757
subst 20692 20685 20342 20756 20758
+ 1 20687
= 20688 20760
refl 20686
law 20762
subst 20761 70 12066 20436 20763
subst 20689 20690 20348 20759 20764
spec 19248 1 19249
spec 12486 20677 20766
subst 20684 20686 20348 20765 20767
subst 20684 20348 20329 20365 20768
= 20322 324
= 20321 1
+ 20677 1
+ 20681 5
= 20773 1
+ 20676 13
+ 20680 8
+ 5 20750
= 20776 20777
* 17 19068
+ 20779 8
+ 20779 1
+ 5 20781
= 20780 20782
all 20783
spec 34 20676 3086
spec 20784 1 20785
spec 20778 5 20786
+ 20676 8
+ 20680 18
= 20789 20750
refl 20788
law 20791
subst 20790 8 13 18652 20792
+ 20681 1
+ 20680 25
= 20794 20795
+ 20779 5
+ 20797 1
= 20798 20780
all 20799
spec 23 20676 3086
spec 20800 5 20801
spec 20796 1 20802
subst 20774 20788 20775 20793 20803
subst 20774 20775 20678 20787 20804
= 20321 13
= 20320 1
* 5 20336
* 17 20339
= 20809 1
+ 5 20676
spec 17833 20676 17834
* 5 12066
+ 8215 20813
* 17 11290
+ 18468 20815
= 20816 1
+ 5 20813
+ 17 20815
= 20819 25
= 20815 1
* 64 17
spec 12023 17 12024
* 59 17
* 69 112
= 20825 8390
refl 20824
law 20827
subst 20826 59 64 12069 20828
= 1 20825
spec 84 17 12074
subst 20830 20824 20813 20831 20828
subst 20821 20824 20822 20829 20832
subst 20821 20822 20676 20823 20833
refl 20818
law 20835
subst 20820 20813 20676 20834 20836
+ 1 20815
= 20816 20838
refl 20814
law 20840
subst 20839 8215 5 18486 20841
subst 20817 20818 20811 20837 20842
spec 18493 12066 18494
subst 20810 20814 20811 20843 20844
subst 20810 20811 20677 20812 20845
= 20320 70
refl 474
law 20848
subst 20847 473 20336 20552 20849
subst 20807 20808 20677 20846 20850
refl 475
law 20852
subst 20806 474 20677 20851 20853
subst 20771 20772 20678 20805 20854
refl 476
law 20856
subst 20770 475 20678 20855 20857
subst 20675 20679 20329 20769 20858
refl 477
law 20860
subst 20674 476 20329 20859 20861
subst 20324 20656 20593 20673 20862
subst 20324 20593 20330 20655 20863
subst 20324 20330 479 20592 20864
gen 20865
gen 20866
gen 20867
mp 483 20318 20868
intro 20869
* 15238 5
* 15848 1
s 20872
= 20871 20873
imp 20874 89
all 20875
imp 20876 89
imp 20877 89
all 20878
imp 20879 89
= 58 435
imp 20881 89
all 20882
spec 16603 193 3086
spec 306 1 3086
mp 306 20884 20885
imp 706 186
imp 4778 20887
spec 19984 17 19985
spec 20888 112 20889
+ 193 5
= 20891 17
spec 492 5 3086
+ 6 17
= 20894 1
+ 51 13
+ 168 5
= 1 20897
= 20897 1
+ 3728 5
= 20900 1
+ 51 18
= 20902 302
refl 3506
law 20904
subst 20903 8 13 18652 20905
+ 3728 1
+ 51 25
= 20907 20908
spec 3508 5 3509
spec 20909 1 20910
subst 20901 3506 20896 20906 20911
= 20897 13
= 168 1
+ 5 51
spec 17833 51 17834
+ 17 51
= 1 20917
= 20917 1
s 5099
s 7977
= 20921 193
refl 20920
law 20923
subst 20922 5099 5 8210 20924
addS 5 0
law 20926
subst 20919 20920 6 20925 20927
refl 20915
law 20929
subst 20918 20915 6 20928 20930
subst 20914 20915 3504 20916 20931
refl 7
law 20933
subst 20913 6 3504 20932 20934
subst 20899 3505 20896 20912 20935
subst 20898 7 20896 20936 20934
+ 302 5
spec 3508 1 3509
spec 3507 5 20939
= 20894 42
= 6 1
+ 1 51
spec 15 1 3086
spec 14 51 20944
= 1 20915
= 20915 1
s 5091
= 20920 193
refl 20948
law 20950
subst 20949 5091 1 5106 20951
addS 1 0
law 20953
subst 20947 20948 193 20952 20954
refl 20943
law 20956
subst 20946 20943 193 20955 20957
subst 20942 20943 302 20945 20958
refl 20891
law 20960
subst 20941 193 302 20959 20961
subst 20895 20938 20896 20940 20962
subst 20895 20896 7 20937 20963
subst 20895 7 17 3086 20964
mp 20892 20893 20965
intro 20966
mp 494 20890 20967
mp 1770 20968 3086
mp 2349 20886 20969
* 16749 5
s 20241
= 20971 20972
imp 20973 89
all 20974
imp 20975 89
imp 20976 89
all 20977
imp 20978 89
* 15238 1
* 15237 15237
* 15237 20981
s 20982
= 20980 20983
imp 20984 89
all 20985
= 302 15237
imp 20987 89
all 20988
imp 20989 89
spec 417 451 3086
spec 9356 435 9357
mp 9346 20992 9359
mp 16650 20993 3086
mp 20990 20991 20994
* 634 761
s 20996
* 20997 5
s 20226
= 20998 20999
imp 21000 89
all 21001
imp 21002 89
imp 21003 89
all 21004
imp 21005 89
* 632 17
* 632 16748
* 21007 21008
+ 21009 5
* 16749 21010
= 21011 20972
imp 21012 89
all 21013
imp 21014 89
* 369 15237
* 13411 21016
+ 21017 1
spec 21004 21018 3086
* 15238 21018
* 15848 21017
s 21021
= 21020 21022
spec 21013 21017 3086
= 21011 1
* 15238 21017
+ 21026 20980
* 16749 21009
+ 21028 20971
= 21029 1
+ 21026 20983
* 16748 16748
* 16748 21032
s 21033
+ 21028 21034
= 21035 1
* 584 21017
s 21037
+ 21026 21038
* 15786 21009
s 21040
+ 21028 21041
= 21042 1
+ 15238 584
* 21044 21017
s 21045
+ 16749 15786
* 21047 21009
s 21048
* 1 21009
s 21050
= 21049 21051
= 1 15877
= 15877 1
+ 369 168
* 21055 583
s 21056
+ 632 369
* 21058 590
s 21059
= 21060 1
+ 15237 584
s 21062
= 1 21047
+ 16749 1
+ 16748 1
s 21066
= 21065 21067
spec 11 15237 3086
spec 21068 584 21069
refl 21044
law 21071
subst 21064 21044 21063 21070 21072
= 21060 193
* 21058 1
+ 642 374
= 21075 21076
+ 634 5
* 21078 1
+ 9484 59
= 21079 21080
all 21081
spec 80 369 3086
spec 21082 168 21083
spec 21077 583 21084
refl 21057
law 21086
subst 21074 21056 21062 21085 21087
subst 21061 21063 21044 21073 21088
s 9155
= 15877 21090
s 1455
= 1 21058
addS 369 17
law 21094
refl 21055
law 21096
subst 21093 21055 21092 21095 21097
= 634 193
+ 632 112
= 1 21100
refl 1455
law 21102
subst 21101 1455 127 3086 21103
refl 632
law 21105
subst 21099 127 1455 21104 21106
subst 18621 21092 21055 21098 21107
refl 15848
law 21109
subst 21091 632 21055 21108 21110
subst 21054 21057 21044 21089 21111
subst 21053 15848 21044 21112 21110
refl 21046
law 21114
subst 21052 21044 15848 21113 21115
+ 21026 21037
s 21117
+ 21028 21040
s 21119
= 21120 193
= 1 21048
* 21047 1
* 16749 1
* 15786 1
+ 21124 21125
= 21123 21126
+ 20997 5
* 21128 1
* 20997 1
+ 21130 59
= 21129 21131
all 21132
spec 80 15238 3086
spec 21133 584 21134
spec 21127 21017 21135
refl 21045
law 21137
subst 21122 21045 21117 21136 21138
refl 21118
law 21140
subst 21121 21117 21045 21139 21141
addS 21026 21037
law 21143
subst 21043 21118 21046 21142 21144
subst 21043 21046 21022 21116 21145
+ 21028 193
= 21035 21147
= 1 21040
= 21040 1
* 168 13411
* 583 21016
* 21151 21152
* 590 21008
* 1 21154
= 21155 21033
* 369 21007
= 1 21157
= 21157 1
* 369 267
* 632 15002
= 21161 642
refl 21160
law 21163
subst 21162 267 583 3086 21164
+ 20680 11290
+ 8356 21166
+ 5 21167
= 1 21161
= 21161 1
+ 5 8356
* 3488 21171
* 3490 19051
= 21173 1
+ 21171 21166
+ 19051 1
+ 17 20387
= 21176 21177
spec 18374 8356 18375
spec 21178 21166 21179
* 51 21171
* 112 21171
+ 21181 21182
* 51 19051
* 127 19051
+ 21184 21185
= 21186 1
+ 21171 21182
+ 19051 21185
= 21189 21176
= 21185 1
+ 11290 20680
+ 1 11336
= 20359 21193
spec 15 11290 3086
spec 21194 20680 21195
* 112 8356
+ 148 21197
* 127 8358
+ 146 21199
= 21200 1
+ 11290 21197
+ 11336 21199
= 21203 20359
= 21199 1
* 5 419
* 17 4301
= 21207 70
refl 21206
law 21209
subst 21208 419 8358 19421 21210
* 11290 17
* 11336 1
* 17 4389
= 21213 21214
spec 8382 112 8383
spec 21215 17 21216
* 148 17
* 146 112
= 21219 8390
refl 21218
law 21221
subst 21220 148 11290 19753 21222
= 1 21219
* 146 1
* 127 70
= 21225 21226
spec 11788 5 11789
spec 21227 17 21228
subst 21224 21218 21197 21229 21222
subst 21205 21218 21212 21223 21230
subst 21205 21212 21206 21217 21231
subst 21205 21206 20680 21211 21232
refl 21202
law 21234
subst 21204 21197 20680 21233 21235
+ 1 21199
= 21200 21237
refl 21198
law 21239
subst 21238 148 11290 19753 21240
subst 21201 21202 21192 21236 21241
* 127 25
+ 146 4389
= 21243 21244
* 435 8
+ 8386 11839
= 21246 21247
all 21248
spec 74 112 3086
spec 21249 5 21250
spec 21245 8356 21251
subst 21191 21198 21192 21242 21252
subst 21191 21192 21166 21196 21253
refl 21188
law 21255
subst 21190 21182 21166 21254 21256
+ 1 21185
= 21186 21258
= 21184 1
* 51 8356
+ 233 21261
+ 10656 19798
= 21263 1
+ 5 21261
+ 17 19798
= 21266 25
spec 56 8356 3086
refl 21265
law 21269
subst 21267 21261 8356 21268 21270
+ 1 19798
= 21263 21272
refl 21262
law 21274
subst 21273 233 5 12124 21275
subst 21264 21265 21171 21271 21276
spec 19818 8356 19819
subst 21260 21262 21171 21277 21278
refl 21183
law 21280
subst 21259 21181 21171 21279 21281
subst 21187 21188 21175 21257 21282
spec 19913 21171 19914
subst 21174 21183 21175 21283 21284
subst 21174 21175 21168 21180 21285
* 3488 267
* 3490 15002
= 21288 19911
= 15002 1
* 3728 5
* 3488 17
= 21292 1
+ 233 69
+ 10656 419
= 21295 1
+ 5 69
+ 17 419
= 21298 25
refl 21297
law 21300
subst 21299 69 8356 8415 21301
= 21295 20705
refl 21294
law 21304
subst 21303 233 5 12124 21305
subst 21296 21297 21171 21302 21306
= 19892 19895
spec 10720 17 10721
spec 21308 5 21309
subst 21293 21294 21171 21307 21310
= 15002 12066
= 369 1
spec 16286 51 16287
= 1 3099
= 3099 1
= 19380 193
add0 17
law 21318
refl 20921
law 21320
subst 21317 7977 17 21319 21321
addS 17 0
law 21323
subst 21316 20921 168 21322 21324
refl 20917
law 21326
subst 21315 20917 168 21325 21327
subst 21313 20917 3728 21314 21328
refl 267
law 21330
subst 21312 168 3728 21329 21331
subst 21290 21291 21171 21311 21332
refl 21287
law 21334
subst 21289 267 21171 21333 21335
* 1 15002
= 21161 21337
subst 21338 369 3488 19393 21164
subst 21170 21287 21172 21336 21339
subst 21170 21172 21168 21286 21340
subst 21169 21160 21168 21341 21164
+ 5 11290
* 3728 21343
+ 17 11336
* 3488 21345
= 21346 1
+ 8356 20680
+ 21343 21348
+ 8358 20779
+ 21345 21350
= 21351 1
+ 11290 21348
+ 5 21353
+ 11336 21350
+ 17 21355
= 21356 25
= 21355 1
+ 8356 21192
+ 11336 20779
+ 8358 21360
= 21361 20387
refl 21359
law 21363
subst 21362 21192 21166 21196 21364
+ 11336 20387
+ 8358 20359
= 21366 21367
+ 11292 8
+ 11292 1
+ 5 21370
= 21369 21371
all 21372
spec 34 11290 3086
spec 21373 8356 21374
spec 21368 20680 21375
subst 21358 21359 21167 21365 21376
refl 21354
law 21378
subst 21357 21353 21167 21377 21379
+ 21345 1
+ 17 20359
= 21381 21382
spec 18374 11290 18375
spec 21383 21348 21384
subst 21352 21354 21168 21380 21385
* 51 21343
* 17 21343
+ 21387 21388
* 51 21345
* 112 21345
+ 21390 21391
= 21392 1
+ 21343 21388
+ 21345 21391
= 21395 21381
= 21391 1
+ 69 20815
* 112 11336
+ 419 21399
= 21400 1
+ 8356 20815
+ 8358 21399
= 21403 20387
= 21399 1
* 8356 112
spec 8424 112 8425
* 419 127
= 21408 11880
refl 20825
law 21410
subst 21409 69 8356 8415 21411
= 1 21408
spec 20723 112 20724
subst 21413 20825 20815 21414 21411
subst 21405 20825 21406 21412 21415
subst 21405 21406 20680 21407 21416
refl 21402
law 21418
subst 21404 20815 20680 21417 21419
+ 1 21399
= 21400 21421
refl 21398
law 21423
subst 21422 69 8356 8415 21424
subst 21401 21402 21348 21420 21425
* 112 25
+ 419 324
= 21427 21428
spec 19248 5 19249
spec 21429 11290 21430
subst 21397 21398 21348 21426 21431
refl 21394
law 21433
subst 21396 21388 21348 21432 21434
+ 1 21391
= 21392 21436
= 21390 1
+ 233 20484
* 51 11336
+ 10656 21440
= 21441 1
+ 5 20484
+ 17 21440
= 21444 25
spec 56 11290 3086
refl 21443
law 21447
subst 21445 20484 11290 21446 21448
+ 1 21440
= 21441 21450
refl 21439
law 21452
subst 21451 233 5 12124 21453
subst 21442 21443 21343 21449 21454
spec 19818 11290 19819
subst 21438 21439 21343 21455 21456
refl 21389
law 21458
subst 21437 21387 21343 21457 21459
subst 21393 21394 21349 21435 21460
spec 21308 21343 21309
subst 21347 21389 21349 21461 21462
subst 21347 21349 21168 21386 21463
* 3728 13411
* 3488 21007
= 21466 19892
= 21007 1
* 3488 5
* 3490 17
= 21470 1
+ 233 148
+ 10656 146
= 21473 1
+ 5 148
+ 17 146
= 21476 25
refl 21475
law 21478
subst 21477 148 11290 19753 21479
+ 1 146
= 21473 21481
refl 21472
law 21483
subst 21482 233 5 12124 21484
subst 21474 21475 21343 21480 21485
spec 19913 5 19914
subst 21471 21472 21343 21486 21487
= 21007 12066
refl 13411
law 21490
subst 21489 369 3488 19393 21491
subst 21468 21469 21343 21488 21492
refl 21465
law 21494
subst 21467 13411 21343 21493 21495
* 1 21007
= 21157 21497
refl 21151
law 21499
subst 21498 168 3728 21329 21500
subst 21159 21465 21344 21496 21501
subst 21159 21344 21168 21464 21502
subst 21159 21168 21160 21342 21503
subst 21159 21160 15237 21165 21504
subst 21158 21151 15237 21505 21500
* 16748 1
= 21507 21033
= 1 21154
= 21154 1
* 583 369
* 21511 15237
* 590 632
* 21513 16748
* 1 16748
= 21514 21515
spec 9169 369 9170
refl 21512
law 21518
subst 21516 21511 15237 21517 21519
= 1 21514
* 21513 1
* 590 642
= 21522 21523
spec 9200 369 9201
spec 21524 15237 21525
subst 21521 21512 21152 21526 21519
subst 21510 21512 20981 21520 21527
refl 21152
law 21529
subst 21509 21152 20981 21528 21530
refl 20982
law 21532
subst 21508 20981 21152 21531 21533
subst 21156 15237 21151 21506 21534
* 21007 1
* 15786 21536
* 21157 8339
= 21537 21538
* 15832 59
* 639 12339
= 21540 21541
all 21542
* 10631 59
* 1376 70
= 21544 21545
all 21546
all 21547
spec 425 168 3086
spec 21548 583 21549
spec 21543 13411 21550
spec 21539 21016 21551
subst 21150 21153 20982 21535 21552
refl 21037
law 21554
subst 21149 21037 20982 21553 21555
refl 21031
law 21557
subst 21148 20982 21037 21556 21558
subst 21036 21039 21022 21146 21559
+ 21028 1
= 21029 21561
refl 21027
law 21563
subst 21562 20980 20983 3086 21564
subst 21030 21031 21022 21560 21565
+ 21009 1
* 16749 21567
+ 21028 21124
= 21568 21569
* 20997 8
+ 20998 21130
= 21571 21572
all 21573
spec 74 15238 3086
spec 21574 21017 21575
spec 21570 1 21576
subst 21025 21027 21022 21566 21577
mp 21023 21024 21578
intro 21579
mp 21015 21019 21580
intro 21581
mp 21006 3086 21582
intro 21583
gen 21584
mp 20986 20995 21585
intro 21586
dne 21587
mp 20979 3086 21588
intro 21589
gen 21590
mp 20883 20970 21591
intro 21592
dne 21593
mp 20880 3086 21594
intro 21595
gen 21596
mp 449 3086 21597
intro 21598
dne 21599
intro 21600
intro 21601
intro 21602
intro 21603
gen 21604
gen 21605
gen 21606
gen 21607
mp 472 20870 21608
intro 21609
* 4301 69
= 21611 1
* 112 83
* 112 69
* 127 21614
= 21615 1
* 112 12022
* 146 148
= 1 21618
spec 21227 70 21228
refl 421
law 21621
subst 21619 421 21617 21620 21622
= 21615 4389
= 21614 1
* 17 148
= 1 21626
= 21626 1
= 21626 70
refl 12022
law 21630
subst 21629 70 12066 20436 21631
subst 21628 20813 20676 20834 21632
subst 21627 12022 20676 21633 21631
* 17 64
= 21197 1
* 1 69
= 21206 59
refl 21637
law 21639
subst 21638 69 8356 8415 21640
* 12066 5
spec 20430 5 20431
* 70 5
= 21218 12066
refl 21644
law 21646
subst 21645 70 12066 20436 21647
= 1 21218
spec 8381 5 20441
subst 21649 21644 21635 21650 21647
subst 21636 21644 21642 21648 21651
subst 21636 21642 21637 21643 21652
subst 21636 21637 20676 21641 21653
= 21614 324
refl 83
law 21656
subst 21655 59 64 12069 21657
subst 21625 21635 20676 21654 21658
subst 21625 20676 12022 21634 21659
refl 21613
law 21661
subst 21624 83 12022 21660 21662
subst 21616 21617 421 21623 21663
spec 19729 59 19730
subst 21612 21613 421 21664 21665
gen 21666
gen 21667
gen 21668
gen 21669
mp 426 21610 21670
intro 21671
spec 408 1 3086
mp 315 21673 3086
* 17 20325
s 21675
= 1403 21676
imp 21677 89
all 21678
imp 21679 89
s 59
* 6 21681
= 21682 412
spec 21678 21681 3086
s 64
* 193 21685
* 1 1
* 1 21687
s 21688
= 21686 21689
subst 4303 5 193 3086 4387
* 6 5
s 21692
* 15474 21693
= 21694 1
+ 21687 21688
+ 21687 21696
+ 21687 21697
+ 1 21698
+ 1 21699
+ 1 21700
+ 51 21701
+ 51 21702
* 193 193
* 193 21704
s 21705
* 6 6
* 6 21707
s 21708
= 1 21709
= 21709 1
+ 21702 51
+ 410 411
+ 410 21713
+ 410 21714
+ 5 21715
+ 5 21716
+ 5 21717
+ 51 21718
+ 21719 51
= 21720 1
+ 21701 51
+ 51 21722
+ 21718 51
+ 51 21724
= 21725 302
= 21724 1
+ 51 21700
+ 1 21728
spec 19848 21700 19850
+ 21700 51
+ 1 21731
+ 21717 51
+ 5 21733
= 21734 8
= 21733 1
+ 51 21699
+ 1 21737
spec 19848 21699 19850
+ 21699 51
+ 1 21740
+ 21716 51
+ 5 21742
= 21743 8
= 21742 1
+ 51 21698
+ 1 21746
spec 19848 21698 19850
+ 21698 51
+ 1 21749
+ 21715 51
+ 5 21751
= 21752 8
= 21751 1
+ 51 21697
+ 21687 21755
+ 410 302
+ 410 1
+ 51 21758
= 21757 21759
+ 20325 8
+ 20325 1
+ 5 21762
= 21761 21763
all 21764
spec 34 21687 3086
spec 21765 51 21766
spec 21760 21697 21767
+ 21697 51
+ 21687 21769
+ 21714 51
+ 410 21771
= 21772 21758
= 21771 1
+ 51 21696
+ 21687 21775
spec 21760 21696 21767
+ 21696 51
+ 21687 21778
+ 21713 51
+ 410 21780
= 21781 21758
= 21780 1
+ 51 21688
+ 21687 21784
spec 21760 21688 21767
+ 21688 51
+ 21687 21787
+ 411 51
+ 410 21789
= 21790 21758
+ 411 1
+ 1 411
= 21792 21793
spec 15 21688 3086
spec 21794 51 21795
refl 21788
law 21797
subst 21791 21787 21784 21796 21798
+ 21713 1
+ 410 21792
= 21800 21801
+ 20325 5
+ 21803 1
= 21804 21761
all 21805
spec 23 21687 3086
spec 21806 21688 21807
spec 21802 51 21808
subst 21783 21788 21785 21799 21809
subst 21783 21785 21775 21786 21810
refl 21779
law 21812
subst 21782 21778 21775 21811 21813
+ 21714 1
+ 410 21800
= 21815 21816
spec 21806 21696 21807
spec 21817 51 21818
subst 21774 21779 21776 21814 21819
subst 21774 21776 21755 21777 21820
refl 21770
law 21822
subst 21773 21769 21755 21821 21823
+ 21715 1
+ 410 21815
= 21825 21826
spec 21806 21697 21807
spec 21827 51 21828
subst 21754 21770 21756 21824 21829
subst 21754 21756 21746 21768 21830
refl 21750
law 21832
subst 21753 21749 21746 21831 21833
+ 21716 1
+ 5 21825
= 21835 21836
spec 22 21698 18415
spec 21837 51 21838
subst 21745 21750 21747 21834 21839
subst 21745 21747 21737 21748 21840
refl 21741
law 21842
subst 21744 21740 21737 21841 21843
+ 21717 1
+ 5 21835
= 21845 21846
spec 22 21699 18415
spec 21847 51 21848
subst 21736 21741 21738 21844 21849
subst 21736 21738 21728 21739 21850
refl 21732
law 21852
subst 21735 21731 21728 21851 21853
+ 21718 1
+ 5 21845
= 21855 21856
spec 22 21700 18415
spec 21857 51 21858
subst 21727 21732 21729 21854 21859
subst 21727 21729 21702 21730 21860
refl 21723
law 21862
subst 21726 21722 21702 21861 21863
+ 21719 1
+ 51 21855
= 21865 21866
spec 3508 21701 3509
spec 21867 51 21868
subst 21721 21723 21703 21864 21869
s 21702
= 1 21720
+ 21702 0
s 21873
+ 21719 0
s 21875
= 21876 193
add0 21702
law 21878
refl 21874
law 21880
subst 21877 21873 21702 21879 21881
addS 21702 0
law 21883
subst 21721 21874 21871 21882 21884
refl 21712
law 21886
subst 21872 21712 21871 21885 21887
= 21709 193
= 21708 1
+ 1 21687
+ 1 21891
+ 51 21892
* 302 21893
+ 5 410
+ 5 21895
+ 51 21896
* 3504 21897
= 21898 1
+ 1 21697
+ 21893 21900
+ 5 21714
+ 21897 21902
= 21903 1
+ 21892 21900
+ 51 21905
+ 21896 21902
+ 51 21907
= 21908 302
= 21907 1
+ 21891 21900
+ 1 21911
+ 21895 21902
+ 5 21913
= 21914 8
= 21913 1
+ 21687 21900
+ 1 21917
+ 410 21902
+ 5 21919
= 21920 8
+ 410 8
+ 5 21758
= 21922 21923
spec 21765 1 21766
spec 21924 21697 21925
refl 21918
law 21927
subst 21921 21917 21699 21926 21928
+ 21895 1
= 21930 21923
spec 22 21687 18415
spec 21931 21900 21932
subst 21916 21918 21700 21929 21933
refl 21912
law 21935
subst 21915 21911 21700 21934 21936
+ 21896 1
+ 5 21930
= 21938 21939
spec 22 21891 18415
spec 21940 21900 21941
subst 21910 21912 21701 21937 21942
refl 21906
law 21944
subst 21909 21905 21701 21943 21945
+ 21897 1
+ 51 21938
= 21947 21948
spec 3508 21892 3509
spec 21949 21900 21950
subst 21904 21906 21702 21946 21951
* 51 21893
* 1 21893
+ 21953 21954
* 51 21897
* 5 21897
+ 21956 21957
= 21958 1
+ 21893 21954
+ 21897 21957
= 21961 21947
= 21957 1
* 1 21892
+ 52 21964
* 5 21896
+ 8215 21966
= 21967 1
+ 1 21964
+ 5 21966
= 21970 8
= 21966 1
* 1 21891
+ 21687 21973
* 5 21895
+ 410 21975
= 21976 21758
* 5 8
+ 410 59
= 21978 21979
spec 73 1 18514
spec 21980 21687 21981
refl 21974
law 21983
subst 21977 21973 21696 21982 21984
spec 21980 21891 21981
subst 21972 21974 21697 21985 21986
refl 21969
law 21988
subst 21971 21964 21697 21987 21989
+ 1 21966
= 21967 21991
refl 21965
law 21993
subst 21992 52 1 8218 21994
subst 21968 21969 21900 21990 21995
spec 18528 21892 18529
subst 21963 21965 21900 21996 21997
refl 21960
law 21999
subst 21962 21954 21900 21998 22000
+ 1 21957
= 21958 22002
= 21956 1
* 51 21892
+ 20481 22005
* 51 21896
+ 20481 22007
= 22008 1
+ 51 22005
+ 51 22007
= 22011 302
= 22007 1
* 51 21891
+ 55 22014
* 51 21895
+ 233 22016
= 22017 1
+ 1 22014
+ 5 22016
= 22020 8
= 22016 1
* 51 21687
+ 55 22023
* 51 410
+ 233 22025
= 22026 1
+ 1 22023
+ 5 22025
= 22029 8
spec 56 21687 3086
refl 22028
law 22032
subst 22030 22023 21687 22031 22033
+ 1 22025
= 22026 22035
refl 22024
law 22037
subst 22036 55 1 12505 22038
subst 22027 22028 21891 22034 22039
spec 11957 1 11958
spec 11956 21687 22041
subst 22022 22024 21891 22040 22042
refl 22019
law 22044
subst 22021 22014 21891 22043 22045
+ 1 22016
= 22017 22047
refl 22015
law 22049
subst 22048 55 1 12505 22050
subst 22018 22019 21892 22046 22051
spec 11956 21891 22041
subst 22013 22015 21892 22052 22053
refl 22010
law 22055
subst 22012 22005 21892 22054 22056
+ 1 22007
= 22008 22058
refl 22006
law 22060
subst 22059 20481 51 20496 22061
subst 22009 22010 21893 22057 22062
spec 20503 21892 20504
subst 22004 22006 21893 22063 22064
refl 21955
law 22066
subst 22003 21953 21893 22065 22067
subst 21959 21960 21901 22001 22068
spec 10720 1 10721
spec 10719 21893 22070
subst 21899 21955 21901 22069 22071
subst 21899 21901 21702 21952 22072
* 302 21704
* 3504 21707
= 22075 10717
= 21707 1
* 302 302
* 3504 3504
= 22079 1
+ 302 21891
spec 3507 21891 20939
* 1 302
+ 20501 22083
* 51 3504
* 5 3504
+ 22085 22086
= 22087 1
+ 302 22083
+ 3504 22086
= 22090 3505
= 22086 1
+ 52 21687
+ 8215 410
+ 1 410
= 22094 22095
refl 22093
law 22097
subst 22096 52 1 8218 22098
spec 18528 1 18529
subst 22092 22093 21891 22099 22100
refl 22089
law 22102
subst 22091 22083 21891 22101 22103
+ 1 22086
= 22087 22105
= 22085 1
+ 20481 233
= 22108 1
+ 51 55
+ 51 233
= 22111 302
refl 22110
law 22113
subst 22112 55 1 12505 22114
+ 1 233
= 22108 22116
refl 20502
law 22118
subst 22117 20481 51 20496 22119
subst 22109 22110 302 22115 22120
spec 20503 1 20504
subst 22107 20502 302 22121 22122
refl 22084
law 22124
subst 22106 20501 302 22123 22125
subst 22088 22089 22081 22104 22126
spec 10719 302 22070
subst 22080 22084 22081 22127 22128
subst 22080 22081 21893 22082 22129
* 302 193
* 3504 6
= 22132 10717
refl 22131
law 22134
subst 22133 193 302 20959 22135
* 1 6
= 21707 22137
refl 21704
law 22139
subst 22138 193 302 20959 22140
subst 22077 22131 22078 22136 22141
subst 22077 22078 21893 22130 22142
refl 22074
law 22144
subst 22076 21704 21893 22143 22145
* 1 21707
= 21708 22147
refl 21705
law 22149
subst 22148 193 302 20959 22150
subst 21890 22074 21894 22146 22151
subst 21890 21894 21702 22073 22152
refl 21706
law 22154
subst 21889 21705 21702 22153 22155
subst 21711 21871 21712 21888 22156
subst 21711 21712 21703 21870 22157
subst 21710 21706 21703 22158 22155
+ 51 302
+ 51 21891
* 22160 22161
+ 51 3504
+ 51 21895
* 22163 22164
= 22165 1
+ 1 21900
+ 51 22167
+ 22161 22168
+ 5 21902
+ 51 22170
+ 22164 22171
= 22172 1
+ 21891 22168
+ 51 22174
+ 21895 22171
+ 51 22176
= 22177 302
= 22176 1
+ 21687 22168
+ 1 22180
+ 410 22171
+ 5 22182
= 22183 8
= 22182 1
+ 21687 22167
+ 51 22186
+ 410 22170
+ 51 22188
= 22189 302
= 22188 1
spec 21924 21900 21925
subst 22191 21918 21700 21929 22192
refl 22187
law 22194
subst 22190 22186 21700 22193 22195
spec 21760 22167 21767
subst 22185 22187 21728 22196 22197
refl 22181
law 22199
subst 22184 22180 21728 22198 22200
spec 21931 22168 21932
subst 22179 22181 21729 22201 22202
subst 22179 21729 21702 21730 22203
refl 22175
law 22205
subst 22178 22174 21702 22204 22206
+ 22164 1
+ 51 21930
= 22208 22209
spec 3508 21891 3509
spec 22210 22168 22211
subst 22173 22175 21703 22207 22212
* 51 22161
* 302 22161
+ 22214 22215
* 51 22164
* 3504 22164
+ 22217 22218
= 22219 1
+ 22161 22215
+ 22164 22218
= 22222 22208
= 22218 1
+ 1 21696
+ 22161 22225
+ 5 21713
+ 22164 22227
= 22228 1
+ 21891 22225
+ 51 22230
+ 21895 22227
+ 51 22232
= 22233 302
= 22232 1
+ 21687 22225
+ 1 22236
+ 410 22227
+ 5 22238
= 22239 8
spec 21924 21696 21925
refl 22237
law 22242
subst 22240 22236 21900 22241 22243
spec 21931 22225 21932
subst 22235 22237 22167 22244 22245
refl 22231
law 22247
subst 22234 22230 22167 22246 22248
spec 22210 22225 22211
subst 22229 22231 22168 22249 22250
* 1 22161
+ 22214 22252
* 5 22164
+ 22217 22254
= 22255 1
+ 22161 22252
+ 22164 22254
= 22258 22208
= 22254 1
+ 52 21973
+ 8215 21975
= 22262 1
+ 1 21973
+ 5 21975
= 22265 8
refl 22264
law 22267
subst 22266 21973 21696 21982 22268
+ 1 21975
= 22262 22270
refl 22261
law 22272
subst 22271 52 1 8218 22273
subst 22263 22264 22225 22269 22274
spec 18528 21891 18529
subst 22260 22261 22225 22275 22276
refl 22257
law 22278
subst 22259 22252 22225 22277 22279
+ 1 22254
= 22255 22281
= 22217 1
+ 20481 22014
+ 20481 22016
= 22285 1
+ 51 22014
+ 51 22016
= 22288 302
refl 22287
law 22290
subst 22289 22014 21891 22043 22291
= 22285 22047
refl 22284
law 22294
subst 22293 20481 51 20496 22295
subst 22286 22287 22161 22292 22296
spec 20503 21891 20504
subst 22283 22284 22161 22297 22298
refl 22253
law 22300
subst 22282 22214 22161 22299 22301
subst 22256 22257 22226 22280 22302
spec 10719 22161 22070
subst 22224 22253 22226 22303 22304
subst 22224 22226 22168 22251 22305
refl 22221
law 22307
subst 22223 22215 22168 22306 22308
+ 1 22218
= 22219 22310
refl 22216
law 22312
subst 22311 22214 22161 22299 22313
subst 22220 22221 22169 22309 22314
* 22163 1
+ 55 10717
= 22316 22317
spec 10720 302 10721
spec 22318 22161 22319
subst 22166 22216 22169 22315 22320
subst 22166 22169 21703 22213 22321
* 193 1
s 22323
* 22160 22324
* 22163 21693
= 22326 22316
= 21693 1
+ 21891 51
+ 21895 51
= 22330 1
+ 51 21687
+ 1 22332
spec 19848 21687 19850
+ 21687 51
+ 1 22335
+ 410 51
+ 5 22337
= 22338 8
= 21758 22095
spec 15 21687 3086
spec 22340 51 22341
refl 22336
law 22343
subst 22339 22335 22332 22342 22344
spec 21931 51 21932
subst 22331 22336 22333 22345 22346
subst 22331 22333 22161 22334 22347
s 21891
= 1 22330
+ 21891 0
s 22351
+ 21895 0
s 22353
= 22354 193
add0 21891
law 22356
refl 22352
law 22358
subst 22355 22351 21891 22357 22359
addS 21891 0
law 22361
subst 22331 22352 22349 22360 22362
refl 22329
law 22364
subst 22350 22329 22349 22363 22365
= 21693 193
= 21692 1
* 302 1
* 3504 5
= 22370 1
+ 55 21687
+ 233 410
= 22373 22095
refl 22372
law 22375
subst 22374 55 1 12505 22376
spec 10719 1 22070
subst 22371 22372 21891 22377 22378
= 21692 64
refl 22323
law 22381
subst 22380 193 302 20959 22382
subst 22368 22369 21891 22379 22383
refl 22324
law 22385
subst 22367 22323 21891 22384 22386
subst 22328 22349 22329 22366 22387
subst 22328 22329 22161 22348 22388
refl 22325
law 22390
subst 22327 22324 22161 22389 22391
* 1 21693
= 21694 22393
s 193
= 15474 1
+ 302 51
+ 3504 51
= 22398 1
+ 51 20943
+ 51 20915
= 22401 302
refl 22400
law 22403
subst 22402 20943 302 20945 22404
spec 3507 51 20939
subst 22399 22400 22160 22405 22406
s 302
= 1 22398
+ 302 0
s 22410
+ 3504 0
s 22412
= 22413 193
add0 302
law 22415
refl 22411
law 22417
subst 22414 22410 302 22416 22418
addS 302 0
law 22420
subst 22399 22411 22408 22419 22421
refl 22397
law 22423
subst 22409 22397 22408 22422 22424
= 15474 193
refl 22395
law 22427
subst 22426 193 302 20959 22428
subst 22396 22408 22397 22425 22429
subst 22396 22397 22160 22407 22430
* 22395 22324
refl 22432
law 22433
subst 22394 22395 22160 22431 22434
subst 21695 22325 22162 22392 22435
subst 21695 22162 21703 22322 22436
subst 21695 21703 21706 22159 22437
subst 21690 193 5 21691 22438
mp 21683 21684 22439
intro 22440
mp 21680 3086 22441
intro 22442
gen 22443
mp 196 21674 22444
intro 22445
dne 22446
intro 22447
gen 22448
mp 418 21672 22449
intro 22450
spec 8270 1 8271
mp 315 22452 3086
mp 5991 22453 6031
intro 22454
mp 192 6043 22455
intro 22456
gen 22457
mp 409 22451 22458
intro 22459
imp 396 89
all 22461
= 17131 17
imp 22463 89
all 22464
imp 22465 89
imp 22466 89
imp 687 22467
imp 22468 89
imp 22469 89
all 22470
imp 22471 89
* 193 5
spec 386 22473 3086
spec 22472 17 22474
imp 695 89
all 22476
imp 22477 89
spec 22476 1 3086
imp 17138 695
* 452 1
+ 22481 5
= 22482 583
imp 22483 89
all 22484
imp 22485 89
imp 22486 89
imp 14967 22487
imp 22488 89
imp 22489 14976
all 22490
= 389 590
imp 22492 89
all 22493
imp 22494 89
imp 22495 89
imp 257 22496
imp 22497 89
= 590 259
imp 22499 89
all 22500
imp 22501 89
imp 22502 89
imp 257 22503
imp 22504 89
imp 22498 22505
all 22506
all 22507
spec 400 112 3086
spec 22508 17 22509
spec 22491 5 22510
spec 22480 1 22511
mp 396 22512 3086
mp 266 22479 22513
intro 22514
mp 22478 3086 22515
intro 22516
gen 22517
mp 22462 22475 22518
intro 22519
dne 22520
gen 22521
gen 22522
gen 22523
mp 407 22460 22524
intro 22525
mp 395 3086 17277
intro 22527
dne 22528
mp 257 3086 22529
mp 393 3086 3086
intro 22531
intro 22532
mp 395 3086 22533
intro 22534
dne 22535
spec 535 1 3086
= 1 17290
subst 22538 389 127 3086 17298
subst 4300 389 259 17299 22539
mp 260 22537 22540
intro 22541
mp 537 3086 22542
intro 22543
gen 22544
mp 392 22536 22545
intro 22546
dne 22547
mp 263 22530 22548
intro 22549
intro 22550
gen 22551
gen 22552
gen 22553
gen 22554
mp 401 22526 22555
intro 22556
= 375 168
imp 22558 89
all 22559
imp 22560 89
imp 22561 89
imp 373 22562
imp 22563 89
imp 22564 89
all 22565
imp 22566 89
imp 385 22567
all 22568
= 7 168
imp 22570 89
all 22571
imp 22572 89
+ 1403 5
= 22574 0
imp 22575 89
all 22576
imp 22577 89
imp 22578 89
imp 22573 22579
imp 22580 89
imp 22581 89
all 22582
imp 22583 89
ind 385
+ 58 0
= 22586 0
imp 22587 89
all 22588
imp 22589 89
imp 22590 89
imp 306 22591
imp 22592 89
spec 22582 0 3086
mp 306 3086 20885
* 193 0
+ 22596 0
= 22597 0
spec 22588 0 3086
* 6 0
+ 22600 0
= 22601 1
mul0 193
law 22603
add0 22596
law 22605
subst 22602 22596 0 22604 22606
mp 22598 22599 22607
intro 22608
mp 22590 22595 22609
intro 22610
mp 22593 22594 22611
intro 22612
mp 22584 22585 22613
+ 642 5
= 22615 369
imp 22616 89
all 22617
imp 22618 89
imp 22619 89
imp 7792 22620
imp 22621 89
imp 22622 89
all 22623
imp 22624 89
mp 379 3086 3086
intro 22626
intro 22627
mp 381 3086 22628
intro 22629
dne 22630
+ 9484 5
= 22632 632
imp 22633 89
all 22634
imp 22635 89
imp 22636 89
imp 20089 22637
imp 22638 89
imp 22639 89
all 22640
imp 22641 89
= 6 369
imp 22643 89
= 6838 632
imp 22645 89
all 22646
imp 22647 89
+ 642 168
= 22649 369
imp 22650 89
all 22651
imp 22652 89
imp 22653 89
imp 22648 22654
imp 22655 89
spec 22640 6 3086
imp 20914 89
imp 22658 6908
imp 13995 22659
spec 210 6 3086
spec 22660 369 22661
mp 16484 22662 3086
mp 22644 22663 3086
mp 22648 3086 22664
+ 374 6
= 22666 168
spec 22651 1 3086
+ 639 168
= 22669 1
s 375
s 17320
= 22672 193
refl 22671
law 22674
subst 22673 375 17 3086 22675
addS 374 5
law 22677
subst 22670 22671 168 22676 22678
mp 22667 22668 22679
intro 22680
mp 22653 22665 22681
intro 22682
mp 22656 22657 22683
intro 22684
mp 22642 3086 22685
intro 22686
+ 642 0
= 22688 369
imp 22689 89
all 22690
imp 22691 89
imp 22692 89
imp 9350 22693
imp 22694 89
spec 22640 0 3086
spec 306 112 3086
mp 9350 3086 22697
* 369 193
+ 22699 0
= 22700 168
spec 22690 193 3086
+ 17723 0
= 22703 1
+ 374 369
= 17568 1
+ 64 1
+ 64 168
= 22707 22708
= 1 632
= 1 168
refl 6
law 22712
subst 22711 6 369 3086 22713
refl 369
law 22715
subst 22710 369 6 22714 22716
+ 58 6
refl 22718
law 22719
subst 22709 6 369 22717 22720
subst 22706 22666 168 22679 22721
mulS 369 1
law 22723
add0 22699
law 22725
subst 22704 22699 22705 22724 22726
subst 22704 22705 168 22722 22727
mp 22701 22702 22728
intro 22729
mp 22692 22698 22730
intro 22731
mp 22695 22696 22732
intro 22733
mp 22642 3086 22734
intro 22735
mp 22644 22687 22736
intro 22737
dne 22738
mp 22642 3086 22739
intro 22740
gen 22741
mp 378 22631 22742
intro 22743
dne 22744
intro 22745
mp 381 3086 17459
intro 22747
dne 22748
mp 373 22746 22749
mp 22625 3086 22750
intro 22751
gen 22752
mp 384 3086 22753
intro 22754
dne 22755
intro 22756
gen 22757
mp 22569 22614 22758
gen 22759
mp 387 22557 22760
intro 22761
imp 6913 354
imp 315 22763
all 22764
imp 22765 358
imp 22766 89
imp 22767 89
imp 315 22768
imp 22769 89
imp 22770 89
all 22771
imp 22772 89
imp 366 22773
all 22774
imp 5964 354
imp 315 22776
all 22777
imp 22778 200
imp 22779 89
imp 22780 89
imp 315 22781
imp 22782 89
imp 22783 89
all 22784
imp 22785 89
ind 366
= 59 168
imp 22788 89
all 22789
imp 22790 89
imp 5964 22791
imp 315 22792
all 22793
imp 102 89
imp 22794 22795
imp 22796 89
imp 22797 89
imp 306 22798
imp 22799 89
spec 22784 193 3086
= 302 0
imp 22802 89
all 22803
imp 22804 89
spec 181 0 3086
imp 108 315
imp 311 22807
all 22808
spec 125 51 3086
spec 22809 1 22810
spec 22808 0 22811
mp 315 22812 3086
mp 5964 22813 3086
mp 22805 22806 22814
intro 22815
dne 22816
intro 22817
intro 22818
gen 22819
mp 22794 3086 22820
mp 102 22821 17113
intro 22822
mp 22797 22595 22823
intro 22824
mp 22800 22801 22825
intro 22826
mp 22786 22787 22827
= 8 632
imp 22829 89
all 22830
imp 22831 89
imp 22832 354
imp 315 22833
all 22834
imp 706 89
imp 22835 22836
imp 22837 89
imp 22838 89
imp 315 22839
imp 22840 89
imp 22841 89
all 22842
imp 22843 89
* 5 168
= 302 22845
imp 22846 89
all 22847
imp 22848 89
* 17 369
= 59 22850
imp 22851 89
all 22852
imp 22853 89
imp 6913 22854
imp 315 22855
all 22856
= 113 22845
imp 22858 89
all 22859
imp 22860 89
imp 22861 89
imp 22857 22862
imp 22863 89
imp 22864 89
imp 22849 22865
imp 22866 89
spec 22842 22137 3086
= 302 168
imp 22869 89
all 22870
imp 22871 89
spec 322 1 3086
spec 321 6 22873
mp 315 22874 3086
spec 306 5 3086
mp 22872 22875 22876
mp 22849 3086 22877
imp 22711 89
= 70 112
imp 22880 89
all 22881
imp 22882 89
= 70 148
imp 22884 89
all 22885
imp 22886 89
imp 22883 22887
spec 335 1 3086
spec 334 5 22889
spec 22888 168 22890
imp 434 487
imp 315 22892
spec 22893 1 3086
mp 315 22894 3086
spec 337 17 20207
spec 209 168 17811
mp 6913 22897 3086
mp 22879 22898 3086
mp 373 22896 22899
mp 350 22895 22900
mp 354 22891 22901
mp 22854 3086 22902
intro 22903
= 64 22845
spec 22852 5 3086
= 12066 22850
subst 4391 1 168 3086 4503
* 1 369
= 374 22909
spec 66 168 3086
spec 22910 5 22911
subst 22907 168 1 22908 22912
mp 22905 22906 22913
intro 22914
mp 22854 3086 22915
intro 22916
mp 22879 22904 22917
intro 22918
dne 22919
intro 22920
intro 22921
gen 22922
mp 22857 3086 22923
= 8 22845
imp 22925 89
all 22926
imp 22927 89
spec 16279 1 16280
spec 17958 22137 22929
mp 121 22930 3086
spec 345 1 3086
spec 344 6 22932
mp 22872 22933 22876
mp 22928 22931 22934
mp 22861 22924 22935
intro 22936
mp 22864 22878 22937
intro 22938
mp 22867 22868 22939
intro 22940
intro 22941
mp 121 3086 3086
intro 22943
intro 22944
mp 359 3086 22945
intro 22946
dne 22947
mp 121 22942 22948
intro 22949
mp 357 3086 3086
intro 22951
intro 22952
mp 359 3086 22953
intro 22954
dne 22955
mp 357 22950 22956
intro 22957
mp 360 3086 3086
intro 22959
intro 22960
mp 362 3086 22961
intro 22962
dne 22963
mp 360 22958 22964
intro 22965
mp 362 3086 16449
intro 22967
dne 22968
mp 315 22966 22969
intro 22970
mp 363 22971 3086
mp 22844 3086 22972
intro 22973
gen 22974
mp 365 3086 22975
intro 22976
dne 22977
intro 22978
gen 22979
mp 22775 22828 22980
gen 22981
mp 368 22762 22982
intro 22983
+ 18468 1
= 22985 69
imp 22986 89
all 22987
imp 22988 89
= 25 18468
imp 22990 89
all 22991
imp 22992 89
= 113 19234
imp 22994 89
all 22995
imp 22996 89
+ 19234 1
= 22998 5
imp 22999 89
all 23000
imp 23001 89
imp 23002 121
imp 22997 23003
spec 17959 8215 17960
spec 23004 59 23005
= 5 8215
spec 17814 8215 17815
= 1 18468
refl 8215
law 23010
subst 23009 8215 5 18486 23011
mp 23007 23008 23012
mp 22993 23006 23013
= 22998 148
imp 23015 89
all 23016
imp 23017 89
imp 315 23018
imp 7555 23019
= 147 19245
imp 23021 89
all 23022
imp 23023 89
imp 108 23024
imp 7611 23025
all 23026
+ 8361 1
= 23028 148
imp 23029 89
all 23030
imp 23031 89
imp 108 23032
imp 2658 23033
all 23034
all 23035
spec 157 5 3086
spec 23036 5 23037
spec 23027 51 23038
spec 23020 1 23039
mp 7948 23040 16478
mp 315 23041 3086
mp 22989 23014 23042
intro 23043
gen 23044
gen 23045
mp 346 22984 23046
intro 23047
+ 20917 1
= 23049 20915
imp 23050 89
all 23051
imp 23052 89
= 10792 18
imp 23054 89
all 23055
imp 23056 89
imp 23057 4783
all 23058
spec 166 5 3086
spec 23059 1 23060
spec 164 51 23061
= 169 20915
imp 23063 89
all 23064
imp 23065 89
= 23049 168
imp 23067 89
all 23068
imp 23069 89
+ 3099 1
= 23071 369
imp 23072 89
all 23073
imp 23074 89
= 23071 5
imp 23076 89
all 23077
imp 23078 89
imp 13995 23079
imp 23075 23080
+ 3092 1
= 23082 17
imp 23083 89
all 23084
imp 23085 89
= 23082 5
imp 23087 89
all 23088
imp 23089 89
imp 108 23090
imp 23086 23091
all 23092
spec 125 20915 3086
spec 23093 6 23094
spec 23081 20943 23095
= 20915 6
imp 20919 23079
spec 110 20915 3086
spec 23098 6 23099
subst 22711 6 3504 20932 22713
subst 20919 3504 6 23101 20916
mp 23097 23100 23102
mp 23070 23096 23103
= 7 20915
imp 23105 89
all 23106
imp 23107 89
= 736 168
imp 23109 89
all 23110
imp 23111 89
imp 186 13995
imp 23112 23113
spec 14000 193 14001
spec 23114 20943 23115
mp 173 23116 3086
= 193 20943
imp 20942 186
spec 110 193 3086
spec 23119 20943 23120
subst 20946 20943 302 20945 20957
subst 20942 302 20943 23122 20959
mp 23118 23121 23123
mp 23108 23117 23124
mp 23066 23104 23125
mp 23053 23062 23126
intro 23127
gen 23128
gen 23129
mp 339 23048 23130
intro 23131
= 4389 419
imp 23133 89
all 23134
imp 23135 89
* 112 64
= 23137 69
spec 23134 64 3086
* 127 8356
= 23140 1
* 324 5
* 19245 17
= 23143 12066
refl 23142
law 23145
subst 23144 324 17 3086 23146
= 1 23143
spec 11788 1 11789
spec 19280 5 23149
subst 23148 23142 23137 23150 23146
subst 23141 23142 69 23147 23151
mp 23138 23139 23152
intro 23153
mp 23136 3086 23154
intro 23155
gen 23156
mp 327 3086 23157
intro 23158
dne 23159
intro 23160
gen 23161
gen 23162
gen 23163
mp 336 23132 23164
intro 23165
+ 20481 1
= 23167 69
imp 23168 89
all 23169
imp 23170 89
= 302 20481
imp 23172 89
all 23173
imp 23174 89
= 23167 5
imp 23176 89
all 23177
imp 23178 89
imp 23179 315
imp 23175 23180
spec 22809 20481 22810
spec 23181 59 23182
= 51 20481
= 51 1
imp 23185 315
spec 110 51 3086
spec 23186 20481 23187
= 1 20481
refl 20481
law 23190
subst 23189 20481 51 20496 23191
mp 23184 23188 23192
mp 23175 23183 23193
= 23167 148
imp 23195 89
all 23196
imp 23197 89
imp 315 23198
imp 564 23199
= 18016 19245
imp 23201 89
all 23202
imp 23203 89
imp 108 23204
imp 430 23205
all 23206
spec 18031 5 18032
spec 23207 51 23208
spec 23200 1 23209
mp 311 23210 3086
mp 315 23211 3086
mp 23171 23194 23212
intro 23213
intro 23214
gen 23215
gen 23216
mp 323 23166 23217
intro 23218
imp 97 306
spec 175 0 3086
spec 23220 1 23221
mp 97 23222 5997
gen 23223
mp 307 23219 23224
intro 23225
= 51 240
imp 23227 89
all 23228
imp 23229 89
imp 23230 89
imp 238 23231
imp 23232 89
= 51 259
imp 23234 89
all 23235
imp 23236 89
imp 23237 89
imp 257 23238
imp 23239 89
= 51 278
imp 23241 89
all 23242
imp 23243 89
imp 23244 89
imp 276 23245
imp 23246 89
imp 23240 23247
imp 251 23248
all 23249
all 23250
imp 23233 89
imp 23251 23252
imp 23253 89
imp 23254 89
imp 23233 23255
imp 23256 89
imp 23257 89
all 23258
imp 23259 89
spec 299 51 3086
s 20481
= 232 23262
imp 23263 89
all 23264
imp 23265 89
* 1 23262
+ 23267 51
= 51 23268
imp 23269 89
all 23270
imp 23271 89
imp 23272 89
imp 23266 23273
imp 23274 89
* 168 51
s 23276
= 7 23277
imp 23278 89
all 23279
imp 23280 89
* 1 23277
+ 23282 5
= 51 23283
imp 23284 89
all 23285
imp 23286 89
imp 23287 89
imp 23281 23288
imp 23289 89
* 270 51
s 23291
= 269 23292
imp 23293 89
all 23294
imp 23295 89
* 1 23292
+ 23297 267
= 51 23298
imp 23299 89
all 23300
imp 23301 89
imp 23302 89
imp 23296 23303
imp 23304 89
imp 23290 23305
imp 251 23306
all 23307
all 23308
imp 23275 89
imp 23309 23310
imp 23311 89
imp 23312 89
imp 23275 23313
imp 23314 89
spec 23258 51 3086
+ 231 0
= 23317 23262
spec 23264 0 3086
= 23317 1
+ 51 51
= 1 23262
= 23262 1
= 1 23321
= 23321 1
+ 51 0
s 23326
= 23327 193
refl 23327
law 23329
subst 23328 23326 51 7800 23330
addS 51 0
law 23332
subst 23325 23327 231 23331 23333
refl 23321
law 23335
subst 23324 23321 231 23334 23336
= 23262 193
refl 23262
law 23339
subst 23338 20481 51 20496 23340
subst 23323 231 23321 23337 23341
subst 23322 23262 23321 23342 23340
+ 23321 0
add0 23321
law 23345
= 23317 5091
refl 23317
law 23348
subst 23347 231 23321 23337 23349
subst 23320 23344 23321 23346 23350
subst 23320 23321 23262 23343 23351
mp 23318 23319 23352
intro 23353
mp 23266 3086 23354
* 0 23262
+ 23356 51
= 51 23357
spec 23270 0 3086
= 1 23357
= 23357 1
+ 0 51
spec 3 51 3086
= 23357 20943
= 23356 1
* 0 23321
spec 49 23321 3086
= 23356 48
refl 23356
law 23369
subst 23368 23262 23321 23342 23370
subst 23365 23366 0 23367 23371
refl 23357
law 23373
subst 23364 23356 0 23372 23374
subst 23361 23362 51 23363 23375
subst 23360 23357 51 23376 23374
mp 23358 23359 23377
intro 23378
mp 23272 23355 23379
intro 23380
mp 23275 3086 23381
mp 23309 3086 16527
mp 23275 23383 23381
intro 23384
mp 23312 23382 23385
intro 23386
mp 23315 23316 23387
intro 23388
mp 23260 23261 23389
intro 23390
mp 301 23226 23391
intro 23392
imp 117 89
= 221 220
* 112 193
= 220 23396
imp 23397 6953
imp 1770 23398
= 23396 221
imp 23400 4905
imp 4783 23401
all 23402
spec 226 5 3086
spec 23403 17 23404
spec 23399 1 23405
imp 22836 434
spec 206 17 3086
spec 23407 5 23408
mp 23394 23409 3086
mp 446 23406 23410
* 112 6
= 1 23412
refl 220
law 23414
subst 23413 220 221 3086 23415
mp 23395 23411 23416
subst 4303 5 17 23417 4387
mp 37 3086 23418
intro 23419
= 23396 220
imp 23421 5164
imp 132 23422
* 127 193
= 23424 221
= 127 5
imp 23425 23426
imp 3542 23427
all 23428
spec 226 17 3086
spec 23429 5 23430
spec 23423 1 23431
mp 117 23432 3086
mp 222 23433 3086
mp 37 3086 23434
intro 23435
mp 23394 23420 23436
intro 23437
dne 23438
intro 23439
gen 23440
gen 23441
gen 23442
mp 230 23393 23443
intro 23444
= 22137 0
= 127 128
= 1 8042
refl 7985
law 23449
subst 23448 7985 112 19383 23450
subst 23447 0 1 6031 23451
subst 5165 113 17 3086 23452
intro 23453
= 22707 0
= 12055 0
imp 23456 191
spec 218 64 3086
spec 23457 1 23458
+ 8356 5
= 23460 1
= 1 22845
mulS 1 5
law 23463
refl 22137
law 23465
subst 23462 22137 22707 23464 23466
subst 23461 22137 0 3086 23467
mp 23455 23459 23468
mp 191 23454 23469
intro 23470
+ 23412 22137
+ 23412 0
= 23472 23473
+ 1 22845
= 23475 5091
= 22845 0
imp 23476 23477
+ 1 22850
= 23479 13
= 22850 5
imp 23480 23481
all 23482
spec 46 22137 3086
spec 23483 0 23484
spec 23478 23412 23485
* 127 168
+ 23487 22845
= 23488 1
* 113 6
* 10791 168
= 23491 1
* 17 6
* 112 168
= 23494 1
+ 23487 0
= 1 23496
add0 23412
law 23498
refl 23473
law 23500
subst 23497 23473 23412 23499 23501
= 1 23487
refl 23412
law 23504
subst 23503 23412 23493 3086 23505
subst 23495 23412 23473 23502 23506
* 1 168
= 23491 23508
refl 23490
law 23510
subst 23509 113 17 3086 23511
subst 23492 23493 23473 23507 23512
+ 11290 112
+ 64 23514
+ 1 23515
= 1 23491
* 3513 3504
+ 5 127
* 23519 3728
= 23520 1
+ 1 64
+ 23522 23514
+ 21171 1
+ 5 12055
= 23524 23525
spec 22 64 18415
spec 23526 23514 23527
* 1 3504
* 112 3504
+ 23529 23530
* 5 3728
* 127 3728
+ 23532 23533
= 23534 1
+ 23522 23530
+ 21171 23533
= 23537 23524
= 23533 1
+ 112 11290
spec 3495 11290 3496
+ 19234 148
* 127 51
+ 23543 146
= 23544 1
+ 112 148
+ 127 146
= 23547 128
refl 23546
law 23549
subst 23548 148 11290 19753 23550
= 23544 21481
spec 53 112 3086
refl 23542
law 23554
subst 23552 19234 112 23553 23555
subst 23545 23546 23540 23551 23556
* 127 302
+ 23543 4389
= 23558 23559
spec 21249 51 21250
spec 23560 5 23561
subst 23539 23542 23540 23557 23562
subst 23539 23540 23514 23541 23563
refl 23536
law 23565
subst 23538 23530 23514 23564 23566
+ 1 23533
= 23534 23568
= 23532 1
+ 52 64
+ 8215 8356
+ 1 8356
= 23572 23573
refl 23571
law 23575
subst 23574 52 1 8218 23576
spec 18528 5 18529
subst 23570 23571 23522 23577 23578
refl 23531
law 23580
subst 23569 23529 23522 23579 23581
subst 23535 23536 23523 23567 23582
* 23519 1
+ 59 4389
= 23584 23585
spec 79 112 18539
spec 23586 3504 23587
subst 23521 23531 23523 23583 23588
subst 23521 23523 23516 23528 23589
* 3513 6
* 23519 168
= 23592 23584
refl 23591
law 23594
subst 23593 6 3504 20932 23595
spec 3495 1 3496
subst 23509 113 3513 23597 23511
subst 23492 23591 23518 23596 23598
subst 23492 23518 23516 23590 23599
subst 23517 23490 23516 23600 23511
+ 23514 23522
+ 11336 127
+ 23603 21171
= 23604 1
+ 64 112
+ 1 23606
+ 11290 23607
+ 8356 127
+ 5 23609
+ 11336 23610
= 23611 1
+ 11290 23606
+ 1 23613
+ 11336 23609
+ 5 23615
= 23616 8
+ 11336 12055
+ 8356 20359
= 23618 23619
spec 21373 64 21374
spec 23620 112 23621
refl 23614
law 23623
subst 23617 23613 23515 23622 23624
spec 21373 1 21374
spec 20361 23606 23626
subst 23612 23614 23516 23625 23627
+ 112 23522
+ 11290 23629
+ 127 21171
+ 11336 23631
= 23632 20359
= 23631 1
+ 112 64
+ 1 23635
+ 127 8356
+ 5 23637
= 23638 8
spec 3495 64 3496
refl 23636
law 23641
subst 23639 23635 23606 23640 23642
spec 18858 64 18859
subst 23634 23636 23607 23643 23644
refl 23630
law 23646
subst 23633 23629 23607 23645 23647
+ 23603 1
+ 11336 128
= 23649 23650
+ 11292 5
+ 23652 1
= 23653 21369
all 23654
spec 23 11290 3086
spec 23655 112 23656
spec 23651 23522 23657
subst 23605 23630 23608 23648 23658
subst 23605 23608 23516 23628 23659
+ 23514 22137
+ 23603 22845
= 23662 23649
= 22845 1
= 22845 59
subst 23665 6 3504 20932 23466
subst 23664 23529 23522 23579 23666
refl 23661
law 23668
subst 23663 22137 23522 23667 23669
= 23488 23475
= 23487 1
= 23487 4389
subst 23673 6 3504 20932 23505
subst 23672 23530 23514 23564 23674
refl 23472
law 23676
subst 23671 23412 23514 23675 23677
subst 23489 23661 23602 23670 23678
subst 23489 23602 23516 23660 23679
subst 23489 23516 23490 23601 23680
subst 23489 23490 23473 23513 23681
mp 23474 23486 23682
mp 23446 23471 23683
mp 5164 3086 23684
intro 23685
gen 23686
mp 116 3086 23687
intro 23688
dne 23689
intro 23690
intro 23691
gen 23692
gen 23693
gen 23694
mp 227 23445 23695
intro 23696
+ 5 193
= 23698 0
= 193 0
imp 23699 23700
imp 217 23701
all 23702
= 5091 0
imp 23704 890
ind 217
mp 23705 23706 5112
= 9 0
nz 8
law 23709
s 18
= 23711 1
+ 17 6
= 1 23713
addS 5 1
law 23715
refl 23698
law 23717
subst 23714 23698 9 23716 23718
subst 23712 23698 0 3086 23719
mp 23708 23710 23720
intro 23721
dne 23722
intro 23723
intro 23724
gen 23725
mp 23703 23707 23726
gen 23727
mp 219 23697 23728
intro 23729
spec 15455 1 15456
mp 108 23731 3086
mp 187 23732 3086
mp 186 14835 23733
mp 204 23734 3086
mp 7943 14831 23735
intro 23736
dne 23737
intro 23738
intro 23739
gen 23740
gen 23741
mp 215 23730 23742
intro 23743
spec 1763 1 3086
= 7050 1
= 1 133
refl 135
law 23748
subst 23747 135 17 3086 23749
subst 5166 17 135 23750 5582
= 7050 128
+ 51 3513
+ 112 193
+ 127 6
= 1 23755
= 23755 1
+ 112 302
+ 127 3504
= 23759 1
+ 51 113
+ 51 10791
= 23762 302
refl 23761
law 23764
subst 23763 113 3513 23597 23765
+ 127 302
= 23767 3502
spec 18849 51 18850
spec 23768 1 23769
subst 23760 23761 23753 23766 23770
= 23755 128
refl 23754
law 23773
subst 23772 193 302 20959 23774
subst 23757 23758 23753 23771 23775
subst 23756 23754 23753 23776 23774
+ 3488 1
+ 3490 5
= 23779 1
spec 3503 1 3510
subst 23780 23761 23753 23766 23781
= 7050 13
refl 736
law 23784
subst 23783 369 3488 19393 23785
subst 23746 23778 23753 23782 23786
subst 23746 23753 23754 23777 23787
subst 23752 193 5 21691 23788
subst 23746 135 17 23751 23789
mp 1728 23745 23790
intro 23791
mp 1765 3086 23792
intro 23793
gen 23794
mp 196 6044 23795
intro 23796
dne 23797
mp 1731 3086 23798
intro 23799
= 112 113
= 1 7985
refl 7977
law 23803
subst 23802 7977 17 21319 23804
subst 23801 0 1 6031 23805
subst 4614 25 5 3086 23806
mp 37 3086 23807
intro 23808
dne 23809
mp 1731 3086 23810
intro 23811
mp 192 23800 23812
intro 23813
dne 23814
mp 1731 3086 23815
intro 23816
gen 23817
mp 107 3086 23818
intro 23819
dne 23820
intro 23821
intro 23822
gen 23823
gen 23824
mp 211 23744 23825
intro 23826
imp 1314 6847
all 23828
imp 206 23829
all 23830
imp 97 89
imp 23832 5964
all 23833
ind 206
mp 97 3086 5997
intro 23836
dne 23837
intro 23838
gen 23839
mp 23834 23835 23840
spec 175 1 3086
spec 174 17 23842
spec 23407 1 3086
= 633 6
imp 23845 89
all 23846
imp 23847 89
imp 706 23848
spec 175 17 3086
spec 23849 1 23850
mp 121 23851 3086
subst 6959 193 5 21691 23852
mp 1731 3086 23853
intro 23854
mp 358 23844 23855
mp 350 23843 23856
subst 22832 193 5 21691 23857
mp 5852 3086 23858
intro 23859
gen 23860
mp 196 6044 23861
intro 23862
dne 23863
mp 6847 3086 23864
intro 23865
spec 97 6 3086
subst 6913 0 1 6031 23867
mp 6847 3086 23868
intro 23869
mp 192 23866 23870
intro 23871
dne 23872
intro 23873
gen 23874
intro 23875
gen 23876
mp 23831 23841 23877
mp 207 23827 23878
intro 23879
imp 23700 89
= 6 193
imp 23882 89
all 23883
imp 23884 89
imp 23881 23885
imp 198 23886
all 23887
imp 890 89
= 0 193
imp 23890 89
all 23891
imp 23892 89
imp 23889 23893
ind 198
mp 890 3086 5111
intro 23896
dne 23897
intro 23898
mp 23894 23895 23899
= 193 193
spec 23883 1 3086
refl 193
law 23903
mp 23901 23902 23904
intro 23905
intro 23906
intro 23907
gen 23908
mp 23888 23900 23909
mp 199 23880 23910
intro 23911
spec 110 1 3086
spec 109 5 23913
subst 4303 5 1 3086 4387
mp 4391 23914 23915
mp 204 14836 23916
mp 7943 14831 23917
intro 23918
intro 23919
gen 23920
gen 23921
mp 190 23912 23922
intro 23923
nz 1
law 23925
= 23698 5099
+ 1 6
= 23928 5091
= 6 0
imp 23929 23930
+ 1 168
= 23932 13
= 168 5
imp 23933 23934
all 23935
spec 46 193 3086
spec 23936 0 23937
spec 23931 5 23938
= 23713 1
= 1 7977
refl 5099
law 23942
subst 23941 5099 5 8210 23943
subst 20899 5 5099 23944 3086
+ 17 3504
= 23946 1
+ 17 302
= 23948 20908
spec 18694 51 18695
spec 23949 1 23950
subst 23947 3506 20896 20906 23951
= 23713 25
subst 23953 193 302 20959 23718
subst 23940 19847 20896 23952 23954
subst 23940 20896 7 20937 23955
subst 23940 7 5099 23945 23956
mp 23927 23939 23957
mp 23700 23926 23958
mp 89 3086 23959
intro 23960
gen 23961
mp 179 3086 23962
intro 23963
dne 23964
intro 23965
gen 23966
mp 182 23924 23967
intro 23968
spec 23110 1 3086
+ 369 5
= 23971 193
subst 4912 25 5 3086 4924
subst 4303 5 25 23973 4387
= 23971 1
+ 51 42
s 25
s 135
= 1 23978
= 23978 1
+ 42 51
+ 5 112
+ 23982 51
= 23983 1
+ 1 3728
spec 19848 17 19850
+ 1 20917
+ 5 3099
= 23988 8
refl 23987
law 23990
subst 23989 20917 3728 21314 23991
+ 23982 1
= 23993 18692
spec 22 17 18415
spec 23994 51 23995
subst 23984 23987 23985 23992 23996
subst 23984 23985 23976 23986 23997
s 42
= 1 23983
+ 42 0
s 24001
+ 23982 0
s 24003
= 24004 193
add0 42
law 24006
refl 24002
law 24008
subst 24005 24001 42 24007 24009
addS 42 0
law 24011
subst 23984 24002 23999 24010 24012
refl 23981
law 24014
subst 24000 23981 23999 24013 24015
= 23978 193
spec 16286 1 16287
refl 23977
law 24019
subst 24017 25 42 24018 24020
subst 23980 23999 23981 24016 24021
subst 23980 23981 23976 23998 24022
subst 23979 23977 23976 24023 24020
+ 3488 5
= 24025 1
+ 51 135
= 24027 302
refl 20908
law 24029
subst 24028 25 42 24018 24030
= 23778 23761
spec 3508 17 3509
spec 24032 1 24033
subst 24026 20908 23976 24031 24034
= 23971 13
refl 169
law 24037
subst 24036 168 3728 21329 24038
subst 23975 20907 23976 24035 24039
subst 23975 23976 23977 24024 24040
subst 23972 25 5 23974 24041
mp 170 23970 24042
intro 24043
mp 23112 3086 24044
intro 24045
gen 24046
mp 107 3086 24047
intro 24048
dne 24049
intro 24050
gen 24051
gen 24052
mp 176 23969 24053
intro 24054
spec 130 1 3086
+ 113 5
= 24057 18
= 10792 113
= 10791 112
imp 24059 24060
= 15994 8
= 15993 5
imp 24062 24063
all 24064
spec 40 113 3086
spec 24065 17 24066
spec 24061 5 24067
+ 10791 17
= 24069 1
+ 1 23982
+ 133 5
= 1 24072
= 24072 1
+ 17 127
+ 24075 5
= 24076 1
+ 5 3513
spec 32 112 18710
+ 17 10791
= 24080 25
refl 18692
law 24082
subst 24081 113 3513 23597 24083
+ 24075 1
+ 17 128
= 24085 24086
spec 18374 112 18375
spec 24087 1 24088
subst 24077 18692 24078 24084 24089
subst 24077 24078 24071 24079 24090
= 24072 13
spec 3495 5 3496
refl 159
law 24094
subst 24092 135 23982 24093 24095
subst 24074 23993 24071 24091 24096
subst 24073 159 24071 24097 24095
+ 3513 5
+ 23519 17
= 24100 1
+ 1 135
+ 5 133
= 24103 8
refl 24102
law 24105
subst 24104 135 23982 24093 24106
+ 23519 1
= 24108 18857
spec 22 112 18415
spec 24109 5 24110
subst 24101 24102 24071 24107 24111
= 24069 42
refl 24057
law 24114
subst 24113 113 3513 23597 24115
subst 24070 24099 24071 24112 24116
subst 24070 24071 159 24098 24117
subst 24070 159 18 3086 24118
mp 24058 24068 24119
mp 114 24056 24120
intro 24121
mp 132 3086 24122
intro 24123
gen 24124
mp 162 3086 24125
intro 24126
dne 24127
intro 24128
gen 24129
gen 24130
gen 24131
mp 167 24055 24132
intro 24133
+ 11792 1
= 24135 146
imp 24136 89
all 24137
imp 24138 89
+ 11794 1
= 24140 11792
imp 24141 89
all 24142
imp 24143 89
+ 11290 4389
+ 11792 24145
= 24146 146
spec 24142 24145 3086
+ 11336 64
+ 11794 24149
= 24150 8390
= 1 18272
refl 546
law 24153
subst 24152 546 127 3086 24154
subst 13326 127 546 24155 13462
* 18272 5
+ 11336 24157
+ 11794 24158
* 18272 1
= 24159 24160
= 1 10791
refl 113
law 24163
subst 24162 113 17 3086 24164
subst 5166 17 113 24165 5582
= 24159 1
+ 11290 11292
+ 11831 24168
+ 64 24169
* 546 113
* 18272 10791
= 1 24172
= 24172 1
+ 5 435
* 24175 3513
+ 17 583
* 24177 23519
= 24178 1
+ 64 11290
+ 11831 11292
+ 24180 24181
+ 8356 11336
+ 9175 11309
+ 24183 24184
= 24185 1
+ 11290 24181
+ 64 24187
+ 11336 24184
+ 8356 24189
= 24190 12055
+ 11336 18346
+ 9175 20359
= 24192 24193
spec 21373 11831 21374
spec 24194 11292 24195
refl 24188
law 24197
subst 24191 24187 24169 24196 24198
+ 24183 1
= 24200 23619
spec 12968 11290 12969
spec 24201 24181 24202
subst 24186 24188 24170 24199 24203
* 5 3513
* 435 3513
+ 24205 24206
* 17 23519
* 583 23519
+ 24208 24209
= 24210 1
+ 24180 24206
+ 24183 24209
= 24213 24200
= 24209 1
+ 11839 11792
+ 9183 11794
= 24217 1
+ 11831 11792
+ 9175 11794
= 24220 18346
refl 24219
law 24222
subst 24221 11792 11292 11797 24223
+ 1 11794
= 24217 24225
refl 24216
law 24227
subst 24226 11839 11831 11844 24228
subst 24218 24219 24181 24224 24229
* 583 8
+ 9183 8340
= 24231 24232
spec 11919 1 11920
spec 24233 112 24234
subst 24215 24216 24181 24230 24235
refl 24212
law 24237
subst 24214 24206 24181 24236 24238
+ 1 24209
= 24210 24240
= 24208 1
+ 59 11290
+ 69 11336
= 24244 21193
refl 24243
law 24246
subst 24245 59 64 12069 24247
spec 72 112 12489
subst 24242 24243 24180 24248 24249
refl 24207
law 24251
subst 24241 24205 24180 24250 24252
subst 24211 24212 24182 24239 24253
* 24177 1
+ 70 8340
= 24255 24256
spec 12103 435 12104
spec 24257 3513 24258
subst 24179 24207 24182 24254 24259
subst 24179 24182 24170 24204 24260
* 24175 113
* 24177 10791
= 24263 24255
refl 24262
law 24265
subst 24264 113 3513 23597 24266
* 1 10791
= 24172 24268
spec 10459 5 10460
refl 24171
law 24271
subst 24269 546 24175 24270 24272
subst 24174 24262 24176 24267 24273
subst 24174 24176 24170 24261 24274
subst 24173 24171 24170 24275 24272
+ 11831 11290
+ 64 24277
+ 11292 24278
+ 9175 11336
+ 8356 24280
+ 11309 24281
= 24282 1
+ 11292 24277
+ 64 24284
+ 11309 24280
+ 8356 24286
= 24287 12055
= 24286 1
+ 11292 11290
+ 11831 24290
+ 11309 11336
+ 9175 24292
= 24293 18346
+ 11309 1
+ 1 11309
= 24295 24296
spec 15 11292 3086
spec 24297 11290 24298
refl 24291
law 24300
subst 24294 24290 24168 24299 24301
+ 11309 18346
+ 9175 24295
= 24303 24304
+ 11330 8
+ 11330 1
+ 5 24307
= 24306 24308
all 24309
spec 34 11292 3086
spec 24310 11831 24311
spec 24305 11290 24312
subst 24289 24291 24169 24302 24313
refl 24285
law 24315
subst 24288 24284 24169 24314 24316
+ 11309 12055
+ 8356 24295
= 24318 24319
spec 24310 64 24311
spec 24320 24277 24321
subst 24283 24285 24170 24317 24322
* 546 1
+ 11290 24324
+ 11292 24325
+ 11309 24158
= 24327 24295
= 24158 1
+ 64 11831
+ 11290 24330
+ 8356 9175
+ 11336 24332
= 24333 1
+ 11290 11831
+ 64 24335
+ 11336 9175
+ 8356 24337
= 24338 12055
spec 21194 11831 21195
refl 24336
law 24341
subst 24339 24335 24277 24340 24342
spec 23620 11831 23621
subst 24334 24336 24278 24343 24344
= 24158 20359
= 24157 1
* 24175 1
* 24177 5
= 24349 1
+ 59 11839
+ 69 9183
= 24352 1
+ 64 11839
+ 8356 9183
= 24355 12055
refl 24354
law 24357
subst 24356 11839 11831 11844 24358
= 24352 12503
refl 24351
law 24361
subst 24360 59 64 12069 24362
subst 24353 24354 24330 24359 24363
spec 24257 1 24258
subst 24350 24351 24330 24364 24365
= 24157 64
refl 24324
law 24368
subst 24367 546 24175 24270 24369
subst 24347 24348 24330 24366 24370
refl 24325
law 24372
subst 24346 24324 24330 24371 24373
subst 24329 24331 24278 24345 24374
refl 24326
law 24376
subst 24328 24325 24278 24375 24377
+ 1 24158
= 24159 24379
+ 11792 24325
refl 24381
law 24382
subst 24380 11792 11292 11797 24383
subst 24167 24326 24279 24378 24384
subst 24167 24279 24170 24323 24385
subst 24167 24170 24171 24276 24386
subst 24161 113 17 24166 24387
subst 24151 546 127 24156 24388
mp 24147 24148 24389
intro 24390
mp 24144 3086 24391
intro 24392
gen 24393
mp 116 3086 24394
intro 24395
dne 24396
mp 24139 3086 24397
intro 24398
gen 24399
mp 131 3086 24400
intro 24401
dne 24402
intro 24403
intro 24404
gen 24405
gen 24406
gen 24407
gen 24408
mp 158 24134 24409
intro 24410
+ 1033 1
= 24412 133
imp 24413 89
all 24414
imp 24415 89
+ 6482 1
= 24417 1033
imp 24418 89
all 24419
imp 24420 89
+ 1033 8
= 24422 133
spec 24419 8 3086
+ 6482 18
= 24425 3513
+ 18272 1
= 24425 24427
= 24425 1
+ 112 435
+ 5 24430
+ 1 24431
+ 546 113
+ 18272 10791
= 1 24434
= 24434 1
+ 24175 3513
+ 24177 23519
= 24438 1
+ 1 24430
+ 5 24440
spec 32 24430 18710
+ 435 3513
+ 5 24443
+ 583 23519
+ 17 24445
= 24446 25
= 24445 1
+ 1 1033
+ 5 6482
= 24450 8
spec 10459 112 10460
refl 24449
law 24453
subst 24451 1033 24430 24452 24454
+ 583 8
+ 5 1104
= 24456 24457
spec 10329 1 10330
spec 24458 112 24459
subst 24448 24449 24440 24455 24460
refl 24444
law 24462
subst 24447 24443 24440 24461 24463
+ 24177 1
+ 17 1104
= 24465 24466
spec 18374 435 18375
spec 24467 3513 24468
subst 24439 24444 24441 24464 24469
subst 24439 24441 24432 24442 24470
+ 24175 113
+ 24177 10791
= 24473 24465
refl 24472
law 24475
subst 24474 113 3513 23597 24476
+ 1 10791
= 24434 24478
refl 24433
law 24480
subst 24479 546 24175 24270 24481
subst 24436 24472 24437 24477 24482
subst 24436 24437 24432 24471 24483
subst 24435 24433 24432 24484 24481
+ 24430 13
+ 127 583
+ 24487 18424
= 24488 1
+ 1 24175
+ 112 24490
+ 5 24177
+ 127 24492
= 24493 1
+ 112 24175
+ 1 24495
+ 127 24177
+ 5 24497
= 24498 8
+ 127 25
= 24500 24086
spec 18849 5 18850
spec 24501 435 24502
refl 24496
law 24504
subst 24499 24495 24431 24503 24505
spec 18858 24175 18859
subst 24494 24496 24432 24506 24507
+ 435 13
+ 112 24509
+ 583 18424
+ 127 24511
= 24512 128
= 24511 1
+ 1 546
+ 5 18272
= 24516 8
refl 24515
law 24518
subst 24517 546 24175 24270 24519
spec 24458 5 24459
subst 24514 24515 24490 24520 24521
refl 24510
law 24523
subst 24513 24509 24490 24522 24524
+ 24487 1
+ 127 1104
= 24526 24527
+ 546 1
= 24529 18846
all 24530
spec 23 112 3086
spec 24531 435 24532
spec 24528 13 24533
subst 24489 24510 24491 24525 24534
subst 24489 24491 24432 24508 24535
+ 24430 8
+ 24487 18
= 24538 24526
refl 24537
law 24540
subst 24539 8 13 18652 24541
+ 1 18
= 24425 24543
refl 24422
law 24545
subst 24544 1033 24430 24452 24546
subst 24429 24537 24486 24542 24547
subst 24429 24486 24432 24536 24548
subst 24429 24432 24433 24485 24549
subst 24428 113 17 24166 24550
subst 24426 546 127 24156 24551
mp 24423 24424 24552
intro 24553
mp 24421 3086 24554
intro 24555
gen 24556
mp 116 3086 24557
intro 24558
dne 24559
mp 24416 3086 24560
intro 24561
gen 24562
mp 131 3086 24563
intro 24564
dne 24565
intro 24566
intro 24567
gen 24568
gen 24569
gen 24570
gen 24571
mp 145 24411 24572
intro 24573
= 10793 17
spec 2656 8 3086
+ 435 18
= 24577 1
= 24577 13
= 1 15993
subst 24580 10791 112 3086 16114
subst 6379 112 10791 24581 6381
+ 1 23519
+ 15993 5
= 1 24584
= 24584 1
+ 16283 5
= 24587 1
+ 5 3494
spec 32 127 18710
+ 17 546
= 24591 25
spec 12948 1 12949
refl 18857
law 24594
subst 24592 128 3494 24593 24595
+ 16283 1
+ 17 2145
= 24597 24598
spec 18374 127 18375
spec 24599 1 24600
subst 24588 18857 24589 24596 24601
subst 24588 24589 24583 24590 24602
= 24584 13
spec 12948 5 12949
refl 10792
law 24606
subst 24604 10791 23519 24605 24607
subst 24586 24108 24583 24603 24608
subst 24585 10792 24583 24609 24607
+ 127 13
+ 435 18424
= 24612 1
+ 5 15993
= 24614 8
refl 24478
law 24616
subst 24615 10791 23519 24605 24617
all 24458
spec 34 127 3086
spec 24619 1 24620
spec 18848 5 24621
subst 24613 24478 24583 24618 24622
= 24577 2145
refl 10793
law 24625
subst 24624 8 13 18652 24626
subst 24578 24611 24583 24623 24627
subst 24578 24583 10792 24610 24628
subst 24579 10791 112 24582 24629
subst 24578 113 17 24166 24630
mp 24575 24576 24631
intro 24632
mp 2658 3086 24633
intro 24634
gen 24635
mp 116 3086 24636
intro 24637
dne 24638
mp 4783 3086 24639
intro 24640
gen 24641
mp 116 3086 24642
intro 24643
dne 24644
intro 24645
intro 24646
gen 24647
gen 24648
gen 24649
mp 126 24574 24650
intro 24651
spec 106 0 3086
= 7977 1
subst 24654 5 1 3086 8210
mp 5100 24653 24655
intro 24656
intro 24657
gen 24658
gen 24659
mp 111 24652 24660
intro 24661
= 20943 193
spec 100 51 3086
= 1 6
subst 24665 193 302 20959 23904
subst 20947 302 193 24666 20945
mp 24663 24664 24667
intro 24668
gen 24669
mp 103 24662 24670
intro 24671
spec 95 1 3086
spec 3 1 3086
mp 3 24673 24674
intro 24675
gen 24676
mp 98 24672 24677
intro 24678
= 5091 1
spec 90 0 3086
mp 24680 24681 5106
intro 24682
gen 24683
mp 93 24679 24684
intro 24685
* 69 193
* 17 221
= 24687 24688
imp 84 24689
all 24690
* 1 0
* 5 24692
= 1000 24693
ind 84
* 69 0
= 24696 1
* 5 0
* 17 0
= 24699 70
= 1 24698
mul0 1
law 24702
refl 24692
law 24704
subst 24701 24692 0 24703 24705
refl 24698
law 24707
subst 24700 0 24692 24706 24708
= 1 24699
mul0 5
law 24711
subst 24710 24698 0 24712 24708
subst 5991 24698 24693 24709 24713
mul0 59
law 24715
subst 24697 0 24693 24714 24716
mp 24694 24695 24717
* 419 6
= 24719 1
+ 82 69
* 419 5
+ 24722 419
= 24723 1
+ 83 69
+ 21614 419
= 24726 1
+ 59 5
* 17 24728
+ 69 17
* 112 24730
= 24731 324
= 1 23493
mulS 5 1
law 24734
refl 221
law 24736
subst 24733 221 24728 24735 24737
refl 24729
law 24739
subst 24732 24728 221 24738 24740
= 1 24731
+ 69 1
* 112 24743
+ 21614 324
= 24744 24745
spec 19248 59 19249
spec 24746 5 24747
subst 24742 24729 24725 24748 24740
subst 24727 24729 24688 24741 24749
= 24723 20705
refl 24721
law 24752
subst 24751 82 83 3086 24753
subst 24724 24725 24688 24750 24754
mulS 69 1
law 24756
subst 24720 24721 24688 24755 24757
intro 24758
gen 24759
mp 24691 24718 24760
gen 24761
gen 24762
mp 87 24686 24763
intro 24764
* 2269 5
= 24766 1
* 1 18
* 5 2269
= 24769 1
+ 12066 64
+ 11290 8356
= 24772 1
+ 70 64
+ 148 8356
+ 148 1
= 24775 24776
spec 66 1 3086
spec 65 5 24778
refl 24774
law 24780
subst 24777 64 59 24779 24781
= 24772 23573
spec 65 17 24778
refl 24771
law 24785
subst 24783 12066 70 24784 24786
subst 24773 24774 77 24782 24787
* 5 113
+ 11290 59
= 24789 24790
spec 73 17 18514
spec 24791 5 24792
subst 24770 24771 77 24788 24793
* 2269 1
* 1 2269
= 24795 24796
spec 66 18 3086
spec 24797 1 24798
subst 24767 24768 77 24794 24799
gen 24800
gen 24801
gen 24802
mp 81 24765 24803
intro 24804
* 17 23698
+ 69 220
= 24806 24807
imp 72 24808
all 24809
* 5 5091
+ 59 24698
= 24811 24812
ind 72
* 17 5099
= 24815 1
= 69 1
+ 59 0
+ 69 0
= 24819 24743
refl 24818
law 24821
subst 24820 0 24698 24713 24822
= 1 24819
add0 59
law 24825
subst 24824 24818 59 24826 24822
subst 24817 24818 24812 24823 24827
= 24815 70
refl 24811
law 24830
subst 24829 5091 1 5106 24831
subst 24816 59 24812 24828 24832
mp 24813 24814 24833
* 112 23713
= 24835 1
* 17 9
* 112 23711
= 24838 1
+ 68 17
* 112 18
+ 24841 112
= 24842 1
+ 71 17
+ 419 148
+ 24845 112
= 24846 1
+ 70 17
+ 69 24848
+ 148 112
+ 419 24850
+ 419 1
= 24851 24852
mulS 17 1
law 24854
subst 23413 220 24848 24855 23415
refl 24849
law 24857
subst 24853 24848 220 24856 24858
+ 24845 1
+ 419 24776
= 24860 24861
+ 4301 5
+ 24863 1
+ 4301 8
= 24864 24865
all 24866
spec 23 69 3086
spec 24867 70 24868
spec 24862 17 24869
subst 24847 24849 24807 24859 24870
= 24842 3513
refl 24840
law 24873
subst 24872 68 71 3086 24874
subst 24843 24844 24807 24871 24875
mulS 17 8
law 24877
subst 24839 24840 24807 24876 24878
= 24835 324
refl 24806
law 24881
subst 24880 23698 9 23716 24882
subst 24836 24837 24807 24879 24883
intro 24884
gen 24885
mp 24810 24834 24886
gen 24887
gen 24888
mp 75 24805 24889
intro 24890
= 221 22473
imp 65 24892
all 24893
= 24692 48
ind 65
= 24698 1
* 0 5
= 1 24898
spec 49 1 3086
refl 48
law 24901
subst 24899 48 0 24900 24902
subst 24897 0 48 24903 24703
mp 24895 24896 24904
= 23493 1
= 24730 1
+ 64 5
= 1 15471
spec 62 1 3086
spec 61 5 24910
refl 22473
law 24912
subst 24909 22473 24908 24911 24913
= 24730 42
refl 24728
law 24916
subst 24915 59 64 3086 24917
subst 24907 24908 22473 24914 24918
subst 24906 24728 22473 24919 24735
intro 24920
gen 24921
mp 24894 24905 24922
gen 24923
mp 67 24891 24924
intro 24925
* 6 193
+ 221 193
= 24927 24928
imp 61 24929
all 24930
+ 24692 0
= 22596 24932
ind 61
= 22600 1
+ 24698 0
= 1 24936
add0 24692
law 24938
refl 24932
law 24940
subst 24937 24932 24692 24939 24941
subst 5991 24692 24932 24942 24706
subst 24935 0 24932 24943 22604
mp 24933 24934 24944
* 168 6
= 24946 1
+ 267 168
= 24948 1
+ 60 6
+ 69 5
+ 24951 168
= 24952 1
+ 60 5
s 24954
+ 24951 17
s 24956
= 24957 1
+ 24728 1
s 24959
+ 24730 5
s 24961
= 24962 1
+ 24728 193
+ 24730 6
= 24965 23928
refl 24964
law 24967
subst 24966 24728 221 24738 24968
= 1 24965
addS 24728 1
law 24971
subst 24970 24964 24960 24972 24968
subst 24963 24964 24928 24969 24973
= 24957 193
+ 24951 1
+ 24743 5
= 24976 24977
+ 516 1
+ 24852 5
= 24979 24980
all 24981
spec 29 59 3086
spec 24982 1 24983
spec 24978 5 24984
refl 24955
law 24986
subst 24975 24954 24959 24985 24987
subst 24958 24960 24928 24974 24988
addS 60 5
law 24990
subst 24953 24955 24928 24989 24991
= 24948 23932
subst 24993 58 60 3086 22720
subst 24949 24950 24928 24992 24994
mulS 6 1
law 24996
subst 24947 22718 24928 24995 24997
intro 24998
gen 24999
mp 24931 24945 25000
gen 25001
mp 63 24926 25002
intro 25003
* 51 193
= 25005 193
imp 56 25006
all 25007
* 51 0
= 25009 0
ind 56
mul0 51
law 25012
mp 25010 25011 25013
* 51 6
= 25015 1
+ 55 51
+ 233 51
= 25018 1
+ 55 0
s 25020
+ 233 0
s 25022
= 25023 1
s 55
= 234 193
refl 25025
law 25027
subst 25026 55 1 3086 25028
= 25023 193
add0 55
law 25031
refl 25021
law 25033
subst 25030 25020 55 25032 25034
subst 25024 25025 193 25029 25035
addS 55 0
law 25037
subst 25019 25021 193 25036 25038
mulS 51 1
law 25040
subst 25016 25017 193 25039 25041
intro 25042
gen 25043
mp 25008 25014 25044
mp 57 25004 25045
intro 25046
= 8215 1
+ 24692 1
+ 24698 5
= 25050 1
= 25050 13
refl 25049
law 25053
subst 25052 24692 0 24703 25054
subst 25051 2 1 24674 25055
mulS 1 0
law 25057
subst 25048 25049 1 25056 25058
gen 25059
mp 54 25047 25060
intro 25061
* 0 193
= 25063 0
imp 49 25064
all 25065
* 0 0
= 25067 0
ind 49
mul0 0
law 25070
mp 25068 25069 25071
* 0 6
= 25073 1
+ 48 0
+ 24898 0
= 25076 1
add0 48
law 25078
subst 25077 48 0 3086 25079
mulS 0 1
law 25081
subst 25074 25075 0 25080 25082
intro 25083
gen 25084
mp 25066 25072 25085
mp 50 25062 25086
intro 25087
= 113 25
imp 25089 5164
= 128 8
imp 25091 23426
all 25092
spec 40 17 3086
spec 25093 5 25094
spec 25090 1 25095
= 23982 1
spec 14 5 20944
subst 25097 13 8 25098 3086
subst 3568 42 8 25099 24018
mp 36 25096 25100
intro 25101
gen 25102
gen 25103
gen 25104
mp 47 25088 25105
intro 25106
+ 17 193
= 25108 23698
imp 25109 37
imp 38 25110
all 25111
= 5099 5091
imp 25113 104
ind 38
subst 24654 5091 1 5106 3086
subst 2888 5099 1 25116 23944
intro 25117
mp 25114 25115 25118
= 23977 9
inj 25 8
law 25121
+ 112 6
= 25123 1
subst 25124 23698 9 23716 3086
= 1 25123
addS 17 1
law 25127
refl 25108
law 25129
subst 25126 25108 23977 25128 25130
subst 23980 25108 9 25125 25131
mp 25120 25122 25132
mp 36 3086 25133
intro 25134
intro 25135
gen 25136
mp 25112 25119 25137
gen 25138
gen 25139
mp 41 25107 25140
intro 25141
+ 112 18
= 25143 1
+ 2269 5
= 25145 1
+ 18424 1
+ 3484 1
= 25148 19109
spec 18374 17 18375
spec 25149 1 25150
= 25145 13
spec 16286 5 16287
refl 19
law 25154
subst 25152 18 18424 25153 25155
subst 25146 25147 31 25151 25156
= 1 25145
= 4971 19108
spec 10795 5 10796
spec 25159 1 25160
subst 25158 19 20 25161 25155
subst 25144 19 31 25157 25162
gen 25163
gen 25164
gen 25165
mp 35 25142 25166
intro 25167
+ 17 13
+ 135 17
= 1 25170
spec 10795 1 10796
spec 18373 5 25172
refl 26
law 25174
subst 25171 26 25169 25173 25175
= 25143 113
refl 20
law 25178
subst 25177 8 13 18652 25179
subst 25144 25169 26 25176 25180
subst 25146 20 26 25181 25161
gen 25182
gen 25183
gen 25184
mp 30 25168 25185
intro 25186
+ 18 193
+ 17 23698
= 25188 25189
imp 21 25190
all 25191
+ 8 0
+ 5 5091
= 25193 25194
ind 21
+ 18 0
= 25197 1
= 1 5099
refl 5091
law 25200
subst 25199 5091 1 5106 25201
subst 4903 1 5091 25202 7804
add0 8
law 25204
subst 25198 8 25194 25203 25205
mp 25195 25196 25206
+ 2269 6
= 25208 1
s 19
s 25145
= 25211 1
s 20
s 25143
= 25214 1
+ 17 9
+ 112 23711
= 25217 113
refl 25216
law 25219
subst 25218 9 23698 23719 25220
= 1 25217
addS 17 8
law 25223
subst 25222 25216 25213 25224 25220
subst 25215 25216 25189 25221 25225
= 25211 193
refl 25210
law 25228
subst 25227 19 20 3086 25229
subst 25212 25213 25189 25226 25230
addS 18 1
law 25232
subst 25209 25210 25189 25231 25233
intro 25234
gen 25235
mp 25192 25207 25236
gen 25237
gen 25238
mp 24 25187 25239
intro 25240
= 23698 20891
imp 14 25242
all 25243
= 5091 2
ind 14
= 1 14428
refl 2
law 25248
subst 25247 2 1 24674 25249
subst 5100 1 2 25250 5106
mp 25245 25246 25251
s 13
= 1 20894
spec 11 1 3086
spec 10 5 25255
subst 25254 20891 25253 25256 20961
= 23711 193
refl 9
law 25259
subst 25258 8 13 3086 25260
subst 23712 25253 20891 25257 25261
subst 23940 9 20891 25262 23716
intro 25263
gen 25264
mp 25244 25252 25265
gen 25266
mp 16 25241 25267
intro 25268
+ 6 193
s 23698
= 25270 25271
imp 10 25272
all 25273
+ 193 0
= 25275 20948
ind 10
+ 6 0
= 25278 1
subst 23882 1 5091 25202 23904
add0 193
law 25281
subst 25279 193 20948 25280 25282
mp 25276 25277 25283
+ 168 6
= 25285 1
s 7
s 20897
= 25288 1
s 9
s 23711
= 25291 193
refl 25290
law 25293
subst 25292 9 23698 23719 25294
= 25288 193
refl 25287
law 25297
subst 25296 7 9 3086 25298
subst 25289 25290 25271 25295 25299
addS 6 1
law 25301
subst 25286 25287 25271 25300 25302
intro 25303
gen 25304
mp 25274 25284 25305
gen 25306
mp 12 25269 25307
intro 25308
+ 0 193
= 25310 193
imp 3 25311
all 25312
+ 0 0
= 25314 0
ind 3
mp 25315 25316 7878
+ 0 6
= 25318 1
s 2
s 14428
= 25321 193
refl 25320
law 25323
subst 25322 2 1 3086 25324
addS 0 1
law 25326
subst 25319 25320 193 25325 25327
intro 25328
gen 25329
mp 25313 25317 25330
mp 4 25309 25331"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 9
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 8
theorem result12 : part12.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part12.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 9 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 8 result11
    (link Peanis.Theory.pa target part11.rest 8 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n6 : Nat, ((((Nat.succ (n0 + n1)) + n6) = n1) → False)) → False) → (n5 = 0)) → ((((∀ n6 : Nat, (((n1 + n6) = (n0 + n1)) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n1 + n6) = (n0 + n1)) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (n0 + n1)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (n0 + n1)) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ (n0 + n1)) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n5) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n2 = (n4 * n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = ((n0 + (Nat.succ 0)) + n1)) → False)) → False) → (((Nat.succ 0) + n6) = ((n0 + (Nat.succ 0)) + n1))) → ((((∀ n7 : Nat, (((((n0 + (Nat.succ 0)) + n1) + n7) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → False)) → False) → ((((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n1) → False)) → False) → (n5 = 0)) → ((((∀ n7 : Nat, (((n1 + n7) = n6) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n1 + n7) = n6) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n6) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n5) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((n3 = (n4 * n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n3))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)))))))) ∧ ((((∃ n6 : Nat, (((Nat.succ (n0 + n1)) + n6) = n1)) → (n5 = 0)) ∧ ((∃ n6 : Nat, ((n1 + n6) = (n0 + n1))) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n1 + n6) = (n0 + n1)) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (n0 + n1))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (n0 + n1)) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ (n0 + n1)) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n1)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n5) = n7))))))))))) ∧ (n2 = (n4 * n5)))))) → ((∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)))))))) ∧ ((∃ n6 : Nat, ((((∃ n7 : Nat, (((Nat.succ 0) + n7) = ((n0 + (Nat.succ 0)) + n1))) → (((Nat.succ 0) + n6) = ((n0 + (Nat.succ 0)) + n1))) ∧ ((∃ n7 : Nat, ((((n0 + (Nat.succ 0)) + n1) + n7) = (Nat.succ 0))) → (n6 = 0))) ∧ (((∃ n7 : Nat, (((Nat.succ n6) + n7) = n1)) → (n5 = 0)) ∧ ((∃ n7 : Nat, ((n1 + n7) = n6)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n1 + n7) = n6) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n6)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n5) = n8))))))))))))) ∧ (n3 = (n4 * n5)))))) → (n2 = n3))))))) :=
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
