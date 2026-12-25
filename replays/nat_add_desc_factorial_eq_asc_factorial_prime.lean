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
v n2
+ 1 12
v n3
+ 5 14
= 13 15
imp 11 16
+ 6 2
= 18 1
imp 19 8
all 20
imp 21 8
= 12 0
imp 22 23
imp 24 8
imp 17 25
imp 26 8
s 1
+ 28 2
v n1
* 1 30
s 31
= 29 32
imp 33 8
all 34
imp 35 8
* 2 32
+ 37 1
= 12 38
imp 39 8
all 40
imp 41 8
imp 42 8
imp 36 43
imp 44 8
s 12
+ 46 2
v n10
= 47 48
imp 49 8
all 50
imp 51 8
s 30
+ 53 2
* 46 14
s 55
= 54 56
imp 57 8
all 58
imp 59 8
* 2 56
+ 61 30
= 5 62
imp 63 8
all 64
imp 65 8
imp 66 8
imp 60 67
imp 68 8
* 46 30
s 70
+ 71 2
s 46
* 73 14
s 74
= 72 75
imp 76 8
all 77
imp 78 8
* 2 75
+ 80 70
= 5 81
imp 82 8
all 83
imp 84 8
imp 85 8
imp 79 86
imp 87 8
imp 69 88
imp 52 89
all 90
all 91
s 5
+ 93 2
v n8
s 95
* 96 30
s 97
= 94 98
imp 99 8
all 100
imp 101 8
* 2 98
+ 103 5
= 12 104
imp 105 8
all 106
imp 107 8
imp 108 8
imp 102 109
imp 110 8
imp 111 8
imp 92 112
imp 113 8
imp 114 8
imp 45 115
imp 116 8
imp 117 8
all 118
imp 119 8
imp 120 8
all 121
imp 122 8
s 4
+ 124 2
v n6
= 125 126
imp 127 8
all 128
imp 129 8
= 2 0
imp 130 131
+ 126 2
= 133 4
imp 134 8
all 135
imp 136 8
v n9
+ 138 14
= 139 95
v n13
= 47 141
imp 142 8
all 143
imp 144 8
imp 145 89
all 146
all 147
v n11
s 149
* 150 30
s 151
= 125 152
imp 153 8
all 154
imp 155 8
* 2 152
+ 157 4
= 12 158
imp 159 8
all 160
imp 161 8
imp 162 8
imp 156 163
imp 164 8
imp 165 8
imp 148 166
imp 167 8
imp 168 8
imp 45 169
imp 170 8
imp 171 8
all 172
imp 173 8
imp 174 8
all 175
imp 176 8
v n14
= 47 178
imp 179 8
all 180
imp 181 8
imp 182 89
all 183
all 184
v n12
s 186
* 187 30
s 188
= 94 189
imp 190 8
all 191
imp 192 8
* 2 189
+ 194 5
= 12 195
imp 196 8
all 197
imp 198 8
imp 199 8
imp 193 200
imp 201 8
imp 202 8
imp 185 203
imp 204 8
imp 205 8
imp 45 206
imp 207 8
imp 208 8
all 209
imp 210 8
imp 211 8
all 212
imp 213 8
= 47 95
imp 215 8
all 216
imp 217 8
imp 218 89
all 219
all 220
s 14
+ 222 2
s 126
* 224 30
s 225
= 223 226
imp 227 8
all 228
imp 229 8
* 2 226
+ 231 14
= 12 232
imp 233 8
all 234
imp 235 8
imp 236 8
imp 230 237
imp 238 8
imp 239 8
imp 221 240
imp 241 8
imp 242 8
imp 45 243
imp 244 8
imp 245 8
all 246
imp 247 8
imp 248 8
all 249
imp 250 8
* 30 2
* 252 5
= 253 12
imp 254 8
imp 251 255
imp 256 8
imp 257 8
imp 214 258
imp 259 8
imp 260 8
imp 177 261
imp 262 8
imp 263 8
imp 140 264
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
imp 137 278
imp 279 8
imp 132 280
imp 281 8
= 14 252
imp 283 8
imp 282 284
imp 285 8
imp 286 8
imp 123 287
imp 288 8
imp 289 8
all 290
imp 291 8
imp 292 8
all 293
imp 294 8
v n7
+ 95 296
= 3 297
imp 298 8
all 299
imp 300 8
+ 296 126
= 3 302
imp 301 303
+ 297 2
= 305 1
imp 306 8
all 307
imp 308 8
imp 309 131
imp 310 8
imp 304 311
imp 312 8
= 54 296
imp 314 8
all 315
imp 316 8
= 30 0
imp 317 318
+ 296 2
= 320 30
imp 321 8
all 322
imp 323 8
+ 48 14
= 325 5
= 47 138
imp 327 8
all 328
imp 329 8
imp 330 89
all 331
all 332
s 296
* 334 30
s 335
= 125 336
imp 337 8
all 338
imp 339 8
* 2 336
+ 341 4
= 12 342
imp 343 8
all 344
imp 345 8
imp 346 8
imp 340 347
imp 348 8
imp 349 8
imp 333 350
imp 351 8
imp 352 8
imp 45 353
imp 354 8
imp 355 8
all 356
imp 357 8
imp 358 8
all 359
imp 360 8
v n15
= 47 362
imp 363 8
all 364
imp 365 8
imp 366 89
all 367
all 368
s 141
* 370 30
s 371
= 94 372
imp 373 8
all 374
imp 375 8
* 2 372
+ 377 5
= 12 378
imp 379 8
all 380
imp 381 8
imp 382 8
imp 376 383
imp 384 8
imp 385 8
imp 369 386
imp 387 8
imp 388 8
imp 45 389
imp 390 8
imp 391 8
all 392
imp 393 8
imp 394 8
all 395
imp 396 8
* 252 4
= 398 12
imp 399 8
imp 251 400
imp 401 8
imp 402 8
imp 397 403
imp 404 8
imp 405 8
imp 361 406
imp 407 8
imp 408 8
imp 326 409
imp 410 8
imp 411 8
all 412
imp 413 8
imp 414 8
all 415
imp 416 8
imp 417 8
all 418
imp 419 8
imp 420 8
all 421
imp 422 8
imp 324 423
imp 424 8
imp 319 425
imp 426 8
imp 427 8
imp 313 428
imp 429 8
imp 430 8
all 431
imp 432 8
= 12 252
imp 434 8
imp 433 435
imp 436 8
imp 437 8
imp 123 438
imp 439 8
imp 440 8
all 441
imp 442 8
imp 443 8
all 444
imp 445 8
= 30 2
imp 446 447
imp 295 448
imp 27 449
all 450
all 451
all 452
all 453
all 454"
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
= 902 583
imp 2698 89
all 2699
imp 2700 89
imp 2701 191
= 1104 435
imp 2703 89
all 2704
imp 2705 89
= 1109 761
imp 1503 2046
imp 2708 89
imp 2709 89
imp 2707 2710
imp 2711 89
imp 2712 89
all 2713
imp 2714 89
imp 2715 89
all 2716
imp 2717 89
imp 2718 89
all 2719
imp 2720 89
imp 2721 89
all 2722
imp 2723 89
imp 2706 2724
imp 2725 89
imp 2702 2726
imp 2727 89
imp 2728 2237
imp 2729 89
imp 2730 89
imp 1094 2731
imp 2732 89
imp 2733 89
all 2734
imp 2735 89
imp 2736 89
all 2737
imp 2738 89
imp 2728 2225
imp 2740 89
imp 2741 89
imp 1094 2742
imp 2743 89
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
all 2748
imp 2749 89
= 2139 590
imp 2751 89
all 2752
imp 2753 89
imp 2754 191
= 2451 583
imp 2756 89
all 2757
imp 2758 89
= 2456 794
imp 2481 1618
imp 2761 89
imp 2762 89
imp 2175 2763
imp 2764 89
imp 2765 89
imp 2760 2766
imp 2767 89
imp 2768 89
all 2769
imp 2770 89
imp 2771 89
all 2772
imp 2773 89
imp 2774 89
all 2775
imp 2776 89
imp 2777 89
all 2778
imp 2779 89
imp 2759 2780
imp 2781 89
imp 2755 2782
imp 2783 89
imp 2784 2069
imp 2785 89
imp 2786 89
imp 1820 2787
imp 2788 89
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
all 2793
imp 2794 89
imp 2784 2237
imp 2796 89
imp 2797 89
imp 1820 2798
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
= 17 1
imp 2806 2807
imp 2795 2808
= 1097 761
imp 2810 89
all 2811
imp 2812 89
imp 2813 191
+ 761 1
= 2815 590
imp 2816 89
all 2817
imp 2818 89
+ 1035 112
= 2820 894
v n16
= 169 2822
imp 2823 89
all 2824
imp 2825 89
imp 2826 286
all 2827
all 2828
s 1148
* 2830 5
s 2831
= 633 2832
imp 2833 89
all 2834
imp 2835 89
* 1 2832
+ 2837 127
= 17 2838
imp 2839 89
all 2840
imp 2841 89
imp 2842 89
imp 2836 2843
imp 2844 89
imp 2845 89
imp 2829 2846
imp 2847 89
imp 2848 89
imp 247 2849
imp 2850 89
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
all 2855
imp 2856 89
imp 2857 1618
imp 2858 89
imp 2859 89
imp 1147 2860
imp 2861 89
imp 2862 89
imp 2821 2863
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
imp 2868 89
all 2869
imp 2870 89
imp 2871 89
all 2872
imp 2873 89
imp 2874 89
all 2875
imp 2876 89
imp 2819 2877
imp 2878 89
imp 2814 2879
imp 2880 89
imp 2881 2225
imp 2882 89
imp 2883 89
imp 1538 2884
imp 2885 89
imp 2886 89
all 2887
imp 2888 89
imp 2889 89
all 2890
imp 2891 89
imp 2881 2237
imp 2893 89
imp 2894 89
imp 1538 2895
imp 2896 89
imp 2897 89
all 2898
imp 2899 89
imp 2900 89
all 2901
imp 2902 89
imp 2903 104
imp 2892 2904
all 2905
+ 903 1
= 2907 435
imp 2908 89
all 2909
imp 2910 89
imp 2911 191
= 2145 761
imp 2913 89
all 2914
imp 2915 89
= 2150 1035
= 902 2832
imp 2918 89
all 2919
imp 2920 89
+ 2837 435
= 17 2922
imp 2923 89
all 2924
imp 2925 89
imp 2926 89
imp 2921 2927
imp 2928 89
imp 2929 89
imp 2829 2930
imp 2931 89
imp 2932 89
imp 247 2933
imp 2934 89
imp 2935 89
all 2936
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
imp 2941 2202
imp 2942 89
imp 2943 89
imp 2917 2944
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
imp 2949 89
all 2950
imp 2951 89
imp 2952 89
all 2953
imp 2954 89
imp 2955 89
all 2956
imp 2957 89
imp 2916 2958
imp 2959 89
imp 2912 2960
imp 2961 89
imp 2962 2225
imp 2963 89
imp 2964 89
imp 965 2965
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
imp 2962 2237
imp 2974 89
imp 2975 89
imp 965 2976
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
imp 2984 104
imp 2973 2985
all 2986
all 2987
hyp
spec 2253 17 2989
spec 2988 112 2990
spec 2906 5 2991
spec 2809 1 2992
mp 2750 2993 2989
+ 51 17
= 2995 892
imp 2335 2996
imp 2341 2350
imp 2998 89
imp 2997 2999
imp 3000 89
imp 2511 2237
imp 3002 89
imp 3003 89
imp 1094 3004
imp 3005 89
imp 3006 89
all 3007
imp 3008 89
imp 3009 89
all 3010
imp 3011 89
+ 794 761
= 302 3013
imp 3014 89
all 3015
imp 3016 89
imp 3017 2430
+ 3013 1
= 3019 51
imp 3020 89
all 3021
imp 3022 89
imp 3023 191
imp 3024 89
imp 3018 3025
imp 3026 89
= 7 761
imp 3028 89
all 3029
imp 3030 89
imp 3031 1461
= 2815 5
imp 3033 89
all 3034
imp 3035 89
= 2820 127
imp 2857 1544
imp 3038 89
imp 3039 89
imp 1258 3040
imp 3041 89
imp 3042 89
imp 3037 3043
imp 3044 89
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
imp 3036 3057
imp 3058 89
imp 3032 3059
imp 3060 89
imp 3061 89
imp 3027 3062
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
imp 3067 2225
imp 3068 89
imp 3069 89
imp 1820 3070
imp 3071 89
imp 3072 89
all 3073
imp 3074 89
imp 3075 89
all 3076
imp 3077 89
= 736 590
imp 3079 89
all 3080
imp 3081 89
imp 3082 191
= 2451 112
imp 3084 89
all 3085
imp 3086 89
= 2456 583
imp 1070 2763
imp 3089 89
imp 3090 89
imp 3088 3091
imp 3092 89
imp 3093 89
all 3094
imp 3095 89
imp 3096 89
all 3097
imp 3098 89
imp 3099 89
all 3100
imp 3101 89
imp 3102 89
all 3103
imp 3104 89
imp 3087 3105
imp 3106 89
imp 3083 3107
imp 3108 89
imp 3109 2225
imp 3110 89
imp 3111 89
imp 1820 3112
imp 3113 89
imp 3114 89
all 3115
imp 3116 89
imp 3117 89
all 3118
imp 3119 89
imp 2537 3120
imp 3078 3121
+ 894 794
= 302 3123
imp 3124 89
all 3125
imp 3126 89
imp 3127 3014
+ 3123 1
= 3129 51
imp 3130 89
all 3131
imp 3132 89
imp 3133 191
imp 3134 89
imp 3128 3135
imp 3136 89
= 7 794
imp 3138 89
all 3139
imp 3140 89
imp 3141 1461
+ 794 1
= 3143 5
imp 3144 89
all 3145
imp 3146 89
+ 1156 112
= 3148 127
v n17
= 169 3150
imp 3151 89
all 3152
imp 3153 89
imp 3154 286
all 3155
all 3156
s 1111
* 3158 5
s 3159
= 633 3160
imp 3161 89
all 3162
imp 3163 89
* 1 3160
+ 3165 127
= 17 3166
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
imp 3164 3171
imp 3172 89
imp 3173 89
imp 3157 3174
imp 3175 89
imp 3176 89
imp 247 3177
imp 3178 89
imp 3179 89
all 3180
imp 3181 89
imp 3182 89
all 3183
imp 3184 89
imp 3185 1544
imp 3186 89
imp 3187 89
imp 1258 3188
imp 3189 89
imp 3190 89
imp 3149 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
imp 3147 3205
imp 3206 89
imp 3142 3207
imp 3208 89
imp 3209 89
imp 3137 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
imp 3215 2225
imp 3216 89
imp 3217 89
imp 1538 3218
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
= 736 761
imp 3227 89
all 3228
imp 3229 89
imp 3230 191
= 2815 112
imp 3232 89
all 3233
imp 3234 89
= 2820 583
imp 1070 2860
imp 3237 89
imp 3238 89
imp 3236 3239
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
imp 3235 3253
imp 3254 89
imp 3231 3255
imp 3256 89
imp 3257 2225
imp 3258 89
imp 3259 89
imp 1538 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
imp 3265 89
all 3266
imp 3267 89
imp 2598 3268
imp 3226 3269
all 3270
+ 1035 583
= 302 3272
imp 3273 89
all 3274
imp 3275 89
+ 894 435
= 302 3277
imp 3276 3278
+ 3272 1
= 3280 51
imp 3281 89
all 3282
imp 3283 89
imp 3284 191
imp 3285 89
imp 3279 3286
imp 3287 89
imp 3288 2633
imp 3289 89
imp 3290 89
all 3291
imp 3292 89
imp 3293 2225
imp 3294 89
imp 3295 89
imp 965 3296
imp 3297 89
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
all 3302
imp 3303 89
= 302 2150
imp 3305 89
all 3306
imp 3307 89
+ 590 17
= 302 3309
imp 3308 3310
+ 2150 1
= 3312 51
imp 3313 89
all 3314
imp 3315 89
imp 3316 191
imp 3317 89
imp 3311 3318
imp 3319 89
imp 3320 2691
imp 3304 3321
all 3322
all 3323
spec 2696 127 2989
spec 3324 112 3325
spec 3271 1 3326
spec 3122 17 3327
mp 3012 3328 2989
mp 3001 3329 2989
mp 2739 2994 3330
intro 3331
intro 3332
intro 3333
gen 3334
gen 3335
gen 3336
gen 3337
gen 3338
intro 3339
imp 999 89
all 3341
spec 888 17 2989
= 633 583
imp 3344 89
all 3345
imp 3346 89
imp 3347 191
= 1104 127
imp 3349 89
all 3350
imp 3351 89
= 1109 590
imp 1796 2046
imp 3354 89
imp 3355 89
imp 3353 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
imp 3364 89
all 3365
imp 3366 89
imp 3367 89
all 3368
imp 3369 89
imp 3352 3370
imp 3371 89
imp 3348 3372
imp 3373 89
imp 3374 2069
imp 3375 89
imp 3376 89
imp 1094 3377
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
imp 2638 89
all 3386
imp 3320 2304
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
all 3393
imp 3394 89
spec 2313 127 2989
spec 3395 112 3396
= 902 590
imp 3398 89
all 3399
imp 3400 89
imp 3401 191
= 2451 435
imp 3403 89
all 3404
imp 3405 89
= 2456 761
imp 1503 2763
imp 3408 89
imp 3409 89
imp 3407 3410
imp 3411 89
imp 3412 89
all 3413
imp 3414 89
imp 3415 89
all 3416
imp 3417 89
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
imp 3406 3424
imp 3425 89
imp 3402 3426
imp 3427 89
= 435 59
imp 3429 89
imp 3428 3430
imp 3431 89
imp 3432 89
imp 1820 3433
imp 3434 89
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
all 3439
imp 3440 89
= 127 70
imp 3442 89
imp 3374 3443
imp 3444 89
imp 3445 89
imp 930 3446
imp 3447 89
imp 3448 89
all 3449
imp 3450 89
spec 3439 5 2989
spec 3449 1 2989
mp 965 2989 2989
= 2995 1686
imp 2527 3455
imp 2533 2350
imp 3457 89
imp 3456 3458
imp 3459 89
imp 2449 2350
imp 2481 2358
imp 3462 89
imp 3463 89
imp 1258 3464
imp 3465 89
imp 3466 89
imp 2457 3467
imp 3468 89
imp 3469 89
all 3470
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
imp 2455 3481
imp 3482 89
imp 3461 3483
imp 3484 89
imp 3485 89
imp 2445 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
imp 2598 2632
imp 3491 3492
imp 3031 2350
imp 2857 2358
imp 3495 89
imp 3496 89
imp 1258 3497
imp 3498 89
imp 3499 89
imp 3037 3500
imp 3501 89
imp 3502 89
all 3503
imp 3504 89
imp 3505 89
all 3506
imp 3507 89
imp 3508 89
all 3509
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
imp 3036 3514
imp 3515 89
imp 3494 3516
imp 3517 89
imp 3518 89
imp 3027 3519
imp 3520 89
imp 3521 89
all 3522
imp 3523 89
imp 2445 2505
imp 3524 3525
all 3526
+ 894 127
= 302 3528
imp 3529 89
all 3530
imp 3531 89
= 302 1109
imp 3532 3533
+ 3528 1
= 3535 51
imp 3536 89
all 3537
imp 3538 89
imp 3539 191
imp 3540 89
imp 3534 3541
imp 3542 89
imp 3543 2383
imp 3544 89
imp 3545 89
all 3546
imp 3547 89
imp 3533 89
all 3549
imp 3550 89
+ 761 17
= 302 3552
imp 3551 3553
+ 1109 1
= 3555 51
imp 3556 89
all 3557
imp 3558 89
imp 3559 191
imp 3560 89
imp 3554 3561
imp 3562 89
imp 3563 2303
imp 3548 3564
all 3565
all 3566
spec 2393 435 2989
spec 3567 127 3568
spec 3527 1 3569
spec 3493 17 3570
mp 2638 3571 2989
mp 3460 3572 2989
mp 2680 2989 3573
imp 3067 3430
imp 3575 89
imp 3576 89
imp 1820 3577
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
imp 3582 89
all 3583
imp 3584 89
= 583 59
imp 3586 89
imp 3215 3587
imp 3588 89
imp 3589 89
imp 1538 3590
imp 3591 89
imp 3592 89
all 3593
imp 3594 89
imp 3595 89
all 3596
imp 3597 89
imp 2511 3442
imp 930 3599
imp 3598 3600
+ 1035 894
= 302 3602
imp 3603 89
all 3604
imp 3605 89
imp 3606 3124
+ 3602 1
= 3608 51
imp 3609 89
all 3610
imp 3611 89
imp 3612 191
imp 3613 89
imp 3607 3614
imp 3615 89
= 7 894
imp 3617 89
all 3618
imp 3619 89
imp 3620 1461
+ 894 1
= 3622 5
imp 3623 89
all 3624
imp 3625 89
+ 1119 112
= 3627 127
v n18
= 169 3629
imp 3630 89
all 3631
imp 3632 89
imp 3633 286
all 3634
all 3635
s 2822
* 3637 5
s 3638
= 633 3639
imp 3640 89
all 3641
imp 3642 89
* 1 3639
+ 3644 127
= 17 3645
imp 3646 89
all 3647
imp 3648 89
imp 3649 89
imp 3643 3650
imp 3651 89
imp 3652 89
imp 3636 3653
imp 3654 89
imp 3655 89
imp 247 3656
imp 3657 89
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
imp 3664 1544
imp 3665 89
imp 3666 89
imp 1258 3667
imp 3668 89
imp 3669 89
imp 3628 3670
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
imp 3681 89
all 3682
imp 3683 89
imp 3626 3684
imp 3685 89
imp 3621 3686
imp 3687 89
imp 3688 89
imp 3616 3689
imp 3690 89
imp 3691 89
all 3692
imp 3693 89
= 590 59
imp 3695 89
imp 3694 3696
imp 3697 89
imp 3698 89
imp 2199 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
imp 3704 89
all 3705
imp 3706 89
imp 3067 3429
imp 1820 3708
imp 3707 3709
all 3710
+ 1156 1035
= 302 3712
imp 3713 89
all 3714
imp 3715 89
imp 3716 3603
+ 3712 1
= 3718 51
imp 3719 89
all 3720
imp 3721 89
imp 3722 191
imp 3723 89
imp 3717 3724
imp 3725 89
= 7 1035
imp 3727 89
all 3728
imp 3729 89
imp 3730 1461
+ 1035 1
= 3732 5
imp 3733 89
all 3734
imp 3735 89
+ 1148 112
= 3737 127
v n19
= 169 3739
imp 3740 89
all 3741
imp 3742 89
imp 3743 286
all 3744
all 3745
s 3150
* 3747 5
s 3748
= 633 3749
imp 3750 89
all 3751
imp 3752 89
* 1 3749
+ 3754 127
= 17 3755
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
imp 3753 3760
imp 3761 89
imp 3762 89
imp 3746 3763
imp 3764 89
imp 3765 89
imp 247 3766
imp 3767 89
imp 3768 89
all 3769
imp 3770 89
imp 3771 89
all 3772
imp 3773 89
imp 3774 1544
imp 3775 89
imp 3776 89
imp 1258 3777
imp 3778 89
imp 3779 89
imp 3738 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
imp 3785 89
all 3786
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
imp 3736 3794
imp 3795 89
imp 3731 3796
imp 3797 89
imp 3798 89
imp 3726 3799
imp 3800 89
imp 3801 89
all 3802
imp 3803 89
imp 3804 2069
imp 3805 89
imp 3806 89
imp 1184 3807
imp 3808 89
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
all 3813
imp 3814 89
imp 3215 2130
imp 1538 3816
imp 3815 3817
all 3818
all 3819
+ 1119 590
= 302 3821
imp 3822 89
all 3823
imp 3824 89
+ 1156 583
= 302 3826
imp 3825 3827
+ 3821 1
= 3829 51
imp 3830 89
all 3831
imp 3832 89
imp 3833 191
imp 3834 89
imp 3828 3835
imp 3836 89
imp 3837 2506
imp 3838 89
imp 3839 89
all 3840
imp 3841 89
imp 3842 2069
imp 3843 89
imp 3844 89
imp 1094 3845
imp 3846 89
imp 3847 89
all 3848
imp 3849 89
imp 3850 89
all 3851
imp 3852 89
+ 1035 435
= 302 3854
imp 3855 89
all 3856
imp 3857 89
imp 3858 3529
+ 3854 1
= 3860 51
imp 3861 89
all 3862
imp 3863 89
imp 3864 191
imp 3865 89
imp 3859 3866
imp 3867 89
imp 3868 2572
imp 3869 89
imp 3870 89
all 3871
imp 3872 89
imp 3873 2130
imp 2104 3874
imp 3853 3875
all 3876
all 3877
all 3878
spec 2584 435 2989
spec 3879 127 3880
spec 3820 112 3881
spec 3711 5 3882
spec 3601 1 3883
mp 3585 3884 2989
mp 965 3885 2989
mp 2638 3886 2989
mp 2224 3574 3887
intro 3888
mp 2682 3454 3889
intro 3890
mp 2685 3453 3891
intro 3892
mp 3451 3452 3893
intro 3894
mp 3441 2989 3895
intro 3896
gen 3897
mp 3387 3397 3898
intro 3899
dne 3900
mp 3385 2989 3901
intro 3902
gen 3903
mp 3342 3343 3904
intro 3905
dne 3906
intro 3907
intro 3908
gen 3909
gen 3910
gen 3911
gen 3912
mp 2697 3340 3913
intro 3914
= 112 69
= 127 419
= 435 1
* 127 112
= 64 3919
= 1 17
= 2139 905
imp 3922 89
all 3923
imp 3924 89
+ 910 583
= 17 3926
imp 3927 89
all 3928
imp 3929 89
imp 3930 89
imp 3925 3931
imp 3932 89
imp 3933 89
imp 901 3934
imp 3935 89
imp 3936 89
imp 247 3937
imp 3938 89
imp 3939 89
all 3940
imp 3941 89
imp 3942 89
all 3943
imp 3944 89
= 736 1045
imp 3946 89
all 3947
imp 3948 89
+ 1050 112
= 17 3950
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
imp 3949 3955
imp 3956 89
imp 3957 89
imp 1042 3958
imp 3959 89
imp 3960 89
imp 247 3961
imp 3962 89
imp 3963 89
all 3964
imp 3965 89
imp 3966 89
all 3967
imp 3968 89
imp 3969 2807
imp 1070 3970
= 736 1513
imp 3972 89
all 3973
imp 3974 89
+ 1518 112
= 17 3976
imp 3977 89
all 3978
imp 3979 89
imp 3980 89
imp 3975 3981
imp 3982 89
imp 3983 89
imp 1510 3984
imp 3985 89
imp 3986 89
imp 247 3987
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
all 3993
imp 3994 89
imp 3995 104
imp 1538 3996
all 3997
spec 1441 435 2989
spec 3998 5 3999
spec 3971 112 4000
mp 1094 4001 2989
mp 3945 4002 2989
refl 5
law 4004
subst 3921 5 112 4003 4005
* 127 1
= 4007 3919
= 1 5
= 112 0
imp 2449 4010
* 59 590
= 4012 17
imp 4013 89
imp 999 4014
imp 4015 89
imp 4016 89
imp 2481 4017
imp 4018 89
imp 4019 89
imp 1258 4020
imp 4021 89
imp 4022 89
imp 2457 4023
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
all 4029
imp 4030 89
imp 4031 89
all 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 2455 4037
imp 4038 89
imp 4011 4039
imp 4040 89
imp 4041 89
imp 2445 4042
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
imp 3067 104
imp 3524 4048
imp 3141 2350
imp 3185 2358
imp 4051 89
imp 4052 89
imp 1258 4053
imp 4054 89
imp 4055 89
imp 3149 4056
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
imp 4067 89
all 4068
imp 4069 89
imp 3147 4070
imp 4071 89
imp 4050 4072
imp 4073 89
imp 4074 89
imp 3137 4075
imp 4076 89
imp 4077 89
all 4078
imp 4079 89
imp 3215 104
imp 4080 4081
all 4082
+ 1035 127
= 302 4084
imp 4085 89
all 4086
imp 4087 89
= 302 2456
imp 4088 4089
+ 4084 1
= 4091 51
imp 4092 89
all 4093
imp 4094 89
imp 4095 191
imp 4096 89
imp 4090 4097
imp 4098 89
imp 4099 2383
imp 4100 89
imp 4101 89
all 4102
imp 4103 89
imp 4099 2417
imp 4105 89
imp 4106 89
all 4107
imp 4108 89
imp 4109 104
imp 4104 4110
all 4111
all 4112
spec 2427 583 2989
spec 4113 435 4114
spec 4083 1 4115
spec 4049 17 4116
mp 2511 4117 2989
mp 4047 4118 2989
refl 1
law 4120
subst 4009 1 17 4119 4121
refl 419
law 4123
subst 4008 17 1 4122 4124
subst 3920 112 5 4006 4125
subst 3918 59 419 4126 2989
intro 4127
mp 2068 2989 2989
intro 4129
intro 4130
mp 2512 2989 4131
intro 4132
dne 4133
mp 2068 4128 4134
intro 4135
mp 2511 2989 2989
intro 4137
intro 4138
mp 2512 2989 4139
intro 4140
dne 4141
mp 2511 4136 4142
intro 4143
mp 2513 2989 2989
intro 4145
intro 4146
mp 2515 2989 4147
intro 4148
dne 4149
mp 2513 4144 4150
intro 4151
mp 1094 2989 2989
intro 4153
intro 4154
mp 2515 2989 4155
intro 4156
dne 4157
mp 1094 4152 4158
intro 4159
mp 2516 4160 2989
mp 3917 2989 4161
intro 4162
gen 4163
mp 2518 2989 4164
intro 4165
dne 4166
mp 3916 2989 4167
intro 4168
gen 4169
mp 2521 2989 4170
intro 4171
dne 4172
intro 4173
intro 4174
intro 4175
gen 4176
gen 4177
gen 4178
gen 4179
gen 4180
mp 2585 3915 4181
intro 4182
imp 582 4010
= 2145 17
imp 4185 89
all 4186
imp 4187 89
= 2150 435
imp 2199 4017
imp 4190 89
imp 4191 89
imp 930 4192
imp 4193 89
imp 4194 89
imp 4189 4195
imp 4196 89
imp 4197 89
all 4198
imp 4199 89
imp 4200 89
all 4201
imp 4202 89
imp 4203 89
all 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
imp 4188 4209
imp 4210 89
imp 4184 4211
imp 4212 89
imp 582 191
imp 930 2202
imp 4215 89
imp 4216 89
imp 4189 4217
imp 4218 89
imp 4219 89
all 4220
imp 4221 89
imp 4222 89
all 4223
imp 4224 89
imp 4225 89
all 4226
imp 4227 89
imp 4228 89
all 4229
imp 4230 89
imp 4188 4231
imp 4232 89
imp 4214 4233
imp 4234 89
= 112 1
imp 4235 4236
imp 4213 4237
= 736 583
imp 4239 89
all 4240
imp 4241 89
imp 4242 1461
= 1104 112
imp 4244 89
all 4245
imp 4246 89
= 1109 583
imp 1070 2611
imp 4249 89
imp 4250 89
imp 4248 4251
imp 4252 89
imp 4253 89
all 4254
imp 4255 89
imp 4256 89
all 4257
imp 4258 89
imp 4259 89
all 4260
imp 4261 89
imp 4262 89
all 4263
imp 4264 89
imp 4247 4265
imp 4266 89
imp 4243 4267
imp 4268 89
imp 4242 191
imp 1070 2046
imp 4271 89
imp 4272 89
imp 4248 4273
imp 4274 89
imp 4275 89
all 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
all 4285
imp 4286 89
imp 4247 4287
imp 4288 89
imp 4270 4289
imp 4290 89
imp 4291 104
imp 4269 4292
all 4293
spec 1874 1 2989
spec 1873 112 4295
spec 4294 17 4296
spec 4238 5 4297
mp 2382 4298 2989
imp 2541 2350
imp 2199 2358
imp 4301 89
imp 4302 89
imp 1258 4303
imp 4304 89
imp 4305 89
imp 2547 4306
imp 4307 89
imp 4308 89
all 4309
imp 4310 89
imp 4311 89
all 4312
imp 4313 89
imp 4314 89
all 4315
imp 4316 89
imp 4317 89
all 4318
imp 4319 89
imp 2546 4320
imp 4321 89
imp 4300 4322
imp 4323 89
imp 4324 89
imp 2537 4325
imp 4326 89
imp 4327 89
all 4328
imp 4329 89
imp 2602 4010
imp 1184 4017
imp 4332 89
imp 4333 89
imp 1258 4334
imp 4335 89
imp 4336 89
imp 2608 4337
imp 4338 89
imp 4339 89
all 4340
imp 4341 89
imp 4342 89
all 4343
imp 4344 89
imp 4345 89
all 4346
imp 4347 89
imp 4348 89
all 4349
imp 4350 89
imp 2607 4351
imp 4352 89
imp 4331 4353
imp 4354 89
imp 4355 89
imp 2598 4356
imp 4357 89
imp 4358 89
all 4359
imp 4360 89
imp 2537 4324
imp 4361 4362
all 3493
+ 794 127
= 302 4365
imp 4366 89
all 4367
imp 4368 89
imp 4369 3305
+ 4365 1
= 4371 51
imp 4372 89
all 4373
imp 4374 89
imp 4375 191
imp 4376 89
imp 4370 4377
imp 4378 89
imp 4379 2383
imp 4380 89
imp 4381 89
all 4382
imp 4383 89
imp 3320 2303
imp 4384 4385
all 4386
all 4387
spec 2393 127 2989
spec 4388 112 4389
spec 4364 5 4390
spec 4363 1 4391
mp 4330 4392 2989
mp 2345 4393 2989
mp 2416 4299 4394
intro 4395
mp 2382 2989 2989
intro 4397
intro 4398
mp 2384 2989 4399
intro 4400
dne 4401
mp 2382 4396 4402
intro 4403
mp 2345 2989 2989
intro 4405
intro 4406
mp 2384 2989 4407
intro 4408
dne 4409
mp 2345 4404 4410
intro 4411
mp 2385 4412 2989
mp 37 2989 4413
intro 4414
gen 4415
mp 2387 2989 4416
intro 4417
dne 4418
intro 4419
intro 4420
gen 4421
gen 4422
gen 4423
gen 4424
mp 2428 4183 4425
intro 4426
= 169 127
imp 4428 89
all 4429
imp 4430 89
imp 4431 2350
= 128 17
imp 4433 89
all 4434
imp 4435 89
= 1467 435
imp 930 2361
imp 4438 89
imp 4439 89
imp 4437 4440
imp 4441 89
imp 4442 89
all 4443
imp 4444 89
imp 4445 89
all 4446
imp 4447 89
imp 4448 89
all 4449
imp 4450 89
imp 4451 89
all 4452
imp 4453 89
imp 4436 4454
imp 4455 89
imp 4432 4456
imp 4457 89
imp 2541 4010
imp 1258 4192
imp 4460 89
imp 4461 89
imp 2547 4462
imp 4463 89
imp 4464 89
all 4465
imp 4466 89
imp 4467 89
all 4468
imp 4469 89
imp 4470 89
all 4471
imp 4472 89
imp 4473 89
all 4474
imp 4475 89
imp 2546 4476
imp 4477 89
imp 4459 4478
imp 4479 89
+ 51 5
= 4481 892
imp 2335 4482
imp 2341 1461
imp 4484 89
imp 4483 4485
imp 4486 89
= 4481 1686
imp 2527 4488
imp 2533 1461
imp 4490 89
imp 4489 4491
imp 4492 89
imp 2537 104
imp 4493 4494
= 4481 2523
imp 2588 4496
imp 2594 1461
imp 4498 89
imp 4497 4499
imp 4500 89
imp 2598 104
imp 4501 4502
all 4503
= 113 2429
imp 4505 89
all 4506
imp 4507 89
= 18 2434
imp 4508 4509
= 2437 112
imp 4511 89
all 4512
imp 4513 89
imp 4514 1461
imp 4515 89
imp 4510 4516
imp 4517 89
= 25 2434
imp 4508 4519
imp 4514 191
imp 4521 89
imp 4520 4522
imp 4523 89
imp 4524 104
imp 4518 4525
all 4526
all 4527
spec 2330 892 2989
spec 4528 51 4529
spec 4504 1 4530
spec 4495 5 4531
mp 2345 4532 2989
mp 4487 4533 2989
subst 4480 1 5 4534 2989
intro 4535
mp 2382 4536 4402
intro 4537
mp 2345 4538 4410
intro 4539
mp 2385 4540 2989
mp 4458 2989 4541
intro 4542
gen 4543
mp 2387 2989 4544
intro 4545
dne 4546
intro 4547
intro 4548
gen 4549
gen 4550
gen 4551
gen 4552
mp 2394 4427 4553
intro 4554
imp 132 89
= 18 25
+ 1 112
= 4558 13
= 112 5
imp 4559 4560
all 4561
spec 46 5 2989
spec 4562 1 4563
spec 44 17 4564
= 2269 1
= 1 135
mp 2321 2989 2989
intro 4568
intro 4569
mp 2324 2989 4570
intro 4571
dne 4572
imp 2546 89
= 8 435
imp 4575 89
all 4576
imp 4577 89
imp 4574 4578
spec 206 112 2989
spec 4579 17 4580
mp 4556 4581 2989
mp 1770 4573 4582
refl 25
law 4584
subst 4567 25 112 4583 4585
mp 2316 2989 2989
intro 4587
intro 4588
mp 2319 2989 4589
intro 4590
dne 4591
mp 1770 4592 4582
subst 4566 112 25 4586 4593
mp 4557 4565 4594
mp 104 2989 4595
intro 4596
mp 2322 2989 2989
intro 4598
intro 4599
mp 2324 2989 4600
intro 4601
dne 4602
mp 132 4603 2989
subst 4009 1 0 4604 4121
mp 2317 2989 2989
intro 4606
intro 4607
mp 2319 2989 4608
intro 4609
dne 4610
mp 132 4611 2989
subst 2807 0 1 4605 4612
mp 104 2989 4613
intro 4614
mp 4556 4597 4615
intro 4616
dne 4617
intro 4618
intro 4619
gen 4620
gen 4621
gen 4622
gen 4623
mp 2331 4555 4624
intro 4625
imp 2270 89
all 4627
imp 4628 89
= 302 18
imp 4629 4630
+ 2269 1
= 4632 51
imp 4633 89
all 4634
imp 4635 89
imp 4636 191
imp 4637 89
imp 4631 4638
imp 4639 89
imp 4640 89
all 4641
= 25 892
imp 4643 89
all 4644
imp 4645 89
= 8 2269
imp 4646 4647
= 2272 17
imp 4649 89
all 4650
imp 4651 89
imp 4652 191
imp 4653 89
imp 4648 4654
imp 4655 89
imp 4656 89
all 4657
imp 4658 89
spec 2263 8 2989
spec 4659 51 4660
imp 2422 89
all 4662
imp 4663 89
imp 811 191
= 1771 435
imp 930 1848
imp 4667 89
imp 4668 89
imp 4666 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
all 4675
imp 4676 89
imp 4677 89
all 4678
imp 4679 89
imp 4680 89
all 4681
imp 4682 89
imp 117 4683
imp 4684 89
imp 4665 4685
imp 4686 89
imp 4687 89
all 4688
spec 2041 1 2989
spec 2040 5 4690
imp 2577 89
all 4692
imp 4693 89
spec 4692 1 2989
= 4481 2269
imp 2268 4696
imp 2276 1461
imp 4698 89
imp 4697 4699
imp 4700 89
imp 4701 4688
imp 4702 89
spec 2420 5 2989
mp 4701 2989 2989
mp 4687 4705 2989
intro 4706
mp 4703 4704 4707
intro 4708
mp 2422 4695 4709
intro 4710
mp 4694 2989 4711
intro 4712
gen 4713
mp 4689 4691 4714
intro 4715
dne 4716
mp 4664 2989 4717
intro 4718
gen 4719
mp 4642 4661 4720
intro 4721
dne 4722
gen 4723
gen 4724
mp 2314 4626 4725
intro 4726
imp 358 350
spec 206 5 2989
spec 4728 1 4729
mp 200 4730 2989
imp 2325 89
all 4732
imp 4733 89
spec 4732 1 2989
intro 2989
mp 2255 2989 4736
mp 117 2989 2989
intro 4738
dne 4739
intro 4740
mp 2256 4737 4741
intro 4742
mp 2259 4735 4743
intro 4744
mp 4734 2989 4745
intro 4746
gen 4747
mp 203 4731 4748
intro 4749
dne 4750
mp 2262 2989 4751
intro 4752
+ 1 0
= 4754 5
imp 204 4755
imp 108 890
imp 4757 89
imp 4756 4758
imp 4759 89
spec 2260 0 2989
+ 5 0
= 4762 1
spec 214 1 2989
spec 213 5 4764
mp 204 4765 2989
mp 108 4766 2989
add0 1
law 4768
subst 4763 1 5 4767 4769
intro 4770
mp 4756 2989 4771
refl 0
law 4773
intro 4774
mp 4757 4772 4775
intro 4776
mp 4760 4761 4777
intro 4778
mp 2262 2989 4779
intro 4780
mp 200 4753 4781
intro 4782
dne 4783
gen 4784
gen 4785
mp 2264 4727 4786
intro 4787
imp 2223 89
all 4789
= 1097 17
imp 4791 89
all 4792
imp 4793 89
imp 4794 191
= 25 590
imp 4796 89
all 4797
imp 4798 89
= 1033 894
imp 1147 1735
imp 4801 89
imp 4802 89
imp 4800 4803
imp 4804 89
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
all 4809
imp 4810 89
imp 4811 89
all 4812
imp 4813 89
imp 4814 89
all 4815
imp 4816 89
imp 4799 4817
imp 4818 89
imp 4795 4819
imp 4820 89
imp 4821 89
all 4822
imp 4823 89
spec 2041 127 2989
spec 4824 112 4825
= 112 17
= 127 1
= 1 112
= 2907 590
imp 4830 89
all 4831
imp 4832 89
imp 4833 191
= 2451 761
imp 4835 89
all 4836
imp 4837 89
= 2456 1035
imp 2941 2763
imp 4840 89
imp 4841 89
imp 4839 4842
imp 4843 89
imp 4844 89
all 4845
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
imp 4838 4856
imp 4857 89
imp 4834 4858
imp 4859 89
imp 4860 2069
imp 4861 89
imp 4862 89
imp 1820 4863
imp 4864 89
imp 4865 89
all 4866
imp 4867 89
imp 4868 89
all 4869
imp 4870 89
+ 1043 1
= 4872 761
imp 4873 89
all 4874
imp 4875 89
imp 4876 191
= 2815 794
imp 4878 89
all 4879
imp 4880 89
= 2820 1156
= 902 3160
imp 4883 89
all 4884
imp 4885 89
+ 3165 435
= 17 4887
imp 4888 89
all 4889
imp 4890 89
imp 4891 89
imp 4886 4892
imp 4893 89
imp 4894 89
imp 3157 4895
imp 4896 89
imp 4897 89
imp 247 4898
imp 4899 89
imp 4900 89
all 4901
imp 4902 89
imp 4903 89
all 4904
imp 4905 89
imp 4906 2860
imp 4907 89
imp 4908 89
imp 4882 4909
imp 4910 89
imp 4911 89
all 4912
imp 4913 89
imp 4914 89
all 4915
imp 4916 89
imp 4917 89
all 4918
imp 4919 89
imp 4920 89
all 4921
imp 4922 89
imp 4881 4923
imp 4924 89
imp 4877 4925
imp 4926 89
imp 4927 3430
imp 4928 89
imp 4929 89
imp 1538 4930
imp 4931 89
imp 4932 89
all 4933
imp 4934 89
imp 4935 89
all 4936
imp 4937 89
= 112 70
imp 2067 4939
imp 930 4940
imp 4938 4941
+ 1511 1
= 4943 794
imp 4944 89
all 4945
imp 4946 89
imp 4947 191
= 3143 894
imp 4949 89
all 4950
imp 4951 89
= 3148 1119
= 902 3639
imp 4954 89
all 4955
imp 4956 89
+ 3644 435
= 17 4958
imp 4959 89
all 4960
imp 4961 89
imp 4962 89
imp 4957 4963
imp 4964 89
imp 4965 89
imp 3636 4966
imp 4967 89
imp 4968 89
imp 247 4969
imp 4970 89
imp 4971 89
all 4972
imp 4973 89
imp 4974 89
all 4975
imp 4976 89
imp 3185 1618
imp 4978 89
imp 4979 89
imp 4977 4980
imp 4981 89
imp 4982 89
imp 4953 4983
imp 4984 89
imp 4985 89
all 4986
imp 4987 89
imp 4988 89
all 4989
imp 4990 89
imp 4991 89
all 4992
imp 4993 89
imp 4994 89
all 4995
imp 4996 89
imp 4952 4997
imp 4998 89
imp 4948 4999
imp 5000 89
imp 5001 3587
imp 5002 89
imp 5003 89
imp 2199 5004
imp 5005 89
imp 5006 89
all 5007
imp 5008 89
imp 5009 89
all 5010
imp 5011 89
imp 4860 2068
imp 1820 5013
imp 5012 5014
all 5015
+ 1476 1
= 5017 894
imp 5018 89
all 5019
imp 5020 89
imp 5021 191
= 3622 1035
imp 5023 89
all 5024
imp 5025 89
= 3627 1148
= 902 3749
imp 5028 89
all 5029
imp 5030 89
+ 3754 435
= 17 5032
imp 5033 89
all 5034
imp 5035 89
imp 5036 89
imp 5031 5037
imp 5038 89
imp 5039 89
imp 3746 5040
imp 5041 89
imp 5042 89
imp 247 5043
imp 5044 89
imp 5045 89
all 5046
imp 5047 89
imp 5048 89
all 5049
imp 5050 89
imp 3664 1618
imp 5052 89
imp 5053 89
imp 5051 5054
imp 5055 89
imp 5056 89
imp 5027 5057
imp 5058 89
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
all 5063
imp 5064 89
imp 5065 89
all 5066
imp 5067 89
imp 5068 89
all 5069
imp 5070 89
imp 5026 5071
imp 5072 89
imp 5022 5073
imp 5074 89
imp 5075 2069
imp 5076 89
imp 5077 89
imp 1184 5078
imp 5079 89
imp 5080 89
all 5081
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
imp 4927 2130
imp 1538 5087
imp 5086 5088
all 5089
all 5090
+ 1157 1
= 5092 583
imp 5093 89
all 5094
imp 5095 89
imp 5096 191
= 1104 1156
imp 5098 89
all 5099
imp 5100 89
= 1109 1111
v n20
= 169 5103
imp 5104 89
all 5105
imp 5106 89
imp 5107 286
all 5108
all 5109
s 3629
* 5111 5
s 5112
= 902 5113
imp 5114 89
all 5115
imp 5116 89
* 1 5113
+ 5118 435
= 17 5119
imp 5120 89
all 5121
imp 5122 89
imp 5123 89
imp 5117 5124
imp 5125 89
imp 5126 89
imp 5110 5127
imp 5128 89
imp 5129 89
imp 247 5130
imp 5131 89
imp 5132 89
all 5133
imp 5134 89
imp 5135 89
all 5136
imp 5137 89
imp 5138 2046
imp 5139 89
imp 5140 89
imp 5102 5141
imp 5142 89
imp 5143 89
all 5144
imp 5145 89
imp 5146 89
all 5147
imp 5148 89
imp 5149 89
all 5150
imp 5151 89
imp 5152 89
all 5153
imp 5154 89
imp 5101 5155
imp 5156 89
imp 5097 5157
imp 5158 89
imp 5159 2069
imp 5160 89
imp 5161 89
imp 1094 5162
imp 5163 89
imp 5164 89
all 5165
imp 5166 89
imp 5167 89
all 5168
imp 5169 89
= 4943 127
imp 5171 89
all 5172
imp 5173 89
imp 5174 191
= 128 894
imp 5176 89
all 5177
imp 5178 89
= 1467 1119
imp 4977 2108
imp 5181 89
imp 5182 89
imp 5180 5183
imp 5184 89
imp 5185 89
all 5186
imp 5187 89
imp 5188 89
all 5189
imp 5190 89
imp 5191 89
all 5192
imp 5193 89
imp 5194 89
all 5195
imp 5196 89
imp 5179 5197
imp 5198 89
imp 5175 5199
imp 5200 89
imp 5201 2130
imp 2104 5202
imp 5170 5203
all 5204
all 5205
all 5206
spec 2137 435 2989
spec 5207 127 5208
spec 5091 17 5209
spec 5016 5 5210
spec 4942 1 5211
mp 4871 5212 2989
mp 965 5213 2989
mp 2223 5214 2989
refl 17
law 5216
subst 4829 17 59 5215 5217
imp 4860 3430
imp 5219 89
imp 5220 89
imp 1820 5221
imp 5222 89
imp 5223 89
all 5224
imp 5225 89
imp 5226 89
all 5227
imp 5228 89
imp 4927 3587
imp 5230 89
imp 5231 89
imp 1538 5232
imp 5233 89
imp 5234 89
all 5235
imp 5236 89
imp 5237 89
all 5238
imp 5239 89
imp 2067 3442
imp 930 5241
imp 5240 5242
imp 5001 3696
imp 5244 89
imp 5245 89
imp 2199 5246
imp 5247 89
imp 5248 89
all 5249
imp 5250 89
imp 5251 89
all 5252
imp 5253 89
imp 4860 3429
imp 1820 5255
imp 5254 5256
all 5257
spec 5091 112 5209
spec 5258 5 5259
spec 5243 1 5260
mp 5229 5261 2989
mp 965 5262 2989
mp 2223 5263 2989
subst 4828 59 17 5218 5264
mp 4827 2989 5265
intro 5266
gen 5267
mp 4790 4826 5268
intro 5269
dne 5270
mp 37 2989 5271
intro 5272
gen 5273
mp 3342 3343 5274
intro 5275
dne 5276
intro 5277
intro 5278
gen 5279
gen 5280
gen 5281
gen 5282
mp 2254 4788 5283
intro 5284
imp 1101 2350
imp 1184 2358
imp 5287 89
imp 5288 89
imp 1147 5289
imp 5290 89
imp 5291 89
imp 1110 5292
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
imp 5303 89
all 5304
imp 5305 89
imp 1108 5306
imp 5307 89
imp 5286 5308
imp 5309 89
imp 4833 1461
imp 2941 2484
imp 5312 89
imp 5313 89
imp 4839 5314
imp 5315 89
imp 5316 89
all 5317
imp 5318 89
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
all 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
imp 4838 5328
imp 5329 89
imp 5311 5330
imp 5331 89
imp 4860 104
imp 5332 5333
imp 4876 1461
imp 4906 3040
imp 5336 89
imp 5337 89
imp 4882 5338
imp 5339 89
imp 5340 89
all 5341
imp 5342 89
imp 5343 89
all 5344
imp 5345 89
imp 5346 89
all 5347
imp 5348 89
imp 5349 89
all 5350
imp 5351 89
imp 4881 5352
imp 5353 89
imp 5335 5354
imp 5355 89
imp 4927 104
imp 5356 5357
all 5358
= 4943 112
imp 5360 89
all 5361
imp 5362 89
imp 5363 1461
= 113 894
imp 5365 89
all 5366
imp 5367 89
= 1771 1119
imp 4977 1823
imp 5370 89
imp 5371 89
imp 5369 5372
imp 5373 89
imp 5374 89
all 5375
imp 5376 89
imp 5377 89
all 5378
imp 5379 89
imp 5380 89
all 5381
imp 5382 89
imp 5383 89
all 5384
imp 5385 89
imp 5368 5386
imp 5387 89
imp 5364 5388
imp 5389 89
imp 5363 191
imp 4977 1848
imp 5392 89
imp 5393 89
imp 5369 5394
imp 5395 89
imp 5396 89
all 5397
imp 5398 89
imp 5399 89
all 5400
imp 5401 89
imp 5402 89
all 5403
imp 5404 89
imp 5405 89
all 5406
imp 5407 89
imp 5368 5408
imp 5409 89
imp 5391 5410
imp 5411 89
imp 5412 104
imp 5390 5413
all 5414
all 5415
spec 1874 583 2989
spec 5416 435 5417
spec 5359 1 5418
spec 5334 17 5419
mp 2067 5420 2989
mp 5310 5421 2989
subst 4009 1 17 5422 4121
subst 4008 17 1 5423 4124
subst 3920 112 5 4006 5424
subst 3918 59 419 5425 2989
intro 5426
mp 2070 2989 4131
intro 5428
dne 5429
mp 2068 5427 5430
intro 5431
mp 2067 2989 2989
intro 5433
intro 5434
mp 2070 2989 5435
intro 5436
dne 5437
mp 2067 5432 5438
intro 5439
mp 2071 2989 2989
intro 5441
intro 5442
mp 2073 2989 5443
intro 5444
dne 5445
mp 2071 5440 5446
intro 5447
mp 2073 2989 4155
intro 5449
dne 5450
mp 1094 5448 5451
intro 5452
mp 2074 5453 2989
mp 3917 2989 5454
intro 5455
gen 5456
mp 2076 2989 5457
intro 5458
dne 5459
mp 3916 2989 5460
intro 5461
gen 5462
mp 2079 2989 5463
intro 5464
dne 5465
intro 5466
intro 5467
intro 5468
gen 5469
gen 5470
gen 5471
gen 5472
gen 5473
mp 2138 5285 5474
intro 5475
s 369
+ 5477 1
= 5478 17
imp 5479 89
all 5480
imp 5481 89
imp 5482 191
= 25 369
imp 5484 89
all 5485
imp 5486 89
= 1033 844
= 902 1923
imp 5489 89
all 5490
imp 5491 89
+ 1928 435
= 17 5493
imp 5494 89
all 5495
imp 5496 89
imp 5497 89
imp 5492 5498
imp 5499 89
imp 5500 89
imp 1920 5501
imp 5502 89
imp 5503 89
imp 247 5504
imp 5505 89
imp 5506 89
all 5507
imp 5508 89
imp 5509 89
all 5510
imp 5511 89
imp 5512 1735
imp 5513 89
imp 5514 89
imp 5488 5515
imp 5516 89
imp 5517 89
all 5518
imp 5519 89
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
all 5524
imp 5525 89
imp 5526 89
all 5527
imp 5528 89
imp 5487 5529
imp 5530 89
imp 5483 5531
imp 5532 89
imp 5533 89
all 5534
imp 5535 89
all 5536
imp 2041 5537
all 5538
imp 311 191
= 25 0
imp 5541 89
all 5542
imp 5543 89
= 1033 0
= 902 234
imp 5546 89
all 5547
imp 5548 89
+ 239 435
= 17 5550
imp 5551 89
all 5552
imp 5553 89
imp 5554 89
imp 5549 5555
imp 5556 89
imp 5557 89
imp 289 5558
imp 5559 89
imp 5560 89
imp 247 5561
imp 5562 89
imp 5563 89
all 5564
imp 5565 89
imp 5566 89
all 5567
imp 5568 89
imp 5569 1735
imp 5570 89
imp 5571 89
imp 5545 5572
imp 5573 89
imp 5574 89
all 5575
imp 5576 89
imp 5577 89
all 5578
imp 5579 89
imp 5580 89
all 5581
imp 5582 89
imp 5583 89
all 5584
imp 5585 89
imp 5544 5586
imp 5587 89
imp 5540 5588
imp 5589 89
imp 5590 89
all 5591
imp 5592 89
all 5593
ind 2041
imp 315 890
imp 216 89
all 5597
imp 5598 89
= 892 0
imp 5569 1008
imp 5601 89
imp 5602 89
imp 5600 5603
imp 5604 89
imp 5605 89
all 5606
imp 5607 89
imp 5608 89
all 5609
imp 5610 89
imp 5611 89
all 5612
imp 5613 89
imp 5614 89
all 5615
imp 5616 89
imp 5599 5617
imp 5618 89
imp 5596 5619
imp 5620 89
spec 5591 0 2989
imp 315 5621
spec 1031 0 2989
spec 5623 1 5624
= 0 1
imp 5626 89
imp 5627 315
imp 97 5628
spec 210 0 2989
spec 5629 1 5630
spec 97 1 2989
mp 97 5631 5632
subst 191 0 1 2989 4774
mp 191 2989 5634
intro 5635
mp 5627 5633 5636
mp 315 5625 5637
mp 5621 5622 5638
intro 5639
mp 5593 2989 5640
intro 5641
imp 315 1231
imp 5569 1880
imp 5644 89
imp 5645 89
imp 5600 5646
imp 5647 89
imp 5648 89
all 5649
imp 5650 89
imp 5651 89
all 5652
imp 5653 89
imp 5654 89
all 5655
imp 5656 89
imp 5657 89
all 5658
imp 5659 89
imp 5599 5660
imp 5661 89
imp 5643 5662
imp 5663 89
spec 5591 51 2989
subst 4009 1 0 2989 4121
spec 1312 0 2989
subst 5664 0 1 5666 5667
mp 5664 5665 5668
intro 5669
mp 5593 2989 5670
intro 5671
mp 192 5642 5672
intro 5673
dne 5674
gen 5675
mp 5594 5595 5676
spec 198 1 2989
mp 192 5678 2989
= 1973 112
imp 5680 89
all 5681
imp 5682 89
imp 5683 191
= 113 632
imp 5685 89
all 5686
imp 5687 89
= 1771 938
imp 2007 1848
imp 5690 89
imp 5691 89
imp 5689 5692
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
imp 5703 89
all 5704
imp 5705 89
imp 5688 5706
imp 5707 89
imp 5684 5708
imp 5709 89
imp 5710 89
all 5711
imp 5712 89
= 633 17
imp 5714 89
all 5715
imp 5716 89
imp 5717 191
= 25 127
imp 5719 89
all 5720
imp 5721 89
= 1033 590
imp 1796 1735
imp 5724 89
imp 5725 89
imp 5723 5726
imp 5727 89
imp 5728 89
all 5729
imp 5730 89
imp 5731 89
all 5732
imp 5733 89
imp 5734 89
all 5735
imp 5736 89
imp 5737 89
all 5738
imp 5739 89
imp 5722 5740
imp 5741 89
imp 5718 5742
imp 5743 89
imp 5744 89
all 5745
= 902 17
imp 5747 89
all 5748
imp 5749 89
imp 5750 191
= 25 435
imp 5752 89
all 5753
imp 5754 89
= 1033 761
imp 1503 1735
imp 5757 89
imp 5758 89
imp 5756 5759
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
imp 5755 5773
imp 5774 89
imp 5751 5775
imp 5776 89
imp 5777 89
all 5778
imp 5779 89
spec 5780 1 2989
= 1644 127
imp 5782 89
all 5783
imp 5784 89
imp 5785 191
= 128 634
imp 5787 89
all 5788
imp 5789 89
= 1467 903
imp 1685 2108
imp 5792 89
imp 5793 89
imp 5791 5794
imp 5795 89
imp 5796 89
all 5797
imp 5798 89
imp 5799 89
all 5800
imp 5801 89
imp 5802 89
all 5803
imp 5804 89
imp 5805 89
all 5806
imp 5807 89
imp 5790 5808
imp 5809 89
imp 5786 5810
imp 5811 89
imp 5812 89
all 5813
imp 5814 89
= 902 369
imp 5816 89
all 5817
imp 5818 89
imp 5819 191
= 1912 761
imp 1503 1951
imp 5822 89
imp 5823 89
imp 5821 5824
imp 5825 89
imp 5826 89
all 5827
imp 5828 89
imp 5829 89
all 5830
imp 5831 89
imp 5832 89
all 5833
imp 5834 89
imp 5835 89
all 5836
imp 5837 89
imp 2653 5838
imp 5839 89
imp 5820 5840
imp 5841 89
imp 5842 89
all 5843
= 2139 17
imp 5845 89
all 5846
imp 5847 89
imp 5848 191
= 25 583
imp 5850 89
all 5851
imp 5852 89
= 1033 794
imp 2175 1735
imp 5855 89
imp 5856 89
imp 5854 5857
imp 5858 89
imp 5859 89
all 5860
imp 5861 89
imp 5862 89
all 5863
imp 5864 89
imp 5865 89
all 5866
imp 5867 89
imp 5868 89
all 5869
imp 5870 89
imp 5853 5871
imp 5872 89
imp 5849 5873
imp 5874 89
imp 5875 89
all 5876
imp 5877 89
spec 5878 6 2989
s 844
+ 5880 1
= 5881 435
imp 5882 89
all 5883
imp 5884 89
imp 5885 191
= 2145 844
imp 5887 89
all 5888
imp 5889 89
= 2150 1043
= 169 2830
imp 5892 89
all 5893
imp 5894 89
imp 5895 286
all 5896
all 5897
s 1157
* 5899 5
s 5900
= 902 5901
imp 5902 89
all 5903
imp 5904 89
* 1 5901
+ 5906 435
= 17 5907
imp 5908 89
all 5909
imp 5910 89
imp 5911 89
imp 5905 5912
imp 5913 89
imp 5914 89
imp 5898 5915
imp 5916 89
imp 5917 89
imp 247 5918
imp 5919 89
imp 5920 89
all 5921
imp 5922 89
imp 5923 89
all 5924
imp 5925 89
imp 5926 2202
imp 5927 89
imp 5928 89
imp 5891 5929
imp 5930 89
imp 5931 89
all 5932
imp 5933 89
imp 5934 89
all 5935
imp 5936 89
imp 5937 89
all 5938
imp 5939 89
imp 5940 89
all 5941
imp 5942 89
imp 5890 5943
imp 5944 89
imp 5886 5945
imp 5946 89
imp 5947 89
all 5948
imp 5949 89
imp 5785 216
imp 1538 1692
imp 5952 89
imp 5953 89
imp 1685 5954
imp 5955 89
imp 5956 89
imp 5791 5957
imp 5958 89
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
all 5963
imp 5964 89
imp 5965 89
all 5966
imp 5967 89
imp 5968 89
all 5969
imp 5970 89
imp 5790 5971
imp 5972 89
imp 5951 5973
imp 5974 89
spec 5948 8 2989
= 5881 5
imp 5977 89
all 5978
imp 5979 89
= 18 0
imp 5980 5981
= 8 844
imp 5983 89
all 5984
imp 5985 89
= 892 1043
* 59 2523
= 5988 17
imp 5989 89
imp 999 5990
imp 5991 89
imp 5992 89
imp 965 5993
imp 5994 89
imp 5995 89
imp 5926 5996
imp 5997 89
imp 5998 89
imp 5987 5999
imp 6000 89
imp 6001 89
all 6002
imp 6003 89
imp 6004 89
all 6005
imp 6006 89
imp 6007 89
all 6008
imp 6009 89
imp 6010 89
all 6011
imp 6012 89
imp 5986 6013
imp 6014 89
imp 5982 6015
imp 6016 89
= 1 127
refl 112
law 6019
subst 6018 112 168 2989 6020
= 902 112
imp 6022 89
all 6023
imp 6024 89
imp 6025 1461
= 113 435
imp 6027 89
all 6028
imp 6029 89
= 1771 761
imp 1503 1823
imp 6032 89
imp 6033 89
imp 6031 6034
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
imp 6045 89
all 6046
imp 6047 89
imp 6030 6048
imp 6049 89
imp 6026 6050
imp 6051 89
= 2139 127
imp 6053 89
all 6054
imp 6055 89
imp 6056 2350
= 128 583
imp 6058 89
all 6059
imp 6060 89
= 1467 794
imp 2175 2361
imp 6063 89
imp 6064 89
imp 6062 6065
imp 6066 89
imp 6067 89
all 6068
imp 6069 89
imp 6070 89
all 6071
imp 6072 89
imp 6073 89
all 6074
imp 6075 89
imp 6076 89
all 6077
imp 6078 89
imp 6061 6079
imp 6080 89
imp 6057 6081
imp 6082 89
= 2139 632
imp 6084 89
all 6085
imp 6086 89
imp 6087 191
= 1578 794
imp 2175 1621
imp 6090 89
imp 6091 89
imp 6089 6092
imp 6093 89
imp 6094 89
all 6095
imp 6096 89
imp 6097 89
all 6098
imp 6099 89
imp 6100 89
all 6101
imp 6102 89
imp 6103 89
all 6104
imp 6105 89
imp 3347 6106
imp 6107 89
imp 6088 6108
imp 6109 89
= 5881 632
imp 6111 89
all 6112
imp 6113 89
imp 6114 5541
= 633 844
imp 6116 89
all 6117
imp 6118 89
= 1578 1043
+ 583 127
* 59 6121
= 6122 17
imp 6123 89
imp 999 6124
imp 6125 89
imp 6126 89
imp 1614 6127
imp 6128 89
imp 6129 89
imp 5926 6130
imp 6131 89
imp 6132 89
imp 6120 6133
imp 6134 89
imp 6135 89
all 6136
imp 6137 89
imp 6138 89
all 6139
imp 6140 89
imp 6141 89
all 6142
imp 6143 89
imp 6144 89
all 6145
imp 6146 89
imp 6119 6147
imp 6148 89
imp 6115 6149
imp 6150 89
imp 6110 6151
imp 6083 6152
= 1097 435
imp 6154 89
all 6155
imp 6156 89
imp 6157 1461
= 2145 590
imp 6159 89
all 6160
imp 6161 89
= 2150 894
imp 1147 2550
imp 6164 89
imp 6165 89
imp 6163 6166
imp 6167 89
imp 6168 89
all 6169
imp 6170 89
imp 6171 89
all 6172
imp 6173 89
imp 6174 89
all 6175
imp 6176 89
imp 6177 89
all 6178
imp 6179 89
imp 6162 6180
imp 6181 89
imp 6158 6182
imp 6183 89
= 1097 634
imp 6185 89
all 6186
imp 6187 89
imp 6188 191
+ 903 112
= 6190 894
= 633 1660
imp 6192 89
all 6193
imp 6194 89
+ 1665 127
= 17 6196
imp 6197 89
all 6198
imp 6199 89
imp 6200 89
imp 6195 6201
imp 6202 89
imp 6203 89
imp 1657 6204
imp 6205 89
imp 6206 89
imp 247 6207
imp 6208 89
imp 6209 89
all 6210
imp 6211 89
imp 6212 89
all 6213
imp 6214 89
imp 6215 1618
imp 6216 89
imp 6217 89
imp 1147 6218
imp 6219 89
imp 6220 89
imp 6191 6221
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
imp 6232 89
all 6233
imp 6234 89
imp 3401 6235
imp 6236 89
imp 6189 6237
imp 6238 89
s 938
+ 6240 1
= 6241 634
imp 6242 89
all 6243
imp 6244 89
imp 6245 216
= 902 938
imp 6247 89
all 6248
imp 6249 89
= 6190 1511
= 169 3158
imp 6252 89
all 6253
imp 6254 89
imp 6255 286
all 6256
all 6257
s 1120
* 6259 5
s 6260
= 902 6261
imp 6262 89
all 6263
imp 6264 89
* 1 6261
+ 6266 435
= 17 6267
imp 6268 89
all 6269
imp 6270 89
imp 6271 89
imp 6265 6272
imp 6273 89
imp 6274 89
imp 6258 6275
imp 6276 89
imp 6277 89
imp 247 6278
imp 6279 89
imp 6280 89
all 6281
imp 6282 89
imp 6283 89
all 6284
imp 6285 89
imp 6215 1692
imp 6287 89
imp 6288 89
imp 6286 6289
imp 6290 89
imp 6291 89
imp 6251 6292
imp 6293 89
imp 6294 89
all 6295
imp 6296 89
imp 6297 89
all 6298
imp 6299 89
imp 6300 89
all 6301
imp 6302 89
imp 6303 89
all 6304
imp 6305 89
imp 6250 6306
imp 6307 89
imp 6246 6308
imp 6309 89
imp 6239 6310
imp 6184 6311
all 6312
= 2907 112
imp 6314 89
all 6315
imp 6316 89
imp 6317 1461
= 113 761
imp 6319 89
all 6320
imp 6321 89
= 1771 1035
imp 2941 1823
imp 6324 89
imp 6325 89
imp 6323 6326
imp 6327 89
imp 6328 89
all 6329
imp 6330 89
imp 6331 89
all 6332
imp 6333 89
imp 6334 89
all 6335
imp 6336 89
imp 6337 89
all 6338
imp 6339 89
imp 6322 6340
imp 6341 89
imp 6318 6342
imp 6343 89
= 2907 369
imp 6345 89
all 6346
imp 6347 89
imp 6348 191
= 1912 1035
imp 2941 1951
imp 6351 89
imp 6352 89
imp 6350 6353
imp 6354 89
imp 6355 89
all 6356
imp 6357 89
imp 6358 89
all 6359
imp 6360 89
imp 6361 89
all 6362
imp 6363 89
imp 6364 89
all 6365
imp 6366 89
imp 3230 6367
imp 6368 89
imp 6349 6369
imp 6370 89
s 903
+ 6372 1
= 6373 369
imp 6374 89
all 6375
imp 6376 89
imp 6377 216
= 736 903
imp 6379 89
all 6380
imp 6381 89
= 1912 1476
= 169 3637
imp 6384 89
all 6385
imp 6386 89
imp 6387 286
all 6388
all 6389
s 2830
* 6391 5
s 6392
= 902 6393
imp 6394 89
all 6395
imp 6396 89
* 1 6393
+ 6398 435
= 17 6399
imp 6400 89
all 6401
imp 6402 89
imp 6403 89
imp 6397 6404
imp 6405 89
imp 6406 89
imp 6390 6407
imp 6408 89
imp 6409 89
imp 247 6410
imp 6411 89
imp 6412 89
all 6413
imp 6414 89
imp 6415 89
all 6416
imp 6417 89
imp 6418 2010
imp 6419 89
imp 6420 89
imp 6383 6421
imp 6422 89
imp 6423 89
all 6424
imp 6425 89
imp 6426 89
all 6427
imp 6428 89
imp 6429 89
all 6430
imp 6431 89
imp 6432 89
all 6433
imp 6434 89
imp 6382 6435
imp 6436 89
imp 6378 6437
imp 6438 89
imp 6371 6439
imp 6344 6440
all 6441
all 6442
spec 2036 127 2989
spec 6443 17 6444
spec 6313 5 6445
spec 6153 1 6446
mp 6052 6447 2989
mp 5842 6448 2989
subst 6017 168 112 6021 6449
mp 5975 5976 6450
intro 6451
mp 5950 2989 6452
intro 6453
gen 6454
mp 5844 5879 6455
intro 6456
dne 6457
mp 5815 2989 6458
intro 6459
gen 6460
mp 5746 5781 6461
intro 6462
dne 6463
mp 5713 2989 6464
intro 6465
gen 6466
mp 196 5679 6467
intro 6468
dne 6469
mp 5536 2989 6470
intro 6471
+ 270 1
= 6473 5
imp 6474 89
all 6475
imp 6476 89
imp 6477 1231
= 8 168
imp 6479 89
all 6480
imp 6481 89
= 892 634
= 169 1511
imp 6484 89
all 6485
imp 6486 89
imp 6487 286
all 6488
all 6489
* 6372 5
s 6491
= 902 6492
imp 6493 89
all 6494
imp 6495 89
* 1 6492
+ 6497 435
= 17 6498
imp 6499 89
all 6500
imp 6501 89
imp 6502 89
imp 6496 6503
imp 6504 89
imp 6505 89
imp 6490 6506
imp 6507 89
imp 6508 89
imp 247 6509
imp 6510 89
imp 6511 89
all 6512
imp 6513 89
imp 6514 89
all 6515
imp 6516 89
imp 6517 1880
imp 6518 89
imp 6519 89
imp 6483 6520
imp 6521 89
imp 6522 89
all 6523
imp 6524 89
imp 6525 89
all 6526
imp 6527 89
imp 6528 89
all 6529
imp 6530 89
imp 6531 89
all 6532
imp 6533 89
imp 6482 6534
imp 6535 89
imp 6478 6536
imp 6537 89
spec 5534 51 2989
= 5478 5
imp 6540 89
all 6541
imp 6542 89
imp 6543 1231
= 8 369
imp 6545 89
all 6546
imp 6547 89
= 892 844
imp 5512 1880
imp 6550 89
imp 6551 89
imp 6549 6552
imp 6553 89
imp 6554 89
all 6555
imp 6556 89
imp 6557 89
all 6558
imp 6559 89
imp 6560 89
all 6561
imp 6562 89
imp 6563 89
all 6564
imp 6565 89
imp 6548 6566
imp 6567 89
imp 6544 6568
imp 6569 89
spec 1312 6 2989
subst 6570 0 1 5666 6571
mp 6538 6539 6572
intro 6573
mp 5536 2989 6574
intro 6575
mp 192 6472 6576
intro 6577
dne 6578
gen 6579
intro 6580
gen 6581
mp 5539 5677 6582
mp 2042 5476 6583
intro 6584
imp 1765 89
imp 4827 89
= 17 112
imp 6588 89
imp 4236 89
= 633 5
imp 6591 89
all 6592
imp 6593 89
imp 6590 6594
imp 706 6595
spec 210 17 2989
spec 6596 112 6597
= 902 5
imp 6599 89
all 6600
imp 6601 89
imp 6602 89
imp 6603 4578
spec 1316 112 2989
spec 6604 17 6605
mp 6586 6606 2989
mp 1770 6598 6607
subst 4829 17 112 2989 5217
mp 4827 2989 6609
intro 6610
mp 6589 6608 6611
imp 1648 5981
imp 1614 5993
imp 6614 89
imp 6615 89
imp 1685 6616
imp 6617 89
imp 6618 89
imp 1650 6619
imp 6620 89
imp 6621 89
all 6622
imp 6623 89
imp 6624 89
all 6625
imp 6626 89
imp 6627 89
all 6628
imp 6629 89
imp 6630 89
all 6631
imp 6632 89
imp 638 6633
imp 6634 89
imp 6613 6635
imp 6636 89
imp 1572 1461
imp 1614 1544
imp 6639 89
imp 6640 89
imp 1503 6641
imp 6642 89
imp 6643 89
imp 1579 6644
imp 6645 89
imp 6646 89
all 6647
imp 6648 89
imp 6649 89
all 6650
imp 6651 89
imp 6652 89
all 6653
imp 6654 89
imp 6655 89
all 6656
imp 6657 89
imp 1577 6658
imp 6659 89
imp 6638 6660
imp 6661 89
imp 1460 2350
imp 1503 2361
imp 6664 89
imp 6665 89
imp 1468 6666
imp 6667 89
imp 6668 89
all 6669
imp 6670 89
imp 6671 89
all 6672
imp 6673 89
imp 6674 89
all 6675
imp 6676 89
imp 6677 89
all 6678
imp 6679 89
imp 1466 6680
imp 6681 89
imp 6663 6682
imp 6683 89
+ 632 5
= 6685 435
imp 2143 4010
imp 2175 4192
imp 6688 89
imp 6689 89
imp 2151 6690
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
imp 6701 89
all 6702
imp 6703 89
imp 2149 6704
imp 6705 89
imp 6687 6706
imp 6707 89
= 2139 634
imp 6709 89
all 6710
imp 6711 89
imp 6712 191
= 6190 794
imp 2175 6218
imp 6715 89
imp 6716 89
imp 6714 6717
imp 6718 89
imp 6719 89
all 6720
imp 6721 89
imp 6722 89
all 6723
imp 6724 89
imp 6725 89
all 6726
imp 6727 89
imp 6728 89
all 6729
imp 6730 89
imp 2701 6731
imp 6732 89
imp 6713 6733
imp 6734 89
= 5881 634
imp 6736 89
all 6737
imp 6738 89
= 113 0
imp 6739 6740
= 902 844
imp 6742 89
all 6743
imp 6744 89
= 6190 1043
+ 590 127
* 59 6747
= 6748 17
imp 6749 89
imp 999 6750
imp 6751 89
imp 6752 89
imp 6215 6753
imp 6754 89
imp 6755 89
imp 5926 6756
imp 6757 89
imp 6758 89
imp 6746 6759
imp 6760 89
imp 6761 89
all 6762
imp 6763 89
imp 6764 89
all 6765
imp 6766 89
imp 6767 89
all 6768
imp 6769 89
imp 6770 89
all 6771
imp 6772 89
imp 6745 6773
imp 6774 89
imp 6741 6775
imp 6776 89
imp 6735 6777
imp 6708 6778
imp 6686 6779
+ 634 17
= 6781 583
imp 1101 1461
imp 1147 2611
imp 6784 89
imp 6785 89
imp 1110 6786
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
imp 1108 6800
imp 6801 89
imp 6783 6802
imp 6803 89
= 1097 844
imp 6805 89
all 6806
imp 6807 89
imp 6808 191
+ 1043 112
= 6810 894
= 633 5901
imp 6812 89
all 6813
imp 6814 89
+ 5906 127
= 17 6816
imp 6817 89
all 6818
imp 6819 89
imp 6820 89
imp 6815 6821
imp 6822 89
imp 6823 89
imp 5898 6824
imp 6825 89
imp 6826 89
imp 247 6827
imp 6828 89
imp 6829 89
all 6830
imp 6831 89
imp 6832 89
all 6833
imp 6834 89
imp 6835 1618
imp 6836 89
imp 6837 89
imp 1147 6838
imp 6839 89
imp 6840 89
imp 6811 6841
imp 6842 89
imp 6843 89
all 6844
imp 6845 89
imp 6846 89
all 6847
imp 6848 89
imp 6849 89
all 6850
imp 6851 89
imp 6852 89
all 6853
imp 6854 89
imp 2754 6855
imp 6856 89
imp 6809 6857
imp 6858 89
= 6241 844
imp 6860 89
all 6861
imp 6862 89
imp 6863 216
= 2139 938
imp 6865 89
all 6866
imp 6867 89
= 6810 1511
imp 6835 1692
imp 6870 89
imp 6871 89
imp 6286 6872
imp 6873 89
imp 6874 89
imp 6869 6875
imp 6876 89
imp 6877 89
all 6878
imp 6879 89
imp 6880 89
all 6881
imp 6882 89
imp 6883 89
all 6884
imp 6885 89
imp 6886 89
all 6887
imp 6888 89
imp 6868 6889
imp 6890 89
imp 6864 6891
imp 6892 89
imp 6859 6893
imp 6804 6894
imp 6782 6895
all 6896
+ 844 17
= 6898 590
= 2907 938
imp 6900 89
all 6901
imp 6902 89
imp 6903 191
+ 1511 112
= 6905 1035
= 633 6261
imp 6907 89
all 6908
imp 6909 89
+ 6266 127
= 17 6911
imp 6912 89
all 6913
imp 6914 89
imp 6915 89
imp 6910 6916
imp 6917 89
imp 6918 89
imp 6258 6919
imp 6920 89
imp 6921 89
imp 247 6922
imp 6923 89
imp 6924 89
all 6925
imp 6926 89
imp 6927 89
all 6928
imp 6929 89
imp 6930 1618
imp 6931 89
imp 6932 89
imp 2941 6933
imp 6934 89
imp 6935 89
imp 6906 6936
imp 6937 89
imp 6938 89
all 6939
imp 6940 89
imp 6941 89
all 6942
imp 6943 89
imp 6944 89
all 6945
imp 6946 89
imp 6947 89
all 6948
imp 6949 89
imp 2813 6950
imp 6951 89
imp 6904 6952
imp 6953 89
= 6373 938
imp 6955 89
all 6956
imp 6957 89
imp 6958 216
= 1097 903
imp 6960 89
all 6961
imp 6962 89
= 6905 1476
imp 6930 1692
imp 6965 89
imp 6966 89
imp 6418 6967
imp 6968 89
imp 6969 89
imp 6964 6970
imp 6971 89
imp 6972 89
all 6973
imp 6974 89
imp 6975 89
all 6976
imp 6977 89
imp 6978 89
all 6979
imp 6980 89
imp 6981 89
all 6982
imp 6983 89
imp 6963 6984
imp 6985 89
imp 6959 6986
imp 6987 89
imp 6954 6988
imp 5332 6989
imp 6899 6990
all 6991
all 6992
= 1455 761
= 4872 127
imp 6995 89
all 6996
imp 6997 89
imp 6998 1461
= 128 794
imp 7000 89
all 7001
imp 7002 89
= 1467 1156
imp 4906 1547
imp 7005 89
imp 7006 89
imp 7004 7007
imp 7008 89
imp 7009 89
all 7010
imp 7011 89
imp 7012 89
all 7013
imp 7014 89
imp 7015 89
all 7016
imp 7017 89
imp 7018 89
all 7019
imp 7020 89
imp 7003 7021
imp 7022 89
imp 6999 7023
imp 7024 89
= 4872 632
imp 7026 89
all 7027
imp 7028 89
imp 7029 191
= 633 794
imp 7031 89
all 7032
imp 7033 89
= 1578 1156
imp 4906 1621
imp 7036 89
imp 7037 89
imp 7035 7038
imp 7039 89
imp 7040 89
all 7041
imp 7042 89
imp 7043 89
all 7044
imp 7045 89
imp 7046 89
all 7047
imp 7048 89
imp 7049 89
all 7050
imp 7051 89
imp 7034 7052
imp 7053 89
imp 7030 7054
imp 7055 89
+ 1921 1
= 7057 632
imp 7058 89
all 7059
imp 7060 89
imp 7061 216
= 633 1043
imp 7063 89
all 7064
imp 7065 89
= 1578 1157
= 169 3747
imp 7068 89
all 7069
imp 7070 89
imp 7071 286
all 7072
all 7073
s 3158
* 7075 5
s 7076
= 902 7077
imp 7078 89
all 7079
imp 7080 89
* 1 7077
+ 7082 435
= 17 7083
imp 7084 89
all 7085
imp 7086 89
imp 7087 89
imp 7081 7088
imp 7089 89
imp 7090 89
imp 7074 7091
imp 7092 89
imp 7093 89
imp 247 7094
imp 7095 89
imp 7096 89
all 7097
imp 7098 89
imp 7099 89
all 7100
imp 7101 89
imp 7102 1695
imp 7103 89
imp 7104 89
imp 7067 7105
imp 7106 89
imp 7107 89
all 7108
imp 7109 89
imp 7110 89
all 7111
imp 7112 89
imp 7113 89
all 7114
imp 7115 89
imp 7116 89
all 7117
imp 7118 89
imp 7066 7119
imp 7120 89
imp 7062 7121
imp 7122 89
imp 7056 7123
imp 7025 7124
imp 6994 7125
all 7126
all 7127
all 7128
spec 1723 127 2989
spec 7129 112 7130
spec 6993 1 7131
spec 6897 17 7132
spec 6780 5 7133
mp 1908 7134 2989
mp 6684 7135 2989
mp 6662 7136 2989
mp 6637 2989 7137
intro 7138
gen 7139
mp 1910 6612 7140
intro 7141
dne 7142
mp 2031 2989 7143
intro 7144
imp 1648 191
imp 1685 1621
imp 7147 89
imp 7148 89
imp 1650 7149
imp 7150 89
imp 7151 89
all 7152
imp 7153 89
imp 7154 89
all 7155
imp 7156 89
imp 7157 89
all 7158
imp 7159 89
imp 7160 89
all 7161
imp 7162 89
imp 638 7163
imp 7164 89
imp 7146 7165
imp 7166 89
= 1 18
= 13 51
= 736 112
imp 7170 89
all 7171
imp 7172 89
imp 7173 1231
= 113 112
imp 7175 89
all 7176
imp 7177 89
= 1771 583
imp 1820 1288
imp 7180 89
imp 7181 89
imp 1070 7182
imp 7183 89
imp 7184 89
imp 7179 7185
imp 7186 89
imp 7187 89
all 7188
imp 7189 89
imp 7190 89
all 7191
imp 7192 89
imp 7193 89
all 7194
imp 7195 89
imp 7196 89
all 7197
imp 7198 89
imp 7178 7199
imp 7200 89
imp 7174 7201
imp 7202 89
imp 7173 1461
imp 1070 1823
imp 7205 89
imp 7206 89
imp 7179 7207
imp 7208 89
imp 7209 89
all 7210
imp 7211 89
imp 7212 89
all 7213
imp 7214 89
imp 7215 89
all 7216
imp 7217 89
imp 7218 89
all 7219
imp 7220 89
imp 7178 7221
imp 7222 89
imp 7204 7223
imp 7224 89
= 633 127
imp 7226 89
all 7227
imp 7228 89
imp 7229 2350
= 128 127
imp 7231 89
all 7232
imp 7233 89
= 1467 590
imp 1796 2361
imp 7236 89
imp 7237 89
imp 7235 7238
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
imp 7249 89
all 7250
imp 7251 89
imp 7234 7252
imp 7253 89
imp 7230 7254
imp 7255 89
imp 7229 191
imp 1796 2108
imp 7258 89
imp 7259 89
imp 7235 7260
imp 7261 89
imp 7262 89
all 7263
imp 7264 89
imp 7265 89
all 7266
imp 7267 89
imp 7268 89
all 7269
imp 7270 89
imp 7271 89
all 7272
imp 7273 89
imp 7234 7274
imp 7275 89
imp 7257 7276
imp 7277 89
imp 7278 2807
imp 7256 7279
= 902 435
imp 7281 89
all 7282
imp 7283 89
imp 7284 1461
= 2145 435
imp 7286 89
all 7287
imp 7288 89
= 2150 761
imp 1503 2550
imp 7291 89
imp 7292 89
imp 7290 7293
imp 7294 89
imp 7295 89
all 7296
imp 7297 89
imp 7298 89
all 7299
imp 7300 89
imp 7301 89
all 7302
imp 7303 89
imp 7304 89
all 7305
imp 7306 89
imp 7289 7307
imp 7308 89
imp 7285 7309
imp 7310 89
imp 7284 191
imp 1503 2202
imp 7313 89
imp 7314 89
imp 7290 7315
imp 7316 89
imp 7317 89
all 7318
imp 7319 89
imp 7320 89
all 7321
imp 7322 89
imp 7323 89
all 7324
imp 7325 89
imp 7326 89
all 7327
imp 7328 89
imp 7289 7329
imp 7330 89
imp 7312 7331
imp 7332 89
imp 7333 104
imp 7311 7334
all 7335
= 2139 112
imp 7337 89
all 7338
imp 7339 89
imp 7340 1461
= 113 583
imp 7342 89
all 7343
imp 7344 89
= 1771 794
imp 2175 1823
imp 7347 89
imp 7348 89
imp 7346 7349
imp 7350 89
imp 7351 89
all 7352
imp 7353 89
imp 7354 89
all 7355
imp 7356 89
imp 7357 89
all 7358
imp 7359 89
imp 7360 89
all 7361
imp 7362 89
imp 7345 7363
imp 7364 89
imp 7341 7365
imp 7366 89
imp 7340 191
imp 2175 1848
imp 7369 89
imp 7370 89
imp 7346 7371
imp 7372 89
imp 7373 89
all 7374
imp 7375 89
imp 7376 89
all 7377
imp 7378 89
imp 7379 89
all 7380
imp 7381 89
imp 7382 89
all 7383
imp 7384 89
imp 7345 7385
imp 7386 89
imp 7368 7387
imp 7388 89
imp 7389 104
imp 7367 7390
all 7391
all 7392
spec 1874 17 2989
spec 7393 17 7394
spec 7336 5 7395
spec 7280 51 7396
subst 2382 112 17 2989 2989
mp 7225 7397 7398
spec 1901 17 2989
mp 7203 7399 7400
subst 3921 5 51 7401 4005
= 302 51
imp 1642 191
imp 1572 7404
imp 5875 191
imp 5848 7406
all 7407
spec 1760 112 2989
spec 7408 168 7409
spec 7405 1 7410
= 7 632
imp 7412 89
all 7413
imp 7414 89
subst 6018 112 17 2989 6020
spec 92 168 2989
subst 7415 17 112 7416 7417
mp 1906 7411 7418
mp 1972 7419 2989
subst 4009 1 0 7420 4121
add0 51
law 7422
subst 7403 0 1 7421 7423
subst 7169 51 5 7402 7424
refl 8
law 7426
subst 7168 8 51 7425 7427
imp 7415 1231
= 1578 127
imp 1614 1288
imp 7431 89
imp 7432 89
imp 1258 7433
imp 7434 89
imp 7435 89
imp 7430 7436
imp 7437 89
imp 7438 89
all 7439
imp 7440 89
imp 7441 89
all 7442
imp 7443 89
imp 7444 89
all 7445
imp 7446 89
imp 7447 89
all 7448
imp 7449 89
imp 6594 7450
imp 7451 89
imp 7429 7452
imp 7453 89
= 369 193
refl 168
law 7456
subst 7455 17 112 7416 7457
spec 1901 168 2989
subst 7454 168 369 7458 7459
subst 7167 51 8 7428 7460
mp 2031 2989 7461
intro 7462
mp 6587 7145 7463
intro 7464
dne 7465
mp 2031 2989 7466
intro 7467
= 13 0
imp 2129 191
imp 1460 7470
spec 7408 17 7409
spec 7471 5 7472
mp 1765 7473 2989
mp 1844 7474 2989
subst 3921 5 0 7475 4005
= 2 0
= 113 369
imp 7478 89
all 7479
imp 7480 89
imp 706 6602
imp 1460 7482
= 2139 5
imp 7484 89
all 7485
imp 7486 89
imp 108 7487
imp 5848 7488
all 7489
spec 125 369 2989
spec 7490 17 7491
spec 7483 168 7492
mp 1765 7493 2989
spec 102 17 2989
mp 7481 7494 7495
mp 1906 7411 7496
mp 1972 7497 2989
subst 4009 1 0 7498 4121
add0 0
law 7500
subst 7477 0 1 7499 7501
subst 7469 0 5 7476 7502
subst 7168 8 0 7503 7427
= 1644 5
imp 7505 89
all 7506
imp 7507 89
imp 7508 890
= 8 634
imp 7510 89
all 7511
imp 7512 89
= 892 903
imp 1685 1008
imp 7515 89
imp 7516 89
imp 7514 7517
imp 7518 89
imp 7519 89
all 7520
imp 7521 89
imp 7522 89
all 7523
imp 7524 89
imp 7525 89
all 7526
imp 7527 89
imp 7528 89
all 7529
imp 7530 89
imp 7513 7531
imp 7532 89
imp 7509 7533
imp 7534 89
imp 7508 7535
spec 1031 369 2989
spec 7536 168 7537
= 1644 6
imp 7539 89
all 7540
imp 7541 89
imp 6602 7542
spec 175 369 2989
spec 7543 17 7544
mp 1765 7545 2989
mp 1977 7538 7546
subst 7167 0 8 7504 7547
mp 2031 2989 7548
intro 7549
mp 6586 7468 7550
intro 7551
dne 7552
intro 7553
intro 7554
gen 7555
gen 7556
gen 7557
gen 7558
mp 2037 6585 7559
intro 7560
spec 888 1 2989
= 169 17
imp 7563 89
all 7564
imp 7565 89
imp 7566 1231
= 25 17
imp 7568 89
all 7569
imp 7570 89
= 1033 435
imp 1094 1288
imp 7573 89
imp 7574 89
imp 930 7575
imp 7576 89
imp 7577 89
imp 7572 7578
imp 7579 89
imp 7580 89
all 7581
imp 7582 89
imp 7583 89
all 7584
imp 7585 89
imp 7586 89
all 7587
imp 7588 89
imp 7589 89
all 7590
imp 7591 89
imp 7571 7592
imp 7593 89
imp 7567 7594
imp 7595 89
* 52 51
= 7597 1
= 4762 5
+ 17 0
= 7600 17
= 1283 5
imp 7602 7203
imp 1341 7603
imp 1437 7604
imp 1437 7605
imp 7601 7606
+ 112 0
= 7608 112
= 902 974
imp 7610 89
all 7611
imp 7612 89
+ 979 435
= 17 7614
imp 7615 89
all 7616
imp 7617 89
imp 7618 89
imp 7613 7619
imp 7620 89
imp 7621 89
imp 972 7622
imp 7623 89
imp 7624 89
imp 247 7625
imp 7626 89
imp 7627 89
all 7628
imp 7629 89
imp 7630 89
all 7631
imp 7632 89
imp 7229 1231
imp 1538 1288
imp 7635 89
imp 7636 89
imp 1796 7637
imp 7638 89
imp 7639 89
imp 7235 7640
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
imp 7651 89
all 7652
imp 7653 89
imp 7234 7654
imp 7655 89
imp 7634 7656
imp 7657 89
imp 1284 7658
imp 1341 7659
imp 2104 7660
imp 7633 7661
imp 7609 7662
all 7663
+ 127 0
= 7665 127
imp 7284 1231
imp 2199 1288
imp 7668 89
imp 7669 89
imp 1503 7670
imp 7671 89
imp 7672 89
imp 7290 7673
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
imp 7684 89
all 7685
imp 7686 89
imp 7289 7687
imp 7688 89
imp 7667 7689
imp 7690 89
imp 1284 7691
imp 1341 7692
imp 965 7693
imp 1258 7694
imp 7666 7695
all 7696
all 7697
= 2139 583
imp 7699 89
all 7700
imp 7701 89
imp 7702 1231
= 1104 583
imp 7704 89
all 7705
imp 7706 89
= 1109 794
imp 1184 1288
imp 7709 89
imp 7710 89
imp 2175 7711
imp 7712 89
imp 7713 89
imp 7708 7714
imp 7715 89
imp 7716 89
all 7717
imp 7718 89
imp 7719 89
all 7720
imp 7721 89
imp 7722 89
all 7723
imp 7724 89
imp 7725 89
all 7726
imp 7727 89
imp 7707 7728
imp 7729 89
imp 7703 7730
imp 7731 89
imp 1284 7732
imp 999 7733
imp 1094 7734
imp 930 7735
imp 7572 7736
all 7737
all 7738
all 7739
= 1097 590
imp 7741 89
all 7742
imp 7743 89
imp 7744 1102
= 2451 590
imp 7746 89
all 7747
imp 7748 89
= 2456 894
imp 2481 1190
imp 7751 89
imp 7752 89
imp 1147 7753
imp 7754 89
imp 7755 89
imp 7750 7756
imp 7757 89
imp 7758 89
all 7759
imp 7760 89
imp 7761 89
all 7762
imp 7763 89
imp 7764 89
all 7765
imp 7766 89
imp 7767 89
all 7768
imp 7769 89
imp 7749 7770
imp 7771 89
imp 7745 7772
imp 7773 89
imp 1096 7774
imp 999 7775
imp 1820 7776
imp 1070 7777
imp 7179 7778
all 7779
all 7780
all 7781
all 7782
= 2907 583
imp 7784 89
all 7785
imp 7786 89
imp 7787 1102
= 1104 761
imp 7789 89
all 7790
imp 7791 89
= 1109 1035
imp 2941 1193
imp 7794 89
imp 7795 89
imp 7793 7796
imp 7797 89
imp 7798 89
all 7799
imp 7800 89
imp 7801 89
all 7802
imp 7803 89
imp 7804 89
all 7805
imp 7806 89
imp 7807 89
all 7808
imp 7809 89
imp 7792 7810
imp 7811 89
imp 7788 7812
imp 7813 89
imp 1096 7814
imp 999 7815
imp 1094 7816
imp 1796 7817
imp 5723 7818
all 7819
all 7820
all 7821
all 7822
all 7823
spec 1225 5 2989
spec 7824 5 7825
spec 7783 51 7826
spec 7740 0 7827
spec 7698 1 7828
spec 7664 1 7829
spec 7607 51 7830
add0 5
law 7832
mp 7599 7831 7833
mp 843 7834 2989
mp 843 7835 2989
mp 301 7836 2989
* 5 51
* 7838 51
= 7839 1
spec 53 1 2989
= 7839 52
refl 7597
law 7843
subst 7842 52 1 7841 7844
subst 7840 52 1 7841 7845
mp 7598 7837 7846
mp 7596 2989 7847
intro 7848
gen 7849
mp 887 7562 7850
intro 7851
dne 7852
gen 7853
mp 1902 7561 7854
intro 7855
= 736 905
imp 7857 89
all 7858
imp 7859 89
+ 910 112
= 17 7861
imp 7862 89
all 7863
imp 7864 89
imp 7865 89
imp 7860 7866
imp 7867 89
imp 7868 89
imp 901 7869
imp 7870 89
imp 7871 89
imp 247 7872
imp 7873 89
imp 7874 89
all 7875
imp 7876 89
imp 7877 89
all 7878
imp 7879 89
imp 7880 89
all 7881
spec 888 127 2989
= 127 112
= 435 127
= 69 193
imp 7886 89
all 7887
= 59 0
imp 7889 89
spec 198 59 2989
= 0 59
imp 315 5627
spec 189 0 2989
spec 7893 59 7894
= 302 148
imp 7896 89
all 7897
imp 7898 89
imp 315 7899
imp 564 7900
spec 322 5 2989
spec 7901 1 7902
imp 3995 315
spec 1726 583 2989
spec 7904 5 7905
mp 1820 7906 2989
mp 311 7903 7907
= 736 940
imp 7909 89
all 7910
imp 7911 89
+ 945 112
= 17 7913
imp 7914 89
all 7915
imp 7916 89
imp 7917 89
imp 7912 7918
imp 7919 89
imp 7920 89
imp 937 7921
imp 7922 89
imp 7923 89
imp 247 7924
imp 7925 89
imp 7926 89
all 7927
imp 7928 89
imp 7929 89
all 7930
imp 7931 89
imp 7932 315
spec 1726 112 2989
spec 7933 1 7934
mp 999 7935 2989
mp 315 7908 7936
mp 319 7895 7937
= 1 69
refl 59
law 7940
subst 7939 59 0 2989 7941
mp 7892 7938 7942
intro 7943
mp 7890 7891 7944
= 583 435
* 583 193
* 435 193
= 7947 7948
* 590 193
= 7950 7947
= 590 583
imp 7951 7952
* 761 193
= 7954 221
= 761 5
imp 7955 7956
all 7957
spec 229 583 2989
spec 7958 435 7959
spec 7953 1 7960
* 590 1
* 583 1
= 7962 7963
* 590 419
= 7965 1
* 69 583
* 435 69
* 419 590
= 7969 1
* 69 435
* 419 583
= 7972 1
* 17 435
* 5 7974
* 583 419
= 1 7976
= 7976 1
* 5 17
* 435 7979
* 17 112
* 583 7981
= 7982 1
* 435 17
* 5 7984
* 583 112
* 17 7986
= 7987 70
* 1 583
= 7963 7989
spec 66 435 2989
spec 7990 17 7991
refl 7985
law 7993
subst 7988 7984 7974 7992 7994
* 5 435
* 7996 17
* 17 583
* 7998 1
* 17 7963
= 7999 8000
* 148 1
* 112 59
= 8002 8003
all 8004
spec 86 5 2989
spec 8005 435 8006
spec 8001 17 8007
* 435 5
* 8009 17
* 583 17
* 8011 112
* 1 112
= 8012 8013
spec 7990 5 7991
refl 8010
law 8016
subst 8014 8009 7996 8015 8017
= 1 8012
* 8011 1
* 583 70
= 8020 8021
* 590 5
* 8023 1
* 590 59
= 8024 8025
all 8026
spec 86 435 2989
spec 8027 5 8028
spec 8022 17 8029
subst 8019 8010 7980 8030 8017
subst 7983 8010 7997 8018 8031
subst 7983 7997 7985 8008 8032
subst 7983 7985 7975 7995 8033
= 7976 7963
= 324 8013
spec 66 17 2989
spec 8036 5 8037
refl 7968
law 8039
subst 8035 69 7979 8038 8040
subst 7978 7980 7975 8034 8041
subst 7977 7968 7975 8042 8040
* 7979 435
* 7981 1
* 17 324
= 8045 8046
spec 8005 17 8006
spec 8047 435 8048
= 7972 7989
refl 7971
law 8051
subst 8050 69 7979 8038 8052
subst 7973 8044 7975 8049 8053
subst 7973 7975 7968 8043 8054
= 1 7972
= 2139 1478
imp 8057 89
all 8058
imp 8059 89
+ 1483 583
= 17 8061
imp 8062 89
all 8063
imp 8064 89
imp 8065 89
imp 8060 8066
imp 8067 89
imp 8068 89
imp 1475 8069
imp 8070 89
imp 8071 89
imp 247 8072
imp 8073 89
imp 8074 89
all 8075
imp 8076 89
imp 8077 89
all 8078
imp 8079 89
= 6747 761
= 435 0
imp 4876 8082
* 59 794
= 8084 17
imp 8085 89
imp 999 8086
imp 8087 89
imp 8088 89
imp 2857 8089
imp 8090 89
imp 8091 89
imp 4906 8092
imp 8093 89
imp 8094 89
imp 4882 8095
imp 8096 89
imp 8097 89
all 8098
imp 8099 89
imp 8100 89
all 8101
imp 8102 89
imp 8103 89
all 8104
imp 8105 89
imp 8106 89
all 8107
imp 8108 89
imp 4881 8109
imp 8110 89
imp 8083 8111
imp 8112 89
= 583 0
imp 4947 8114
* 59 894
= 8116 17
imp 8117 89
imp 999 8118
imp 8119 89
imp 8120 89
imp 3185 8121
imp 8122 89
imp 8123 89
imp 4977 8124
imp 8125 89
imp 8126 89
imp 4953 8127
imp 8128 89
imp 8129 89
all 8130
imp 8131 89
imp 8132 89
all 8133
imp 8134 89
imp 8135 89
all 8136
imp 8137 89
imp 8138 89
all 8139
imp 8140 89
imp 4952 8141
imp 8142 89
imp 8115 8143
imp 8144 89
+ 761 435
= 8146 794
= 1097 1159
imp 8148 89
all 8149
imp 8150 89
+ 1164 590
= 17 8152
imp 8153 89
all 8154
imp 8155 89
imp 8156 89
imp 8151 8157
imp 8158 89
imp 8159 89
imp 1155 8160
imp 8161 89
imp 8162 89
imp 247 8163
imp 8164 89
imp 8165 89
all 8166
imp 8167 89
imp 8168 89
all 8169
imp 8170 89
* 324 583
= 8172 127
imp 7880 8173
imp 8080 8174
imp 8171 8175
imp 8147 8176
imp 8145 8177
= 590 0
imp 5021 8179
* 59 1035
= 8181 17
imp 8182 89
imp 999 8183
imp 8184 89
imp 8185 89
imp 3664 8186
imp 8187 89
imp 8188 89
imp 5051 8189
imp 8190 89
imp 8191 89
imp 5027 8192
imp 8193 89
imp 8194 89
all 8195
imp 8196 89
imp 8197 89
all 8198
imp 8199 89
imp 8200 89
all 8201
imp 8202 89
imp 8203 89
all 8204
imp 8205 89
imp 5026 8206
imp 8207 89
imp 8180 8208
imp 8209 89
+ 794 583
= 8211 894
= 2907 1122
imp 8213 89
all 8214
imp 8215 89
+ 1127 761
= 17 8217
imp 8218 89
all 8219
imp 8220 89
imp 8221 89
imp 8216 8222
imp 8223 89
imp 8224 89
imp 1118 8225
imp 8226 89
imp 8227 89
imp 247 8228
imp 8229 89
imp 8230 89
all 8231
imp 8232 89
imp 8233 89
all 8234
imp 8235 89
= 4012 435
imp 3969 8237
imp 1184 8238
imp 8236 8239
imp 8212 8240
imp 8210 8241
all 8242
= 5092 1035
imp 8244 89
all 8245
imp 8246 89
= 761 0
imp 8247 8248
= 3732 1156
imp 8250 89
all 8251
imp 8252 89
= 3737 1111
* 59 1156
= 8255 17
imp 8256 89
imp 999 8257
imp 8258 89
imp 8259 89
imp 3774 8260
imp 8261 89
imp 8262 89
imp 5138 8263
imp 8264 89
imp 8265 89
imp 8254 8266
imp 8267 89
imp 8268 89
all 8269
imp 8270 89
imp 8271 89
all 8272
imp 8273 89
imp 8274 89
all 8275
imp 8276 89
imp 8277 89
all 8278
imp 8279 89
imp 8253 8280
imp 8281 89
imp 8249 8282
imp 8283 89
+ 894 590
= 8285 1035
imp 3995 1186
imp 2481 8287
imp 2941 8288
imp 8286 8289
imp 8284 8290
all 8291
all 8292
+ 1120 1
= 8294 1156
imp 8295 89
all 8296
imp 8297 89
= 794 0
imp 8298 8299
+ 1156 1
= 8301 1119
imp 8302 89
all 8303
imp 8304 89
+ 1111 112
= 8306 2822
v n21
= 169 8308
imp 8309 89
all 8310
imp 8311 89
imp 8312 286
all 8313
all 8314
s 3739
* 8316 5
s 8317
= 902 8318
imp 8319 89
all 8320
imp 8321 89
* 1 8318
+ 8323 435
= 17 8324
imp 8325 89
all 8326
imp 8327 89
imp 8328 89
imp 8322 8329
imp 8330 89
imp 8331 89
imp 8315 8332
imp 8333 89
imp 8334 89
imp 247 8335
imp 8336 89
imp 8337 89
all 8338
imp 8339 89
imp 8340 89
all 8341
imp 8342 89
= 633 5113
imp 8344 89
all 8345
imp 8346 89
+ 5118 127
= 17 8348
imp 8349 89
all 8350
imp 8351 89
imp 8352 89
imp 8347 8353
imp 8354 89
imp 8355 89
imp 5110 8356
imp 8357 89
imp 8358 89
imp 247 8359
imp 8360 89
imp 8361 89
all 8362
imp 8363 89
imp 8364 89
all 8365
imp 8366 89
* 59 1119
= 8368 17
imp 8369 89
imp 999 8370
imp 8371 89
imp 8372 89
imp 8367 8373
imp 8374 89
imp 8375 89
imp 8343 8376
imp 8377 89
imp 8378 89
imp 8307 8379
imp 8380 89
imp 8381 89
all 8382
imp 8383 89
imp 8384 89
all 8385
imp 8386 89
imp 8387 89
all 8388
imp 8389 89
imp 8390 89
all 8391
imp 8392 89
imp 8305 8393
imp 8394 89
imp 8300 8395
imp 8396 89
imp 999 8085
imp 2857 8398
imp 4906 8399
imp 4882 8400
imp 8397 8401
all 8402
all 8403
all 8404
+ 2830 1
= 8406 1119
imp 8407 89
all 8408
imp 8409 89
imp 8410 1102
+ 1119 1
= 8412 1148
imp 8413 89
all 8414
imp 8415 89
+ 2822 112
= 8417 3150
v n22
= 169 8419
imp 8420 89
all 8421
imp 8422 89
imp 8423 286
all 8424
all 8425
s 5103
* 8427 5
s 8428
= 902 8429
imp 8430 89
all 8431
imp 8432 89
* 1 8429
+ 8434 435
= 17 8435
imp 8436 89
all 8437
imp 8438 89
imp 8439 89
imp 8433 8440
imp 8441 89
imp 8442 89
imp 8426 8443
imp 8444 89
imp 8445 89
imp 247 8446
imp 8447 89
imp 8448 89
all 8449
imp 8450 89
imp 8451 89
all 8452
imp 8453 89
= 633 8318
imp 8455 89
all 8456
imp 8457 89
+ 8323 127
= 17 8459
imp 8460 89
all 8461
imp 8462 89
imp 8463 89
imp 8458 8464
imp 8465 89
imp 8466 89
imp 8315 8467
imp 8468 89
imp 8469 89
imp 247 8470
imp 8471 89
imp 8472 89
all 8473
imp 8474 89
imp 8475 89
all 8476
imp 8477 89
imp 8478 1190
imp 8479 89
imp 8480 89
imp 8454 8481
imp 8482 89
imp 8483 89
imp 8418 8484
imp 8485 89
imp 8486 89
all 8487
imp 8488 89
imp 8489 89
all 8490
imp 8491 89
imp 8492 89
all 8493
imp 8494 89
imp 8495 89
all 8496
imp 8497 89
imp 8416 8498
imp 8499 89
imp 8411 8500
imp 8501 89
imp 3185 1443
imp 4977 8503
imp 4953 8504
imp 8502 8505
all 8506
all 8507
all 8508
all 8509
+ 3158 1
= 8511 583
imp 8512 89
all 8513
imp 8514 89
imp 8515 1102
= 1104 1111
imp 8517 89
all 8518
imp 8519 89
= 1109 3629
v n23
= 169 8522
imp 8523 89
all 8524
imp 8525 89
imp 8526 286
all 8527
all 8528
s 8308
* 8530 5
s 8531
= 902 8532
imp 8533 89
all 8534
imp 8535 89
* 1 8532
+ 8537 435
= 17 8538
imp 8539 89
all 8540
imp 8541 89
imp 8542 89
imp 8536 8543
imp 8544 89
imp 8545 89
imp 8529 8546
imp 8547 89
imp 8548 89
imp 247 8549
imp 8550 89
imp 8551 89
all 8552
imp 8553 89
imp 8554 89
all 8555
imp 8556 89
imp 8557 1193
imp 8558 89
imp 8559 89
imp 8521 8560
imp 8561 89
imp 8562 89
all 8563
imp 8564 89
imp 8565 89
all 8566
imp 8567 89
imp 8568 89
all 8569
imp 8570 89
imp 8571 89
all 8572
imp 8573 89
imp 8520 8574
imp 8575 89
imp 8516 8576
imp 8577 89
= 1033 1148
imp 5051 1444
imp 8579 8580
imp 8578 8581
all 8582
all 8583
all 8584
all 8585
all 8586
spec 1453 761 2989
spec 8587 590 8588
spec 8510 435 8589
spec 8405 127 8590
spec 8293 112 8591
spec 8243 17 8592
spec 8178 5 8593
mp 8113 8594 2989
mp 8081 8595 2989
mp 8080 8596 2989
mp 1796 8597 2989
mp 965 8598 2989
subst 8056 7971 112 8599 8052
subst 4828 7971 7968 8055 8600
imp 4876 8114
imp 2857 8121
imp 8603 89
imp 8604 89
imp 4906 8605
imp 8606 89
imp 8607 89
imp 4882 8608
imp 8609 89
imp 8610 89
all 8611
imp 8612 89
imp 8613 89
all 8614
imp 8615 89
imp 8616 89
all 8617
imp 8618 89
imp 8619 89
all 8620
imp 8621 89
imp 4881 8622
imp 8623 89
imp 8602 8624
imp 8625 89
imp 4947 8179
imp 3185 8186
imp 8628 89
imp 8629 89
imp 4977 8630
imp 8631 89
imp 8632 89
imp 4953 8633
imp 8634 89
imp 8635 89
all 8636
imp 8637 89
imp 8638 89
all 8639
imp 8640 89
imp 8641 89
all 8642
imp 8643 89
imp 8644 89
all 8645
imp 8646 89
imp 4952 8647
imp 8648 89
imp 8627 8649
imp 8650 89
* 324 590
= 8652 127
imp 7880 8653
imp 8080 8654
imp 8171 8655
imp 8147 8656
imp 8651 8657
imp 5021 8248
imp 3664 8260
imp 8660 89
imp 8661 89
imp 5051 8662
imp 8663 89
imp 8664 89
imp 5027 8665
imp 8666 89
imp 8667 89
all 8668
imp 8669 89
imp 8670 89
all 8671
imp 8672 89
imp 8673 89
all 8674
imp 8675 89
imp 8676 89
all 8677
imp 8678 89
imp 5026 8679
imp 8680 89
imp 8659 8681
imp 8682 89
= 1185 435
imp 3969 8684
imp 1184 8685
imp 8236 8686
imp 8212 8687
imp 8683 8688
all 8689
imp 8247 8299
imp 3774 8373
imp 8692 89
imp 8693 89
imp 5138 8694
imp 8695 89
imp 8696 89
imp 8254 8697
imp 8698 89
imp 8699 89
all 8700
imp 8701 89
imp 8702 89
all 8703
imp 8704 89
imp 8705 89
all 8706
imp 8707 89
imp 8708 89
all 8709
imp 8710 89
imp 8253 8711
imp 8712 89
imp 8691 8713
imp 8714 89
imp 3995 8085
imp 2481 8716
imp 2941 8717
imp 8286 8718
imp 8715 8719
all 8720
all 8721
= 894 0
imp 8298 8723
* 59 1148
= 8725 17
imp 8726 89
imp 999 8727
imp 8728 89
imp 8729 89
imp 8367 8730
imp 8731 89
imp 8732 89
imp 8343 8733
imp 8734 89
imp 8735 89
imp 8307 8736
imp 8737 89
imp 8738 89
all 8739
imp 8740 89
imp 8741 89
all 8742
imp 8743 89
imp 8744 89
all 8745
imp 8746 89
imp 8747 89
all 8748
imp 8749 89
imp 8305 8750
imp 8751 89
imp 8724 8752
imp 8753 89
imp 999 8117
imp 2857 8755
imp 4906 8756
imp 4882 8757
imp 8754 8758
all 8759
all 8760
all 8761
spec 8510 583 8589
spec 8762 127 8763
spec 8722 112 8764
spec 8690 17 8765
spec 8658 5 8766
mp 8626 8767 2989
mp 8081 8768 2989
mp 8080 8769 2989
mp 1796 8770 2989
mp 965 8771 2989
subst 7970 112 7968 8601 8772
* 5 7998
= 1 7969
* 7979 583
spec 8047 583 8048
* 1 590
= 7969 8778
refl 7967
law 8780
subst 8779 69 7979 8038 8781
subst 7970 8776 8774 8777 8782
subst 8775 7967 8774 8783 8781
* 583 7979
* 590 7981
= 8786 1
* 5 8011
* 590 112
* 17 8789
= 8790 70
= 7962 8778
spec 66 583 2989
spec 8792 17 8793
refl 8788
law 8795
subst 8791 8011 7998 8794 8796
* 5 583
* 8798 17
* 17 590
* 8800 1
* 17 7962
= 8801 8802
spec 8005 583 8006
spec 8803 17 8804
* 583 5
* 8806 17
* 590 17
* 8808 112
= 8809 8013
spec 8792 5 8793
refl 8807
law 8812
subst 8810 8806 8798 8811 8813
= 1 8809
* 8808 1
* 590 70
= 8816 8817
* 761 5
* 8819 1
* 761 59
= 8820 8821
all 8822
spec 86 583 2989
spec 8823 5 8824
spec 8818 17 8825
subst 8815 8807 8785 8826 8813
subst 8787 8807 8799 8814 8827
subst 8787 8799 8788 8805 8828
subst 8787 8788 8774 8797 8829
= 7965 7962
* 583 69
refl 8832
law 8833
subst 8831 69 7979 8038 8834
subst 7966 8785 8774 8830 8835
subst 7966 8774 7967 8784 8836
subst 7966 7967 7968 8773 8837
subst 7964 69 193 2989 8838
mp 7949 7961 8839
mp 7946 2989 8840
intro 8841
gen 8842
mp 7888 7945 8843
intro 8844
dne 8845
mp 7885 2989 8846
intro 8847
gen 8848
mp 3342 3343 8849
intro 8850
dne 8851
mp 7884 2989 8852
intro 8853
gen 8854
mp 7882 7883 8855
intro 8856
dne 8857
mp 4827 2989 8858
intro 8859
gen 8860
mp 7882 7883 8861
intro 8862
dne 8863
mp 37 2989 8864
intro 8865
gen 8866
mp 1769 6607 8867
intro 8868
dne 8869
mp 104 2989 8870
intro 8871
spec 7471 1 7472
mp 1765 8873 2989
mp 1869 8874 2989
subst 4009 1 0 8875 4121
subst 2807 0 1 8876 7475
mp 104 2989 8877
intro 8878
mp 6586 8872 8879
intro 8880
dne 8881
intro 8882
intro 8883
gen 8884
gen 8885
gen 8886
gen 8887
mp 1875 7856 8888
intro 8889
mp 1732 2989 2989
intro 8891
intro 8892
mp 1755 2989 8893
intro 8894
dne 8895
mp 1731 8896 2989
intro 8897
intro 8898
gen 8899
gen 8900
gen 8901
mp 1761 8890 8902
intro 8903
imp 1368 315
all 8905
imp 1726 8906
all 8907
imp 1341 315
all 8909
ind 1726
spec 1343 1 2989
mp 1341 8912 2989
subst 4009 1 51 8913 4121
spec 306 0 2989
subst 315 51 1 8914 8915
intro 8916
gen 8917
mp 8910 8911 8918
= 169 938
imp 8920 89
all 8921
imp 8922 89
imp 8923 286
all 8924
all 8925
* 1643 5
s 8927
= 736 8928
imp 8929 89
all 8930
imp 8931 89
* 1 8928
+ 8933 112
= 17 8934
imp 8935 89
all 8936
imp 8937 89
imp 8938 89
imp 8932 8939
imp 8940 89
imp 8941 89
imp 8926 8942
imp 8943 89
imp 8944 89
imp 247 8945
imp 8946 89
imp 8947 89
all 8948
imp 8949 89
imp 8950 89
all 8951
imp 8952 89
= 5 374
imp 8954 89
imp 999 8955
imp 8956 89
imp 8957 89
all 8958
imp 8959 89
imp 8953 8960
spec 1412 5 2989
spec 8961 1 8962
mp 1368 8963 2989
subst 3921 5 1403 2989 4005
= 302 369
imp 8966 89
all 8967
imp 8968 89
= 302 632
imp 8970 89
all 8971
imp 8972 89
= 302 639
imp 8974 89
all 8975
imp 8976 89
imp 315 8977
imp 8973 8978
spec 322 168 2989
spec 8979 1 8980
spec 306 17 2989
mp 8969 8981 8982
imp 999 315
spec 8984 1 2989
mp 1402 8985 2989
mp 315 8983 8986
subst 315 1403 5 8965 8987
intro 8988
mp 1404 2989 2989
intro 8990
intro 8991
mp 1406 2989 8992
intro 8993
dne 8994
mp 1404 8989 8995
intro 8996
mp 1402 2989 2989
intro 8998
intro 8999
mp 1406 2989 9000
intro 9001
dne 9002
mp 1402 8997 9003
intro 9004
mp 1407 9005 2989
mp 311 2989 9006
intro 9007
gen 9008
mp 1409 8964 9009
intro 9010
dne 9011
intro 9012
gen 9013
intro 9014
gen 9015
mp 8908 8919 9016
mp 1727 8904 9017
intro 9018
imp 6739 5981
imp 6215 5993
imp 9021 89
imp 9022 89
imp 5926 9023
imp 9024 89
imp 9025 89
imp 6746 9026
imp 9027 89
imp 9028 89
all 9029
imp 9030 89
imp 9031 89
all 9032
imp 9033 89
imp 9034 89
all 9035
imp 9036 89
imp 9037 89
all 9038
imp 9039 89
imp 6745 9040
imp 9041 89
imp 9020 9042
imp 9043 89
= 2269 0
imp 6863 9045
* 59 2434
= 9047 17
imp 9048 89
imp 999 9049
imp 9050 89
imp 9051 89
imp 6835 9052
imp 9053 89
imp 9054 89
imp 6286 9055
imp 9056 89
imp 9057 89
imp 6869 9058
imp 9059 89
imp 9060 89
all 9061
imp 9062 89
imp 9063 89
all 9064
imp 9065 89
imp 9066 89
all 9067
imp 9068 89
imp 9069 89
all 9070
imp 9071 89
imp 6868 9072
imp 9073 89
imp 9046 9074
imp 9075 89
imp 6958 5600
* 59 2429
= 9078 17
imp 9079 89
imp 999 9080
imp 9081 89
imp 9082 89
imp 6930 9083
imp 9084 89
imp 9085 89
imp 6418 9086
imp 9087 89
imp 9088 89
imp 6964 9089
imp 9090 89
imp 9091 89
all 9092
imp 9093 89
imp 9094 89
all 9095
imp 9096 89
imp 9097 89
all 9098
imp 9099 89
imp 9100 89
all 9101
imp 9102 89
imp 6963 9103
imp 9104 89
imp 9077 9105
imp 9106 89
* 634 1
* 973 9108
* 9109 892
* 938 17
= 9110 9111
* 903 112
s 9113
+ 9114 1
= 9115 6492
imp 9116 89
all 9117
imp 9118 89
+ 6497 9113
= 17 9120
imp 9121 89
all 9122
imp 9123 89
imp 9124 89
imp 9119 9125
imp 9126 89
imp 9127 89
imp 6490 9128
imp 9129 89
imp 9130 89
imp 247 9131
imp 9132 89
imp 9133 89
all 9134
imp 9135 89
imp 9136 89
all 9137
imp 9138 89
* 1043 127
s 9140
+ 9141 1
= 9142 1923
imp 9143 89
all 9144
imp 9145 89
+ 1928 9140
= 17 9147
imp 9148 89
all 9149
imp 9150 89
imp 9151 89
imp 9146 9152
imp 9153 89
imp 9154 89
imp 1920 9155
imp 9156 89
imp 9157 89
imp 247 9158
imp 9159 89
imp 9160 89
all 9161
imp 9162 89
imp 9163 89
all 9164
imp 9165 89
* 1511 435
s 9167
+ 9168 1
= 9169 1589
imp 9170 89
all 9171
imp 9172 89
+ 1594 9167
= 17 9174
imp 9175 89
all 9176
imp 9177 89
imp 9178 89
imp 9173 9179
imp 9180 89
imp 9181 89
imp 1586 9182
imp 9183 89
imp 9184 89
imp 247 9185
imp 9186 89
imp 9187 89
all 9188
imp 9189 89
imp 9190 89
all 9191
imp 9192 89
+ 844 634
= 9194 938
+ 938 844
= 9196 903
* 1476 583
s 9198
+ 9199 1
= 9200 1660
imp 9201 89
all 9202
imp 9203 89
+ 1665 9198
= 17 9205
imp 9206 89
all 9207
imp 9208 89
imp 9209 89
imp 9204 9210
imp 9211 89
imp 9212 89
imp 1657 9213
imp 9214 89
imp 9215 89
imp 247 9216
imp 9217 89
imp 9218 89
all 9219
imp 9220 89
imp 9221 89
all 9222
imp 9223 89
= 736 1923
imp 9225 89
all 9226
imp 9227 89
+ 1928 112
= 17 9229
imp 9230 89
all 9231
imp 9232 89
imp 9233 89
imp 9228 9234
imp 9235 89
imp 9236 89
imp 1920 9237
imp 9238 89
imp 9239 89
imp 247 9240
imp 9241 89
imp 9242 89
all 9243
imp 9244 89
imp 9245 89
all 9246
imp 9247 89
* 9111 1
* 9249 1686
= 9250 9113
= 7057 903
imp 9252 89
all 9253
imp 9254 89
= 1686 0
imp 9255 9256
= 2907 1043
imp 9258 89
all 9259
imp 9260 89
+ 1476 112
= 9262 1157
= 633 6393
imp 9264 89
all 9265
imp 9266 89
+ 6398 127
= 17 9268
imp 9269 89
all 9270
imp 9271 89
imp 9272 89
imp 9267 9273
imp 9274 89
imp 9275 89
imp 6390 9276
imp 9277 89
imp 9278 89
imp 247 9279
imp 9280 89
imp 9281 89
all 9282
imp 9283 89
imp 9284 89
all 9285
imp 9286 89
* 59 3013
= 9288 17
imp 9289 89
imp 999 9290
imp 9291 89
imp 9292 89
imp 9287 9293
imp 9294 89
imp 9295 89
imp 7102 9296
imp 9297 89
imp 9298 89
imp 9263 9299
imp 9300 89
imp 9301 89
all 9302
imp 9303 89
imp 9304 89
all 9305
imp 9306 89
imp 9307 89
all 9308
imp 9309 89
imp 9310 89
all 9311
imp 9312 89
imp 9261 9313
imp 9314 89
imp 9257 9315
imp 9316 89
imp 9251 9317
imp 9248 9318
imp 9193 9319
imp 9224 9320
imp 9197 9321
+ 903 938
= 9323 1043
* 1157 590
s 9325
+ 9326 1
= 9327 5901
imp 9328 89
all 9329
imp 9330 89
+ 5906 9325
= 17 9332
imp 9333 89
all 9334
imp 9335 89
imp 9336 89
imp 9331 9337
imp 9338 89
imp 9339 89
imp 5898 9340
imp 9341 89
imp 9342 89
imp 247 9343
imp 9344 89
imp 9345 89
all 9346
imp 9347 89
imp 9348 89
all 9349
imp 9350 89
= 736 1589
imp 9352 89
all 9353
imp 9354 89
+ 1594 112
= 17 9356
imp 9357 89
all 9358
imp 9359 89
imp 9360 89
imp 9355 9361
imp 9362 89
imp 9363 89
imp 1586 9364
imp 9365 89
imp 9366 89
imp 247 9367
imp 9368 89
imp 9369 89
all 9370
imp 9371 89
imp 9372 89
all 9373
imp 9374 89
= 5988 9140
+ 1587 1
= 9377 1043
imp 9378 89
all 9379
imp 9380 89
= 2523 0
imp 9381 9382
= 4872 1511
imp 9384 89
all 9385
imp 9386 89
+ 1157 112
= 9388 1120
= 169 5111
imp 9390 89
all 9391
imp 9392 89
imp 9393 286
all 9394
all 9395
s 3637
* 9397 5
s 9398
= 902 9399
imp 9400 89
all 9401
imp 9402 89
* 1 9399
+ 9404 435
= 17 9405
imp 9406 89
all 9407
imp 9408 89
imp 9409 89
imp 9403 9410
imp 9411 89
imp 9412 89
imp 9396 9413
imp 9414 89
imp 9415 89
imp 247 9416
imp 9417 89
imp 9418 89
all 9419
imp 9420 89
imp 9421 89
all 9422
imp 9423 89
= 633 7077
imp 9425 89
all 9426
imp 9427 89
+ 7082 127
= 17 9429
imp 9430 89
all 9431
imp 9432 89
imp 9433 89
imp 9428 9434
imp 9435 89
imp 9436 89
imp 7074 9437
imp 9438 89
imp 9439 89
imp 247 9440
imp 9441 89
imp 9442 89
all 9443
imp 9444 89
imp 9445 89
all 9446
imp 9447 89
* 59 3123
= 9449 17
imp 9450 89
imp 999 9451
imp 9452 89
imp 9453 89
imp 9448 9454
imp 9455 89
imp 9456 89
imp 9424 9457
imp 9458 89
imp 9459 89
imp 9389 9460
imp 9461 89
imp 9462 89
all 9463
imp 9464 89
imp 9465 89
all 9466
imp 9467 89
imp 9468 89
all 9469
imp 9470 89
imp 9471 89
all 9472
imp 9473 89
imp 9387 9474
imp 9475 89
imp 9383 9476
imp 9477 89
imp 9376 9478
imp 9375 9479
imp 6215 9480
imp 9351 9481
imp 9324 9482
all 9483
+ 1043 903
= 9485 1511
= 736 1660
imp 9487 89
all 9488
imp 9489 89
+ 1665 112
= 17 9491
imp 9492 89
all 9493
imp 9494 89
imp 9495 89
imp 9490 9496
imp 9497 89
imp 9498 89
imp 1657 9499
imp 9500 89
imp 9501 89
imp 247 9502
imp 9503 89
imp 9504 89
all 9505
imp 9506 89
imp 9507 89
all 9508
imp 9509 89
+ 1658 1
= 9511 1511
imp 9512 89
all 9513
imp 9514 89
= 2434 0
imp 9515 9516
= 4943 1476
imp 9518 89
all 9519
imp 9520 89
+ 1120 112
= 9522 2830
= 169 8316
imp 9524 89
all 9525
imp 9526 89
imp 9527 286
all 9528
all 9529
s 3747
* 9531 5
s 9532
= 902 9533
imp 9534 89
all 9535
imp 9536 89
* 1 9533
+ 9538 435
= 17 9539
imp 9540 89
all 9541
imp 9542 89
imp 9543 89
imp 9537 9544
imp 9545 89
imp 9546 89
imp 9530 9547
imp 9548 89
imp 9549 89
imp 247 9550
imp 9551 89
imp 9552 89
all 9553
imp 9554 89
imp 9555 89
all 9556
imp 9557 89
= 633 9399
imp 9559 89
all 9560
imp 9561 89
+ 9404 127
= 17 9563
imp 9564 89
all 9565
imp 9566 89
imp 9567 89
imp 9562 9568
imp 9569 89
imp 9570 89
imp 9396 9571
imp 9572 89
imp 9573 89
imp 247 9574
imp 9575 89
imp 9576 89
all 9577
imp 9578 89
imp 9579 89
all 9580
imp 9581 89
* 59 3602
= 9583 17
imp 9584 89
imp 999 9585
imp 9586 89
imp 9587 89
imp 9582 9588
imp 9589 89
imp 9590 89
imp 9558 9591
imp 9592 89
imp 9593 89
imp 9523 9594
imp 9595 89
imp 9596 89
all 9597
imp 9598 89
imp 9599 89
all 9600
imp 9601 89
imp 9602 89
all 9603
imp 9604 89
imp 9605 89
all 9606
imp 9607 89
imp 9521 9608
imp 9609 89
imp 9517 9610
imp 9611 89
imp 9048 9612
imp 9510 9613
imp 6835 9614
imp 6286 9615
imp 9486 9616
all 9617
all 9618
+ 5899 1
= 9620 1476
imp 9621 89
all 9622
imp 9623 89
= 2429 0
imp 9624 9625
= 5017 1157
imp 9627 89
all 9628
imp 9629 89
+ 2830 112
= 9631 3158
= 169 8427
imp 9633 89
all 9634
imp 9635 89
imp 9636 286
all 9637
all 9638
s 5111
* 9640 5
s 9641
= 902 9642
imp 9643 89
all 9644
imp 9645 89
* 1 9642
+ 9647 435
= 17 9648
imp 9649 89
all 9650
imp 9651 89
imp 9652 89
imp 9646 9653
imp 9654 89
imp 9655 89
imp 9639 9656
imp 9657 89
imp 9658 89
imp 247 9659
imp 9660 89
imp 9661 89
all 9662
imp 9663 89
imp 9664 89
all 9665
imp 9666 89
= 633 9533
imp 9668 89
all 9669
imp 9670 89
+ 9538 127
= 17 9672
imp 9673 89
all 9674
imp 9675 89
imp 9676 89
imp 9671 9677
imp 9678 89
imp 9679 89
imp 9530 9680
imp 9681 89
imp 9682 89
imp 247 9683
imp 9684 89
imp 9685 89
all 9686
imp 9687 89
imp 9688 89
all 9689
imp 9690 89
* 59 3712
= 9692 17
imp 9693 89
imp 999 9694
imp 9695 89
imp 9696 89
imp 9691 9697
imp 9698 89
imp 9699 89
imp 9667 9700
imp 9701 89
imp 9702 89
imp 9632 9703
imp 9704 89
imp 9705 89
all 9706
imp 9707 89
imp 9708 89
all 9709
imp 9710 89
imp 9711 89
all 9712
imp 9713 89
imp 9714 89
all 9715
imp 9716 89
imp 9630 9717
imp 9718 89
imp 9626 9719
imp 9720 89
imp 9079 9721
imp 999 9722
imp 6930 9723
imp 6418 9724
imp 6964 9725
all 9726
all 9727
all 9728
+ 6259 1
= 9730 1157
imp 9731 89
all 9732
imp 9733 89
imp 9734 1102
= 5092 1120
imp 9736 89
all 9737
imp 9738 89
+ 3158 112
= 9740 3637
= 169 8530
imp 9742 89
all 9743
imp 9744 89
imp 9745 286
all 9746
all 9747
s 8316
* 9749 5
s 9750
= 902 9751
imp 9752 89
all 9753
imp 9754 89
* 1 9751
+ 9756 435
= 17 9757
imp 9758 89
all 9759
imp 9760 89
imp 9761 89
imp 9755 9762
imp 9763 89
imp 9764 89
imp 9748 9765
imp 9766 89
imp 9767 89
imp 247 9768
imp 9769 89
imp 9770 89
all 9771
imp 9772 89
imp 9773 89
all 9774
imp 9775 89
= 633 9642
imp 9777 89
all 9778
imp 9779 89
+ 9647 127
= 17 9781
imp 9782 89
all 9783
imp 9784 89
imp 9785 89
imp 9780 9786
imp 9787 89
imp 9788 89
imp 9639 9789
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
imp 9800 1190
imp 9801 89
imp 9802 89
imp 9776 9803
imp 9804 89
imp 9805 89
imp 9741 9806
imp 9807 89
imp 9808 89
all 9809
imp 9810 89
imp 9811 89
all 9812
imp 9813 89
imp 9814 89
all 9815
imp 9816 89
imp 9817 89
all 9818
imp 9819 89
imp 9739 9820
imp 9821 89
imp 9735 9822
imp 9823 89
imp 1096 9824
imp 999 9825
imp 9287 9826
imp 7102 9827
imp 9263 9828
all 9829
all 9830
all 9831
all 9832
= 1033 1120
+ 6391 1
= 9835 583
imp 9836 89
all 9837
imp 9838 89
imp 9839 1102
= 1104 2830
imp 9841 89
all 9842
imp 9843 89
= 1109 3747
s 8419
= 169 9846
imp 9847 89
all 9848
imp 9849 89
imp 9850 286
all 9851
all 9852
s 8427
* 9854 5
s 9855
= 902 9856
imp 9857 89
all 9858
imp 9859 89
* 1 9856
+ 9861 435
= 17 9862
imp 9863 89
all 9864
imp 9865 89
imp 9866 89
imp 9860 9867
imp 9868 89
imp 9869 89
imp 9853 9870
imp 9871 89
imp 9872 89
imp 247 9873
imp 9874 89
imp 9875 89
all 9876
imp 9877 89
imp 9878 89
all 9879
imp 9880 89
imp 9881 1193
imp 9882 89
imp 9883 89
imp 9845 9884
imp 9885 89
imp 9886 89
all 9887
imp 9888 89
imp 9889 89
all 9890
imp 9891 89
imp 9892 89
all 9893
imp 9894 89
imp 9895 89
all 9896
imp 9897 89
imp 9844 9898
imp 9899 89
imp 9840 9900
imp 9901 89
imp 1096 9902
imp 999 9903
imp 1094 9904
imp 9424 9905
imp 9834 9906
all 9907
all 9908
all 9909
all 9910
all 9911
spec 1225 938 2989
spec 9912 844 9913
spec 9833 892 9914
spec 9729 634 9915
spec 9619 9111 9916
spec 9484 973 9917
spec 9322 9108 9918
= 9196 1
+ 844 435
s 9921
+ 938 583
s 9923
= 9924 193
refl 9922
law 9926
subst 9925 9921 590 2989 9927
+ 435 583
+ 51 9929
+ 51 9930
= 1 9924
= 9924 1
+ 9930 51
+ 583 590
+ 51 9935
+ 9936 51
= 9937 1
+ 9929 51
+ 51 9939
+ 9935 51
+ 51 9941
= 9942 302
= 9941 1
+ 51 583
+ 435 9945
+ 583 302
+ 51 1104
= 9947 9948
+ 590 8
+ 5 2451
= 9950 9951
all 9952
spec 34 435 2989
spec 9953 51 9954
spec 9949 583 9955
+ 583 51
+ 435 9957
+ 590 51
+ 583 9959
= 9960 1104
+ 1 590
= 2451 9962
spec 15 583 2989
spec 9963 51 9964
refl 9958
law 9966
subst 9961 9957 9945 9965 9967
+ 9935 1
+ 583 2451
= 9969 9970
+ 590 5
+ 9972 1
= 9973 9950
all 9974
spec 23 435 2989
spec 9975 583 9976
spec 9971 51 9977
subst 9944 9958 9946 9968 9978
subst 9944 9946 9930 9956 9979
refl 9940
law 9981
subst 9943 9939 9930 9980 9982
+ 9936 1
+ 51 9969
= 9984 9985
+ 4481 1
+ 51 8
= 9987 9988
all 9989
spec 23 51 2989
spec 9990 9929 9991
spec 9986 51 9992
subst 9938 9940 9931 9983 9993
s 9930
= 1 9937
+ 9930 0
s 9997
+ 9936 0
s 9999
= 10000 193
add0 9930
law 10002
refl 9998
law 10004
subst 10001 9997 9930 10003 10005
addS 9930 0
law 10007
subst 9938 9998 9995 10006 10008
refl 9934
law 10010
subst 9996 9934 9995 10009 10011
= 9923 1
+ 9945 435
+ 51 590
+ 10015 583
= 10016 1
+ 51 2523
+ 51 2434
= 10019 302
spec 9963 435 9964
refl 10018
law 10022
subst 10020 2523 9929 10021 10023
+ 10015 1
+ 51 2451
= 10025 10026
spec 9990 583 9991
spec 10027 435 10028
subst 10017 10018 9930 10024 10029
+ 1 583
= 9923 10031
= 938 1
= 1 9959
= 9959 1
+ 583 0
s 10036
+ 590 0
s 10038
= 10039 193
add0 583
law 10041
refl 10037
law 10043
subst 10040 10036 583 10042 10044
addS 583 0
law 10046
subst 10035 10037 844 10045 10047
refl 9957
law 10049
subst 10034 9957 844 10048 10050
subst 10033 9957 9945 9965 10051
refl 9921
law 10053
subst 10032 844 9945 10052 10054
subst 10013 10014 9930 10030 10055
subst 9925 9921 9930 10056 9927
subst 9933 9995 9934 10012 10057
subst 9933 9934 9931 9994 10058
subst 9932 9922 9931 10059 9927
+ 51 435
+ 9945 10061
+ 10015 9945
= 10063 1
+ 583 10061
+ 51 10065
+ 590 9945
+ 51 10067
= 10068 302
= 10067 1
+ 590 302
= 10071 10026
+ 761 8
+ 5 2815
= 10073 10074
all 10075
spec 34 583 2989
spec 10076 51 10077
spec 10072 435 10078
subst 10070 10018 9930 10024 10079
refl 10066
law 10081
subst 10069 10065 9930 10080 10082
spec 10027 10061 10028
subst 10064 10066 9931 10083 10084
+ 9945 634
+ 10015 844
= 10087 10025
= 844 1
+ 435 51
= 1104 10031
spec 15 435 2989
spec 10091 51 10092
= 1 9957
= 9957 1
+ 435 0
s 10096
= 10037 193
add0 435
law 10099
refl 10097
law 10101
subst 10098 10096 435 10100 10102
addS 435 0
law 10104
subst 10095 10097 634 10103 10105
refl 10090
law 10107
subst 10094 10090 634 10106 10108
subst 10089 10090 10061 10093 10109
refl 10086
law 10111
subst 10088 634 10061 10110 10112
+ 1 844
= 9196 10114
refl 9194
law 10116
subst 10115 844 9945 10052 10117
subst 9920 10086 10062 10113 10118
subst 9920 10062 9931 10085 10119
subst 9920 9931 9922 10060 10120
subst 9920 9922 938 9928 10121
mp 9195 9919 10122
= 736 1478
imp 10124 89
all 10125
imp 10126 89
+ 1483 112
= 17 10128
imp 10129 89
all 10130
imp 10131 89
imp 10132 89
imp 10127 10133
imp 10134 89
imp 10135 89
imp 1475 10136
imp 10137 89
imp 10138 89
imp 247 10139
imp 10140 89
imp 10141 89
all 10142
imp 10143 89
imp 10144 89
all 10145
imp 10146 89
* 1476 112
s 10148
+ 10149 1
= 10150 1660
imp 10151 89
all 10152
imp 10153 89
+ 1665 10148
= 17 10155
imp 10156 89
all 10157
imp 10158 89
imp 10159 89
imp 10154 10160
imp 10161 89
imp 10162 89
imp 1657 10163
imp 10164 89
imp 10165 89
imp 247 10166
imp 10167 89
imp 10168 89
all 10169
imp 10170 89
imp 10171 89
all 10172
imp 10173 89
imp 10147 10174
spec 884 590 2989
spec 10175 17 10176
mp 1796 10177 2989
mp 9193 10123 10178
* 1511 112
s 10180
+ 10181 1
= 10182 1589
imp 10183 89
all 10184
imp 10185 89
+ 1594 10180
= 17 10187
imp 10188 89
all 10189
imp 10190 89
imp 10191 89
imp 10186 10192
imp 10193 89
imp 10194 89
imp 1586 10195
imp 10196 89
imp 10197 89
imp 247 10198
imp 10199 89
imp 10200 89
all 10201
imp 10202 89
imp 10203 89
all 10204
imp 10205 89
imp 3995 10206
spec 884 583 2989
spec 10207 5 10208
mp 1820 10209 2989
mp 9166 10179 10210
* 1043 112
s 10212
+ 10213 1
= 10214 1923
imp 10215 89
all 10216
imp 10217 89
+ 1928 10212
= 17 10219
imp 10220 89
all 10221
imp 10222 89
imp 10223 89
imp 10218 10224
imp 10225 89
imp 10226 89
imp 1920 10227
imp 10228 89
imp 10229 89
imp 247 10230
imp 10231 89
imp 10232 89
all 10233
imp 10234 89
imp 10235 89
all 10236
imp 10237 89
imp 3969 10238
spec 884 435 2989
spec 10239 1 10240
mp 7880 10241 2989
mp 9139 10211 10242
* 9111 973
* 10244 1686
= 10245 1
* 5 9108
* 10247 127
* 844 10248
* 973 1
* 10250 112
* 634 10251
+ 10249 10252
* 17 973
* 10254 435
* 938 10255
* 9111 5
* 10257 127
* 844 10258
+ 10256 10259
= 10260 1
* 844 17
* 634 17
+ 10262 10263
* 938 112
* 844 112
+ 10265 10266
* 193 112
= 10267 10268
= 1 761
= 1 9923
subst 10271 9921 590 2989 10054
refl 590
law 10273
subst 10270 590 9921 10272 10274
= 10267 1
+ 7974 7998
+ 17 10277
+ 17 10278
* 9922 17
* 9924 112
= 1 10281
= 10281 1
* 9931 17
+ 51 9936
* 10285 112
= 10286 1
* 51 17
* 9930 17
+ 10288 10289
* 51 112
* 9936 112
+ 10291 10292
= 10293 1
+ 17 10289
+ 112 10292
= 10296 113
= 10292 1
* 9929 17
+ 10288 10299
* 9935 112
+ 10291 10301
= 10302 1
+ 17 10299
+ 112 10301
= 10305 113
= 10301 1
+ 7984 8011
+ 7986 8789
= 10309 1
+ 7974 8011
* 112 583
+ 10312 8789
+ 10312 1
= 10313 10314
refl 10311
law 10316
subst 10315 8011 7998 8794 10317
+ 1 8789
= 10309 10319
refl 10308
law 10321
subst 10320 7984 7974 7992 10322
subst 10310 10311 10277 10318 10323
* 9935 1
+ 7963 7962
= 10325 10326
* 9972 1
+ 7962 59
= 10328 10329
all 10330
spec 80 435 2989
spec 10331 583 10332
spec 10327 17 10333
subst 10307 10308 10277 10324 10334
refl 10304
law 10336
subst 10306 10299 10277 10335 10337
+ 1 10301
= 10302 10339
spec 56 17 2989
refl 10300
law 10342
subst 10340 10288 17 10341 10343
subst 10303 10304 10278 10338 10344
* 9936 1
+ 55 10325
= 10346 10347
* 4481 1
+ 55 59
= 10349 10350
all 10351
spec 80 51 2989
spec 10352 9929 10353
spec 10348 17 10354
subst 10298 10300 10278 10345 10355
refl 10295
law 10357
subst 10297 10289 10278 10356 10358
+ 1 10292
= 10293 10360
refl 10290
law 10362
subst 10361 10288 17 10341 10363
subst 10294 10295 10279 10359 10364
* 10285 1
+ 55 10346
= 10366 10367
spec 10352 9930 10353
spec 10368 17 10369
subst 10287 10290 10279 10365 10370
= 10281 8013
refl 10280
law 10373
subst 10372 9922 9931 10059 10374
subst 10283 10284 10279 10371 10375
subst 10282 10280 10279 10376 10374
+ 17 7998
+ 17 7974
+ 10378 10379
* 112 590
+ 112 10381
+ 112 10312
+ 10382 10383
= 10384 1
+ 7998 10379
+ 17 10386
+ 10381 10383
+ 112 10388
= 10389 113
= 10388 1
+ 7998 7974
+ 17 10392
+ 10381 10312
+ 112 10394
= 10395 113
+ 10381 1
+ 1 10381
= 10397 10398
spec 15 7998 2989
spec 10399 7974 10400
refl 10393
law 10402
subst 10396 10392 10277 10401 10403
+ 10381 113
+ 112 10397
= 10405 10406
* 127 761
+ 10408 8
+ 10408 1
+ 5 10410
= 10409 10411
all 10412
spec 34 7998 2989
spec 10413 17 10414
spec 10407 7974 10415
subst 10391 10393 10278 10404 10416
refl 10387
law 10418
subst 10390 10386 10278 10417 10419
+ 10382 1
= 10421 10406
+ 127 5
+ 10423 1
+ 127 8
= 10424 10425
all 10426
spec 23 17 2989
spec 10427 7998 10428
spec 10422 10379 10429
subst 10385 10387 10279 10420 10430
+ 10378 10263
+ 10382 10266
= 10433 10421
= 10266 1
* 10061 17
* 9945 112
= 10437 1
+ 10288 7984
+ 10291 7986
= 10440 1
+ 17 7984
+ 112 7986
= 10443 113
refl 10442
law 10445
subst 10444 7984 7974 7992 10446
+ 1 7986
= 10440 10448
refl 10439
law 10450
subst 10449 10288 17 10341 10451
subst 10441 10442 10379 10447 10452
* 9945 1
+ 55 7963
= 10454 10455
spec 10352 435 10353
spec 10456 17 10457
subst 10438 10439 10379 10453 10458
= 10266 8013
refl 10263
law 10461
subst 10460 634 10061 10110 10462
subst 10435 10436 10379 10459 10463
refl 10432
law 10465
subst 10434 10263 10379 10464 10466
+ 1 10266
= 10267 10468
= 10265 1
* 9945 17
* 10015 112
= 10472 1
+ 10288 8011
+ 10291 8789
= 10475 1
+ 17 8011
+ 112 8789
= 10478 113
refl 10477
law 10480
subst 10479 8011 7998 8794 10481
= 10475 10319
refl 10474
law 10484
subst 10483 10288 17 10341 10485
subst 10476 10477 10378 10482 10486
* 10015 1
+ 55 7962
= 10488 10489
spec 10352 583 10353
spec 10490 17 10491
subst 10473 10474 10378 10487 10492
= 10265 8013
refl 10262
law 10495
subst 10494 844 9945 10052 10496
subst 10470 10471 10378 10493 10497
refl 10264
law 10499
subst 10469 10262 10378 10498 10500
subst 10276 10432 10380 10467 10501
subst 10276 10380 10279 10431 10502
subst 10276 10279 10280 10377 10503
subst 10269 9921 590 10275 10504
* 938 1
+ 10506 10259
= 10507 10267
= 1 10255
+ 583 634
= 10510 590
imp 4833 1102
imp 2941 7753
imp 10513 89
imp 10514 89
imp 4839 10515
imp 10516 89
imp 10517 89
all 10518
imp 10519 89
imp 10520 89
all 10521
imp 10522 89
imp 10523 89
all 10524
imp 10525 89
imp 10526 89
all 10527
imp 10528 89
imp 4838 10529
imp 10530 89
imp 10512 10531
imp 10532 89
+ 590 844
= 10534 761
* 70 435
= 10536 112
imp 9248 10537
imp 1796 10538
imp 8080 10539
imp 10535 10540
imp 8113 10541
+ 761 938
= 10543 794
= 2353 127
imp 9375 10545
imp 2199 10546
imp 8171 10547
imp 10544 10548
imp 8145 10549
all 10550
+ 794 903
= 10552 894
imp 9510 4013
imp 1184 10554
imp 1147 10555
imp 10553 10556
imp 8210 10557
all 10558
all 10559
imp 999 1186
imp 2481 10561
imp 2941 10562
imp 4839 10563
imp 8284 10564
all 10565
all 10566
all 10567
imp 8298 1102
imp 8367 1190
imp 10570 89
imp 10571 89
imp 8343 10572
imp 10573 89
imp 10574 89
imp 8307 10575
imp 10576 89
imp 10577 89
all 10578
imp 10579 89
imp 10580 89
all 10581
imp 10582 89
imp 10583 89
all 10584
imp 10585 89
imp 10586 89
all 10587
imp 10588 89
imp 8305 10589
imp 10590 89
imp 10569 10591
imp 10592 89
imp 2857 1443
imp 4906 10594
imp 4882 10595
imp 10593 10596
all 10597
all 10598
all 10599
all 10600
= 8406 583
imp 10602 89
all 10603
imp 10604 89
imp 10605 1102
= 1104 1148
imp 10607 89
all 10608
imp 10609 89
= 1109 3150
imp 8454 1193
imp 10612 89
imp 10613 89
imp 10611 10614
imp 10615 89
imp 10616 89
all 10617
imp 10618 89
imp 10619 89
all 10620
imp 10621 89
imp 10622 89
all 10623
imp 10624 89
imp 10625 89
all 10626
imp 10627 89
imp 10610 10628
imp 10629 89
imp 10606 10630
imp 10631 89
= 1033 1119
imp 4977 1444
imp 10633 10634
imp 10632 10635
all 10636
all 10637
all 10638
all 10639
all 10640
spec 1453 590 2989
spec 10641 583 10642
spec 10601 127 10643
spec 10568 634 10644
spec 10560 17 10645
spec 10551 5 10646
spec 10542 9108 10647
mp 10533 10648 2989
= 10534 1
subst 10271 9921 9930 10056 10054
= 10534 2451
refl 10510
law 10653
subst 10652 634 10061 10110 10654
subst 10650 10065 9930 10080 10655
subst 10650 9930 9921 10651 10656
subst 10650 9921 590 2989 10657
mp 10511 10649 10658
mp 1796 10659 2989
mp 1820 10660 2989
mp 9139 10661 10242
refl 10248
law 10663
subst 10509 10248 17 10662 10664
* 844 1
+ 10265 10666
= 10667 10267
= 1 10258
= 9921 590
imp 6903 4010
imp 6930 4017
imp 10672 89
imp 10673 89
imp 2941 10674
imp 10675 89
imp 10676 89
imp 6906 10677
imp 10678 89
imp 10679 89
all 10680
imp 10681 89
imp 10682 89
all 10683
imp 10684 89
imp 10685 89
all 10686
imp 10687 89
imp 10688 89
all 10689
imp 10690 89
imp 2813 10691
imp 10692 89
imp 10671 10693
imp 10694 89
= 4872 903
imp 10696 89
all 10697
imp 10698 89
imp 10699 1102
= 2907 794
imp 10701 89
all 10702
imp 10703 89
= 9262 1156
imp 9287 1190
imp 10706 89
imp 10707 89
imp 4906 10708
imp 10709 89
imp 10710 89
imp 10705 10711
imp 10712 89
imp 10713 89
all 10714
imp 10715 89
imp 10716 89
all 10717
imp 10718 89
imp 10719 89
all 10720
imp 10721 89
imp 10722 89
all 10723
imp 10724 89
imp 10704 10725
imp 10726 89
imp 10700 10727
imp 10728 89
= 9923 761
* 9249 127
= 10731 112
imp 3969 10732
imp 9193 10733
imp 8080 10734
imp 10730 10735
imp 10729 10736
= 4943 1043
imp 10738 89
all 10739
imp 10740 89
imp 10741 8082
= 4872 894
imp 10743 89
all 10744
imp 10745 89
= 9388 1119
imp 9448 8089
imp 10748 89
imp 10749 89
imp 4977 10750
imp 10751 89
imp 10752 89
imp 10747 10753
imp 10754 89
imp 10755 89
all 10756
imp 10757 89
imp 10758 89
all 10759
imp 10760 89
imp 10761 89
all 10762
imp 10763 89
imp 10764 89
all 10765
imp 10766 89
imp 10746 10767
imp 10768 89
imp 10742 10769
imp 10770 89
+ 903 590
= 10772 794
= 1539 127
imp 3995 10774
imp 6215 10775
imp 8171 10776
imp 10773 10777
imp 10771 10778
all 10779
= 5017 1511
imp 10781 89
all 10782
imp 10783 89
imp 10784 8114
= 4943 1035
imp 10786 89
all 10787
imp 10788 89
= 9522 1148
imp 9582 8121
imp 10791 89
imp 10792 89
imp 5051 10793
imp 10794 89
imp 10795 89
imp 10790 10796
imp 10797 89
imp 10798 89
all 10799
imp 10800 89
imp 10801 89
all 10802
imp 10803 89
imp 10804 89
all 10805
imp 10806 89
imp 10807 89
all 10808
imp 10809 89
imp 10789 10810
imp 10811 89
imp 10785 10812
imp 10813 89
+ 1043 761
= 10815 894
imp 10147 2354
imp 6835 10817
imp 1147 10818
imp 10816 10819
imp 10814 10820
all 10821
all 10822
= 5092 1476
imp 10824 89
all 10825
imp 10826 89
imp 10827 8179
= 5017 1156
imp 10829 89
all 10830
imp 10831 89
= 9631 1111
imp 9691 8186
imp 10834 89
imp 10835 89
imp 5138 10836
imp 10837 89
imp 10838 89
imp 10833 10839
imp 10840 89
imp 10841 89
all 10842
imp 10843 89
imp 10844 89
all 10845
imp 10846 89
imp 10847 89
all 10848
imp 10849 89
imp 10850 89
all 10851
imp 10852 89
imp 10832 10853
imp 10854 89
imp 10828 10855
imp 10856 89
imp 999 4013
imp 6930 10858
imp 2941 10859
imp 6906 10860
imp 10857 10861
all 10862
all 10863
all 10864
= 8294 1157
imp 10866 89
all 10867
imp 10868 89
imp 10869 1102
= 5092 1119
imp 10871 89
all 10872
imp 10873 89
= 9740 2822
imp 8343 9803
imp 10876 89
imp 10877 89
imp 10875 10878
imp 10879 89
imp 10880 89
all 10881
imp 10882 89
imp 10883 89
all 10884
imp 10885 89
imp 10886 89
all 10887
imp 10888 89
imp 10889 89
all 10890
imp 10891 89
imp 10874 10892
imp 10893 89
imp 10870 10894
imp 10895 89
imp 9287 1443
imp 4906 10897
imp 10705 10898
imp 10896 10899
all 10900
all 10901
all 10902
all 10903
spec 10641 844 10642
spec 10904 112 10905
spec 10865 435 10906
spec 10823 17 10907
spec 10780 973 10908
spec 10737 1 10909
mp 10695 10910 2989
mp 10670 10911 2989
mp 1796 10912 2989
mp 9166 10913 10210
mp 7880 10914 2989
refl 10251
law 10916
subst 10669 10251 17 10915 10917
subst 10668 17 10251 10918 10500
subst 10508 17 10248 10665 10919
subst 10261 10264 9111 10505 10920
* 5 112
* 1 10922
* 112 435
* 5 10924
* 1 10925
* 435 583
* 112 10927
* 5 10928
* 1 10929
* 5 10312
* 1 10931
* 5 127
* 1 10933
* 127 435
* 5 10935
* 1 10936
* 127 10927
* 5 10938
* 1 10939
* 127 583
* 5 10941
* 1 10942
+ 10940 10943
+ 10937 10944
+ 10934 10945
+ 10932 10946
+ 10930 10947
+ 10926 10948
+ 10923 10949
= 1 10260
+ 10930 10932
+ 10926 10952
+ 10923 10953
+ 10946 10954
* 17 10927
* 5 10956
* 583 590
* 435 10958
* 17 10959
* 5 10960
* 435 590
* 17 10962
* 5 10963
+ 10961 10964
+ 10957 10965
+ 7975 10966
* 17 127
* 5 10968
* 17 10941
* 5 10970
* 127 10958
* 17 10972
* 5 10973
* 127 590
* 17 10975
* 5 10976
+ 10974 10977
+ 10971 10978
+ 10969 10979
+ 10967 10980
= 10981 1
+ 10932 10945
+ 10930 10983
+ 10926 10984
+ 10923 10985
+ 10934 10986
+ 10977 10966
+ 10974 10988
+ 10971 10989
+ 10969 10990
+ 7975 10991
= 10992 1
+ 10934 10985
+ 10923 10994
+ 7975 10990
+ 10969 10996
+ 10969 1
= 10997 10998
= 10996 1
+ 10934 10984
+ 10926 11001
+ 7975 10989
+ 10971 11003
+ 10971 1
= 11004 11005
= 11003 1
+ 10934 10983
+ 10930 11008
+ 7975 10988
+ 10974 11010
+ 10974 1
= 11011 11012
+ 10977 1
+ 7975 11014
+ 7975 1
+ 10977 11016
= 11015 11017
* 17 10312
+ 11019 8
+ 11019 1
+ 5 11021
= 11020 11022
all 11023
spec 34 10934 2989
spec 11024 10932 11025
spec 11018 10945 11026
refl 11009
law 11028
subst 11013 11008 10947 11027 11029
+ 7975 11012
+ 10974 11016
= 11031 11032
spec 11024 10930 11025
spec 11033 10983 11034
subst 11007 11009 10948 11030 11035
refl 11002
law 11037
subst 11006 11001 10948 11036 11038
+ 7975 11005
+ 10971 11016
= 11040 11041
spec 11024 10926 11025
spec 11042 10984 11043
subst 11000 11002 10949 11039 11044
refl 10995
law 11046
subst 10999 10994 10949 11045 11047
+ 7975 10998
+ 10969 11016
= 11049 11050
spec 11024 10923 11025
spec 11051 10985 11052
subst 10993 10995 10950 11048 11053
+ 10945 10954
+ 10934 11055
+ 10966 10980
+ 7975 11057
= 11058 11016
= 11057 1
+ 10932 10944
+ 10930 11061
+ 10926 11062
+ 10923 11063
+ 10937 11064
+ 10977 10965
+ 10974 11066
+ 10971 11067
+ 10969 11068
+ 10957 11069
= 11070 1
+ 10937 11063
+ 10923 11072
+ 10957 11068
+ 10969 11074
= 11075 10998
= 11074 1
+ 10937 11062
+ 10926 11078
+ 10957 11067
+ 10971 11080
= 11081 11005
= 11080 1
+ 10937 11061
+ 10930 11084
+ 10957 11066
+ 10974 11086
= 11087 11012
+ 10957 11014
+ 10957 1
+ 10977 11090
= 11089 11091
* 112 10958
* 17 11093
+ 11094 8
+ 11094 1
+ 5 11096
= 11095 11097
all 11098
spec 34 10937 2989
spec 11099 10932 11100
spec 11092 10944 11101
refl 11085
law 11103
subst 11088 11084 10983 11102 11104
+ 10957 11012
+ 10974 11090
= 11106 11107
spec 11099 10930 11100
spec 11108 11061 11109
subst 11083 11085 10984 11105 11110
refl 11079
law 11112
subst 11082 11078 10984 11111 11113
+ 10957 11005
+ 10971 11090
= 11115 11116
spec 11099 10926 11100
spec 11117 11062 11118
subst 11077 11079 10985 11114 11119
refl 11073
law 11121
subst 11076 11072 10985 11120 11122
+ 10957 10998
+ 10969 11090
= 11124 11125
spec 11099 10923 11100
spec 11126 11063 11127
subst 11071 11073 10986 11123 11128
+ 10944 10954
+ 10937 11130
+ 10965 10980
+ 10957 11132
= 11133 11090
= 11132 1
+ 10932 10943
+ 10930 11136
+ 10926 11137
+ 10923 11138
+ 10940 11139
+ 10977 10964
+ 10974 11141
+ 10971 11142
+ 10969 11143
+ 10961 11144
= 11145 1
+ 10940 11138
+ 10923 11147
+ 10961 11143
+ 10969 11149
= 11150 10998
= 11149 1
+ 10940 11137
+ 10926 11153
+ 10961 11142
+ 10971 11155
= 11156 11005
= 11155 1
+ 10940 11136
+ 10930 11159
+ 10961 11141
+ 10974 11161
= 11162 11012
+ 10961 11014
+ 10961 1
+ 10977 11165
= 11164 11166
* 590 761
* 583 11168
* 112 11169
* 17 11170
+ 11171 8
+ 11171 1
+ 5 11173
= 11172 11174
all 11175
spec 34 10940 2989
spec 11176 10932 11177
spec 11167 10943 11178
refl 11160
law 11180
subst 11163 11159 11061 11179 11181
+ 10961 11012
+ 10974 11165
= 11183 11184
spec 11176 10930 11177
spec 11185 11136 11186
subst 11158 11160 11062 11182 11187
refl 11154
law 11189
subst 11157 11153 11062 11188 11190
+ 10961 11005
+ 10971 11165
= 11192 11193
spec 11176 10926 11177
spec 11194 11137 11195
subst 11152 11154 11063 11191 11196
refl 11148
law 11198
subst 11151 11147 11063 11197 11199
+ 10961 10998
+ 10969 11165
= 11201 11202
spec 11176 10923 11177
spec 11203 11138 11204
subst 11146 11148 11064 11200 11205
+ 10943 10954
+ 10940 11207
+ 10964 10980
+ 10961 11209
= 11210 11165
= 11209 1
+ 10943 10953
+ 10923 11213
+ 10964 10979
+ 10969 11215
= 11216 10998
= 11215 1
+ 10943 10952
+ 10926 11219
+ 10964 10978
+ 10971 11221
= 11222 11005
= 11221 1
+ 10943 10932
+ 10930 11225
+ 10964 10977
+ 10974 11227
= 11228 11012
+ 10964 1
+ 1 10964
= 11230 11231
spec 15 10943 2989
spec 11232 10932 11233
refl 11226
law 11235
subst 11229 11225 11136 11234 11236
+ 10964 11012
+ 10974 11230
= 11238 11239
* 583 761
* 112 11241
* 17 11242
+ 11243 8
+ 11243 1
+ 5 11245
= 11244 11246
all 11247
spec 34 10943 2989
spec 11248 10930 11249
spec 11240 10932 11250
subst 11224 11226 11137 11237 11251
refl 11220
law 11253
subst 11223 11219 11137 11252 11254
+ 10964 11005
+ 10971 11230
= 11256 11257
spec 11248 10926 11249
spec 11258 10952 11259
subst 11218 11220 11138 11255 11260
refl 11214
law 11262
subst 11217 11213 11138 11261 11263
+ 10964 10998
+ 10969 11230
= 11265 11266
spec 11248 10923 11249
spec 11267 10953 11268
subst 11212 11214 11139 11264 11269
refl 11208
law 11271
subst 11211 11207 11139 11270 11272
+ 10965 1
+ 10961 11230
= 11274 11275
+ 11171 5
+ 11277 1
= 11278 11172
all 11279
spec 23 10940 2989
spec 11280 10943 11281
spec 11276 10954 11282
subst 11135 11208 11140 11273 11283
subst 11135 11140 11064 11206 11284
refl 11131
law 11286
subst 11134 11130 11064 11285 11287
+ 10966 1
+ 10957 11274
= 11289 11290
+ 11094 5
+ 11292 1
= 11293 11095
all 11294
spec 23 10937 2989
spec 11295 10944 11296
spec 11291 10954 11297
subst 11060 11131 11065 11288 11298
subst 11060 11065 10986 11129 11299
refl 11056
law 11301
subst 11059 11055 10986 11300 11302
+ 10967 1
+ 7975 11289
= 11304 11305
+ 11019 5
+ 11307 1
= 11308 11020
all 11309
spec 23 10934 2989
spec 11310 10945 11311
spec 11306 10954 11312
subst 10982 11056 10987 11303 11313
subst 10982 10987 10950 11054 11314
+ 10946 10252
+ 10967 10259
= 11317 11304
= 10259 1
+ 10923 10932
* 10061 11320
+ 10969 10977
* 9945 11322
= 11323 1
+ 10926 10930
+ 11320 11325
+ 10971 10974
+ 11322 11327
= 11328 1
+ 10932 11325
+ 10923 11330
+ 10977 11327
+ 10969 11332
= 11333 10998
= 11332 1
+ 10932 10930
+ 10926 11336
+ 10977 10974
+ 10971 11338
= 11339 11005
+ 1 10977
= 11014 11341
spec 15 10932 2989
spec 11342 10930 11343
refl 11337
law 11345
subst 11340 11336 10952 11344 11346
+ 10977 11005
+ 10971 11014
= 11348 11349
* 435 761
* 112 11351
* 17 11352
+ 11353 8
+ 11353 1
+ 5 11355
= 11354 11356
all 11357
spec 34 10932 2989
spec 11358 10926 11359
spec 11350 10930 11360
subst 11335 11337 10953 11347 11361
refl 11331
law 11363
subst 11334 11330 10953 11362 11364
+ 11322 1
+ 10969 11014
= 11366 11367
* 17 10924
+ 11369 5
+ 11370 1
+ 11369 8
= 11371 11372
all 11373
spec 23 10923 2989
spec 11374 10932 11375
spec 11368 11325 11376
subst 11329 11331 10954 11365 11377
* 51 11320
* 435 11320
+ 11379 11380
* 51 11322
* 583 11322
+ 11382 11383
= 11384 1
+ 11320 11380
+ 11322 11383
= 11387 11366
= 11383 1
* 435 10923
* 435 10932
+ 11390 11391
* 583 10969
* 583 10977
+ 11393 11394
= 11395 1
+ 10926 11391
+ 10971 11394
= 11398 11005
= 11394 1
* 435 10931
* 1 11401
* 583 10976
* 5 11403
= 11404 59
= 11403 1
* 435 10312
* 5 11407
* 583 10975
* 17 11409
= 11410 70
= 11409 1
* 10924 583
* 10941 1
* 127 7963
= 11414 11415
* 8009 1
* 435 59
= 11417 11418
all 11419
spec 86 112 2989
spec 11420 435 11421
spec 11416 583 11422
* 435 112
* 11424 583
* 583 127
* 11426 590
= 11427 8778
spec 7990 112 7991
refl 11425
law 11430
subst 11428 11424 10924 11429 11431
= 1 11427
* 11426 1
* 583 4007
= 11434 11435
spec 8027 112 8028
spec 11436 583 11437
subst 11433 11425 11407 11438 11431
subst 11412 11425 11413 11432 11439
subst 11412 11413 10928 11423 11440
refl 11408
law 11442
subst 11411 11407 10928 11441 11443
* 7996 10312
spec 8001 10312 8007
* 8009 10312
* 8011 10975
* 1 10975
= 11448 11449
refl 11447
law 11451
subst 11450 8009 7996 8015 11452
= 1 11448
spec 8022 10312 8029
subst 11454 11447 11401 11455 11452
subst 11406 11447 11445 11453 11456
subst 11406 11445 11408 11446 11457
subst 11406 11408 10929 11444 11458
refl 11402
law 11460
subst 11405 11401 10929 11459 11461
* 1 435
* 11463 10931
* 8798 1
* 5 7963
= 11465 11466
spec 86 1 2989
spec 85 435 11468
spec 11467 10931 11469
* 435 1
* 11471 10931
* 8806 10976
* 1 10976
= 11473 11474
spec 7990 1 7991
refl 11472
law 11477
subst 11475 11471 11463 11476 11478
= 1 11473
* 8806 1
* 583 59
= 11481 11482
spec 8027 1 8028
spec 11483 10931 11484
subst 11480 11472 11391 11485 11478
subst 11400 11472 11464 11479 11486
subst 11400 11464 11402 11470 11487
subst 11400 11402 10930 11462 11488
refl 11397
law 11490
subst 11399 11391 10930 11489 11491
+ 1 11394
= 11395 11493
= 11393 1
* 435 10922
* 1 11496
* 583 10968
* 5 11498
= 11499 59
= 11498 1
* 5 11424
* 17 11426
= 11503 70
refl 11502
law 11505
subst 11504 11424 10924 11429 11506
* 7996 112
spec 8001 112 8007
* 8009 112
* 8011 127
* 1 127
= 11511 11512
refl 11510
law 11514
subst 11513 8009 7996 8015 11515
= 1 11511
spec 8022 112 8029
subst 11517 11510 11496 11518 11515
subst 11501 11510 11508 11516 11519
subst 11501 11508 11502 11509 11520
subst 11501 11502 10925 11507 11521
refl 11497
law 11523
subst 11500 11496 10925 11522 11524
* 11463 10922
spec 11467 10922 11469
* 11471 10922
* 8806 10968
* 1 10968
= 11529 11530
refl 11528
law 11532
subst 11531 11471 11463 11476 11533
= 1 11529
spec 11483 10922 11484
subst 11535 11528 11390 11536 11533
subst 11495 11528 11526 11534 11537
subst 11495 11526 11497 11527 11538
subst 11495 11497 10926 11525 11539
refl 11392
law 11541
subst 11494 11390 10926 11540 11542
subst 11396 11397 11325 11492 11543
* 583 10998
+ 11393 7963
= 11545 11546
* 590 8
+ 8023 7962
= 11548 11549
all 11550
spec 74 435 2989
spec 11551 10923 11552
spec 11547 10932 11553
subst 11389 11392 11325 11544 11554
refl 11386
law 11556
subst 11388 11380 11325 11555 11557
+ 1 11383
= 11384 11559
= 11382 1
* 51 10923
* 51 10932
+ 11562 11563
* 51 10969
* 51 10977
+ 11565 11566
= 11567 1
+ 10923 11563
+ 10969 11566
= 11570 10998
spec 56 10932 2989
refl 11569
law 11573
subst 11571 11563 10932 11572 11574
+ 1 11566
= 11567 11576
spec 56 10923 2989
refl 11564
law 11579
subst 11577 11562 10923 11578 11580
subst 11568 11569 11320 11575 11581
* 51 10998
+ 11565 55
= 11583 11584
* 51 8
+ 233 55
= 11586 11587
all 11588
spec 74 51 2989
spec 11589 10923 11590
spec 11585 10932 11591
subst 11561 11564 11320 11582 11592
refl 11381
law 11594
subst 11560 11379 11320 11593 11595
subst 11385 11386 11326 11558 11596
spec 10456 11320 10457
subst 11324 11381 11326 11597 11598
subst 11324 11326 10954 11378 11599
* 10061 10251
* 9945 10258
= 11602 10454
= 10258 1
* 1 8798
+ 64 11605
* 11606 112
* 5 8800
+ 7979 11608
* 11609 127
= 11610 1
* 64 112
* 11605 112
+ 11612 11613
* 7979 127
* 11608 127
+ 11615 11616
= 11617 1
+ 10923 11613
+ 10969 11616
= 11620 10998
= 11616 1
* 8798 112
* 1 11623
* 8800 127
* 5 11625
= 11626 59
= 11625 1
* 5 7986
* 590 127
* 17 11630
= 11631 70
spec 8792 112 8793
refl 11629
law 11634
subst 11632 7986 10312 11633 11635
spec 8803 112 8804
subst 11628 11629 10931 11636 11637
refl 11624
law 11639
subst 11627 11623 10931 11638 11640
* 11608 1
* 5 8801
= 11642 11643
spec 85 8798 11468
spec 11644 112 11645
subst 11622 11624 10932 11641 11646
refl 11619
law 11648
subst 11621 11613 10932 11647 11649
+ 1 11616
= 11617 11651
* 7979 1
* 5 70
= 11653 11654
spec 85 5 11468
spec 11655 112 11656
refl 11614
law 11658
subst 11652 11612 10923 11657 11659
subst 11618 11619 11320 11650 11660
* 11609 1
+ 11653 11642
= 11662 11663
+ 7981 5
* 11665 1
+ 8045 59
= 11666 11667
all 11668
spec 80 64 2989
spec 11669 11605 11670
spec 11664 112 11671
subst 11611 11614 11320 11661 11672
= 10258 11512
= 10257 1
+ 5 8798
* 11676 1
+ 17 8800
* 11678 5
= 11679 1
+ 59 11465
* 8800 5
+ 69 11682
= 11683 1
+ 64 11465
+ 7979 11682
+ 7979 1
= 11686 11687
= 11682 1
* 5 7989
* 5 590
* 17 11691
= 11692 1
* 64 583
spec 11655 583 11656
* 69 590
= 11696 8778
* 1 17
= 70 11698
spec 66 5 2989
spec 11699 1 11700
refl 2353
law 11702
subst 11697 59 64 11701 11703
= 1 11696
spec 8005 1 8006
spec 84 583 11706
subst 11705 2353 11690 11707 11703
subst 11693 2353 11694 11704 11708
subst 11693 11694 11605 11695 11709
* 17 8023
= 11711 70
spec 8792 1 8793
refl 11466
law 11714
subst 11712 7963 7989 11713 11715
spec 8803 1 8804
subst 11689 11466 11690 11716 11717
subst 11689 11690 11605 11710 11718
refl 11685
law 11720
subst 11688 11465 11605 11719 11721
+ 1 11682
= 11683 11723
refl 11681
law 11725
subst 11724 59 64 11701 11726
subst 11684 11685 11606 11722 11727
* 11678 1
+ 70 8801
= 11729 11730
* 135 1
+ 324 59
= 11732 11733
all 11734
spec 80 5 2989
spec 11735 8798 11736
spec 11731 1 11737
subst 11680 11681 11606 11728 11738
= 10257 64
= 9111 1
* 9945 5
* 10015 17
= 11743 1
+ 233 8806
+ 10288 8808
= 11746 1
+ 5 8806
+ 17 8808
= 11749 25
refl 11748
law 11751
subst 11750 8806 8798 8811 11752
+ 1 8808
= 11746 11754
spec 56 5 2989
refl 11745
law 11757
subst 11755 233 5 11756 11758
subst 11747 11748 11676 11753 11759
spec 10490 5 10491
subst 11744 11745 11676 11760 11761
= 9111 11698
refl 973
law 11764
subst 11763 844 9945 10052 11765
subst 11741 11742 11676 11762 11766
refl 10250
law 11768
subst 11740 973 11676 11767 11769
subst 11675 11677 11606 11739 11770
subst 11674 10250 11606 11771 10917
subst 11604 11607 11320 11673 11772
refl 11601
law 11774
subst 11603 10251 11320 11773 11775
* 1 10258
= 10259 11777
refl 10252
law 11779
subst 11778 634 10061 10110 11780
subst 11319 11601 11321 11776 11781
subst 11319 11321 10954 11600 11782
refl 11316
law 11784
subst 11318 10252 10954 11783 11785
+ 1 10259
= 10260 11787
= 10256 1
+ 10934 10937
* 9945 11790
+ 7975 10957
* 10015 11792
= 11793 1
+ 11790 10944
+ 11792 1
+ 7975 11090
= 11796 11797
spec 11310 10937 11311
spec 11798 10944 11799
* 51 11790
* 583 11790
+ 11801 11802
* 51 11792
* 590 11792
+ 11804 11805
= 11806 1
+ 11790 11802
+ 11792 11805
= 11809 11796
= 11805 1
+ 10943 10940
spec 11232 10940 11233
* 583 10934
* 583 10937
+ 11814 11815
* 590 7975
* 590 10957
+ 11817 11818
= 11819 1
+ 10943 11815
+ 10964 11818
= 11822 11230
= 11818 1
* 583 10936
* 1 11825
* 590 10956
* 5 11827
= 11828 59
= 11827 1
* 583 10935
* 5 11831
* 590 10927
* 17 11833
= 11834 70
= 11833 1
* 583 435
* 127 11837
* 590 583
* 435 11839
= 11840 11471
spec 8792 435 8793
refl 11838
law 11843
subst 11841 11837 10927 11842 11844
* 10941 435
* 10962 1
* 435 7962
= 11847 11848
all 11483
spec 86 127 2989
spec 11850 583 11851
spec 11849 435 11852
* 11426 435
* 590 435
* 11855 583
= 11856 7989
spec 8792 127 8793
refl 11854
law 11859
subst 11857 11426 10941 11858 11860
= 1 11856
* 11855 1
* 590 11471
= 11863 11864
spec 8823 127 8824
spec 11865 435 11866
subst 11862 11854 11831 11867 11860
subst 11836 11854 11846 11861 11868
subst 11836 11846 11838 11853 11869
subst 11836 11838 10938 11845 11870
refl 11832
law 11872
subst 11835 11831 10938 11871 11873
* 8798 10935
spec 8803 10935 8804
* 8806 10935
* 8808 10927
* 1 10927
= 11878 11879
refl 11877
law 11881
subst 11880 8806 8798 8811 11882
= 1 11878
spec 8818 10935 8825
subst 11884 11877 11825 11885 11882
subst 11830 11877 11875 11883 11886
subst 11830 11875 11832 11876 11887
subst 11830 11832 10939 11874 11888
refl 11826
law 11890
subst 11829 11825 10939 11889 11891
* 7989 10936
* 11691 1
* 5 7962
= 11894 11895
spec 85 583 11468
spec 11896 10936 11897
* 7963 10936
* 8023 10956
* 1 10956
= 11900 11901
refl 11899
law 11903
subst 11902 7963 7989 11713 11904
= 1 11900
spec 8823 1 8824
spec 8026 10936 11907
subst 11906 11899 11815 11908 11904
subst 11824 11899 11893 11905 11909
subst 11824 11893 11826 11898 11910
subst 11824 11826 10940 11892 11911
refl 11821
law 11913
subst 11823 11815 10940 11912 11914
+ 1 11818
= 11819 11916
= 11817 1
* 583 10933
* 1 11919
* 590 7974
* 5 11921
= 11922 59
= 11921 1
* 5 11426
* 17 11855
= 11926 70
refl 11925
law 11928
subst 11927 11426 10941 11858 11929
* 8798 127
spec 8803 127 8804
* 8806 127
* 8808 435
= 11934 11463
refl 11933
law 11936
subst 11935 8806 8798 8811 11937
= 1 11934
spec 8818 127 8825
subst 11939 11933 11919 11940 11937
subst 11924 11933 11931 11938 11941
subst 11924 11931 11925 11932 11942
subst 11924 11925 10942 11930 11943
refl 11920
law 11945
subst 11923 11919 10942 11944 11946
* 7989 10933
spec 11896 10933 11897
* 7963 10933
* 8023 7974
* 1 7974
= 11951 11952
refl 11950
law 11954
subst 11953 7963 7989 11713 11955
= 1 11951
spec 8026 10933 11907
subst 11957 11950 11814 11958 11955
subst 11918 11950 11948 11956 11959
subst 11918 11948 11920 11949 11960
subst 11918 11920 10943 11947 11961
refl 11816
law 11963
subst 11917 11814 10943 11962 11964
subst 11820 11821 11812 11915 11965
* 590 11016
+ 11817 7962
= 11967 11968
* 761 8
* 761 1
+ 8819 11971
= 11970 11972
all 11973
spec 74 583 2989
spec 11974 10934 11975
spec 11969 10937 11976
subst 11811 11816 11812 11966 11977
subst 11811 11812 10944 11813 11978
refl 11808
law 11980
subst 11810 11802 10944 11979 11981
+ 1 11805
= 11806 11983
= 11804 1
* 51 10934
* 51 10937
+ 11986 11987
* 51 7975
* 51 10957
+ 11989 11990
= 11991 1
+ 10934 11987
+ 7975 11990
= 11994 11016
spec 56 10937 2989
refl 11993
law 11997
subst 11995 11987 10937 11996 11998
+ 1 11990
= 11991 12000
spec 56 10934 2989
refl 11988
law 12003
subst 12001 11986 10934 12002 12004
subst 11992 11993 11790 11999 12005
* 51 11016
+ 11989 55
= 12007 12008
spec 11589 10934 11590
spec 12009 10937 12010
subst 11985 11988 11790 12006 12011
refl 11803
law 12013
subst 11984 11801 11790 12012 12014
subst 11807 11808 11795 11982 12015
spec 10490 11790 10491
subst 11794 11803 11795 12016 12017
subst 11794 11795 10946 11800 12018
* 9945 10248
* 10015 10255
= 12021 10488
= 10255 1
* 1 7996
+ 64 12024
* 12025 127
+ 7979 8774
* 12027 435
= 12028 1
* 64 127
* 12024 127
+ 12030 12031
* 8774 435
+ 8044 12033
= 12034 1
+ 10934 12031
+ 7975 12033
= 12037 11016
= 12033 1
* 7996 127
* 1 12040
* 7998 435
* 5 12042
= 12043 59
= 12042 1
* 435 127
* 5 12046
* 17 11837
= 12048 70
spec 7990 127 7991
refl 12047
law 12051
subst 12049 12046 10935 12050 12052
spec 8001 127 8007
subst 12045 12047 10936 12053 12054
refl 12041
law 12056
subst 12044 12040 10936 12055 12057
* 8774 1
* 5 7999
= 12059 12060
spec 85 7996 11468
spec 12061 127 12062
subst 12039 12041 10937 12058 12063
refl 12036
law 12065
subst 12038 12031 10937 12064 12066
+ 1 12033
= 12034 12068
spec 11655 127 11656
refl 12032
law 12071
subst 12069 12030 10934 12070 12072
subst 12035 12036 11790 12067 12073
* 12027 1
+ 11653 12059
= 12075 12076
spec 11669 12024 11670
spec 12077 127 12078
subst 12029 12032 11790 12074 12079
= 10255 11463
= 10254 1
+ 1 11463
* 5 12083
* 17 11676
= 12085 1
* 5 11463
+ 59 12087
* 17 8798
+ 69 12089
= 12090 1
+ 64 12087
+ 7979 12089
= 12093 11687
= 12089 1
* 64 435
spec 11655 435 11656
= 7967 7989
refl 1539
law 12099
subst 12098 59 64 11701 12100
= 1 7967
spec 84 435 11706
subst 12102 1539 12087 12103 12100
subst 12095 1539 12096 12101 12104
subst 12095 12096 12024 12097 12105
refl 12092
law 12107
subst 12094 12087 12024 12106 12108
+ 1 12089
= 12090 12110
refl 12088
law 12112
subst 12111 59 64 11701 12113
subst 12091 12092 12025 12109 12114
* 112 8
+ 148 324
= 12116 12117
all 12118
spec 74 5 2989
spec 12119 1 12120
spec 72 11463 12121
subst 12086 12088 12025 12115 12122
= 10254 70
= 973 1
* 10061 1
= 11742 1
+ 55 11471
= 11745 1
+ 1 11471
= 11748 8
refl 12130
law 12132
subst 12131 11471 11463 11476 12133
+ 1 8806
= 11745 12135
spec 56 1 2989
refl 12128
law 12138
subst 12136 55 1 12137 12139
subst 12129 12130 12083 12134 12140
spec 10456 1 10457
subst 12127 12128 12083 12141 12142
= 973 64
refl 9108
law 12145
subst 12144 634 10061 10110 12146
subst 12125 12126 12083 12143 12147
refl 10247
law 12149
subst 12124 9108 12083 12148 12150
subst 12082 12084 12025 12123 12151
subst 12081 10247 12025 12152 10664
subst 12023 12026 11790 12080 12153
refl 12020
law 12155
subst 12022 10248 11790 12154 12156
* 1 10255
= 10256 12158
refl 10249
law 12160
subst 12159 844 9945 10052 12161
subst 11789 12020 11791 12157 12162
subst 11789 11791 10946 12019 12163
refl 10253
law 12165
subst 11788 10249 10946 12164 12166
subst 10261 11316 10955 11786 12167
subst 10261 10955 10950 11315 12168
subst 10951 10253 10950 12169 12166
* 5 10927
* 1 12171
+ 12172 11605
+ 12024 12173
+ 64 12174
+ 112 127
* 12175 12176
* 17 10958
* 5 12178
+ 12179 11608
+ 8774 12180
+ 7979 12181
+ 127 435
* 12182 12183
= 12184 1
+ 10923 10934
+ 12186 10985
+ 10969 7975
+ 12188 10990
= 12189 1
+ 12188 1
= 12191 11050
spec 11374 10934 11375
spec 12192 10985 12193
subst 12190 10995 10950 11048 12194
* 64 12176
* 12174 12176
+ 12196 12197
* 7979 12183
* 12181 12183
+ 12199 12200
= 12201 1
+ 12186 12197
+ 12188 12200
= 12204 12191
= 12200 1
+ 10926 10937
+ 12207 11062
+ 10971 10957
+ 12209 11067
= 12210 1
+ 12209 1
= 12212 11116
* 112 10962
* 17 12214
+ 12215 5
+ 12216 1
+ 12215 8
= 12217 12218
all 12219
spec 23 10926 2989
spec 12220 10937 12221
spec 12213 11062 12222
subst 12211 11079 10985 11114 12223
* 12024 12176
* 12173 12176
+ 12225 12226
* 8774 12183
* 12180 12183
+ 12228 12229
= 12230 1
+ 12207 12226
+ 12209 12229
= 12233 12212
= 12229 1
+ 10930 10940
+ 12236 11136
+ 10974 10961
+ 12238 11141
= 12239 1
+ 12238 1
= 12241 11184
* 435 11168
* 112 12243
* 17 12244
+ 12245 5
+ 12246 1
+ 12245 8
= 12247 12248
all 12249
spec 23 10930 2989
spec 12250 10940 12251
spec 12242 11136 12252
subst 12240 11160 11062 11182 12253
* 12172 12176
* 11605 12176
+ 12255 12256
* 12179 12183
* 11608 12183
+ 12258 12259
= 12260 1
+ 12236 12256
+ 12238 12259
= 12263 12241
= 12259 1
* 11605 127
+ 11613 12266
* 11608 435
+ 11616 12268
= 12269 1
+ 10932 12266
+ 10977 12268
= 12272 11014
= 12268 1
* 1 11931
* 8800 435
* 5 12276
= 12277 59
= 12276 1
subst 12279 11925 10942 11930 11932
refl 12275
law 12281
subst 12278 11931 10942 12280 12282
spec 11644 127 11645
subst 12274 12275 10943 12283 12284
refl 12271
law 12286
subst 12273 12266 10943 12285 12287
+ 1 12268
= 12269 12289
refl 12267
law 12291
subst 12290 11613 10932 11647 12292
subst 12270 12271 11136 12288 12293
* 11608 128
+ 11616 11642
= 12295 12296
* 112 761
* 17 12298
* 12299 8
* 12299 5
* 12299 1
+ 12301 12302
= 12300 12303
all 12304
spec 74 11605 2989
spec 12305 112 12306
spec 12297 127 12307
subst 12265 12267 11136 12294 12308
refl 12262
law 12310
subst 12264 12256 11136 12309 12311
+ 1 12259
= 12260 12313
= 12258 1
* 12172 112
* 12172 127
+ 12316 12317
* 12179 127
* 12179 435
+ 12319 12320
= 12321 1
+ 10930 12317
+ 10974 12320
= 12324 11012
= 12320 1
* 12171 127
* 1 12327
* 12178 435
* 5 12329
= 12330 59
= 12329 1
* 10927 127
* 5 12333
* 10958 435
* 17 12335
= 12336 70
= 12335 1
* 435 10941
* 583 10962
= 12340 1
* 10935 583
* 10927 1
* 435 7963
= 12343 12344
spec 11850 435 11851
spec 12345 583 12346
* 12046 583
* 11837 590
= 12349 8778
refl 12348
law 12351
subst 12350 12046 10935 12050 12352
= 1 12349
* 11837 1
* 583 11471
= 12355 12356
spec 8027 127 8028
spec 12357 583 12358
subst 12354 12348 12339 12359 12352
subst 12341 12348 12342 12353 12360
subst 12341 12342 10938 12347 12361
* 435 11426
* 583 11855
= 12364 7963
refl 12363
law 12366
subst 12365 11426 10941 11858 12367
* 10958 1
* 583 7962
= 12369 12370
spec 8027 583 8028
spec 12371 127 12372
subst 12338 12363 12339 12368 12373
subst 12338 12339 10938 12362 12374
refl 12334
law 12376
subst 12337 12333 10938 12375 12377
* 12178 1
* 17 12369
= 12379 12380
spec 8005 10927 8006
spec 12381 127 12382
subst 12332 12334 10939 12378 12383
refl 12328
law 12385
subst 12331 12327 10939 12384 12386
* 12179 1
* 5 12379
= 12388 12389
spec 85 12171 11468
spec 12390 127 12391
subst 12326 12328 10940 12387 12392
refl 12323
law 12394
subst 12325 12317 10940 12393 12395
+ 1 12320
= 12321 12397
= 12319 1
* 12171 112
* 1 12400
* 12178 127
* 5 12402
= 12403 59
= 12402 1
* 10927 112
* 5 12406
* 10958 127
* 17 12408
= 12409 70
= 12408 1
* 435 7986
* 583 11630
= 12413 7963
refl 12412
law 12415
subst 12414 7986 10312 11633 12416
spec 12371 112 12372
subst 12411 12412 11407 12417 12418
subst 12411 11407 10928 11441 12419
refl 12407
law 12421
subst 12410 12406 10928 12420 12422
spec 12381 112 12382
subst 12405 12407 10929 12423 12424
refl 12401
law 12426
subst 12404 12400 10929 12425 12427
spec 12390 112 12391
subst 12399 12401 10930 12428 12429
refl 12318
law 12431
subst 12398 12316 10930 12430 12432
subst 12322 12323 12236 12396 12433
* 12179 128
+ 12319 12388
= 12435 12436
* 112 11168
* 17 12438
* 12439 8
* 12439 5
* 12439 1
+ 12441 12442
= 12440 12443
all 12444
spec 74 12172 2989
spec 12445 112 12446
spec 12437 127 12447
subst 12315 12318 12236 12434 12448
refl 12257
law 12450
subst 12314 12255 12236 12449 12451
subst 12261 12262 12237 12312 12452
* 12180 1
+ 12388 11642
= 12454 12455
+ 12439 5
* 12457 1
+ 12442 59
= 12458 12459
all 12460
spec 80 12172 2989
spec 12461 11605 12462
spec 12456 12176 12463
subst 12235 12257 12237 12453 12464
subst 12235 12237 11062 12254 12465
refl 12232
law 12467
subst 12234 12226 11062 12466 12468
+ 1 12229
= 12230 12470
= 12228 1
* 12024 112
+ 12473 12031
* 8774 127
+ 12475 12033
= 12476 1
+ 10926 12031
+ 10971 12033
= 12479 11005
refl 12478
law 12481
subst 12480 12031 10937 12064 12482
= 12476 12068
= 12475 1
* 1 11508
* 7998 127
* 5 12487
= 12488 59
= 12487 1
subst 12490 11502 10925 11507 11509
refl 12486
law 12492
subst 12489 11508 10925 12491 12493
spec 12061 112 12062
subst 12485 12486 10926 12494 12495
refl 12474
law 12497
subst 12484 12473 10926 12496 12498
subst 12477 12478 12207 12483 12499
* 8774 128
+ 12475 12059
= 12501 12502
* 17 10381
* 12504 8
* 12504 5
* 12504 1
+ 12506 12507
= 12505 12508
all 12509
spec 74 12024 2989
spec 12510 112 12511
spec 12503 127 12512
subst 12472 12474 12207 12500 12513
refl 12227
law 12515
subst 12471 12225 12207 12514 12516
subst 12231 12232 12208 12469 12517
* 12181 1
+ 12059 12454
= 12519 12520
+ 12504 5
* 12522 1
+ 12507 59
= 12523 12524
all 12525
spec 80 12024 2989
spec 12526 12173 12527
spec 12521 12176 12528
subst 12206 12227 12208 12518 12529
subst 12206 12208 10985 12224 12530
refl 12203
law 12532
subst 12205 12197 10985 12531 12533
+ 1 12200
= 12201 12535
= 12199 1
+ 11612 12030
+ 11615 8044
= 12539 1
+ 10923 12030
+ 10969 8044
= 12542 10998
refl 12541
law 12544
subst 12543 12030 10934 12070 12545
+ 1 8044
= 12539 12547
refl 12538
law 12549
subst 12548 11612 10923 11657 12550
subst 12540 12541 12186 12546 12551
* 7979 128
+ 11615 11653
= 12553 12554
* 7981 8
* 7981 5
+ 12557 8045
= 12556 12558
all 12559
spec 74 64 2989
spec 12560 112 12561
spec 12555 127 12562
subst 12537 12538 12186 12552 12563
refl 12198
law 12565
subst 12536 12196 12186 12564 12566
subst 12202 12203 12187 12534 12567
* 12182 1
+ 11653 12519
= 12569 12570
spec 11669 12174 11670
spec 12571 12176 12572
subst 12185 12198 12187 12568 12573
subst 12185 12187 10950 12195 12574
* 12175 892
* 12182 1686
= 12577 12569
+ 1 435
= 2145 12579
spec 15 127 2989
spec 12580 112 12581
refl 12576
law 12583
subst 12578 892 12176 12582 12584
* 1 1686
= 10245 12586
= 10244 1
* 11676 12083
* 11678 11676
= 12590 1
+ 12025 12173
+ 12027 1
+ 8774 1
+ 7979 12594
= 12593 12595
+ 11665 1
+ 7981 8
= 12597 12598
all 12599
spec 23 64 2989
spec 12600 12024 12601
spec 12596 12173 12602
* 8798 12083
+ 12084 12604
* 8800 11676
+ 12085 12606
= 12607 1
+ 12025 12604
+ 12027 12606
= 12610 12593
= 12606 1
+ 11605 12172
+ 11608 1
+ 1 11608
= 12614 12615
spec 15 11605 2989
spec 12616 12172 12617
* 8798 11463
+ 11465 12619
* 8800 8798
+ 11682 12621
= 12622 1
+ 11605 12619
+ 11608 12621
= 12625 12614
= 12621 1
* 5 11879
* 5 10958
* 17 12629
= 12630 1
* 64 10927
spec 11655 10927 11656
* 59 10927
* 69 10958
* 1 10958
= 12635 12636
refl 12634
law 12638
subst 12637 59 64 11701 12639
= 1 12635
spec 84 10927 11706
subst 12641 12634 12628 12642 12639
subst 12631 12634 12632 12640 12643
subst 12631 12632 12172 12633 12644
* 583 11463
* 5 12646
* 590 8798
* 17 12648
= 12649 70
= 12648 1
* 1 11837
* 5 11839
= 12653 59
refl 12652
law 12655
subst 12654 11837 10927 11842 12656
* 7989 435
spec 11896 435 11897
* 7963 435
* 8023 583
= 12661 7989
refl 12660
law 12663
subst 12662 7963 7989 11713 12664
= 1 12661
spec 8026 435 11907
subst 12666 12660 12646 12667 12664
subst 12651 12660 12658 12665 12668
subst 12651 12658 12652 12659 12669
subst 12651 12652 11879 12657 12670
refl 12647
law 12672
subst 12650 12646 11879 12671 12673
spec 8803 11463 8804
subst 12627 12647 12628 12674 12675
subst 12627 12628 12172 12645 12676
refl 12624
law 12678
subst 12626 12619 12172 12677 12679
+ 1 12621
= 12622 12681
refl 12620
law 12683
subst 12682 11465 11605 11719 12684
subst 12623 12624 12613 12680 12685
* 8800 8
+ 11682 8801
= 12687 12688
* 12298 8
* 12298 5
* 12298 1
+ 12691 12692
= 12690 12693
all 12694
spec 74 8798 2989
spec 12695 1 12696
spec 12689 11463 12697
subst 12612 12620 12613 12686 12698
subst 12612 12613 12173 12618 12699
refl 12609
law 12701
subst 12611 12604 12173 12700 12702
+ 1 12606
= 12607 12704
refl 12605
law 12706
subst 12705 12084 12025 12123 12707
subst 12608 12609 12592 12703 12708
spec 11731 12083 11737
subst 12591 12605 12592 12709 12710
subst 12591 12592 12175 12603 12711
* 11676 9108
* 11678 973
= 12714 11729
refl 12713
law 12716
subst 12715 9108 12083 12148 12717
* 1 973
= 10244 12719
refl 9109
law 12721
subst 12720 973 11676 11767 12722
subst 12588 12713 12589 12718 12723
subst 12588 12589 12175 12712 12724
refl 9110
law 12726
subst 12587 9109 12175 12725 12727
subst 10246 12576 12177 12585 12728
subst 10246 12177 10950 12575 12729
subst 10246 10950 10253 12170 12730
subst 10246 10253 9111 10921 12731
mp 9112 10243 12732
mp 9107 2989 12733
intro 12734
gen 12735
mp 7882 7883 12736
intro 12737
dne 12738
mp 9076 2989 12739
intro 12740
gen 12741
mp 7882 7883 12742
intro 12743
dne 12744
mp 9044 2989 12745
intro 12746
gen 12747
mp 7882 7883 12748
intro 12749
dne 12750
intro 12751
intro 12752
intro 12753
gen 12754
gen 12755
gen 12756
gen 12757
gen 12758
mp 1724 9019 12759
intro 12760
mp 1211 2989 2989
intro 12762
intro 12763
mp 1213 2989 12764
intro 12765
dne 12766
spec 1106 112 2989
mp 1034 12768 2989
intro 12769
mp 1108 12767 12770
= 7971 112
= 7972 127
* 3919 590
= 12774 435
* 12046 761
= 12776 583
* 11837 794
= 12778 1
= 1 590
= 4872 1122
imp 12781 89
all 12782
imp 12783 89
+ 1127 794
= 17 12785
imp 12786 89
all 12787
imp 12788 89
imp 12789 89
imp 12784 12790
imp 12791 89
imp 12792 89
imp 1118 12793
imp 12794 89
imp 12795 89
imp 247 12796
imp 12797 89
imp 12798 89
all 12799
imp 12800 89
imp 12801 89
all 12802
imp 12803 89
= 4943 2832
imp 12805 89
all 12806
imp 12807 89
+ 2837 894
= 17 12809
imp 12810 89
all 12811
imp 12812 89
imp 12813 89
imp 12808 12814
imp 12815 89
imp 12816 89
imp 2829 12817
imp 12818 89
imp 12819 89
imp 247 12820
imp 12821 89
imp 12822 89
all 12823
imp 12824 89
imp 12825 89
all 12826
imp 12827 89
= 736 2832
imp 12829 89
all 12830
imp 12831 89
+ 2837 112
= 17 12833
imp 12834 89
all 12835
imp 12836 89
imp 12837 89
imp 12832 12838
imp 12839 89
imp 12840 89
imp 2829 12841
imp 12842 89
imp 12843 89
imp 247 12844
imp 12845 89
imp 12846 89
all 12847
imp 12848 89
imp 12849 89
all 12850
imp 12851 89
= 590 1
imp 12852 12853
imp 12828 12854
= 736 3160
imp 12856 89
all 12857
imp 12858 89
+ 3165 112
= 17 12860
imp 12861 89
all 12862
imp 12863 89
imp 12864 89
imp 12859 12865
imp 12866 89
imp 12867 89
imp 3157 12868
imp 12869 89
imp 12870 89
imp 247 12871
imp 12872 89
imp 12873 89
all 12874
imp 12875 89
imp 12876 89
all 12877
imp 12878 89
imp 12879 104
imp 3185 12880
all 12881
spec 1441 894 2989
spec 12882 583 12883
spec 12855 17 12884
mp 12804 12885 2989
mp 1147 12886 2989
refl 583
law 12888
subst 12780 583 17 12887 12889
* 11463 794
= 12891 112
= 1 583
= 2907 1159
imp 12894 89
all 12895
imp 12896 89
+ 1164 761
= 17 12898
imp 12899 89
all 12900
imp 12901 89
imp 12902 89
imp 12897 12903
imp 12904 89
imp 12905 89
imp 1155 12906
imp 12907 89
imp 12908 89
imp 247 12909
imp 12910 89
imp 12911 89
all 12912
imp 12913 89
imp 12914 89
all 12915
imp 12916 89
= 736 1122
imp 12918 89
all 12919
imp 12920 89
+ 1127 112
= 17 12922
imp 12923 89
all 12924
imp 12925 89
imp 12926 89
imp 12921 12927
imp 12928 89
imp 12929 89
imp 1118 12930
imp 12931 89
imp 12932 89
imp 247 12933
imp 12934 89
imp 12935 89
all 12936
imp 12937 89
imp 12938 89
all 12939
imp 12940 89
= 583 1
imp 12941 12942
imp 12804 12943
imp 12852 104
imp 2857 12945
all 12946
spec 1441 794 2989
spec 12947 435 12948
spec 12944 5 12949
mp 12917 12950 2989
mp 1184 12951 2989
refl 435
law 12953
subst 12893 435 5 12952 12954
* 70 794
= 12956 112
= 1 435
= 1097 1513
imp 12959 89
all 12960
imp 12961 89
+ 1518 590
= 17 12963
imp 12964 89
all 12965
imp 12966 89
imp 12967 89
imp 12962 12968
imp 12969 89
imp 12970 89
imp 1510 12971
imp 12972 89
imp 12973 89
imp 247 12974
imp 12975 89
imp 12976 89
all 12977
imp 12978 89
imp 12979 89
all 12980
imp 12981 89
= 2907 1478
imp 12983 89
all 12984
imp 12985 89
+ 1483 761
= 17 12987
imp 12988 89
all 12989
imp 12990 89
imp 12991 89
imp 12986 12992
imp 12993 89
imp 12994 89
imp 1475 12995
imp 12996 89
imp 12997 89
imp 247 12998
imp 12999 89
imp 13000 89
all 13001
imp 13002 89
imp 13003 89
all 13004
imp 13005 89
imp 10147 3918
imp 13006 13007
= 736 1159
imp 13009 89
all 13010
imp 13011 89
+ 1164 112
= 17 13013
imp 13014 89
all 13015
imp 13016 89
imp 13017 89
imp 13012 13018
imp 13019 89
imp 13020 89
imp 1155 13021
imp 13022 89
imp 13023 89
imp 247 13024
imp 13025 89
imp 13026 89
all 13027
imp 13028 89
imp 13029 89
all 13030
imp 13031 89
imp 13032 104
imp 1184 13033
all 13034
spec 1441 590 2989
spec 13035 127 13036
spec 13008 1 13037
mp 12982 13038 2989
imp 582 286
all 13040
all 13041
* 369 5
s 13043
= 633 13044
imp 13045 89
all 13046
imp 13047 89
* 1 13044
+ 13049 127
= 17 13050
imp 13051 89
all 13052
imp 13053 89
imp 13054 89
imp 13048 13055
imp 13056 89
imp 13057 89
imp 13042 13058
imp 13059 89
imp 13060 89
imp 247 13061
imp 13062 89
imp 13063 89
all 13064
imp 13065 89
imp 13066 89
all 13067
imp 13068 89
+ 794 590
= 1109 13070
+ 1 127
+ 1 761
= 13072 13073
= 127 761
imp 13074 13075
= 12579 13
= 435 5
imp 13077 13078
all 13079
spec 46 112 2989
spec 13080 590 13081
spec 13076 794 13082
= 3528 1
+ 894 761
= 1 13085
refl 13070
law 13087
subst 13086 13070 894 2989 13088
subst 13084 894 13070 13089 2989
mp 13071 13083 13090
subst 13069 112 590 13091 2989
mp 3995 13039 13092
refl 127
law 13094
subst 12958 127 1 13093 13095
subst 12957 1 127 13096 2989
subst 12892 5 435 12955 13097
subst 12779 17 583 12890 13098
intro 13099
mp 1186 2989 2989
intro 13101
intro 13102
mp 1188 2989 13103
intro 13104
dne 13105
mp 1186 13100 13106
intro 13107
mp 999 2989 2989
intro 13109
intro 13110
mp 1188 2989 13111
intro 13112
dne 13113
mp 999 13108 13114
intro 13115
mp 1189 2989 2989
intro 13117
intro 13118
mp 1191 2989 13119
intro 13120
dne 13121
mp 1189 13116 13122
intro 13123
mp 1184 2989 2989
intro 13125
intro 13126
mp 1191 2989 13127
intro 13128
dne 13129
mp 1184 13124 13130
intro 13131
mp 1192 2989 2989
intro 13133
intro 13134
mp 1194 2989 13135
intro 13136
dne 13137
mp 1192 13132 13138
intro 13139
mp 1147 2989 2989
intro 13141
intro 13142
mp 1194 2989 13143
intro 13144
dne 13145
mp 1147 13140 13146
intro 13147
mp 1195 2989 2989
intro 13149
intro 13150
mp 1197 2989 13151
intro 13152
dne 13153
mp 1195 13148 13154
intro 13155
mp 1110 2989 2989
intro 13157
intro 13158
mp 1197 2989 13159
intro 13160
dne 13161
mp 1110 13156 13162
intro 13163
mp 1198 13164 2989
mp 12777 2989 13165
intro 13166
gen 13167
mp 1200 2989 13168
intro 13169
dne 13170
mp 12775 2989 13171
intro 13172
gen 13173
mp 1203 2989 13174
intro 13175
dne 13176
mp 12773 2989 13177
intro 13178
gen 13179
mp 1206 2989 13180
intro 13181
dne 13182
mp 12772 2989 13183
intro 13184
gen 13185
mp 1209 12771 13186
intro 13187
dne 13188
intro 13189
intro 13190
intro 13191
intro 13192
intro 13193
gen 13194
gen 13195
gen 13196
gen 13197
gen 13198
gen 13199
gen 13200
mp 1454 12761 13201
intro 13202
= 633 8928
imp 13204 89
all 13205
imp 13206 89
+ 8933 127
= 17 13208
imp 13209 89
all 13210
imp 13211 89
imp 13212 89
imp 13207 13213
imp 13214 89
imp 13215 89
imp 8926 13216
imp 13217 89
imp 13218 89
imp 247 13219
imp 13220 89
imp 13221 89
all 13222
imp 13223 89
imp 13224 89
all 13225
imp 13226 89
imp 8953 104
imp 13227 13228
all 13229
all 13230
imp 1441 13231
all 13232
imp 1341 104
imp 1282 13234
all 13235
all 13236
ind 1441
spec 1343 5 2989
mp 1282 13239 2989
subst 2807 51 1 8914 13240
intro 13241
intro 13242
gen 13243
gen 13244
mp 13237 13238 13245
= 17 374
imp 13247 89
imp 999 13248
imp 13249 89
imp 13250 89
all 13251
= 169 903
imp 13253 89
all 13254
imp 13255 89
imp 13256 286
all 13257
all 13258
* 5880 5
s 13260
= 736 13261
imp 13262 89
all 13263
imp 13264 89
* 1 13261
+ 13266 112
= 17 13267
imp 13268 89
all 13269
imp 13270 89
imp 13271 89
imp 13265 13272
imp 13273 89
imp 13274 89
imp 13259 13275
imp 13276 89
imp 13277 89
imp 247 13278
imp 13279 89
imp 13280 89
all 13281
imp 13282 89
imp 13283 89
all 13284
imp 13285 89
= 5 642
imp 13287 89
imp 7932 13288
imp 13289 89
imp 13290 89
all 13291
imp 13292 89
imp 13286 13293
spec 1412 17 2989
spec 13294 5 13295
mp 13227 13296 2989
= 17 642
imp 13298 89
imp 7932 13299
imp 13300 89
imp 13301 89
all 13302
= 633 13261
imp 13304 89
all 13305
imp 13306 89
+ 13266 127
= 17 13308
imp 13309 89
all 13310
imp 13311 89
imp 13312 89
imp 13307 13313
imp 13314 89
imp 13315 89
imp 13259 13316
imp 13317 89
imp 13318 89
imp 247 13319
imp 13320 89
imp 13321 89
all 13322
imp 13323 89
imp 13324 89
all 13325
imp 13326 89
= 169 1043
imp 13328 89
all 13329
imp 13330 89
imp 13331 286
all 13332
all 13333
* 6240 5
s 13335
= 736 13336
imp 13337 89
all 13338
imp 13339 89
* 1 13336
+ 13341 112
= 17 13342
imp 13343 89
all 13344
imp 13345 89
imp 13346 89
imp 13340 13347
imp 13348 89
imp 13349 89
imp 13334 13350
imp 13351 89
imp 13352 89
imp 247 13353
imp 13354 89
imp 13355 89
all 13356
imp 13357 89
imp 13358 89
all 13359
imp 13360 89
= 5 9108
imp 13362 89
imp 7880 13363
imp 13364 89
imp 13365 89
all 13366
imp 13367 89
imp 13361 13368
spec 1412 112 2989
spec 13369 5 13370
mp 13327 13371 2989
= 10263 1
mp 13298 2989 2989
intro 13374
intro 13375
mp 13300 2989 13376
intro 13377
dne 13378
subst 4829 17 642 13379 5217
= 10263 9108
imp 7880 2807
imp 930 13382
imp 3969 104
imp 1820 13384
all 13385
spec 13386 5 2989
spec 13383 1 13387
= 112 639
imp 13389 89
imp 965 13390
intro 3454
intro 13392
mp 13391 2989 13393
intro 13394
dne 13395
mp 965 13388 13396
mp 7932 2989 2989
intro 13398
intro 13399
mp 13300 2989 13400
intro 13401
dne 13402
mp 7932 13397 13403
refl 639
law 13405
subst 13381 5 1 13404 13406
subst 13373 642 17 13380 13407
mp 13389 2989 2989
intro 13409
intro 13410
mp 13391 2989 13411
intro 13412
dne 13413
subst 4828 639 17 13408 13414
mp 4827 2989 13415
intro 13416
gen 13417
mp 13303 13372 13418
intro 13419
dne 13420
mp 37 2989 13421
intro 13422
gen 13423
mp 13252 13297 13424
intro 13425
dne 13426
intro 13427
intro 13428
gen 13429
gen 13430
intro 13431
gen 13432
mp 13233 13246 13433
mp 1442 13203 13434
intro 13435
imp 13252 89
= 112 642
imp 13438 89
imp 7932 13439
imp 13440 89
imp 13441 89
all 13442
imp 13443 89
s 10263
= 7 13445
imp 13446 89
all 13447
imp 13448 89
* 1 13445
+ 13450 5
= 112 13451
imp 13452 89
all 13453
imp 13454 89
imp 13455 89
imp 13449 13456
imp 13457 89
imp 13458 89
all 13459
= 435 259
imp 13461 89
all 13462
imp 13463 89
imp 13464 89
imp 257 13465
imp 13466 89
imp 13467 89
all 13468
imp 13469 89
all 13470
spec 406 5 2989
spec 13471 1 13472
spec 404 112 13473
= 127 9108
imp 13475 89
imp 7880 13476
imp 13477 89
imp 13478 89
all 13479
imp 13480 89
spec 13479 1 2989
= 127 240
imp 13483 89
all 13484
imp 13485 89
imp 13486 89
imp 238 13487
imp 13488 89
= 583 259
imp 13490 89
all 13491
imp 13492 89
imp 13493 89
imp 257 13494
imp 13495 89
= 583 278
imp 13497 89
all 13498
imp 13499 89
imp 13500 89
imp 276 13501
imp 13502 89
imp 13496 13503
imp 969 13504
all 13505
all 13506
= 169 974
imp 13508 89
all 13509
imp 13510 89
+ 979 17
= 127 13512
imp 13513 89
all 13514
imp 13515 89
imp 13516 89
imp 13511 13517
imp 13518 89
imp 13519 89
imp 13507 13520
imp 13521 89
imp 13522 89
imp 13489 13523
imp 13524 89
imp 13525 89
all 13526
imp 13527 89
spec 7930 17 2989
s 10288
= 232 13530
imp 13531 89
all 13532
imp 13533 89
* 1 13530
+ 13535 51
= 112 13536
imp 13537 89
all 13538
imp 13539 89
imp 13540 89
imp 13534 13541
imp 13542 89
* 270 127
s 13544
= 269 13545
imp 13546 89
all 13547
imp 13548 89
* 1 13545
+ 13550 267
= 435 13551
imp 13552 89
all 13553
imp 13554 89
imp 13555 89
imp 13549 13556
imp 13557 89
imp 818 13558
imp 1372 13559
all 13560
all 13561
imp 13562 13459
imp 13563 89
imp 13564 89
imp 13543 13565
imp 13566 89
spec 13526 5 2989
mp 13543 2989 2989
= 7 455
imp 13570 89
all 13571
imp 13572 89
* 1 455
+ 13574 5
= 583 13575
imp 13576 89
all 13577
imp 13578 89
imp 13579 89
imp 13573 13580
imp 13581 89
+ 13044 1
* 5477 435
s 13584
= 13583 13585
imp 13586 89
all 13587
imp 13588 89
* 1 13585
+ 13590 13043
= 583 13591
imp 13592 89
all 13593
imp 13594 89
imp 13595 89
imp 13589 13596
imp 13597 89
imp 13582 13598
imp 6382 13599
* 270 583
s 13601
= 269 13602
imp 13603 89
all 13604
imp 13605 89
* 1 13602
+ 13607 267
= 590 13608
imp 13609 89
all 13610
imp 13611 89
imp 13612 89
imp 13606 13613
imp 13614 89
imp 599 13615
imp 13331 13616
all 13617
spec 13618 5 2989
spec 13600 1 13619
= 2451 938
imp 13621 89
all 13622
imp 13623 89
= 736 5
imp 13625 89
all 13626
imp 13627 89
imp 3036 13628
imp 3230 13629
imp 108 6594
imp 5717 13631
all 13632
spec 125 6 2989
spec 13633 583 13634
spec 13630 844 13635
mp 1372 13636 2989
spec 102 583 2989
mp 13624 13637 13638
mp 8923 13620 13639
mp 818 13640 2989
intro 13641
intro 13642
gen 13643
gen 13644
mp 13562 2989 13645
mp 13458 13646 2989
intro 13647
mp 13564 13569 13648
intro 13649
mp 13567 13568 13650
intro 13651
mp 13528 13529 13652
intro 13653
mp 7932 2989 13654
+ 1377 1
* 1643 17
s 13657
= 13656 13658
imp 13659 89
all 13660
imp 13661 89
* 1 13658
+ 13663 1376
= 112 13664
imp 13665 89
all 13666
imp 13667 89
imp 13668 89
imp 13662 13669
imp 13670 89
= 633 13658
imp 13672 89
all 13673
imp 13674 89
+ 13663 127
= 112 13676
imp 13677 89
all 13678
imp 13679 89
imp 13680 89
imp 13675 13681
imp 13682 89
* 5880 112
s 13684
= 902 13685
imp 13686 89
all 13687
imp 13688 89
* 1 13685
+ 13690 435
= 127 13691
imp 13692 89
all 13693
imp 13694 89
imp 13695 89
imp 13689 13696
imp 13697 89
= 7 13685
imp 13699 89
all 13700
imp 13701 89
+ 13690 5
= 127 13703
imp 13704 89
all 13705
imp 13706 89
imp 13707 89
imp 13702 13708
imp 13709 89
imp 13710 4828
imp 13698 13711
* 6240 127
s 13713
= 169 13714
imp 13715 89
all 13716
imp 13717 89
* 1 13714
+ 13719 17
= 435 13720
imp 13721 89
all 13722
imp 13723 89
imp 13724 89
imp 13718 13725
imp 13726 89
= 7 13714
imp 13728 89
all 13729
imp 13730 89
+ 13719 5
= 435 13732
imp 13733 89
all 13734
imp 13735 89
imp 13736 89
imp 13731 13737
imp 13738 89
imp 13739 104
imp 13727 13740
all 13741
= 169 455
imp 13743 89
all 13744
imp 13745 89
+ 13574 17
= 583 13747
imp 13748 89
all 13749
imp 13750 89
imp 13751 89
imp 13746 13752
imp 13753 89
imp 13582 104
imp 13754 13755
all 13756
all 13757
= 590 533
imp 13759 89
all 13760
imp 13761 89
imp 13762 89
imp 531 13763
imp 13764 89
= 590 688
imp 13766 89
all 13767
imp 13768 89
imp 13769 89
imp 687 13770
imp 13771 89
imp 13772 104
imp 13765 13773
all 13774
all 13775
all 13776
spec 701 17 2989
spec 13777 5 13778
spec 13758 632 13779
spec 13742 112 13780
spec 13712 642 13781
mp 13683 13782 2989
= 902 634
imp 13784 89
all 13785
imp 13786 89
= 2139 844
imp 13788 89
all 13789
imp 13790 89
s 10266
= 7 13792
imp 13793 89
all 13794
imp 13795 89
* 1 13792
+ 13797 5
= 127 13798
imp 13799 89
all 13800
imp 13801 89
imp 13802 89
imp 13796 13803
imp 13804 89
+ 974 1
= 13806 13685
imp 13807 89
all 13808
imp 13809 89
+ 13690 973
= 127 13811
imp 13812 89
all 13813
imp 13814 89
imp 13815 89
imp 13810 13816
imp 13817 89
imp 13805 13818
imp 13791 13819
imp 8923 13559
all 13821
spec 13822 127 2989
spec 13820 1 13823
spec 92 632 2989
mp 13787 13824 13825
mp 13458 13826 2989
mp 13671 13783 13827
mp 13438 13655 13828
intro 13829
mp 13441 13482 13830
intro 13831
mp 13481 2989 13832
intro 13833
gen 13834
mp 13460 13474 13835
intro 13836
dne 13837
intro 13838
mp 1356 2989 2989
intro 13840
intro 13841
mp 1358 2989 13842
intro 13843
dne 13844
mp 1356 13839 13845
intro 13846
mp 851 2989 2989
intro 13848
intro 13849
mp 1358 2989 13850
intro 13851
dne 13852
mp 851 13847 13853
intro 13854
mp 1359 2989 2989
intro 13856
intro 13857
mp 1361 2989 13858
intro 13859
dne 13860
mp 1359 13855 13861
intro 13862
mp 247 2989 2989
intro 13864
intro 13865
mp 1361 2989 13866
intro 13867
dne 13868
mp 247 13863 13869
intro 13870
mp 1362 13871 2989
mp 13444 2989 13872
intro 13873
gen 13874
mp 1364 2989 13875
intro 13876
dne 13877
mp 13437 2989 13878
intro 13879
gen 13880
mp 1367 2989 13881
intro 13882
dne 13883
intro 13884
gen 13885
gen 13886
mp 1413 13436 13887
intro 13888
= 5 51
= 17 51
= 633 13530
imp 13892 89
all 13893
imp 13894 89
+ 13535 127
= 112 13896
imp 13897 89
all 13898
imp 13899 89
imp 13900 89
imp 13895 13901
imp 13902 89
= 7 13530
imp 13904 89
all 13905
imp 13906 89
+ 13535 5
= 112 13908
imp 13909 89
all 13910
imp 13911 89
imp 13912 89
imp 13907 13913
imp 13914 89
imp 13915 4236
imp 13903 13916
s 10291
= 169 13918
imp 13919 89
all 13920
imp 13921 89
* 1 13918
+ 13923 17
= 127 13924
imp 13925 89
all 13926
imp 13927 89
imp 13928 89
imp 13922 13929
imp 13930 89
= 7 13918
imp 13932 89
all 13933
imp 13934 89
+ 13923 5
= 127 13936
imp 13937 89
all 13938
imp 13939 89
imp 13940 89
imp 13935 13941
imp 13942 89
imp 13943 104
imp 13931 13944
all 13945
= 583 533
imp 13947 89
all 13948
imp 13949 89
imp 13950 89
imp 531 13951
imp 13952 89
= 583 688
imp 13954 89
all 13955
imp 13956 89
imp 13957 89
imp 687 13958
imp 13959 89
imp 13960 104
imp 13953 13961
all 13962
all 13963
all 13964
spec 701 5 2989
spec 13965 1 13966
spec 699 0 13967
spec 13946 17 13968
spec 13917 51 13969
mp 1329 13970 2989
mp 247 13971 2989
intro 13972
mp 1329 2989 2989
intro 13974
intro 13975
mp 1331 2989 13976
intro 13977
dne 13978
mp 1329 13973 13979
intro 13980
mp 289 2989 2989
intro 13982
intro 13983
mp 1331 2989 13984
intro 13985
dne 13986
mp 289 13981 13987
intro 13988
mp 1332 2989 2989
intro 13990
intro 13991
mp 1334 2989 13992
intro 13993
dne 13994
mp 1332 13989 13995
intro 13996
mp 1334 2989 13866
intro 13998
dne 13999
mp 247 13997 14000
intro 14001
mp 1335 14002 2989
mp 13891 2989 14003
intro 14004
gen 14005
mp 1337 2989 14006
intro 14007
dne 14008
mp 13890 2989 14009
intro 14010
gen 14011
mp 1340 2989 14012
intro 14013
dne 14014
intro 14015
gen 14016
mp 1344 13889 14017
intro 14018
imp 204 89
spec 630 1 2989
spec 629 5 14021
mp 14020 14022 2989
mp 186 2989 14023
intro 14024
dne 14025
intro 14026
gen 14027
gen 14028
mp 1317 14019 14029
intro 14030
imp 251 1231
= 2 17
imp 14033 89
all 14034
imp 14035 89
= 1233 435
imp 930 1291
imp 14038 89
imp 14039 89
imp 14037 14040
imp 14041 89
imp 14042 89
all 14043
imp 14044 89
imp 14045 89
all 14046
imp 14047 89
imp 14048 89
all 14049
imp 14050 89
imp 14051 89
all 14052
imp 14053 89
imp 14036 14054
imp 14055 89
imp 14032 14056
imp 14057 89
* 55 51
= 14059 1
+ 0 5
= 14061 5
+ 0 17
= 14063 17
= 14059 5
= 736 0
imp 14066 89
all 14067
imp 14068 89
imp 14069 1231
= 2 112
imp 14071 89
all 14072
imp 14073 89
= 1233 583
imp 1070 1291
imp 14076 89
imp 14077 89
imp 14075 14078
imp 14079 89
imp 14080 89
all 14081
imp 14082 89
imp 14083 89
all 14084
imp 14085 89
imp 14086 89
all 14087
imp 14088 89
imp 14089 89
all 14090
imp 14091 89
imp 14074 14092
imp 14093 89
imp 14070 14094
imp 14095 89
imp 14065 14096
imp 1402 14097
imp 301 14098
imp 1437 14099
imp 14064 14100
= 1233 112
= 633 0
imp 14103 89
all 14104
imp 14105 89
imp 14106 1231
= 2 127
imp 14108 89
all 14109
imp 14110 89
= 1233 590
imp 1796 1291
imp 14113 89
imp 14114 89
imp 14112 14115
imp 14116 89
imp 14117 89
all 14118
imp 14119 89
imp 14120 89
all 14121
imp 14122 89
imp 14123 89
all 14124
imp 14125 89
imp 14126 89
all 14127
imp 14128 89
imp 14111 14129
imp 14130 89
imp 14107 14131
imp 14132 89
imp 1284 14133
imp 999 14134
imp 1282 14135
imp 7633 14136
imp 14102 14137
all 14138
+ 0 127
= 14140 127
= 902 0
imp 14142 89
all 14143
imp 14144 89
imp 14145 1231
= 2 435
imp 14147 89
all 14148
imp 14149 89
= 1233 761
imp 1503 1291
imp 14152 89
imp 14153 89
imp 14151 14154
imp 14155 89
imp 14156 89
all 14157
imp 14158 89
imp 14159 89
all 14160
imp 14161 89
imp 14162 89
all 14163
imp 14164 89
imp 14165 89
all 14166
imp 14167 89
imp 14150 14168
imp 14169 89
imp 14146 14170
imp 14171 89
imp 1284 14172
imp 7932 14173
imp 1282 14174
imp 1258 14175
imp 14141 14176
all 14177
all 14178
= 2139 0
imp 14180 89
all 14181
imp 14182 89
imp 14183 1231
= 2 583
imp 14185 89
all 14186
imp 14187 89
= 1233 794
imp 2175 1291
imp 14190 89
imp 14191 89
imp 14189 14192
imp 14193 89
imp 14194 89
all 14195
imp 14196 89
imp 14197 89
all 14198
imp 14199 89
imp 14200 89
all 14201
imp 14202 89
imp 14203 89
all 14204
imp 14205 89
imp 14188 14206
imp 14207 89
imp 14184 14208
imp 14209 89
imp 1284 14210
imp 999 14211
imp 1282 14212
imp 930 14213
imp 14037 14214
all 14215
all 14216
all 14217
= 1097 0
imp 14219 89
all 14220
imp 14221 89
imp 14222 1102
= 2 590
imp 14224 89
all 14225
imp 14226 89
= 1233 894
imp 1282 1190
imp 14229 89
imp 14230 89
imp 1147 14231
imp 14232 89
imp 14233 89
imp 14228 14234
imp 14235 89
imp 14236 89
all 14237
imp 14238 89
imp 14239 89
all 14240
imp 14241 89
imp 14242 89
all 14243
imp 14244 89
imp 14245 89
all 14246
imp 14247 89
imp 14227 14248
imp 14249 89
imp 14223 14250
imp 14251 89
imp 1096 14252
imp 999 14253
imp 1282 14254
imp 1070 14255
imp 14075 14256
all 14257
all 14258
all 14259
all 14260
spec 7824 0 7825
spec 14261 51 14262
spec 14218 5 14263
spec 14179 1 14264
spec 14139 51 14265
spec 14101 1 14266
spec 3 5 2989
mp 14062 14267 14268
mp 843 14269 2989
mp 301 14270 2989
mp 843 14271 2989
* 233 51
= 14273 1
= 14273 52
refl 14059
law 14276
subst 14275 55 1 12137 14277
subst 14274 52 1 7841 14278
mp 14060 14272 14279
mp 14058 2989 14280
intro 14281
gen 14282
mp 887 7562 14283
intro 14284
dne 14285
gen 14286
mp 1313 14031 14287
intro 14288
spec 181 583 2989
= 2907 5
imp 14291 89
all 14292
imp 14293 89
imp 2455 14294
imp 4833 14295
= 4872 17
imp 14297 89
all 14298
imp 14299 89
= 4872 5
imp 14301 89
all 14302
imp 14303 89
imp 108 14304
imp 14300 14305
all 14306
spec 125 844 2989
spec 14307 435 14308
spec 14296 583 14309
mp 1101 14310 2989
mp 1108 14311 12770
mp 7744 14290 14312
intro 14313
dne 14314
intro 14315
mp 1103 2989 14316
+ 761 583
= 14318 794
imp 3969 4014
imp 14320 89
imp 14321 89
imp 2199 14322
imp 14323 89
imp 14324 89
imp 2175 14325
imp 14326 89
imp 14327 89
imp 14319 14328
imp 14329 89
imp 14330 89
all 14331
imp 14332 89
imp 14333 89
all 14334
imp 14335 89
imp 14336 89
all 14337
imp 14338 89
spec 1208 112 2989
+ 590 435
= 14341 761
= 1097 1478
imp 14343 89
all 14344
imp 14345 89
+ 1483 590
= 17 14347
imp 14348 89
all 14349
imp 14350 89
imp 14351 89
imp 14346 14352
imp 14353 89
imp 14354 89
imp 1475 14355
imp 14356 89
imp 14357 89
imp 247 14358
imp 14359 89
imp 14360 89
all 14361
imp 14362 89
imp 14363 89
all 14364
imp 14365 89
imp 10545 89
imp 7880 14367
imp 14368 89
imp 14369 89
imp 1538 14370
imp 14371 89
imp 14372 89
imp 14366 14373
imp 14374 89
imp 14375 89
imp 14342 14376
imp 14377 89
imp 14378 89
all 14379
imp 14380 89
imp 14381 89
all 14382
imp 14383 89
spec 14337 17 2989
= 6121 590
= 2139 1513
imp 14387 89
all 14388
imp 14389 89
+ 1518 583
= 17 14391
imp 14392 89
all 14393
imp 14394 89
imp 14395 89
imp 14390 14396
imp 14397 89
imp 14398 89
imp 1510 14399
imp 14400 89
imp 14401 89
imp 247 14402
imp 14403 89
imp 14404 89
all 14405
imp 14406 89
imp 14407 89
all 14408
imp 14409 89
imp 10537 89
imp 7932 14411
imp 14412 89
imp 14413 89
imp 1070 14414
imp 14415 89
imp 14416 89
imp 14410 14417
imp 14418 89
imp 14419 89
imp 14386 14420
imp 14421 89
imp 14422 89
all 14423
imp 14424 89
spec 14382 5 2989
spec 14423 1 2989
mp 1034 2989 2989
mp 1070 2989 2989
mp 1096 13109 2989
intro 14430
mp 1617 4153 14431
intro 14432
mp 1734 14429 14433
intro 14434
mp 1737 14428 14435
intro 14436
mp 1740 14427 14437
intro 14438
mp 14425 14426 14439
intro 14440
mp 14384 14385 14441
intro 14442
mp 14339 14340 14443
intro 14444
intro 14445
mp 1211 14317 14446
intro 14447
intro 14448
intro 14449
intro 14450
intro 14451
intro 14452
gen 14453
gen 14454
gen 14455
gen 14456
gen 14457
gen 14458
gen 14459
mp 1226 14289 14460
intro 14461
mp 891 2989 4775
spec 181 5 2989
imp 108 13628
imp 1731 14465
spec 13633 1 13634
spec 14466 5 14467
mp 186 14468 2989
mp 204 14469 2989
mp 7566 14464 14470
intro 14471
dne 14472
intro 14473
mp 1026 14463 14474
intro 14475
intro 14476
gen 14477
gen 14478
mp 1032 14462 14479
intro 14480
imp 1368 89
all 14482
imp 14483 89
imp 888 14484
all 14485
imp 1341 89
all 14487
imp 14488 89
ind 888
spec 14487 51 2989
mp 301 14491 2989
intro 14492
mp 14489 14490 14493
imp 8953 89
all 14495
imp 14496 89
spec 14495 58 2989
* 634 112
s 14499
+ 14500 1
= 14501 8928
imp 14502 89
all 14503
imp 14504 89
+ 8933 14499
= 17 14506
imp 14507 89
all 14508
imp 14509 89
imp 14510 89
imp 14505 14511
imp 14512 89
imp 14513 89
imp 8926 14514
imp 14515 89
imp 14516 89
imp 247 14517
imp 14518 89
imp 14519 89
all 14520
imp 14521 89
imp 14522 89
all 14523
imp 14524 89
imp 1402 14525
spec 884 5 2989
spec 14526 1 14527
mp 843 14528 2989
mp 882 14498 14529
intro 14530
mp 14497 2989 14531
intro 14532
gen 14533
mp 887 2989 14534
intro 14535
dne 14536
intro 14537
gen 14538
mp 14486 14494 14539
mp 889 14481 14540
intro 14541
* 634 127
s 14543
+ 14544 1
= 14545 8928
imp 14546 89
all 14547
imp 14548 89
+ 8933 14543
= 17 14550
imp 14551 89
all 14552
imp 14553 89
imp 14554 89
imp 14549 14555
imp 14556 89
imp 14557 89
imp 8926 14558
imp 14559 89
imp 14560 89
imp 247 14561
imp 14562 89
imp 14563 89
all 14564
imp 14565 89
imp 14566 89
all 14567
imp 14568 89
* 844 435
s 14570
+ 14571 1
= 14572 13261
imp 14573 89
all 14574
imp 14575 89
+ 13266 14570
= 17 14577
imp 14578 89
all 14579
imp 14580 89
imp 14581 89
imp 14576 14582
imp 14583 89
imp 14584 89
imp 13259 14585
imp 14586 89
imp 14587 89
imp 247 14588
imp 14589 89
imp 14590 89
all 14591
imp 14592 89
imp 14593 89
all 14594
imp 14595 89
= 7 452
imp 14597 89
all 14598
imp 14599 89
* 1 452
+ 14601 5
= 583 14602
imp 14603 89
all 14604
imp 14605 89
imp 14606 89
imp 14600 14607
imp 14608 89
imp 14609 266
imp 13256 14610
all 14611
all 14612
imp 14613 89
imp 14584 14614
imp 14615 89
imp 14616 89
all 14617
imp 14618 89
imp 14619 89
all 14620
imp 599 266
imp 13331 14622
all 14623
all 14624
imp 14625 89
imp 13349 14626
imp 14627 89
imp 14628 89
all 14629
imp 14630 89
imp 14631 89
all 14632
imp 14633 89
* 369 17
= 794 763
imp 14636 89
all 14637
imp 14638 89
imp 14639 89
imp 760 14640
imp 14641 89
imp 14642 266
imp 754 14643
all 14644
all 14645
imp 14646 89
imp 750 14647
imp 14648 89
imp 14649 89
all 14650
imp 14651 89
imp 14652 89
all 14653
imp 14654 89
all 14655
all 14656
spec 786 5 2989
spec 14657 1 14658
spec 784 369 14659
spec 14634 14635 14660
* 938 583
s 14662
+ 14663 1
= 14664 13336
imp 14665 89
all 14666
imp 14667 89
+ 13341 14662
= 17 14669
imp 14670 89
all 14671
imp 14672 89
imp 14673 89
imp 14668 14674
imp 14675 89
imp 14676 89
imp 13334 14677
imp 14678 89
imp 14679 89
imp 247 14680
imp 14681 89
imp 14682 89
all 14683
imp 14684 89
imp 14685 89
all 14686
imp 14687 89
* 903 590
s 14689
+ 14690 1
= 14691 6492
imp 14692 89
all 14693
imp 14694 89
+ 6497 14689
= 17 14696
imp 14697 89
all 14698
imp 14699 89
imp 14700 89
imp 14695 14701
imp 14702 89
imp 14703 89
imp 6490 14704
imp 14705 89
imp 14706 89
imp 247 14707
imp 14708 89
imp 14709 89
all 14710
imp 14711 89
imp 14712 89
all 14713
imp 14714 89
= 112 240
imp 14716 89
all 14717
imp 14718 89
imp 14719 89
imp 238 14720
imp 14721 89
= 435 278
imp 14723 89
all 14724
imp 14725 89
imp 14726 89
imp 276 14727
imp 14728 89
imp 13467 14729
imp 13331 14730
all 14731
all 14732
= 112 14669
imp 14734 89
all 14735
imp 14736 89
imp 14737 89
imp 14668 14738
imp 14739 89
imp 14740 89
imp 14733 14741
imp 14742 89
imp 14743 89
imp 14722 14744
imp 14745 89
imp 14746 89
all 14747
imp 14748 89
spec 14713 5 2989
spec 14747 1 2989
= 232 13918
imp 14752 89
all 14753
imp 14754 89
+ 13923 51
= 127 14756
imp 14757 89
all 14758
imp 14759 89
imp 14760 89
imp 14755 14761
imp 14762 89
= 302 844
imp 14764 89
all 14765
imp 14766 89
= 302 938
imp 14768 89
all 14769
imp 14770 89
* 51 127
s 14772
= 7 14773
imp 14774 89
all 14775
imp 14776 89
* 1 14773
+ 14778 5
= 435 14779
imp 14780 89
all 14781
imp 14782 89
imp 14783 89
imp 14777 14784
imp 14785 89
imp 14786 13915
imp 14771 14787
spec 14612 0 2989
spec 14788 51 14789
spec 306 435 2989
mp 14767 14790 14791
mp 14763 14792 2989
mp 247 2989 14793
= 5 590
imp 14795 89
* 270 435
s 14797
= 269 14798
imp 14799 89
all 14800
imp 14801 89
* 1 14798
+ 14803 267
= 583 14804
imp 14805 89
all 14806
imp 14807 89
imp 14808 89
imp 14802 14809
imp 14810 89
= 6473 903
imp 14812 89
all 14813
imp 14814 89
= 5478 1043
imp 14816 89
all 14817
imp 14818 89
* 5477 583
s 14820
= 7 14821
imp 14822 89
all 14823
imp 14824 89
* 1 14821
+ 14826 5
= 590 14827
imp 14828 89
all 14829
imp 14830 89
imp 14831 89
imp 14825 14832
imp 14833 89
* 5477 127
s 14835
= 7 14836
imp 14837 89
all 14838
imp 14839 89
* 1 14836
+ 14841 5
= 435 14842
imp 14843 89
all 14844
imp 14845 89
imp 14846 89
imp 14840 14847
imp 14848 89
imp 14834 14849
imp 14819 14850
imp 770 14609
imp 6487 14852
all 14853
spec 14854 6 2989
spec 14851 58 14855
= 5478 6
imp 14857 89
all 14858
imp 14859 89
imp 13628 14860
spec 175 6 2989
spec 14861 590 14862
mp 969 14863 2989
mp 14815 14856 14864
= 736 794
imp 14866 89
all 14867
imp 14868 89
* 369 583
s 14870
= 7 14871
imp 14872 89
all 14873
imp 14874 89
* 1 14871
+ 14876 5
= 590 14877
imp 14878 89
all 14879
imp 14880 89
imp 14881 89
imp 14875 14882
imp 14883 89
= 13583 14821
imp 14885 89
all 14886
imp 14887 89
+ 14826 13043
= 590 14889
imp 14890 89
all 14891
imp 14892 89
imp 14893 89
imp 14888 14894
imp 14895 89
imp 14884 14896
imp 14869 14897
* 270 590
s 14899
= 269 14900
imp 14901 89
all 14902
imp 14903 89
* 1 14900
+ 14905 267
= 761 14906
imp 14907 89
all 14908
imp 14909 89
imp 14910 89
imp 14904 14911
imp 14912 89
imp 770 14913
imp 898 14914
all 14915
spec 14916 5 2989
spec 14898 1 14917
mp 969 14918 2989
all 14854
imp 1917 804
all 14921
all 14922
= 736 1043
imp 14924 89
all 14925
imp 14926 89
imp 695 14884
imp 14927 14928
imp 14923 14929
* 168 794
s 14931
= 7 14932
imp 14933 89
all 14934
imp 14935 89
* 1 14932
+ 14937 5
= 894 14938
imp 14939 89
all 14940
imp 14941 89
imp 14942 89
imp 14936 14943
imp 14944 89
imp 14945 770
imp 1583 14946
all 14947
all 14948
imp 14609 770
imp 6487 14950
imp 14949 14951
all 14952
* 168 894
s 14954
= 7 14955
imp 14956 89
all 14957
imp 14958 89
* 1 14955
+ 14960 5
= 1035 14961
imp 14962 89
all 14963
imp 14964 89
imp 14965 89
imp 14959 14966
imp 14967 89
imp 14968 803
imp 582 14969
all 14970
all 14971
imp 599 803
imp 811 14973
imp 14972 14974
all 14975
all 14976
* 168 1035
s 14978
= 7 14979
imp 14980 89
all 14981
imp 14982 89
* 1 14979
+ 14984 5
= 1156 14985
imp 14986 89
all 14987
imp 14988 89
imp 14989 89
imp 14983 14990
imp 14991 89
= 894 592
imp 14993 89
all 14994
imp 14995 89
imp 14996 89
imp 589 14997
imp 14998 89
imp 14992 14999
imp 582 15000
all 15001
all 15002
= 761 714
imp 15004 89
all 15005
imp 15006 89
imp 15007 89
imp 712 15008
imp 15009 89
imp 15010 14945
imp 811 15011
imp 15003 15012
all 15013
all 15014
all 15015
* 168 1156
s 15017
= 7 15018
imp 15019 89
all 15020
imp 15021 89
* 1 15018
+ 15023 5
= 1119 15024
imp 15025 89
all 15026
imp 15027 89
imp 15028 89
imp 15022 15029
imp 15030 89
imp 15031 599
imp 582 15032
all 15033
all 15034
imp 818 14968
imp 811 15036
imp 15035 15037
all 15038
all 15039
all 15040
all 15041
= 1148 796
imp 15043 89
all 15044
imp 15045 89
imp 15046 89
imp 793 15047
imp 15048 89
imp 15049 599
imp 582 15050
all 15051
all 15052
= 1156 592
imp 15054 89
all 15055
imp 15056 89
imp 15057 89
imp 589 15058
imp 15059 89
imp 818 15060
imp 811 15061
imp 15053 15062
all 15063
all 15064
all 15065
all 15066
all 15067
spec 827 435 2989
spec 15068 127 15069
spec 15042 112 15070
spec 15016 17 15071
spec 14977 938 15072
spec 14953 5 15073
spec 14930 1 15074
mp 14920 15075 2989
mp 13256 15076 2989
mp 266 15077 2989
mp 14609 14919 15078
mp 14811 14865 15079
intro 15080
= 25 761
imp 15082 89
all 15083
imp 15084 89
imp 2807 89
imp 15086 13628
imp 121 15087
spec 210 5 2989
spec 15088 590 15089
= 736 6
imp 15091 89
all 15092
imp 15093 89
imp 15094 121
spec 338 5 2989
spec 15095 590 15096
mp 13256 15097 2989
mp 15085 15090 15098
mp 14796 15099 2989
mp 969 15081 15100
mp 285 2989 15101
intro 15102
* 6 17
s 15104
+ 15105 1
s 6
* 15107 127
s 15108
= 15106 15109
imp 15110 89
all 15111
imp 15112 89
* 1 15109
+ 15114 15104
= 435 15115
imp 15116 89
all 15117
imp 15118 89
imp 15119 89
imp 15113 15120
imp 15121 89
subst 3921 5 590 2989 4005
+ 1045 1
* 1921 127
s 15125
= 15124 15126
imp 15127 89
all 15128
imp 15129 89
* 1 15126
+ 15131 1044
= 435 15132
imp 15133 89
all 15134
imp 15135 89
imp 15136 89
imp 15130 15137
imp 15138 89
= 7 9114
imp 15140 89
all 15141
imp 15142 89
* 1 9114
+ 15144 5
= 127 15145
imp 15146 89
all 15147
imp 15148 89
imp 15149 89
imp 15143 15150
imp 15151 89
= 1097 9114
imp 15153 89
all 15154
imp 15155 89
+ 15144 590
= 127 15157
imp 15158 89
all 15159
imp 15160 89
imp 15161 89
imp 15156 15162
imp 15163 89
= 2907 9141
imp 15165 89
all 15166
imp 15167 89
* 1 9141
+ 15169 761
= 435 15170
imp 15171 89
all 15172
imp 15173 89
imp 15174 89
imp 15168 15175
imp 15176 89
= 7 9141
imp 15178 89
all 15179
imp 15180 89
+ 15169 5
= 435 15182
imp 15183 89
all 15184
imp 15185 89
imp 15186 89
imp 15181 15187
imp 15188 89
imp 15189 12853
imp 15177 15190
= 169 9168
imp 15192 89
all 15193
imp 15194 89
* 1 9168
+ 15196 17
= 583 15197
imp 15198 89
all 15199
imp 15200 89
imp 15201 89
imp 15195 15202
imp 15203 89
= 7 9168
imp 15205 89
all 15206
imp 15207 89
+ 15196 5
= 583 15209
imp 15210 89
all 15211
imp 15212 89
imp 15213 89
imp 15208 15214
imp 15215 89
imp 15216 104
imp 15204 15217
all 15218
= 169 14871
imp 15220 89
all 15221
imp 15222 89
+ 14876 17
= 590 15224
imp 15225 89
all 15226
imp 15227 89
imp 15228 89
imp 15223 15229
imp 15230 89
imp 14884 104
imp 15231 15232
all 15233
all 15234
= 761 533
imp 15236 89
all 15237
imp 15238 89
imp 15239 89
imp 531 15240
imp 15241 89
= 761 688
imp 15243 89
all 15244
imp 15245 89
imp 15246 89
imp 687 15247
imp 15248 89
imp 15249 104
imp 15242 15250
all 15251
all 15252
all 15253
spec 701 112 2989
spec 15254 17 15255
spec 15235 590 15256
spec 15219 583 15257
spec 15191 1 15258
* 903 435
s 15260
= 1097 15261
imp 15262 89
all 15263
imp 15264 89
* 1 15261
+ 15266 590
= 583 15267
imp 15268 89
all 15269
imp 15270 89
imp 15271 89
imp 15265 15272
imp 15273 89
= 2907 903
imp 15275 89
all 15276
imp 15277 89
= 4872 1043
imp 15279 89
all 15280
imp 15281 89
* 1043 583
s 15283
= 7 15284
imp 15285 89
all 15286
imp 15287 89
* 1 15284
+ 15289 5
= 590 15290
imp 15291 89
all 15292
imp 15293 89
imp 15294 89
imp 15288 15295
imp 15296 89
imp 15297 15189
imp 15282 15298
spec 14854 590 2989
spec 15299 583 15300
spec 92 938 2989
mp 15278 15301 15302
mp 15274 15303 2989
mp 15164 15259 15304
= 169 496
imp 15306 89
all 15307
imp 15308 89
* 1 496
+ 15310 17
= 435 15311
imp 15312 89
all 15313
imp 15314 89
imp 15315 89
imp 15309 15316
imp 15317 89
subst 15318 5 590 2989 2989
mp 15152 15305 15319
subst 15139 583 1 15320 2989
subst 15122 590 5 15123 15321
mp 285 2989 15322
intro 15323
mp 14796 15103 15324
intro 15325
dne 15326
intro 15327
intro 15328
gen 15329
gen 15330
mp 13259 2989 15331
mp 14584 15332 2989
intro 15333
mp 14587 14794 15334
intro 15335
mp 14590 14751 15336
intro 15337
mp 14749 14750 15338
intro 15339
intro 15340
mp 14613 2989 2989
intro 15342
intro 15343
mp 14615 2989 15344
intro 15345
dne 15346
mp 14613 15341 15347
intro 15348
mp 14584 2989 2989
intro 15350
intro 15351
mp 14615 2989 15352
intro 15353
dne 15354
mp 14584 15349 15355
intro 15356
mp 14616 15357 2989
mp 14715 2989 15358
intro 15359
gen 15360
mp 14618 2989 15361
intro 15362
dne 15363
mp 14688 2989 15364
intro 15365
gen 15366
mp 14621 14661 15367
intro 15368
dne 15369
intro 15370
mp 750 2989 2989
intro 15372
intro 15373
mp 833 2989 15374
intro 15375
dne 15376
mp 750 15371 15377
intro 15378
mp 831 2989 2989
intro 15380
intro 15381
mp 833 2989 15382
intro 15383
dne 15384
mp 831 15379 15385
intro 15386
mp 834 2989 2989
intro 15388
intro 15389
mp 836 2989 15390
intro 15391
dne 15392
mp 834 15387 15393
intro 15394
mp 836 2989 13866
intro 15396
dne 15397
mp 247 15395 15398
intro 15399
mp 837 15400 2989
mp 14596 2989 15401
intro 15402
gen 15403
mp 839 2989 15404
intro 15405
dne 15406
mp 14569 2989 15407
intro 15408
gen 15409
mp 842 2989 15410
intro 15411
dne 15412
intro 15413
gen 15414
gen 15415
mp 885 14542 15416
intro 15417
* 369 590
s 15419
= 7 15420
imp 15421 89
all 15422
imp 15423 89
* 1 15420
+ 15425 5
= 761 15426
imp 15427 89
all 15428
imp 15429 89
imp 15430 89
imp 15424 15431
imp 15432 89
imp 15433 89
all 15434
imp 803 89
all 15436
imp 15437 89
= 894 259
imp 15439 89
all 15440
imp 15441 89
imp 15442 89
imp 257 15443
imp 15444 89
imp 15445 89
all 15446
imp 15447 89
all 15448
spec 406 583 2989
spec 15449 435 15450
spec 15438 5 15451
= 169 15420
imp 15453 89
all 15454
imp 15455 89
+ 15425 17
= 761 15457
imp 15458 89
all 15459
imp 15460 89
imp 15461 89
imp 15456 15462
imp 15463 89
* 632 761
s 15465
= 7 15466
imp 15467 89
all 15468
imp 15469 89
* 1 15466
+ 15471 5
= 794 15472
imp 15473 89
all 15474
imp 15475 89
imp 15476 89
imp 15470 15477
imp 15478 89
* 632 583
s 15480
= 169 15481
imp 15482 89
all 15483
imp 15484 89
* 1 15481
+ 15486 17
= 590 15487
imp 15488 89
all 15489
imp 15490 89
imp 15491 89
imp 15485 15492
imp 15493 89
= 7 15481
imp 15495 89
all 15496
imp 15497 89
+ 15486 5
= 590 15499
imp 15500 89
all 15501
imp 15502 89
imp 15503 89
imp 15498 15504
imp 15505 89
imp 15506 104
imp 15494 15507
* 634 590
s 15509
= 169 15510
imp 15511 89
all 15512
imp 15513 89
* 1 15510
+ 15515 17
= 761 15516
imp 15517 89
all 15518
imp 15519 89
imp 15520 89
imp 15514 15521
imp 15522 89
= 7 15510
imp 15524 89
all 15525
imp 15526 89
+ 15515 5
= 761 15528
imp 15529 89
all 15530
imp 15531 89
imp 15532 89
imp 15527 15533
imp 15534 89
imp 15535 104
imp 15523 15536
all 15537
* 369 761
s 15539
= 169 15540
imp 15541 89
all 15542
imp 15543 89
* 1 15540
+ 15545 17
= 794 15546
imp 15547 89
all 15548
imp 15549 89
imp 15550 89
imp 15544 15551
imp 15552 89
= 7 15540
imp 15554 89
all 15555
imp 15556 89
+ 15545 5
= 794 15558
imp 15559 89
all 15560
imp 15561 89
imp 15562 89
imp 15557 15563
imp 15564 89
imp 15565 104
imp 15553 15566
all 15567
all 15568
= 894 533
imp 15570 89
all 15571
imp 15572 89
imp 15573 89
imp 531 15574
imp 15575 89
= 894 688
imp 15577 89
all 15578
imp 15579 89
imp 15580 89
imp 687 15581
imp 15582 89
imp 15583 104
imp 15576 15584
all 15585
all 15586
all 15587
spec 701 435 2989
spec 15588 127 15589
spec 15569 17 15590
spec 15538 1 15591
spec 15508 5 15592
imp 15479 15506
imp 1577 15594
imp 754 14946
all 15596
spec 15597 17 2989
spec 15595 1 15598
mp 1911 15599 2989
mp 15433 15600 2989
mp 13582 15593 15601
mp 13754 15602 2989
subst 15479 1 5 15603 2989
mp 15464 2989 15604
intro 15605
gen 15606
mp 15435 15452 15607
intro 15608
dne 15609
intro 15610
intro 15611
intro 15612
gen 15613
gen 15614
gen 15615
gen 15616
gen 15617
gen 15618
gen 15619
mp 828 15418 15620
intro 15621
imp 434 354
imp 315 15623
all 15624
+ 435 17
+ 15626 1
= 15627 5
imp 15628 89
all 15629
imp 15630 89
imp 15631 89
imp 15625 15632
imp 15633 89
imp 15634 89
imp 315 15635
imp 15636 89
imp 15637 89
all 15638
+ 1771 1
= 15640 5
imp 15641 89
all 15642
imp 15643 89
imp 15644 89
imp 357 15645
imp 15646 89
imp 15647 89
imp 315 15648
imp 15649 89
imp 15650 89
all 15651
imp 15652 89
spec 367 113 2989
spec 15653 5 15654
imp 803 266
imp 1372 15656
all 15657
all 15658
imp 15659 89
imp 1425 15660
imp 15661 89
imp 15662 89
all 15663
imp 15664 89
imp 15665 89
all 15666
imp 15667 89
imp 770 721
imp 754 15669
all 15670
all 15671
imp 15672 89
all 15673
imp 4578 354
imp 315 15675
all 15676
imp 803 721
imp 1372 15678
all 15679
all 15680
imp 15681 89
all 15682
imp 15683 89
imp 2607 15684
imp 15677 15685
imp 315 15686
imp 14945 721
imp 582 15688
all 15689
all 15690
imp 15691 89
all 15692
imp 15693 89
imp 2455 15694
imp 357 15695
imp 315 15696
all 15697
= 1035 592
imp 15699 89
all 15700
imp 15701 89
imp 15702 89
imp 589 15703
imp 15704 89
imp 15705 721
imp 582 15706
all 15707
all 15708
imp 15709 89
all 15710
imp 15711 89
imp 3036 15712
imp 357 15713
imp 315 15714
all 15715
all 15716
spec 734 127 2989
spec 15717 112 15718
spec 15698 17 15719
spec 15687 1 15720
mp 315 15721 2989
mp 15625 15722 2989
= 2145 15626
imp 15724 89
all 15725
imp 15726 89
= 1104 1771
imp 15728 89
all 15729
imp 15730 89
imp 15644 2607
imp 15731 15732
= 2451 17
imp 15734 89
all 15735
imp 15736 89
imp 108 2455
imp 15737 15738
all 15739
spec 125 127 2989
spec 15740 10423 15741
spec 15733 1 15742
= 10423 10423
spec 15725 5 2989
refl 10423
law 15746
mp 15744 15745 15747
intro 15748
mp 15727 15743 15749
mp 15631 15750 2989
mp 2546 15723 15751
imp 14945 266
imp 969 15753
all 15754
all 15755
imp 15756 89
imp 7621 15757
imp 15758 89
imp 15759 89
all 15760
imp 15761 89
imp 15762 89
all 15763
imp 15764 89
= 633 14500
imp 15766 89
all 15767
imp 15768 89
* 1 14500
+ 15770 127
= 5 15771
imp 15772 89
all 15773
imp 15774 89
imp 15775 89
imp 15769 15776
imp 15777 89
= 127 14602
imp 15779 89
all 15780
imp 15781 89
imp 15782 89
imp 14600 15783
imp 15784 89
= 112 14602
imp 15786 89
all 15787
imp 15788 89
imp 15789 89
imp 14600 15790
imp 15791 89
imp 15785 15792
imp 1372 15793
all 15794
all 15795
imp 15796 89
imp 15778 15797
imp 15798 89
imp 15799 89
all 15800
imp 4578 487
imp 315 15802
all 15803
= 8 583
imp 15805 89
all 15806
imp 15807 89
imp 15808 568
imp 315 15809
all 15810
* 844 127
s 15812
= 169 15813
imp 15814 89
all 15815
imp 15816 89
* 1 15813
+ 15818 17
= 5 15819
imp 15820 89
all 15821
imp 15822 89
imp 15823 89
imp 15817 15824
imp 15825 89
= 435 592
imp 15827 89
all 15828
imp 15829 89
imp 15830 89
imp 589 15831
imp 15832 89
imp 15833 606
imp 969 15834
all 15835
all 15836
imp 15837 89
imp 15826 15838
imp 15839 89
imp 15840 89
all 15841
imp 15842 89
imp 350 15843
imp 15811 15844
imp 564 15845
imp 350 439
imp 315 15847
all 15848
= 5 13747
imp 15850 89
all 15851
imp 15852 89
imp 15853 89
imp 13746 15854
imp 15855 89
= 583 763
imp 15857 89
all 15858
imp 15859 89
imp 15860 89
imp 760 15861
imp 15862 89
= 112 763
imp 15864 89
all 15865
imp 15866 89
imp 15867 89
imp 760 15868
imp 15869 89
imp 15863 15870
imp 582 15871
all 15872
all 15873
imp 15874 89
imp 15856 15875
imp 15876 89
imp 15877 89
all 15878
imp 15879 89
imp 434 15880
imp 15849 15881
imp 430 15882
all 15883
spec 622 1 2989
spec 621 5 15885
spec 15884 112 15886
spec 15846 17 15887
mp 311 15888 2989
mp 15804 15889 2989
= 15640 17
imp 15891 89
all 15892
imp 15893 89
= 113 1771
imp 15895 89
all 15896
imp 15897 89
= 128 6747
imp 15899 89
all 15900
imp 15901 89
+ 6747 1
= 15903 5
imp 15904 89
all 15905
imp 15906 89
imp 15907 706
imp 15902 15908
imp 108 2546
imp 4188 15910
all 15911
spec 125 17 2989
spec 15912 15626 15913
spec 15909 5 15914
+ 17 435
= 15916 15626
spec 15896 435 2989
= 113 4558
spec 15 17 2989
spec 15919 435 15920
mp 15917 15918 15921
intro 15922
mp 15898 15915 15923
mp 15894 15924 2989
mp 117 15890 15925
= 2139 940
imp 15927 89
all 15928
imp 15929 89
+ 945 583
= 17 15931
imp 15932 89
all 15933
imp 15934 89
imp 15935 89
imp 15930 15936
imp 15937 89
imp 14968 266
imp 934 15939
all 15940
all 15941
imp 15942 89
imp 15938 15943
imp 15944 89
imp 15945 89
all 15946
imp 15947 89
imp 15948 89
all 15949
imp 15950 89
spec 15949 1 2989
imp 803 15792
imp 1372 15953
all 15954
all 15955
imp 15956 89
imp 15778 15957
imp 15958 89
spec 15760 17 2989
mp 15778 2989 2989
= 435 14877
imp 15962 89
all 15963
imp 15964 89
imp 15965 89
imp 14875 15966
imp 15967 89
= 127 14877
imp 15969 89
all 15970
imp 15971 89
imp 15972 89
imp 14875 15973
imp 15974 89
imp 15968 15975
imp 3230 15976
= 435 763
imp 15978 89
all 15979
imp 15980 89
imp 15981 89
imp 760 15982
imp 15983 89
imp 15863 15984
imp 934 15985
all 15986
spec 15987 5 2989
spec 15977 1 15988
mp 1372 15989 2989
* 369 794
s 15991
= 7 15992
imp 15993 89
all 15994
imp 15995 89
* 1 15992
+ 15997 5
= 894 15998
imp 15999 89
all 16000
imp 16001 89
imp 16002 89
imp 15996 16003
imp 16004 89
imp 16005 15968
imp 3230 16006
imp 14968 15863
imp 934 16008
all 16009
spec 16010 5 2989
spec 16007 1 16011
mp 1372 16012 2989
mp 803 16013 2989
mp 15785 15990 16014
intro 16015
intro 16016
gen 16017
gen 16018
mp 15956 15961 16019
intro 16020
mp 15959 15960 16021
intro 16022
mp 15762 15952 16023
intro 16024
intro 16025
mp 15796 2989 2989
intro 16027
intro 16028
mp 15798 2989 16029
intro 16030
dne 16031
mp 15796 16026 16032
intro 16033
intro 15961
intro 16035
mp 15798 2989 16036
intro 16037
dne 16038
mp 15778 16034 16039
intro 16040
mp 15799 16041 2989
mp 15951 2989 16042
intro 16043
gen 16044
mp 15801 15926 16045
intro 16046
dne 16047
mp 15765 2989 16048
intro 16049
gen 16050
mp 15674 15752 16051
intro 16052
dne 16053
intro 16054
mp 15631 2989 2989
intro 16056
intro 16057
mp 15633 2989 16058
intro 16059
dne 16060
mp 15631 16055 16061
intro 16062
mp 15625 2989 2989
intro 16064
intro 16065
mp 15633 2989 16066
intro 16067
dne 16068
mp 15625 16063 16069
intro 16070
mp 15634 2989 2989
intro 16072
intro 16073
mp 15636 2989 16074
intro 16075
dne 16076
mp 15634 16071 16077
intro 16078
mp 315 2989 2989
intro 16080
intro 16081
mp 15636 2989 16082
intro 16083
dne 16084
mp 315 16079 16085
intro 16086
mp 15637 16087 2989
mp 15668 2989 16088
intro 16089
gen 16090
mp 15639 15655 16091
intro 16092
dne 16093
gen 16094
gen 16095
gen 16096
gen 16097
mp 787 15622 16098
intro 16099
imp 770 15792
imp 4431 16101
all 16102
all 16103
imp 16104 89
all 16105
imp 16106 89
imp 350 16107
all 16108
spec 16108 5 2989
spec 92 5 2989
mp 7571 16110 16111
intro 16112
= 169 632
imp 16114 89
all 16115
imp 16116 89
imp 16117 16101
all 16118
all 16119
imp 16120 89
all 16121
imp 16122 89
imp 494 16123
imp 16108 16124
all 16125
imp 251 722
all 16127
all 16128
imp 16129 89
all 16130
imp 16131 89
imp 14036 16132
ind 16108
= 0 259
imp 16135 89
all 16136
imp 16137 89
imp 16138 89
imp 257 16139
imp 16140 89
imp 14609 16141
imp 251 16142
all 16143
all 16144
spec 16130 0 2989
imp 97 13628
imp 14069 16147
spec 13633 0 13634
spec 16148 5 16149
mp 251 16150 2989
spec 97 5 2989
mp 14036 16151 16152
mp 7566 14464 16153
intro 16154
dne 16155
intro 16156
intro 16157
gen 16158
gen 16159
mp 16145 16146 16160
intro 16161
intro 16162
mp 16133 16134 16163
mp 350 2989 2989
= 169 634
imp 16166 89
all 16167
imp 16168 89
imp 803 606
imp 16169 16170
all 16171
all 16172
imp 16173 89
all 16174
imp 16175 89
imp 14884 89
all 16177
imp 770 89
all 16179
imp 16180 89
= 794 259
imp 16182 89
all 16183
imp 16184 89
imp 16185 89
imp 257 16186
imp 16187 89
imp 16188 89
all 16189
imp 16190 89
all 16191
spec 406 435 2989
spec 16192 127 16193
spec 16181 5 16194
imp 14945 15870
imp 848 16196
all 16197
all 16198
imp 16199 89
all 16200
imp 16201 89
* 632 435
s 16203
= 169 16204
imp 16205 89
all 16206
imp 16207 89
* 1 16204
+ 16209 17
= 5 16210
imp 16211 89
all 16212
imp 16213 89
imp 16214 89
imp 16208 16215
imp 16216 89
imp 15984 15870
imp 754 16218
all 16219
all 16220
imp 16221 89
imp 16217 16222
imp 16223 89
imp 16224 89
all 16225
= 302 435
imp 16227 89
all 16228
imp 16229 89
= 59 583
imp 16231 89
all 16232
imp 16233 89
imp 4578 16234
imp 315 16235
all 16236
* 634 583
s 16238
= 169 16239
imp 16240 89
all 16241
imp 16242 89
* 1 16239
+ 16244 17
= 5 16245
imp 16246 89
all 16247
imp 16248 89
imp 16249 89
imp 16243 16250
imp 16251 89
= 583 796
imp 16253 89
all 16254
imp 16255 89
imp 16256 89
imp 793 16257
imp 16258 89
= 112 796
imp 16260 89
all 16261
imp 16262 89
imp 16263 89
imp 793 16264
imp 16265 89
imp 16259 16266
imp 1372 16267
all 16268
all 16269
imp 16270 89
imp 16252 16271
imp 16272 89
imp 16273 89
all 16274
imp 16275 89
imp 4578 16276
imp 16237 16277
imp 16230 16278
= 302 583
imp 16280 89
all 16281
imp 16282 89
= 59 590
imp 16284 89
all 16285
imp 16286 89
imp 350 16287
imp 315 16288
all 16289
= 5 15457
imp 16291 89
all 16292
imp 16293 89
imp 16294 89
imp 15456 16295
imp 16296 89
= 590 14938
imp 16298 89
all 16299
imp 16300 89
imp 16301 89
imp 14936 16302
imp 16303 89
= 112 14938
imp 16305 89
all 16306
imp 16307 89
imp 16308 89
imp 14936 16309
imp 16310 89
imp 16304 16311
imp 582 16312
all 16313
all 16314
imp 16315 89
imp 16297 16316
imp 16317 89
imp 16318 89
all 16319
imp 16320 89
imp 15808 16321
imp 16290 16322
imp 16283 16323
all 16324
= 761 592
imp 16326 89
all 16327
imp 16328 89
imp 16329 89
imp 589 16330
imp 16331 89
imp 16332 606
imp 582 16333
all 16334
all 16335
imp 16336 89
imp 578 16337
imp 16338 89
imp 16339 89
all 16340
imp 16341 89
imp 350 16342
imp 571 16343
imp 564 16344
all 16345
all 16346
spec 622 5 2989
spec 16347 112 16348
spec 16325 17 16349
spec 16279 1 16350
mp 430 16351 2989
= 8 590
imp 16353 89
all 16354
imp 16355 89
imp 16356 16234
imp 315 16357
spec 16358 1 2989
mp 315 16359 2989
imp 2546 108
imp 5755 16361
spec 125 1 2989
spec 124 112 16363
spec 16362 435 16364
mp 434 16365 2989
mp 6061 16366 2989
mp 15808 16360 16367
intro 16368
intro 16369
gen 16370
mp 442 16352 16371
= 2451 127
imp 16373 89
all 16374
imp 16375 89
imp 3036 108
imp 15085 16377
spec 124 583 16363
spec 16378 112 16379
* 632 590
s 16381
= 7 16382
imp 16383 89
all 16384
imp 16385 89
* 1 16382
+ 16387 5
= 761 16388
imp 16389 89
all 16390
imp 16391 89
imp 16392 89
imp 16386 16393
imp 16394 89
= 8 761
imp 16396 89
all 16397
imp 16398 89
imp 16395 16399
= 8 794
imp 16401 89
all 16402
imp 16403 89
imp 803 16404
all 16405
= 8 894
imp 16407 89
all 16408
imp 16409 89
imp 15445 16410
all 16411
all 16412
spec 627 583 2989
spec 16413 435 16414
spec 16406 17 16415
spec 16400 1 16416
mp 14884 16417 2989
mp 16356 16380 16418
mp 16376 16419 2989
mp 434 16372 16420
imp 14968 16266
imp 8923 16422
all 16423
all 16424
imp 16425 89
all 16426
imp 16427 89
spec 16426 1 2989
= 5 435
imp 16430 89
= 583 15558
imp 16432 89
all 16433
imp 16434 89
imp 16435 89
imp 15557 16436
imp 16437 89
= 127 15558
imp 16439 89
all 16440
imp 16441 89
imp 16442 89
imp 15557 16443
imp 16444 89
imp 16438 16445
imp 3082 16446
= 435 14938
imp 16448 89
all 16449
imp 16450 89
imp 16451 89
imp 14936 16452
imp 16453 89
imp 16304 16454
imp 969 16455
all 16456
spec 16457 5 2989
spec 16447 1 16458
mp 754 16459 2989
* 369 894
s 16461
= 7 16462
imp 16463 89
all 16464
imp 16465 89
* 1 16462
+ 16467 5
= 1035 16468
imp 16469 89
all 16470
imp 16471 89
imp 16472 89
imp 16466 16473
imp 16474 89
imp 16475 16438
imp 3082 16476
imp 14992 16304
imp 969 16478
all 16479
spec 16480 5 2989
spec 16477 1 16481
mp 754 16482 2989
mp 14945 16483 2989
mp 15984 16460 16484
intro 16485
spec 15088 435 15089
spec 15095 435 15096
mp 848 16488 2989
mp 5853 16487 16489
mp 16431 16490 2989
mp 754 16486 16491
mp 15870 2989 16492
intro 16493
* 6 761
s 16495
= 169 16496
imp 16497 89
all 16498
imp 16499 89
* 1 16496
+ 16501 17
= 127 16502
imp 16503 89
all 16504
imp 16505 89
imp 16506 89
imp 16500 16507
imp 16508 89
subst 3921 5 435 2989 4005
* 844 794
s 16511
= 7 16512
imp 16513 89
all 16514
imp 16515 89
* 1 16512
+ 16517 5
= 894 16518
imp 16519 89
all 16520
imp 16521 89
imp 16522 89
imp 16516 16523
imp 16524 89
* 938 761
s 16526
= 7 16527
imp 16528 89
all 16529
imp 16530 89
* 1 16527
+ 16532 5
= 127 16533
imp 16534 89
all 16535
imp 16536 89
imp 16537 89
imp 16531 16538
imp 16539 89
= 633 16512
imp 16541 89
all 16542
imp 16543 89
+ 16517 127
= 894 16545
imp 16546 89
all 16547
imp 16548 89
imp 16549 89
imp 16544 16550
imp 16551 89
* 938 894
s 16553
= 902 16554
imp 16555 89
all 16556
imp 16557 89
* 1 16554
+ 16559 435
= 1035 16560
imp 16561 89
all 16562
imp 16563 89
imp 16564 89
imp 16558 16565
imp 16566 89
= 7 16554
imp 16568 89
all 16569
imp 16570 89
+ 16559 5
= 1035 16572
imp 16573 89
all 16574
imp 16575 89
imp 16576 89
imp 16571 16577
imp 16578 89
imp 16579 4828
imp 16567 16580
* 903 1035
s 16582
= 169 16583
imp 16584 89
all 16585
imp 16586 89
* 1 16583
+ 16588 17
= 1156 16589
imp 16590 89
all 16591
imp 16592 89
imp 16593 89
imp 16587 16594
imp 16595 89
= 7 16583
imp 16597 89
all 16598
imp 16599 89
+ 16588 5
= 1156 16601
imp 16602 89
all 16603
imp 16604 89
imp 16605 89
imp 16600 16606
imp 16607 89
imp 16608 104
imp 16596 16609
all 16610
* 369 1156
s 16612
= 169 16613
imp 16614 89
all 16615
imp 16616 89
* 1 16613
+ 16618 17
= 1119 16619
imp 16620 89
all 16621
imp 16622 89
imp 16623 89
imp 16617 16624
imp 16625 89
= 7 16613
imp 16627 89
all 16628
imp 16629 89
+ 16618 5
= 1119 16631
imp 16632 89
all 16633
imp 16634 89
imp 16635 89
imp 16630 16636
imp 16637 89
imp 16638 104
imp 16626 16639
all 16640
all 16641
= 1148 533
imp 16643 89
all 16644
imp 16645 89
imp 16646 89
imp 531 16647
imp 16648 89
= 1148 688
imp 16650 89
all 16651
imp 16652 89
imp 16653 89
imp 687 16654
imp 16655 89
imp 16656 104
imp 16649 16657
all 16658
all 16659
all 16660
spec 701 794 2989
spec 16661 761 16662
spec 16642 435 16663
spec 16611 112 16664
spec 16581 1 16665
mp 16552 16666 2989
mp 16525 16667 2989
subst 16540 112 1 16668 2989
intro 16669
* 6 894
s 16671
= 169 16672
imp 16673 89
all 16674
imp 16675 89
* 1 16672
+ 16677 17
= 1035 16678
imp 16679 89
all 16680
imp 16681 89
imp 16682 89
imp 16676 16683
imp 16684 89
subst 12893 435 5 16510 12954
subst 16685 5 435 16686 2989
mp 16525 16670 16687
subst 16509 435 5 16510 16688
mp 15870 2989 16689
intro 16690
mp 16431 16494 16691
intro 16692
dne 16693
intro 16694
intro 16695
gen 16696
gen 16697
mp 16199 16429 16698
intro 16699
intro 16700
mp 16221 2989 2989
intro 16702
intro 16703
mp 16223 2989 16704
intro 16705
dne 16706
mp 16221 16701 16707
intro 16708
mp 16217 2989 2989
intro 16710
intro 16711
mp 16223 2989 16712
intro 16713
dne 16714
mp 16217 16709 16715
intro 16716
mp 16224 16717 2989
mp 16428 2989 16718
intro 16719
gen 16720
mp 16226 16421 16721
intro 16722
dne 16723
mp 16202 2989 16724
intro 16725
gen 16726
mp 16178 16195 16727
intro 16728
dne 16729
mp 16176 2989 16730
intro 16731
gen 16732
mp 16106 16165 16733
intro 16734
dne 16735
intro 16736
= 25 168
imp 16738 89
all 16739
imp 16740 89
imp 186 108
imp 16741 16742
spec 124 193 16363
spec 16743 17 16744
spec 102 1 2989
mp 102 16745 16746
mp 494 16747 2989
mp 350 16737 16748
intro 16749
intro 16750
gen 16751
mp 16126 16164 16752
mp 16109 16113 16753
intro 16754
intro 16755
intro 16756
gen 16757
gen 16758
gen 16759
gen 16760
mp 735 16100 16761
intro 16762
+ 541 5
= 16764 435
imp 16765 89
all 16766
imp 16767 89
imp 16768 89
imp 687 16769
imp 16770 89
+ 541 17
= 16772 435
imp 16773 89
all 16774
imp 16775 89
imp 16776 89
imp 531 16777
imp 16778 89
= 736 16204
imp 16780 89
all 16781
imp 16782 89
* 16204 1
+ 16784 112
= 16785 583
imp 16786 89
all 16787
imp 16788 89
imp 16789 89
imp 16783 16790
imp 16791 89
= 7 16204
imp 16793 89
all 16794
imp 16795 89
+ 16784 5
= 16797 583
imp 16798 89
all 16799
imp 16800 89
imp 16801 89
imp 16796 16802
imp 16803 89
imp 16804 2807
imp 16792 16805
* 16239 1
+ 16807 17
= 16808 590
imp 16809 89
all 16810
imp 16811 89
imp 16812 89
imp 16243 16813
imp 16814 89
= 7 16239
imp 16816 89
all 16817
imp 16818 89
+ 16807 5
= 16820 590
imp 16821 89
all 16822
imp 16823 89
imp 16824 89
imp 16819 16825
imp 16826 89
imp 16827 104
imp 16815 16828
all 16829
= 658 761
imp 16831 89
all 16832
imp 16833 89
imp 16834 89
imp 657 16835
imp 16836 89
= 375 761
imp 16838 89
all 16839
imp 16840 89
imp 16841 89
imp 373 16842
imp 16843 89
imp 16844 104
imp 16837 16845
all 16846
all 16847
spec 677 127 2989
spec 16848 252 16849
spec 16830 5 16850
spec 16806 1 16851
+ 16209 5
= 583 16853
imp 16854 89
all 16855
imp 16856 89
imp 16857 89
imp 16796 16858
imp 16859 89
imp 16860 16804
* 585 1
+ 16862 5
= 16863 590
imp 16864 89
all 16865
imp 16866 89
imp 16867 89
imp 589 16868
imp 16869 89
imp 599 16870
all 16871
= 761 259
imp 16873 89
all 16874
imp 16875 89
imp 16876 89
imp 257 16877
imp 16878 89
= 389 761
imp 16880 89
all 16881
imp 16882 89
imp 16883 89
imp 257 16884
imp 16885 89
imp 16879 16886
all 16887
all 16888
spec 682 127 2989
spec 16889 112 16890
spec 16872 17 16891
spec 16861 5 16892
mp 540 16893 2989
mp 16779 16852 16894
spec 16861 1 16892
mp 695 16896 2989
mp 16771 16895 16897
intro 16898
intro 16899
gen 16900
gen 16901
gen 16902
gen 16903
gen 16904
mp 702 16763 16905
intro 16906
mp 257 2989 2989
intro 16908
intro 16909
mp 265 2989 16910
intro 16911
dne 16912
mp 257 2989 16913
mp 263 2989 2989
intro 16915
intro 16916
mp 265 2989 16917
intro 16918
dne 16919
spec 16774 1 2989
* 499 5
+ 16922 17
= 16923 1
subst 12958 127 259 2989 13095
= 16923 42
= 541 532
spec 66 253 2989
spec 16927 1 16928
refl 389
law 16930
subst 16926 388 258 16929 16931
subst 16924 259 127 16925 16932
mp 390 16921 16933
intro 16934
mp 16776 2989 16935
intro 16936
gen 16937
mp 262 16920 16938
intro 16939
dne 16940
mp 393 16914 16941
intro 16942
intro 16943
gen 16944
gen 16945
gen 16946
gen 16947
mp 683 16907 16948
intro 16949
imp 644 89
all 16951
+ 639 17
= 640 16953
= 13072 4558
imp 16955 7884
spec 13080 17 13081
spec 16956 639 16957
+ 10263 127
= 16959 1
+ 9108 112
+ 10263 112
= 16961 16962
imp 350 2807
imp 121 16964
spec 214 5 2989
spec 16965 1 16966
= 736 634
imp 16968 89
all 16969
imp 16970 89
+ 1376 112
= 16972 583
+ 9108 127
= 16974 583
imp 16975 204
imp 16973 16976
imp 6119 16977
+ 973 127
= 16979 590
+ 10666 435
= 16981 590
imp 16982 204
imp 16980 16983
imp 6250 16984
all 16985
= 2139 903
imp 16987 89
all 16988
imp 16989 89
+ 939 435
= 16991 761
+ 10506 17
= 16993 761
imp 16994 204
imp 16992 16995
imp 16990 16996
all 16997
all 16998
+ 904 112
= 17000 794
* 903 1
+ 17002 17
= 17003 794
imp 17004 204
imp 17001 17005
imp 7066 17006
all 17007
all 17008
all 17009
= 640 894
= 643 894
imp 17012 204
imp 17011 17013
imp 638 17014
all 17015
all 17016
all 17017
all 17018
spec 652 435 2989
spec 17019 127 17020
spec 17010 17 17021
spec 16999 112 17022
spec 16986 1 17023
spec 16978 5 17024
mp 16971 17025 2989
mp 644 17026 2989
mp 641 17027 2989
mp 108 16967 17028
= 16959 583
= 16961 583
imp 17031 350
imp 17030 17032
imp 6745 17033
+ 973 435
= 17035 590
+ 10666 127
= 17037 590
imp 17038 204
imp 17036 17039
imp 6868 17040
all 17041
+ 939 583
= 17043 761
imp 17044 16995
imp 6963 17045
all 17046
all 17047
spec 17010 112 17021
spec 17048 17 17049
spec 17042 5 17050
spec 17034 1 17051
mp 638 17052 2989
mp 641 17053 2989
mp 644 17054 2989
mp 204 17029 17055
subst 3921 5 1 17056 4005
subst 4009 1 5 17057 4121
refl 16953
law 17059
subst 16963 5 1 17058 17060
= 1 16972
refl 643
law 17063
subst 17062 643 435 2989 17064
subst 12942 643 16953 17061 17065
subst 16960 435 16953 17066 2989
mp 16954 16958 17067
mp 4827 2989 17068
intro 17069
gen 17070
mp 16952 2989 17071
intro 17072
dne 17073
mp 37 2989 17074
intro 17075
gen 17076
mp 661 2989 17077
intro 17078
dne 17079
intro 17080
mp 669 2989 2989
intro 17082
intro 17083
mp 671 2989 17084
intro 17085
dne 17086
mp 669 17081 17087
intro 17088
mp 373 2989 2989
intro 17090
intro 17091
mp 671 2989 17092
intro 17093
dne 17094
mp 373 17089 17095
intro 17096
mp 672 17097 2989
intro 17098
mp 662 2989 2989
intro 17100
intro 17101
mp 664 2989 17102
intro 17103
dne 17104
mp 662 17099 17105
intro 17106
mp 657 2989 2989
intro 17108
intro 17109
mp 664 2989 17110
intro 17111
dne 17112
mp 657 17107 17113
intro 17114
mp 665 17115 2989
intro 17116
intro 17117
gen 17118
gen 17119
gen 17120
gen 17121
mp 678 16950 17122
intro 17123
s 16959
+ 17125 1
= 17126 16959
imp 17127 89
all 17128
imp 17129 89
spec 181 640 2989
+ 16972 1
= 17132 16959
imp 17133 89
all 17134
imp 17135 89
= 17126 16972
imp 17137 89
all 17138
imp 17139 89
+ 10266 435
s 17141
+ 17142 1
+ 10262 127
= 17143 17144
imp 17145 89
all 17146
imp 17147 89
+ 17144 1
= 17149 5
imp 17150 89
all 17151
imp 17152 89
= 17143 5
imp 17154 89
all 17155
imp 17156 89
imp 17153 17157
imp 17148 17158
* 938 127
+ 17160 583
s 17161
+ 17162 1
= 17163 17
imp 17164 89
all 17165
imp 17166 89
= 17163 5
imp 17168 89
all 17169
imp 17170 89
imp 108 17171
imp 17167 17172
all 17173
s 640
spec 125 17175 2989
spec 17174 643 17176
spec 17159 640 17177
+ 10263 634
+ 17179 1
= 17180 16972
imp 17181 89
all 17182
imp 17183 89
= 17126 17179
imp 17185 89
all 17186
imp 17187 89
+ 10266 844
= 17143 17189
imp 17190 89
all 17191
imp 17192 89
+ 17189 1
= 17194 5
imp 17195 89
all 17196
imp 17197 89
imp 17198 17157
imp 17193 17199
+ 639 632
spec 17174 17201 17176
spec 17200 643 17202
+ 10263 632
+ 17204 1
= 17205 17179
imp 17206 89
all 17207
imp 17208 89
= 17126 17204
imp 17210 89
all 17211
imp 17212 89
+ 10266 634
= 17143 17214
imp 17215 89
all 17216
imp 17217 89
+ 17214 1
= 17219 5
imp 17220 89
all 17221
imp 17222 89
imp 17223 17157
imp 17218 17224
+ 639 369
spec 17174 17226 17176
spec 17225 17201 17227
= 17175 17226
= 17125 1
imp 17230 17157
spec 110 17175 2989
spec 17231 17226 17232
= 1 17204
addS 639 112
law 17235
refl 17226
law 17237
subst 17234 17226 17175 17236 17238
mp 17229 17233 17239
mp 17213 17228 17240
+ 10263 1
= 17242 10263
imp 17243 89
all 17244
imp 17245 89
+ 10266 1
= 17247 10266
imp 17248 89
all 17249
imp 17250 89
+ 10266 5
= 17219 17252
imp 17253 89
all 17254
imp 17255 89
imp 6602 17256
imp 17251 17257
+ 17160 1
= 17259 17160
imp 17260 89
all 17261
imp 17262 89
+ 17160 17
+ 17264 1
+ 17160 5
= 17265 17266
imp 17267 89
all 17268
imp 17269 89
imp 108 17270
imp 17263 17271
all 17272
+ 15260 1
= 17274 112
imp 17275 89
all 17276
imp 17277 89
+ 15260 17
+ 17279 1
= 17280 135
imp 17281 89
all 17282
imp 17283 89
imp 108 17284
imp 17278 17285
all 17286
all 17287
spec 144 639 2989
spec 17288 639 17289
spec 17273 369 17290
spec 17258 632 17291
spec 92 639 2989
mp 17246 17292 17293
mp 638 17294 2989
mp 17209 17241 17295
mp 17188 17203 17296
+ 1376 1
= 17298 16972
imp 17299 89
all 17300
imp 17301 89
= 17180 1376
imp 17303 89
all 17304
imp 17305 89
= 17194 10262
imp 17307 89
all 17308
imp 17309 89
+ 10262 1
= 17311 5
imp 17312 89
all 17313
imp 17314 89
imp 17315 17198
imp 17310 17316
+ 17160 938
+ 17318 1
= 17319 17
imp 17320 89
all 17321
imp 17322 89
= 17319 5
imp 17324 89
all 17325
imp 17326 89
imp 108 17327
imp 17323 17328
all 17329
spec 125 17201 2989
spec 17330 642 17331
spec 17317 643 17332
* 634 168
+ 17334 1
= 17335 1376
imp 17336 89
all 17337
imp 17338 89
= 17180 17334
imp 17340 89
all 17341
imp 17342 89
* 844 369
= 17194 17344
imp 17345 89
all 17346
imp 17347 89
+ 17344 1
= 17349 5
imp 17350 89
all 17351
imp 17352 89
imp 17353 17198
imp 17348 17354
* 632 6
spec 17330 17356 17331
spec 17355 642 17357
= 17201 17356
= 17179 1
imp 17360 17198
spec 110 17201 2989
spec 17361 17356 17362
= 1 17334
mulS 632 5
law 17365
refl 17356
law 17367
subst 17364 17356 17201 17366 17368
mp 17359 17363 17369
mp 17343 17358 17370
= 17349 973
imp 17372 89
all 17373
imp 17374 89
imp 13628 17375
imp 13791 17376
= 1097 938
imp 17378 89
all 17379
imp 17380 89
+ 9111 1
= 17382 939
imp 17383 89
all 17384
imp 17385 89
imp 108 17386
imp 17381 17387
all 17388
* 903 17
+ 17390 1
= 17391 148
imp 17392 89
all 17393
imp 17394 89
imp 108 17395
imp 6317 17396
all 17397
all 17398
spec 157 632 2989
spec 17399 632 17400
spec 17389 6 17401
spec 17377 1 17402
mp 13787 17403 13825
mp 186 17404 2989
mp 17339 17371 17405
mp 17306 17333 17406
= 643 643
spec 17300 17 2989
mp 17408 17409 17064
intro 17410
mp 17302 17407 17411
mp 17184 17297 17412
mp 17140 17178 17413
= 643 640
= 16972 1
imp 17416 17153
spec 110 643 2989
spec 17417 640 17418
= 1 16959
refl 640
law 17421
subst 17420 640 435 2989 17422
subst 17416 435 640 17423 2989
mp 17415 17419 17424
mp 17136 17414 17425
mp 17130 17131 17426
intro 17427
mp 186 17428 14023
intro 17429
dne 17430
intro 17431
intro 17432
intro 17433
gen 17434
gen 17435
gen 17436
gen 17437
gen 17438
gen 17439
mp 653 17124 17440
intro 17441
imp 4009 89
spec 210 1 2989
spec 209 5 17444
mp 204 17445 4731
imp 2807 121
spec 110 5 2989
spec 17447 1 17448
subst 4009 1 5 2989 4121
mp 104 17449 17450
mp 108 2989 17451
intro 17452
mp 17443 17446 17453
intro 17454
gen 17455
gen 17456
mp 631 17442 17457
intro 17458
+ 5 258
= 17460 127
spec 5753 258 2989
* 5 499
+ 17 17463
= 17464 1
= 25 42
spec 15 5 2989
spec 17466 258 17467
subst 17465 259 127 16925 17468
mp 17461 17462 17469
intro 17470
mp 5755 2989 17471
intro 17472
gen 17473
mp 262 16920 17474
intro 17475
dne 17476
intro 17477
gen 17478
gen 17479
gen 17480
gen 17481
mp 628 17459 17482
intro 17483
* 6 435
s 17485
* 17486 1
* 16204 17
s 17488
= 17487 17489
imp 17490 89
all 17491
imp 17492 89
imp 2349 17493
all 17494
imp 17495 89
all 17496
imp 204 439
imp 315 17498
all 17499
* 6 583
s 17501
* 17502 1
* 14871 17
s 17504
= 17503 17505
imp 17506 89
all 17507
imp 17508 89
imp 494 17509
all 17510
imp 17511 89
all 17512
imp 17513 89
imp 17500 17514
imp 430 17515
spec 513 17 2989
spec 17516 5 17517
mp 564 17518 2989
mp 571 17519 2989
+ 16209 112
= 5 17521
imp 17522 89
all 17523
imp 17524 89
imp 17525 89
imp 16783 17526
imp 17527 89
imp 770 15870
imp 754 17529
all 17530
all 17531
imp 17532 89
imp 17528 17533
imp 17534 89
imp 17535 89
all 17536
imp 17537 89
s 16922
* 498 435
+ 17540 17
* 17539 17541
+ 435 17542
= 17543 533
imp 17544 89
all 17545
imp 17546 89
imp 17547 89
imp 531 17548
imp 17549 89
* 16239 112
s 17551
* 16238 590
+ 17553 127
* 17552 17554
+ 590 17555
= 17556 592
imp 17557 89
all 17558
imp 17559 89
imp 17560 89
imp 589 17561
imp 17562 89
imp 599 17563
imp 582 17564
all 17565
all 17566
imp 17567 89
imp 17550 17568
imp 17569 89
s 388
* 252 127
+ 17572 5
* 17571 17573
+ 127 17574
spec 17536 17575 2989
= 25 498
imp 17577 89
all 17578
imp 17579 89
imp 121 15094
spec 175 5 2989
spec 17581 252 17582
= 128 498
imp 17584 89
all 17585
imp 17586 89
imp 2546 121
imp 6030 17588
imp 108 706
imp 4436 17590
all 17591
spec 125 5 2989
spec 17592 112 17593
spec 17589 252 17594
mp 5722 17595 2989
+ 14772 1
= 17597 498
imp 17598 89
all 17599
imp 17600 89
= 128 14772
imp 17602 89
all 17603
imp 17604 89
* 51 435
= 2145 17606
imp 17607 89
all 17608
imp 17609 89
+ 17606 1
= 17611 5
imp 17612 89
all 17613
imp 17614 89
imp 17615 2546
imp 17610 17616
= 1104 17
imp 17618 89
all 17619
imp 17620 89
imp 108 2607
imp 17621 17622
all 17623
spec 125 112 2989
spec 17624 10291 17625
spec 17617 252 17626
= 112 10291
imp 4828 2546
spec 110 112 2989
spec 17629 10291 17630
= 1 14772
spec 56 112 2989
refl 10291
law 17634
subst 17632 10291 112 17633 17635
mp 17628 17631 17636
mp 17605 17627 17637
= 17611 639
imp 17639 89
all 17640
imp 17641 89
imp 2546 17642
imp 8973 17643
= 302 634
imp 17645 89
all 17646
imp 17647 89
+ 10288 1
= 17649 1376
imp 17650 89
all 17651
imp 17652 89
imp 108 17653
imp 17648 17654
all 17655
= 17649 148
imp 17657 89
all 17658
imp 17659 89
imp 108 17660
imp 564 17661
all 17662
all 17663
spec 157 51 2989
spec 17664 168 17665
spec 17656 112 17666
spec 17644 112 17667
mp 8969 17668 8982
spec 92 112 2989
mp 7234 17669 17670
mp 17601 17638 17671
mp 17587 17596 17672
mp 17580 17583 17673
mp 531 2989 17674
* 1 17573
+ 17676 127
* 17677 253
+ 17678 5
= 17575 17679
spec 17545 17677 2989
s 541
* 17682 17541
+ 435 17683
* 1 17541
+ 17685 435
* 17686 499
+ 17687 17
= 17684 17688
s 16784
* 16203 583
+ 17691 5
* 17690 17692
+ 583 17693
* 1 17692
+ 17695 583
* 17696 16204
+ 17697 5
= 17694 17698
all 17699
s 16807
* 16238 17
+ 17702 5
* 17701 17703
+ 17 17704
* 1 17703
+ 17706 17
* 17707 16239
+ 17708 5
= 17705 17709
all 17710
all 17711
spec 526 252 2989
spec 17712 127 17713
spec 17700 5 17714
spec 17689 1 17715
mp 17680 17681 17716
intro 17717
mp 17547 17675 17718
intro 17719
mp 17550 2989 17720
= 16862 17555
imp 17722 89
all 17723
imp 17724 89
* 15420 1
= 17726 5
imp 17727 89
all 17728
imp 17729 89
+ 761 5
= 17731 15457
imp 17732 89
all 17733
imp 17734 89
imp 17735 89
imp 15456 17736
imp 17737 89
imp 17730 17738
imp 15464 17739
+ 17691 112
* 17489 17741
= 169 15466
imp 17743 89
all 17744
imp 17745 89
+ 15471 17
= 794 17747
imp 17748 89
all 17749
imp 17750 89
imp 17751 89
imp 17746 17752
imp 17753 89
* 15466 1
= 17755 5
imp 17756 89
all 17757
imp 17758 89
+ 794 5
= 17760 17747
imp 17761 89
all 17762
imp 17763 89
imp 17764 89
imp 17746 17765
imp 17766 89
imp 17759 17767
imp 17754 17768
all 17769
= 169 15992
imp 17771 89
all 17772
imp 17773 89
+ 15997 17
= 894 17775
imp 17776 89
all 17777
imp 17778 89
imp 17779 89
imp 17774 17780
imp 17781 89
* 15992 1
= 17783 5
imp 17784 89
all 17785
imp 17786 89
+ 894 5
= 17788 17775
imp 17789 89
all 17790
imp 17791 89
imp 17792 89
imp 17774 17793
imp 17794 89
imp 17787 17795
imp 17782 17796
all 17797
all 17798
= 1035 533
imp 17800 89
all 17801
imp 17802 89
imp 17803 89
imp 531 17804
imp 17805 89
+ 1035 5
= 17807 533
imp 17808 89
all 17809
imp 17810 89
imp 17811 89
imp 531 17812
imp 17813 89
imp 545 17814
imp 17806 17815
all 17816
all 17817
all 17818
spec 559 583 2989
spec 17819 435 17820
spec 17799 5 17821
spec 17770 1 17822
spec 17740 17742 17823
mp 599 17824 2989
= 16862 17552
imp 17826 89
all 17827
imp 17828 89
* 844 590
s 17830
* 17831 127
s 17832
= 17726 17833
imp 17834 89
all 17835
imp 17836 89
* 17833 5
= 17726 17838
imp 17839 89
all 17840
imp 17841 89
imp 17837 17842
= 17755 17
imp 17844 89
all 17845
imp 17846 89
= 17755 69
imp 17848 89
all 17849
imp 17850 89
imp 17847 17851
all 17852
spec 335 17486 2989
spec 17853 17489 17854
spec 17843 17741 17855
* 6 590
s 17857
* 17858 1
= 17859 17833
imp 17860 89
all 17861
imp 17862 89
imp 2602 17863
spec 17864 5 2989
mp 582 17865 2989
mp 17829 17856 17866
mp 17725 17825 17867
intro 17868
intro 17869
gen 17870
gen 17871
mp 17567 17721 17872
intro 17873
mp 17570 17576 17874
intro 17875
mp 17538 2989 17876
intro 17877
gen 17878
mp 17497 17520 17879
intro 17880
dne 17881
intro 17882
intro 17883
intro 17884
gen 17885
gen 17886
gen 17887
gen 17888
mp 623 17484 17889
intro 17890
mp 531 2989 2989
intro 17892
intro 17893
mp 539 2989 17894
intro 17895
dne 17896
mp 531 2989 17897
mp 537 2989 2989
intro 17899
intro 17900
mp 539 2989 17901
intro 17902
dne 17903
+ 583 17
= 17905 17521
imp 17906 89
all 17907
imp 17908 89
= 16784 17
imp 17910 89
all 17911
+ 16244 127
= 1467 17913
imp 17914 89
all 17915
imp 17916 89
* 8 16204
+ 17918 112
= 17905 17919
spec 17915 8 2989
* 18 16239
+ 17922 127
= 4558 17923
* 5 16204
+ 17925 112
subst 12780 583 17926 2989 12889
* 17 16239
+ 17928 127
+ 17929 1
= 17930 17923
* 16239 5
= 1 17932
refl 16784
law 17934
subst 17933 16784 17 2989 17935
subst 4829 17 16784 17936 5217
+ 17929 17932
= 17938 1
* 1 10935
+ 7996 112
+ 10936 17941
+ 5 17942
+ 11463 17943
+ 17940 17944
+ 1 17945
= 1 17923
= 17923 1
+ 10936 7996
+ 5 17949
+ 11463 17950
+ 17940 17951
+ 1 17952
+ 17953 112
+ 10956 7998
+ 17 17955
+ 8798 17956
+ 12171 17957
+ 5 17958
+ 17959 127
= 17960 1
+ 17952 112
+ 1 17962
+ 17958 127
+ 5 17964
= 17965 8
= 17964 1
+ 17951 112
+ 17940 17968
+ 17957 127
+ 12171 17970
+ 12171 1
= 17971 17972
= 17970 1
+ 17950 112
+ 11463 17975
+ 17956 127
+ 8798 17977
+ 8798 1
= 17978 17979
= 17977 1
+ 17949 112
+ 5 17982
+ 17955 127
+ 17 17984
= 17985 25
+ 17955 1
+ 7998 1
+ 10956 17988
= 17987 17989
+ 11093 5
+ 17991 1
+ 11093 8
= 17992 17993
all 17994
spec 23 10936 2989
spec 17995 7996 17996
spec 17990 112 17997
refl 17983
law 17999
subst 17986 17982 17942 17998 18000
+ 17956 1
+ 17 17987
= 18002 18003
+ 112 8
= 159 18005
all 18006
spec 23 5 2989
spec 18007 17949 18008
spec 18004 112 18009
subst 17981 17983 17943 18001 18010
refl 17976
law 18012
subst 17980 17975 17943 18011 18013
+ 17957 1
+ 8798 18002
= 18015 18016
+ 8800 5
+ 18018 1
+ 8800 8
= 18019 18020
all 18021
spec 23 11463 2989
spec 18022 17950 18023
spec 18017 112 18024
subst 17974 17976 17944 18014 18025
refl 17969
law 18027
subst 17973 17968 17944 18026 18028
+ 17958 1
+ 12171 18015
= 18030 18031
+ 12178 5
+ 18033 1
+ 12178 8
= 18034 18035
all 18036
spec 23 17940 2989
spec 18037 17951 18038
spec 18032 112 18039
subst 17967 17969 17945 18029 18040
refl 17963
law 18042
subst 17966 17962 17945 18041 18043
+ 17959 1
+ 5 18030
= 18045 18046
spec 23 1 2989
spec 22 17952 18048
spec 18047 112 18049
subst 17961 17963 17946 18044 18050
= 17923 13072
= 17922 1
+ 10935 435
+ 51 18054
* 13 18055
+ 5 17
+ 10927 583
+ 51 18058
* 18057 18059
= 18060 1
+ 17940 11463
+ 1 18062
+ 18063 17950
+ 12171 8798
+ 5 18065
+ 18066 17956
= 18067 1
+ 18062 17950
+ 1 18069
+ 18065 17956
+ 5 18071
= 18072 8
+ 18065 1
+ 12171 17979
= 18074 18075
spec 18037 11463 18038
spec 18076 17950 18077
refl 18070
law 18079
subst 18073 18069 17952 18078 18080
+ 18066 1
+ 5 18074
= 18082 18083
spec 22 18062 18048
spec 18084 17950 18085
subst 18068 18070 17953 18081 18086
* 1 18055
* 5 18055
+ 18088 18089
* 5 18059
* 17 18059
+ 18091 18092
= 18093 1
+ 18063 18089
+ 18066 18092
= 18096 18082
= 18092 1
* 5 18054
+ 7838 18099
* 17 51
* 17 18058
+ 18101 18102
= 18103 1
+ 5 18099
+ 17 18102
= 18106 25
+ 10927 1
* 17 18108
+ 10956 70
= 18109 18110
spec 12119 10935 12120
spec 18111 435 18112
refl 18105
law 18114
subst 18107 18099 17949 18113 18115
+ 1 18102
= 18103 18117
spec 53 5 2989
refl 18100
law 18120
subst 18118 7838 5 18119 18121
subst 18104 18105 17950 18116 18122
* 17 302
+ 18101 70
= 18124 18125
spec 12119 51 12120
spec 18126 18054 18127
subst 18098 18100 17950 18123 18128
refl 18095
law 18130
subst 18097 18089 17950 18129 18131
+ 1 18092
= 18093 18133
= 18091 1
* 1 18054
+ 52 18136
* 5 18058
+ 7838 18138
= 18139 1
+ 1 18136
+ 5 18138
= 18142 8
* 5 18108
+ 12171 59
= 18144 18145
spec 74 1 2989
spec 73 10935 18147
spec 18146 435 18148
refl 18141
law 18150
subst 18143 18136 18062 18149 18151
+ 1 18138
= 18139 18153
refl 18137
law 18155
subst 18154 52 1 7841 18156
subst 18140 18141 18063 18152 18157
* 5 302
+ 7838 59
= 18159 18160
spec 73 51 18147
spec 18161 18054 18162
subst 18135 18137 18063 18158 18163
refl 18090
law 18165
subst 18134 18088 18063 18164 18166
subst 18094 18095 18064 18132 18167
* 18057 1
+ 59 70
= 18169 18170
spec 80 1 2989
spec 79 5 18172
spec 18171 18055 18173
subst 18061 18090 18064 18168 18174
subst 18061 18064 17953 18087 18175
* 13 16204
* 18057 16239
= 18178 18169
= 16239 1
+ 18054 51
+ 18058 51
= 18182 1
+ 10935 10061
+ 10927 302
+ 51 18108
= 18185 18186
+ 10958 8
+ 10958 1
+ 5 18189
= 18188 18190
all 18191
spec 34 10935 2989
spec 18192 51 18193
spec 18187 435 18194
+ 10935 10090
+ 10927 9957
= 18197 18108
refl 18196
law 18199
subst 18198 10090 10061 10093 18200
+ 18058 1
+ 10927 1104
= 18202 18203
+ 10958 5
+ 18205 1
= 18206 18188
all 18207
spec 23 10935 2989
spec 18208 435 18209
spec 18204 51 18210
subst 18183 18196 18184 18201 18211
subst 18183 18184 18055 18195 18212
s 18054
= 1 18182
+ 18054 0
s 18216
+ 18058 0
s 18218
= 18219 193
add0 18054
law 18221
refl 18217
law 18223
subst 18220 18216 18054 18222 18224
addS 18054 0
law 18226
subst 18183 18217 18214 18225 18227
refl 18181
law 18229
subst 18215 18181 18214 18228 18230
= 16239 193
= 16238 1
+ 51 127
* 18234 435
* 10061 583
= 18236 1
+ 435 10935
spec 10091 10935 10092
+ 17606 10935
* 51 583
+ 18241 10927
+ 1 10927
= 18242 18243
spec 56 435 2989
refl 18240
law 18246
subst 18244 17606 435 18245 18247
= 12126 12128
spec 10352 127 10353
spec 18249 435 18250
subst 18237 18240 18238 18248 18251
subst 18237 18238 18054 18239 18252
= 16238 7989
= 634 1
+ 127 51
spec 12580 51 12581
= 1 10090
= 10090 1
s 7665
= 10097 193
add0 127
law 18262
refl 18260
law 18264
subst 18261 7665 127 18263 18265
addS 127 0
law 18267
subst 18259 18260 632 18266 18268
refl 18256
law 18270
subst 18258 18256 632 18269 18271
subst 18255 18256 18234 18257 18272
refl 16203
law 18274
subst 18254 632 18234 18273 18275
subst 18233 18235 18054 18253 18276
refl 16204
law 18278
subst 18232 16203 18054 18277 18279
subst 18180 18214 18181 18231 18280
subst 18180 18181 18055 18213 18281
refl 18177
law 18283
subst 18179 16204 18055 18282 18284
= 17922 16244
spec 17466 1 17467
refl 17918
law 18288
subst 18286 8 13 18287 18289
subst 18053 18177 18056 18285 18290
subst 18053 18056 17953 18176 18291
refl 17919
law 18293
subst 18052 17918 17953 18292 18294
subst 17948 17954 17946 18051 18295
subst 17947 17919 17946 18296 18294
+ 17943 18063
+ 7998 127
+ 10956 18299
+ 17 18300
+ 18301 18066
= 18302 1
+ 11463 17942
+ 17940 18304
+ 1 18305
+ 5 18306
+ 8798 18300
+ 12171 18308
+ 5 18309
+ 17 18310
= 18311 1
+ 5 18305
+ 1 18313
+ 17 18309
+ 5 18315
= 18316 8
= 18315 1
+ 5 18304
+ 17940 18319
+ 17 18308
+ 12171 18321
= 18322 17972
+ 17 17979
+ 8798 25
= 18324 18325
+ 5 113
= 18005 18327
all 18328
spec 34 5 2989
spec 18329 11463 18330
spec 18326 17942 18331
refl 18320
law 18333
subst 18323 18319 17944 18332 18334
+ 17 17972
+ 12171 25
= 18336 18337
spec 18329 17940 18330
spec 18338 18304 18339
subst 18318 18320 17945 18335 18340
refl 18314
law 18342
subst 18317 18313 17945 18341 18343
spec 18329 1 18330
spec 32 18305 18345
subst 18312 18314 17946 18344 18346
+ 17942 18063
+ 5 18348
+ 18300 18066
+ 17 18350
= 18351 25
= 18350 1
+ 11463 17941
+ 17940 18354
+ 1 18355
+ 10936 18356
+ 8798 18299
+ 12171 18358
+ 5 18359
+ 10956 18360
= 18361 1
+ 10936 18355
+ 1 18363
+ 10956 18359
+ 5 18365
= 18366 8
= 18365 1
+ 10936 18354
+ 17940 18369
+ 10956 18358
+ 12171 18371
= 18372 17972
+ 10956 17979
+ 10956 1
+ 8798 18375
= 18374 18376
+ 11093 1
+ 5 18378
= 17993 18379
all 18380
spec 34 10936 2989
spec 18381 11463 18382
spec 18377 17941 18383
refl 18370
law 18385
subst 18373 18369 18304 18384 18386
+ 10956 17972
+ 12171 18375
= 18388 18389
spec 18381 17940 18382
spec 18390 18354 18391
subst 18368 18370 18305 18387 18392
refl 18364
law 18394
subst 18367 18363 18305 18393 18395
+ 10956 8
+ 5 18375
= 18397 18398
spec 18381 1 18382
spec 18399 18355 18400
subst 18362 18364 18306 18396 18401
+ 17941 18063
+ 10936 18403
+ 18299 18066
+ 10956 18405
= 18406 18375
= 18405 1
+ 11463 112
+ 17940 18409
+ 1 18410
+ 7996 18411
+ 8798 127
+ 12171 18413
+ 5 18414
+ 7998 18415
= 18416 1
+ 7996 18410
+ 1 18418
+ 7998 18414
+ 5 18420
= 18421 8
= 18420 1
+ 7996 18409
+ 17940 18424
+ 7998 18413
+ 12171 18426
= 18427 17972
+ 7998 17979
+ 8798 17988
= 18429 18430
+ 10381 8
+ 5 10397
= 18432 18433
all 18434
spec 34 7996 2989
spec 18435 11463 18436
spec 18431 112 18437
refl 18425
law 18439
subst 18428 18424 18354 18438 18440
+ 7998 17972
+ 12171 17988
= 18442 18443
spec 18435 17940 18436
spec 18444 18409 18445
subst 18423 18425 18355 18441 18446
refl 18419
law 18448
subst 18422 18418 18355 18447 18449
+ 7998 8
+ 5 17988
= 18451 18452
spec 18435 1 18436
spec 18453 18410 18454
subst 18417 18419 18356 18450 18455
+ 112 18063
+ 7996 18457
+ 127 18066
+ 7998 18459
= 18460 17988
= 18459 1
+ 112 18062
+ 1 18463
+ 127 18065
+ 5 18465
= 18466 8
= 18465 1
+ 112 11463
+ 17940 18469
+ 127 8798
+ 12171 18471
= 18472 17972
= 128 13072
spec 15 112 2989
spec 18474 11463 18475
refl 18470
law 18477
subst 18473 18469 18409 18476 18478
+ 127 17972
+ 12171 128
= 18480 18481
+ 435 8
+ 5 2145
= 18483 18484
all 18485
spec 34 112 2989
spec 18486 17940 18487
spec 18482 11463 18488
subst 18468 18470 18410 18479 18489
refl 18464
law 18491
subst 18467 18463 18410 18490 18492
+ 5 128
= 10425 18494
spec 18486 1 18487
spec 18495 18062 18496
subst 18462 18464 18411 18493 18497
refl 18458
law 18499
subst 18461 18457 18411 18498 18500
+ 18299 1
+ 7998 128
= 18502 18503
+ 10381 5
+ 18505 1
= 18506 18432
all 18507
spec 23 7996 2989
spec 18508 112 18509
spec 18504 18063 18510
subst 18408 18458 18412 18501 18511
subst 18408 18412 18356 18456 18512
refl 18404
law 18514
subst 18407 18403 18356 18513 18515
+ 18300 1
+ 10956 18502
= 18517 18518
spec 17995 17941 17996
spec 18519 18063 18520
subst 18353 18404 18357 18516 18521
subst 18353 18357 18306 18402 18522
refl 18349
law 18524
subst 18352 18348 18306 18523 18525
+ 18301 1
+ 17 18517
= 18527 18528
spec 18007 17942 18008
spec 18529 18063 18530
subst 18303 18349 18307 18526 18531
subst 18303 18307 17946 18347 18532
+ 17943 16784
+ 18301 17932
= 18535 18527
= 17932 1
* 18055 1
* 18059 5
= 18539 1
* 18054 1
+ 55 18541
* 18058 5
+ 233 18543
= 18544 1
+ 1 18541
+ 5 18543
= 18547 8
= 18543 1
* 10935 1
+ 18550 11471
* 10927 5
+ 18552 8806
= 18553 1
+ 17940 11471
+ 12171 8806
= 18556 17972
refl 18555
law 18558
subst 18557 11471 11463 11476 18559
= 18553 12135
= 18552 1
* 127 11463
* 435 8798
= 18564 1
* 11512 435
* 7996 1
* 5 11471
= 18567 18568
spec 85 127 11468
spec 18569 435 18570
* 4007 435
* 8009 583
= 18573 7989
= 11471 11463
spec 66 127 2989
spec 18575 1 18576
refl 18572
law 18578
subst 18574 4007 11512 18577 18579
= 1 18573
spec 11850 1 11851
spec 11419 435 18582
subst 18581 18572 18563 18583 18579
subst 18565 18572 18566 18580 18584
subst 18565 18566 17940 18571 18585
* 127 11471
* 435 8806
= 18588 11471
refl 18587
law 18590
subst 18589 11471 11463 11476 18591
spec 12345 1 12346
subst 18562 18587 18563 18592 18593
subst 18562 18563 17940 18586 18594
refl 18551
law 18596
subst 18561 18550 17940 18595 18597
subst 18554 18555 18062 18560 18598
* 18058 1
+ 12343 7963
= 18600 18601
* 18205 1
+ 12369 59
= 18603 18604
all 18605
spec 80 10935 2989
spec 18606 435 18607
spec 18602 1 18608
subst 18549 18551 18062 18599 18609
refl 18546
law 18611
subst 18548 18541 18062 18610 18612
+ 1 18543
= 18544 18614
refl 18542
law 18616
subst 18615 55 1 12137 18617
subst 18545 18546 18063 18613 18618
* 18059 1
+ 55 18600
= 18620 18621
spec 10352 18054 10353
spec 18622 1 18623
subst 18540 18542 18063 18619 18624
= 17932 64
subst 18626 16204 18055 18282 17935
subst 18537 18538 18063 18625 18627
refl 18534
law 18629
subst 18536 16784 18063 18628 18630
+ 1 17932
= 17938 18632
= 17929 1
= 17929 13072
= 17928 1
= 17928 70
refl 17925
law 18638
subst 18637 16204 18055 18282 18639
subst 18636 18089 17950 18129 18640
refl 17926
law 18642
subst 18635 17925 17950 18641 18643
subst 18634 17975 17943 18011 18644
+ 17926 16784
refl 18646
law 18647
subst 18633 17926 17943 18645 18648
subst 17939 18534 18298 18631 18649
subst 17939 18298 17946 18533 18650
subst 17939 17946 17919 18297 18651
subst 17931 16784 17 17937 18652
subst 17924 17926 583 17927 18653
mp 17920 17921 18654
intro 18655
mp 17917 2989 18656
intro 18657
gen 18658
mp 17912 2989 18659
intro 18660
dne 18661
mp 17909 2989 18662
intro 18663
gen 18664
mp 536 17904 18665
intro 18666
dne 18667
mp 550 17898 18668
intro 18669
intro 18670
intro 18671
gen 18672
gen 18673
gen 18674
gen 18675
gen 18676
mp 560 17891 18677
intro 18678
+ 3919 17
* 737 18680
+ 112 18681
= 18682 1
* 1 7981
* 112 112
* 17 18685
* 1 18686
+ 17 7981
+ 5 18688
+ 18687 18689
+ 18684 18690
+ 10923 18691
+ 64 18692
* 5 18680
+ 18694 112
* 18695 632
+ 18696 17
= 1 18697
= 18697 1
+ 18687 18688
+ 18684 18700
+ 10923 18701
+ 64 18702
+ 18703 5
* 112 127
* 5 18705
* 127 127
* 112 18707
* 5 18708
+ 112 18705
+ 18709 18710
+ 18706 18711
+ 10969 18712
+ 7979 18713
+ 18714 17
= 18715 1
+ 18702 5
+ 64 18717
+ 18713 17
+ 7979 18719
= 18720 11687
= 18719 1
+ 18701 5
+ 10923 18723
+ 18712 17
+ 10969 18725
= 18726 10998
= 18725 1
+ 18700 5
+ 18684 18729
+ 18711 17
+ 18706 18731
+ 18706 1
= 18732 18733
= 18731 1
+ 18688 5
+ 18687 18736
+ 18710 17
+ 18709 18738
+ 18709 1
= 18739 18740
= 18738 1
+ 5 7981
+ 17 18743
+ 112 25
+ 17 113
= 18745 18746
all 18495
spec 34 17 2989
spec 18748 5 18749
spec 18747 7981 18750
+ 17 11665
+ 18705 17
+ 112 18753
= 18754 113
+ 18705 1
+ 1 18705
= 18756 18757
spec 15 7981 2989
spec 18758 5 18759
refl 18752
law 18761
subst 18755 11665 18743 18760 18762
+ 18710 1
+ 112 18756
= 18764 18765
spec 10427 7981 10428
spec 18766 5 18767
subst 18742 18752 18744 18763 18768
subst 18742 18744 18689 18751 18769
refl 18737
law 18771
subst 18741 18736 18689 18770 18772
+ 18711 1
+ 18709 18764
= 18774 18775
* 435 435
* 127 18777
* 17 18778
+ 18779 5
+ 18780 1
+ 18779 8
= 18781 18782
all 18783
spec 23 18687 2989
spec 18784 18688 18785
spec 18776 5 18786
subst 18735 18737 18690 18773 18787
refl 18730
law 18789
subst 18734 18729 18690 18788 18790
+ 18712 1
+ 18706 18774
= 18792 18793
* 17 10935
+ 18795 5
+ 18796 1
+ 18795 8
= 18797 18798
all 18799
spec 23 18684 2989
spec 18800 18700 18801
spec 18794 5 18802
subst 18728 18730 18691 18791 18803
refl 18724
law 18805
subst 18727 18723 18691 18804 18806
+ 18713 1
+ 10969 18792
= 18808 18809
spec 11374 18701 11375
spec 18810 5 18811
subst 18722 18724 18692 18807 18812
refl 18718
law 18814
subst 18721 18717 18692 18813 18815
+ 18714 1
+ 7979 18808
= 18817 18818
spec 12600 18702 12601
spec 18819 5 18820
subst 18716 18718 18693 18816 18821
= 18697 42
= 18696 1
+ 18684 17
+ 64 18825
+ 51 112
* 18826 18827
+ 18706 112
+ 7979 18829
* 18830 18234
= 18831 1
+ 64 10923
+ 18833 18701
+ 7979 10969
+ 18835 1
+ 7979 10998
= 18836 18837
spec 12600 10923 12601
spec 18838 18701 18839
* 64 18827
* 18825 18827
+ 18841 18842
* 7979 18234
* 18829 18234
+ 18844 18845
= 18846 1
+ 18833 18842
+ 18835 18845
= 18849 18836
= 18845 1
+ 18684 18687
+ 18852 18688
+ 18706 18709
+ 18854 1
+ 18706 18740
= 18855 18856
spec 18800 18687 18801
spec 18857 18688 18858
* 18684 18827
* 17 18827
+ 18860 18861
* 18706 18234
* 112 18234
+ 18863 18864
= 18865 1
+ 18852 18861
+ 18854 18864
= 18868 18855
= 18864 1
+ 18101 7981
* 112 51
+ 18872 18705
= 18873 18757
spec 53 17 2989
refl 18871
law 18876
subst 18874 18101 17 18875 18877
* 112 302
+ 18872 324
= 18879 18880
* 127 8
* 127 5
+ 18883 4007
= 18882 18884
all 18885
spec 74 17 2989
spec 18886 51 18887
spec 18881 112 18888
subst 18870 18871 18688 18878 18889
refl 18867
law 18891
subst 18869 18861 18688 18890 18892
+ 1 18864
= 18865 18894
= 18863 1
* 18684 51
* 18684 112
+ 18897 18898
* 18706 51
* 18706 127
+ 18900 18901
= 18902 1
+ 18684 18898
+ 18706 18901
= 18905 18733
= 18901 1
* 7981 112
* 1 18908
* 18705 127
* 5 18910
= 18911 59
* 18705 1
* 112 4007
= 18913 18914
* 18883 1
* 127 59
= 18916 18917
all 18918
spec 86 17 2989
spec 18919 112 18920
spec 18915 112 18921
refl 18909
law 18923
subst 18912 18908 18686 18922 18924
* 18706 1
* 5 18913
= 18926 18927
spec 85 7981 11468
spec 18928 112 18929
subst 18907 18909 18687 18925 18930
refl 18904
law 18932
subst 18906 18898 18687 18931 18933
+ 1 18901
= 18902 18935
spec 53 18684 2989
refl 18899
law 18938
subst 18936 18897 18684 18937 18939
subst 18903 18904 18852 18934 18940
* 18706 302
+ 18900 18926
= 18942 18943
* 18795 8
* 18795 5
* 18795 1
+ 18946 18947
= 18945 18948
all 18949
spec 74 18684 2989
spec 18950 51 18951
spec 18944 112 18952
subst 18896 18899 18852 18941 18953
refl 18862
law 18955
subst 18895 18860 18852 18954 18956
subst 18866 18867 18853 18893 18957
* 18829 1
+ 18926 324
= 18959 18960
* 18796 1
+ 18947 59
= 18962 18963
all 18964
spec 80 18684 2989
spec 18965 17 18966
spec 18961 18827 18967
subst 18851 18862 18853 18958 18968
subst 18851 18853 18701 18859 18969
refl 18848
law 18971
subst 18850 18842 18701 18970 18972
+ 1 18845
= 18846 18974
= 18844 1
* 64 51
+ 18977 11612
* 7979 51
+ 18979 11615
= 18980 1
+ 64 11612
+ 7979 11615
= 18983 11687
refl 18982
law 18985
subst 18984 11612 10923 11657 18986
+ 1 11615
= 18980 18988
spec 53 64 2989
refl 18978
law 18991
subst 18989 18977 64 18990 18992
subst 18981 18982 18833 18987 18993
* 7979 302
+ 18979 11653
= 18995 18996
spec 12560 51 12561
spec 18997 112 18998
subst 18976 18978 18833 18994 18999
refl 18843
law 19001
subst 18975 18841 18833 19000 19002
subst 18847 18848 18834 18973 19003
* 18830 1
+ 11653 18959
= 19005 19006
spec 11669 18825 11670
spec 19007 18827 19008
subst 18832 18843 18834 19004 19009
subst 18832 18834 18703 18840 19010
* 18826 369
* 18830 632
= 19013 19005
= 632 1
+ 112 51
spec 18474 51 18475
= 1 18256
= 18256 1
s 7608
= 18260 193
add0 112
law 19022
refl 19020
law 19024
subst 19021 7608 112 19023 19025
addS 112 0
law 19027
subst 19019 19020 369 19026 19028
refl 19016
law 19030
subst 19018 19016 369 19029 19031
subst 19015 19016 18827 19017 19032
refl 19012
law 19034
subst 19014 369 18827 19033 19035
* 1 632
= 18696 19037
= 18695 1
+ 64 18684
+ 19040 17
+ 7979 18706
+ 19042 1
+ 7979 18733
= 19043 19044
spec 12600 18684 12601
spec 19045 17 19046
= 18695 4558
= 18694 1
* 1 18743
* 5 25
+ 7979 59
= 19051 19052
spec 73 5 18147
spec 19053 7981 19054
= 18694 59
= 18680 1
= 18680 42
= 4007 11512
spec 66 112 2989
spec 19059 17 19060
refl 516
law 19062
subst 19058 419 7981 19061 19063
subst 19057 11665 18743 18760 19064
refl 519
law 19066
subst 19056 516 18743 19065 19067
subst 19049 19050 19040 19055 19068
refl 520
law 19070
subst 19048 519 19040 19069 19071
subst 19039 19041 18826 19047 19072
refl 521
law 19074
subst 19038 520 18826 19073 19075
subst 18824 19012 18828 19036 19076
subst 18824 18828 18703 19011 19077
refl 522
law 19079
subst 18823 521 18703 19078 19080
subst 18699 18704 18693 18822 19081
subst 18698 522 18693 19082 19080
+ 18687 18743
+ 18684 19084
+ 10923 19085
+ 64 19086
+ 17 19087
+ 17 18705
+ 18709 19089
+ 18706 19090
+ 10969 19091
+ 7979 19092
+ 112 19093
= 19094 1
+ 17 19086
+ 64 19096
+ 112 19092
+ 7979 19098
= 19099 11687
= 19098 1
+ 17 19085
+ 10923 19102
+ 112 19091
+ 10969 19104
= 19105 10998
= 19104 1
+ 17 19084
+ 18684 19108
+ 112 19090
+ 18706 19110
= 19111 18733
= 19110 1
+ 18687 18744
+ 112 19089
+ 18709 19115
= 19116 18740
refl 19114
law 19118
subst 19117 18744 18689 18751 19119
+ 112 18740
+ 18709 113
= 19121 19122
spec 18748 18687 18749
spec 19123 18743 19124
subst 19113 19114 18690 19120 19125
refl 19109
law 19127
subst 19112 19108 18690 19126 19128
+ 112 18733
+ 18706 113
= 19130 19131
spec 18748 18684 18749
spec 19132 19084 19133
subst 19107 19109 18691 19129 19134
refl 19103
law 19136
subst 19106 19102 18691 19135 19137
+ 112 10998
+ 10969 113
= 19139 19140
spec 18748 10923 18749
spec 19141 19085 19142
subst 19101 19103 18692 19138 19143
refl 19097
law 19145
subst 19100 19096 18692 19144 19146
+ 112 11687
+ 7979 113
= 19148 19149
spec 18748 64 18749
spec 19150 19086 19151
subst 19095 19097 18693 19147 19152
= 18682 113
= 18681 1
+ 1 8013
+ 51 19156
* 19157 18743
+ 5 10933
+ 51 19159
* 19160 19089
= 19161 1
+ 10923 18852
+ 64 19163
+ 18743 19164
+ 10969 18854
+ 7979 19166
+ 19089 19167
= 19168 1
+ 18687 7981
+ 18684 19170
+ 10923 19171
+ 64 19172
+ 5 19173
+ 18709 18705
+ 18706 19175
+ 10969 19176
+ 7979 19177
+ 17 19178
= 19179 1
+ 5 19172
+ 64 19181
+ 17 19177
+ 7979 19183
= 19184 11687
= 19183 1
+ 5 19171
+ 10923 19187
+ 17 19176
+ 10969 19189
= 19190 10998
= 19189 1
+ 5 19170
+ 18684 19193
+ 17 19175
+ 18706 19195
= 19196 18733
+ 17 18740
+ 18709 25
= 19198 19199
spec 18329 18687 18330
spec 19200 7981 19201
refl 19194
law 19203
subst 19197 19193 19084 19202 19204
+ 17 18733
+ 18706 25
= 19206 19207
spec 18329 18684 18330
spec 19208 19170 19209
subst 19192 19194 19085 19205 19210
refl 19188
law 19212
subst 19191 19187 19085 19211 19213
+ 17 10998
+ 10969 25
= 19215 19216
spec 18329 10923 18330
spec 19217 19171 19218
subst 19186 19188 19086 19214 19219
refl 19182
law 19221
subst 19185 19181 19086 19220 19222
+ 17 11687
+ 7979 25
= 19224 19225
spec 18329 64 18330
spec 19226 19172 19227
subst 19180 19182 19087 19223 19228
+ 7981 19164
+ 5 19230
+ 18705 19167
+ 17 19232
= 19233 25
= 19232 1
+ 7981 19163
+ 64 19236
+ 18705 19166
+ 7979 19238
= 19239 11687
= 19238 1
+ 7981 18852
+ 10923 19242
+ 18705 18854
+ 10969 19244
= 19245 10998
= 19244 1
+ 7981 18687
+ 18684 19248
+ 18705 18709
+ 18706 19250
= 19251 18733
spec 18758 18687 18759
refl 19249
law 19254
subst 19252 19248 19170 19253 19255
+ 18705 18733
+ 18706 18756
= 19257 19258
+ 10935 8
+ 10935 1
+ 5 19261
= 19260 19262
all 19263
spec 34 7981 2989
spec 19264 18684 19265
spec 19259 18687 19266
subst 19247 19249 19171 19256 19267
refl 19243
law 19269
subst 19246 19242 19171 19268 19270
+ 18705 10998
+ 10969 18756
= 19272 19273
spec 19264 10923 19265
spec 19274 18852 19275
subst 19241 19243 19172 19271 19276
refl 19237
law 19278
subst 19240 19236 19172 19277 19279
+ 18705 11687
+ 7979 18756
= 19281 19282
spec 19264 64 19265
spec 19283 19163 19284
subst 19235 19237 19173 19280 19285
refl 19231
law 19287
subst 19234 19230 19173 19286 19288
+ 19089 1
+ 17 18756
= 19290 19291
spec 18007 7981 18008
spec 19292 19164 19293
subst 19169 19231 19174 19289 19294
subst 19169 19174 19087 19229 19295
* 51 18743
* 19156 18743
+ 19297 19298
* 51 19089
* 19159 19089
+ 19300 19301
= 19302 1
+ 18743 19298
+ 19089 19301
= 19305 19290
= 19301 1
+ 10923 18687
+ 19040 19308
+ 10969 18709
+ 19042 19310
= 19311 1
+ 18684 19308
+ 64 19313
+ 18706 19310
+ 7979 19315
= 19316 11687
+ 18706 10998
+ 10969 18733
= 19318 19319
+ 18795 1
+ 5 19321
= 18798 19322
all 19323
spec 34 18684 2989
spec 19324 10923 19325
spec 19320 18687 19326
refl 19314
law 19328
subst 19317 19313 19163 19327 19329
spec 19045 19308 19046
subst 19312 19314 19164 19330 19331
* 8013 18743
+ 19050 19333
* 5 19089
* 10933 19089
+ 19335 19336
= 19337 1
+ 19040 19333
+ 19042 19336
= 19340 19043
= 19336 1
* 8013 5
* 8013 7981
+ 19343 19344
* 10933 17
* 10933 18705
+ 19346 19347
= 19348 1
+ 10923 19344
+ 10969 19347
= 19351 10998
= 19347 1
* 112 7981
* 1 19354
* 127 18705
* 5 19356
= 19357 59
= 19356 1
* 419 112
* 3919 127
= 19361 11512
refl 19360
law 19363
subst 19362 419 7981 19061 19364
= 1 19361
* 3919 1
* 127 324
= 19367 19368
spec 11420 17 11421
spec 19369 112 19370
subst 19366 19360 19354 19371 19364
subst 19359 19360 18908 19365 19372
subst 19359 18908 18686 18922 19373
refl 19355
law 19375
subst 19358 19354 18686 19374 19376
* 10933 1
* 5 4007
= 19378 19379
spec 85 112 11468
spec 19380 7981 19381
subst 19353 19355 18687 19377 19382
refl 19350
law 19384
subst 19352 19344 18687 19383 19385
+ 1 19347
= 19348 19387
= 19346 1
* 1 148
* 5 146
= 19391 59
spec 19059 5 19060
refl 19390
law 19394
subst 19392 148 10922 19393 19395
spec 19380 5 19381
subst 19389 19390 10923 19396 19397
refl 19345
law 19399
subst 19388 19343 10923 19398 19400
subst 19349 19350 19308 19386 19401
* 10933 25
+ 19346 19378
= 19403 19404
* 7974 8
* 7974 5
* 7974 1
+ 19407 19408
= 19406 19409
all 19410
spec 74 8013 2989
spec 19411 5 19412
spec 19405 7981 19413
subst 19342 19345 19308 19402 19414
refl 19339
law 19416
subst 19341 19333 19308 19415 19417
+ 1 19336
= 19337 19419
refl 19334
law 19421
subst 19420 19050 19040 19055 19422
subst 19338 19339 19309 19418 19423
* 19159 1
+ 59 19378
= 19425 19426
spec 79 8013 18172
spec 19427 18743 19428
subst 19307 19334 19309 19424 19429
subst 19307 19309 19164 19332 19430
refl 19304
law 19432
subst 19306 19298 19164 19431 19433
+ 1 19301
= 19302 19435
= 19300 1
* 51 7981
+ 233 19438
* 51 18705
+ 10288 19440
= 19441 1
+ 5 19438
+ 17 19440
= 19444 25
spec 56 7981 2989
refl 19443
law 19447
subst 19445 19438 7981 19446 19448
+ 1 19440
= 19441 19450
refl 19439
law 19452
subst 19451 233 5 11756 19453
subst 19442 19443 18743 19449 19454
* 51 25
+ 10288 55
= 19456 19457
spec 11589 5 11590
spec 19458 7981 19459
subst 19437 19439 18743 19455 19460
refl 19299
law 19462
subst 19436 19297 18743 19461 19463
subst 19303 19304 19165 19434 19464
* 19160 1
+ 55 19425
= 19466 19467
spec 10352 19156 10353
spec 19468 18743 19469
subst 19162 19299 19165 19465 19470
subst 19162 19165 19087 19296 19471
* 19157 516
* 19160 18680
= 19474 19466
refl 19473
law 19476
subst 19475 516 18743 19065 19477
* 1 18680
= 18681 19479
= 737 1
+ 19156 51
+ 19159 51
= 19483 1
+ 51 8013
+ 1 19485
+ 5 302
= 19487 9988
spec 34 1 2989
spec 33 51 19489
spec 19488 8013 19490
+ 8013 51
+ 1 19492
+ 10933 51
+ 5 19494
= 19495 8
+ 10933 1
+ 1 10933
= 19497 19498
spec 15 8013 2989
spec 19499 51 19500
refl 19493
law 19502
subst 19496 19492 19485 19501 19503
+ 19159 1
+ 5 19497
= 19505 19506
spec 22 8013 18048
spec 19507 51 19508
subst 19484 19493 19486 19504 19509
subst 19484 19486 19157 19491 19510
s 19156
= 1 19483
+ 19156 0
s 19514
+ 19159 0
s 19516
= 19517 193
add0 19156
law 19519
refl 19515
law 19521
subst 19518 19514 19156 19520 19522
addS 19156 0
law 19524
subst 19484 19515 19512 19523 19525
refl 19482
law 19527
subst 19513 19482 19512 19526 19528
= 737 193
= 639 1
* 18827 1
* 18234 5
= 19533 1
+ 55 324
+ 233 18883
= 19536 1
+ 1 324
+ 5 18883
= 19539 8
spec 19059 1 19060
refl 19538
law 19542
subst 19540 324 8013 19541 19543
+ 1 18883
= 19536 19545
refl 19535
law 19547
subst 19546 55 1 12137 19548
subst 19537 19538 19156 19544 19549
* 18234 1
+ 55 4007
= 19551 19552
spec 10352 112 10353
spec 19553 1 19554
subst 19534 19535 19156 19550 19555
= 639 64
refl 374
law 19558
subst 19557 369 18827 19033 19559
subst 19531 19532 19156 19556 19560
refl 515
law 19562
subst 19530 374 19156 19561 19563
subst 19481 19512 19482 19529 19564
subst 19481 19482 19157 19511 19565
refl 517
law 19567
subst 19480 515 19157 19566 19568
subst 19155 19473 19158 19478 19569
subst 19155 19158 19087 19472 19570
refl 518
law 19572
subst 19154 517 19087 19571 19573
subst 18683 19088 18693 19153 19574
subst 18683 18693 522 19083 19575
gen 19576
gen 19577
gen 19578
gen 19579
mp 527 18679 19580
intro 19581
imp 494 17493
all 19583
imp 19584 89
all 19585
imp 19586 89
imp 204 19587
all 19588
spec 19588 1 2989
spec 92 1 2989
mp 92 19590 19591
intro 19592
imp 373 17493
all 19594
imp 19595 89
all 19596
imp 19597 89
imp 450 19598
imp 19588 19599
all 19600
imp 1230 505
all 19602
imp 19603 89
all 19604
imp 19605 89
imp 97 19606
ind 19588
* 6 112
s 19609
* 19610 1
* 253 0
s 19612
= 19611 19613
imp 19614 89
all 19615
imp 19616 89
imp 1230 19617
all 19618
spec 19604 0 2989
spec 181 1 2989
imp 97 186
imp 251 19622
all 14466
spec 125 193 2989
spec 19624 0 19625
spec 19623 1 19626
mp 1230 19627 2989
mp 97 19628 5632
mp 180 19621 19629
intro 19630
dne 19631
intro 19632
gen 19633
mp 19619 19620 19634
intro 19635
intro 19636
mp 19607 19608 19637
spec 16743 5 16744
mp 102 19639 16746
mp 450 19640 2989
mp 204 2989 19641
* 16239 17
s 19643
= 17503 19644
imp 19645 89
all 19646
imp 19647 89
imp 7415 19648
all 19649
imp 19650 89
all 19651
imp 19652 89
* 455 5
= 19654 17690
imp 19655 89
all 19656
imp 19657 89
imp 19658 89
all 19659
* 585 5
= 19661 17701
imp 19662 89
all 19663
imp 19664 89
imp 19665 89
all 19666
imp 19667 89
imp 2349 19668
imp 7234 19669
imp 16237 19670
imp 16230 19671
imp 15808 16287
imp 315 19673
all 19674
* 756 5
s 17726
= 19676 19677
imp 19678 89
all 19679
imp 19680 89
imp 19681 89
all 19682
imp 19683 89
imp 450 19684
imp 5755 19685
imp 19675 19686
imp 16283 19687
all 19688
= 302 590
imp 19690 89
all 19691
imp 19692 89
= 59 761
imp 19694 89
all 19695
imp 19696 89
imp 434 19697
imp 315 19698
all 19699
* 789 5
* 15540 1
s 19702
= 19701 19703
imp 19704 89
all 19705
imp 19706 89
imp 19707 89
all 19708
imp 19709 89
imp 450 19710
imp 446 19711
imp 19700 19712
imp 19693 19713
all 19714
all 19715
spec 471 112 2989
spec 19716 17 19717
spec 19689 17 19718
spec 19672 5 19719
mp 430 19720 2989
mp 442 19721 2989
spec 92 17 2989
mp 7178 19722 19723
mp 811 19724 2989
= 7 634
imp 19726 89
all 19727
imp 19728 89
* 17831 17
s 19730
= 17859 19731
imp 19732 89
all 19733
imp 19734 89
imp 19729 19735
all 19736
imp 19737 89
all 19738
imp 19739 89
= 7 844
imp 19741 89
all 19742
imp 19743 89
* 16496 1
* 16527 17
s 19746
= 19745 19747
imp 19748 89
all 19749
imp 19750 89
imp 19744 19751
all 19752
imp 19753 89
all 19754
imp 19755 89
* 127 19731
+ 19757 17
* 17831 19758
s 19759
= 17859 19760
imp 19761 89
all 19762
imp 19763 89
imp 19729 19764
all 19765
* 17 17690
+ 19767 1
spec 19754 19768 2989
* 789 1
= 19770 5
imp 19771 89
all 19772
imp 19773 89
s 17932
* 17552 19775
* 112 19775
+ 19777 5
* 16239 19778
s 19779
= 1 19760
* 17831 1
s 19782
* 127 19783
+ 19784 1
* 17831 19785
s 19786
* 17833 19783
= 19787 19788
* 16527 1
s 19790
* 5 19791
+ 19792 1
* 16527 19793
s 19794
* 16527 5
s 19796
* 19797 19791
= 19795 19798
all 19799
spec 482 16239 2989
spec 19800 112 19801
spec 19789 5 19802
refl 19780
law 19804
subst 19781 19780 19776 19803 19805
imp 6018 89
* 17833 19731
= 17859 19808
imp 19809 89
all 19810
imp 19811 89
* 16527 435
s 19813
= 19770 19814
imp 19815 89
all 19816
imp 19817 89
* 19814 5
= 19770 19819
imp 19820 89
all 19821
imp 19822 89
imp 19818 19823
= 17783 17
imp 19825 89
all 19826
imp 19827 89
= 17783 69
imp 19829 89
all 19830
imp 19831 89
imp 19828 19832
all 19833
* 193 583
s 19835
spec 335 19836 2989
spec 19834 17552 19837
spec 19824 19775 19838
= 19745 19814
imp 19840 89
all 19841
imp 19842 89
imp 2602 19843
spec 19844 1 2989
spec 209 127 17444
spec 338 1 2989
spec 337 127 19847
mp 19729 19848 2989
mp 4578 19846 19849
mp 19807 19850 2989
mp 2541 19845 19851
mp 17863 19839 19852
mp 19812 2989 19853
intro 19854
* 16527 112
s 19856
* 19814 19857
= 19745 19858
imp 19859 89
all 19860
imp 19861 89
subst 4009 1 127 2989 4121
* 844 761
s 19864
* 19865 1
= 19866 5
imp 19867 89
all 19868
imp 19869 89
* 19775 17552
= 1 19808
* 17833 1
* 1 17833
= 19873 19874
spec 66 17552 2989
spec 19875 19775 19876
refl 19776
law 19878
subst 19872 19776 19871 19877 19879
* 15510 1
= 19881 19731
imp 19882 89
all 19883
imp 19884 89
= 19866 19857
imp 19886 89
all 19887
imp 19888 89
* 19857 5
= 19866 19890
imp 19891 89
all 19892
imp 19893 89
imp 19889 19894
* 938 794
s 19896
* 19897 1
= 19898 17
imp 19899 89
all 19900
imp 19901 89
= 19898 69
imp 19903 89
all 19904
imp 19905 89
imp 19902 19906
all 19907
spec 335 15481 2989
spec 19908 19775 19909
spec 19895 17552 19910
* 15481 17
= 19912 19775
spec 19883 17 2989
mp 19913 19914 2989
intro 19915
mp 19885 19911 19916
subst 19870 19871 19776 19880 19917
subst 19862 127 1 19863 19918
mp 19812 2989 19919
intro 19920
mp 19807 19855 19921
intro 19922
dne 19923
subst 19774 19776 19780 19806 19924
intro 19925
gen 19926
mp 19766 19769 19927
intro 19928
mp 19756 2989 19929
intro 19930
gen 19931
mp 19657 2989 19932
intro 19933
dne 19934
mp 19740 2989 19935
intro 19936
gen 19937
mp 19660 19725 19938
intro 19939
dne 19940
mp 19653 2989 19941
intro 19942
gen 19943
mp 19586 19642 19944
intro 19945
dne 19946
intro 19947
intro 19948
gen 19949
mp 19601 19638 19950
mp 19589 19593 19951
intro 19952
intro 19953
gen 19954
gen 19955
mp 514 19582 19956
intro 19957
s 148
* 17 19959
+ 19960 5
* 112 19961
s 19962
= 19963 1
* 17 17
* 5 19965
* 1 19966
+ 11698 7979
+ 19967 19968
+ 51 19969
s 419
* 19971 19959
= 1 19972
= 19972 1
+ 51 7979
+ 51 11698
* 19975 19976
+ 51 7981
+ 51 10922
* 19978 19979
= 19980 1
+ 19967 7979
+ 19976 19982
* 5 18686
+ 19984 7981
+ 19979 19985
= 19986 1
+ 11698 19982
+ 51 19988
+ 10922 19985
+ 51 19990
= 19991 302
+ 19984 1
+ 10922 19993
+ 10922 1
+ 19984 19995
= 19994 19996
+ 10968 8
+ 10968 1
+ 5 19999
= 19998 20000
all 20001
spec 34 11698 2989
spec 20002 19967 20003
spec 19997 7979 20004
refl 19989
law 20006
subst 19992 19988 19969 20005 20007
+ 19979 1
+ 51 19995
= 20009 20010
spec 9990 11698 9991
spec 20011 19982 20012
subst 19987 19989 19970 20008 20013
* 51 19976
* 7979 19976
+ 20015 20016
* 51 19979
* 7981 19979
+ 20018 20019
= 20020 1
+ 19976 20016
+ 19979 20019
= 20023 20009
= 20019 1
+ 7979 19967
+ 7981 1
+ 1 7981
= 20027 20028
spec 15 7979 2989
spec 20029 19967 20030
* 7979 11698
+ 18979 20032
* 7981 51
* 7981 10922
+ 20034 20035
= 20036 1
+ 7979 20032
+ 7981 20035
= 20039 20027
= 20035 1
* 1 19965
* 5 20042
* 5 18685
* 17 20044
= 20045 1
* 64 19965
spec 11655 19965 11656
* 59 19965
* 69 18685
* 1 18685
= 20050 20051
refl 20049
law 20053
subst 20052 59 64 11701 20054
= 1 20050
spec 84 19965 11706
subst 20056 20049 20043 20057 20054
subst 20046 20049 20047 20055 20058
subst 20046 20047 19967 20048 20059
* 17 11698
* 5 20061
* 112 10922
* 17 20063
= 20064 70
= 20063 1
* 11698 17
* 10922 1
* 5 324
= 20068 20069
spec 85 17 11468
spec 20070 17 20071
* 70 17
* 148 112
= 20074 8013
spec 8036 1 8037
refl 20073
law 20077
subst 20075 70 11698 20076 20078
= 1 20074
spec 18919 1 18920
spec 8004 17 20081
subst 20080 20073 20061 20082 20078
subst 20066 20073 20067 20079 20083
subst 20066 20067 20042 20072 20084
refl 20062
law 20086
subst 20065 20061 20042 20085 20087
spec 8047 11698 8048
subst 20041 20062 20043 20088 20089
subst 20041 20043 19967 20060 20090
refl 20038
law 20092
subst 20040 20032 19967 20091 20093
+ 1 20035
= 20036 20095
spec 53 7979 2989
refl 20033
law 20098
subst 20096 18979 7979 20097 20099
subst 20037 20038 20026 20094 20100
* 7981 302
+ 20034 8045
= 20102 20103
* 18705 8
* 18705 5
+ 20106 18913
= 20105 20107
all 20108
spec 74 7979 2989
spec 20109 51 20110
spec 20104 11698 20111
subst 20025 20033 20026 20101 20112
subst 20025 20026 19982 20031 20113
refl 20022
law 20115
subst 20024 20016 19982 20114 20116
+ 1 20019
= 20020 20118
= 20018 1
* 51 51
* 51 11698
+ 20121 20122
* 51 10922
+ 20121 20124
= 20125 1
+ 51 20122
+ 51 20124
= 20128 302
spec 56 11698 2989
refl 20127
law 20131
subst 20129 20122 11698 20130 20132
+ 1 20124
= 20125 20134
spec 56 51 2989
refl 20123
law 20137
subst 20135 20121 51 20136 20138
subst 20126 20127 19976 20133 20139
* 51 302
+ 20121 55
= 20141 20142
spec 11589 51 11590
spec 20143 11698 20144
subst 20120 20123 19976 20140 20145
refl 20017
law 20147
subst 20119 20015 19976 20146 20148
subst 20021 20022 19983 20117 20149
* 19978 1
+ 55 8045
= 20151 20152
spec 10352 7979 10353
spec 20153 19976 20154
subst 19981 20017 19983 20150 20155
subst 19981 19983 19970 20014 20156
* 19975 473
* 19978 19959
= 20159 20151
= 19959 1
+ 11698 51
+ 1 10922
= 19995 20163
spec 15 11698 2989
spec 20164 51 20165
s 11698
+ 10922 51
= 1 20168
= 20168 1
+ 11698 0
s 20171
+ 10922 0
s 20173
= 20174 193
add0 11698
law 20176
refl 20172
law 20178
subst 20175 20171 11698 20177 20179
addS 11698 0
law 20181
subst 20170 20172 20167 20180 20182
refl 20162
law 20184
subst 20169 20162 20167 20183 20185
= 19959 193
refl 473
law 20188
subst 20187 70 11698 20076 20189
subst 20161 20167 20162 20186 20190
subst 20161 20162 19976 20166 20191
refl 20158
law 20193
subst 20160 473 19976 20192 20194
* 1 19959
= 19972 20196
= 19971 1
+ 7979 51
spec 20029 51 20030
s 7979
+ 7981 51
= 1 20202
= 20202 1
+ 7979 0
s 20205
+ 7981 0
s 20207
= 20208 193
add0 7979
law 20210
refl 20206
law 20212
subst 20209 20205 7979 20211 20213
addS 7979 0
law 20215
subst 20204 20206 20201 20214 20216
refl 20199
law 20218
subst 20203 20199 20201 20217 20219
= 19971 193
refl 478
law 20222
subst 20221 69 7979 8038 20223
subst 20198 20201 20199 20220 20224
subst 20198 20199 19975 20200 20225
refl 479
law 20227
subst 20197 478 19975 20226 20228
subst 19974 20158 19977 20195 20229
subst 19974 19977 19970 20157 20230
subst 19973 479 19970 20231 20228
+ 19969 51
+ 10922 7981
+ 19984 20234
+ 20235 51
= 20236 1
+ 51 19968
+ 19967 20238
+ 19984 302
+ 51 19993
= 20240 20241
* 17 18708
+ 20243 8
+ 20243 1
+ 5 20245
= 20244 20246
all 20247
spec 34 19967 2989
spec 20248 51 20249
spec 20242 19968 20250
+ 19968 51
+ 19967 20252
+ 20234 51
+ 19984 20254
= 20255 19993
= 20254 1
+ 11698 19975
+ 10922 302
= 20259 20010
spec 20002 51 20003
spec 20260 7979 20261
+ 11698 20199
+ 10922 20202
= 20264 19995
refl 20263
law 20266
subst 20265 20199 19975 20200 20267
+ 20234 1
+ 10922 20027
= 20269 20270
+ 10968 5
+ 20272 1
= 20273 19998
all 20274
spec 23 11698 2989
spec 20275 7979 20276
spec 20271 51 20277
subst 20257 20263 20258 20268 20278
subst 20257 20258 20238 20262 20279
refl 20253
law 20281
subst 20256 20252 20238 20280 20282
+ 20235 1
+ 19984 20269
= 20284 20285
+ 20243 5
+ 20287 1
= 20288 20244
all 20289
spec 23 19967 2989
spec 20290 19968 20291
spec 20286 51 20292
subst 20237 20253 20239 20283 20293
subst 20237 20239 19970 20251 20294
s 19969
= 1 20236
+ 19969 0
s 20298
+ 20235 0
s 20300
= 20301 193
add0 19969
law 20303
refl 20299
law 20305
subst 20302 20298 19969 20304 20306
addS 19969 0
law 20308
subst 20237 20299 20296 20307 20309
refl 20233
law 20311
subst 20297 20233 20296 20310 20312
= 19963 193
= 19962 1
* 1 7979
+ 20316 5
+ 1 20317
* 17 20318
* 5 7981
+ 20320 17
+ 5 20321
* 112 20322
= 20323 1
* 17 20317
+ 70 20325
* 112 20321
+ 148 20327
= 20328 1
+ 11698 20325
+ 10922 20327
= 20331 19995
= 20327 1
* 17 20316
+ 20334 69
* 112 20320
+ 20336 419
= 20337 1
+ 19967 69
+ 19984 419
= 20340 19993
refl 20339
law 20342
subst 20341 69 7979 8038 20343
+ 1 419
= 20337 20345
= 20336 1
* 17 7979
* 1 20348
* 5 19354
= 20350 59
= 19354 1
* 7979 17
spec 8047 17 8048
* 69 17
= 19360 8013
refl 20355
law 20357
subst 20356 69 7979 8038 20358
= 1 19360
* 419 1
* 112 70
= 20361 20362
spec 18919 5 18920
spec 20363 17 20364
subst 20360 20355 20348 20365 20358
subst 20352 20355 20353 20359 20366
subst 20352 20353 19966 20354 20367
refl 20349
law 20369
subst 20351 20348 19966 20368 20370
* 11698 7979
spec 20070 7979 20071
* 70 7979
* 148 7981
= 20375 18684
refl 20374
law 20377
subst 20376 70 11698 20076 20378
= 1 20375
spec 8004 7979 20081
subst 20380 20374 20334 20381 20378
subst 20347 20374 20372 20379 20382
subst 20347 20372 20349 20373 20383
subst 20347 20349 19967 20371 20384
refl 20335
law 20386
subst 20346 20334 19967 20385 20387
subst 20338 20339 19982 20344 20388
+ 20320 1
* 112 20390
+ 20336 324
= 20391 20392
spec 18886 20316 18887
spec 20393 5 20394
subst 20333 20335 19982 20389 20395
refl 20330
law 20397
subst 20332 20325 19982 20396 20398
+ 1 20327
= 20328 20400
refl 20326
law 20402
subst 20401 70 11698 20076 20403
subst 20329 20330 19988 20399 20404
spec 18886 1 18887
spec 12118 20317 20406
subst 20324 20326 19988 20405 20407
subst 20324 19988 19969 20005 20408
= 19962 324
= 19961 1
+ 20317 1
+ 20321 5
= 20413 1
+ 20316 13
+ 20320 8
+ 5 20390
= 20416 20417
* 17 18705
+ 20419 8
+ 20419 1
+ 5 20421
= 20420 20422
all 20423
spec 34 20316 2989
spec 20424 1 20425
spec 20418 5 20426
+ 20316 8
+ 20320 18
= 20429 20390
refl 20428
law 20431
subst 20430 8 13 18287 20432
+ 20321 1
+ 20320 25
= 20434 20435
+ 20419 5
+ 20437 1
= 20438 20420
all 20439
spec 23 20316 2989
spec 20440 5 20441
spec 20436 1 20442
subst 20414 20428 20415 20433 20443
subst 20414 20415 20318 20427 20444
= 19961 13
= 19960 1
* 5 19976
* 17 19979
= 20449 1
+ 5 20316
spec 17466 20316 17467
* 5 11698
+ 7838 20453
* 17 10922
+ 18101 20455
= 20456 1
+ 5 20453
+ 17 20455
= 20459 25
= 20455 1
* 64 17
spec 11655 17 11656
* 59 17
* 69 112
= 20465 8013
refl 20464
law 20467
subst 20466 59 64 11701 20468
= 1 20465
spec 84 17 11706
subst 20470 20464 20453 20471 20468
subst 20461 20464 20462 20469 20472
subst 20461 20462 20316 20463 20473
refl 20458
law 20475
subst 20460 20453 20316 20474 20476
+ 1 20455
= 20456 20478
refl 20454
law 20480
subst 20479 7838 5 18119 20481
subst 20457 20458 20451 20477 20482
spec 18126 11698 18127
subst 20450 20454 20451 20483 20484
subst 20450 20451 20317 20452 20485
= 19960 70
refl 474
law 20488
subst 20487 473 19976 20192 20489
subst 20447 20448 20317 20486 20490
refl 475
law 20492
subst 20446 474 20317 20491 20493
subst 20411 20412 20318 20445 20494
refl 476
law 20496
subst 20410 475 20318 20495 20497
subst 20315 20319 19969 20409 20498
refl 477
law 20500
subst 20314 476 19969 20499 20501
subst 19964 20296 20233 20313 20502
subst 19964 20233 19970 20295 20503
subst 19964 19970 479 20232 20504
gen 20505
gen 20506
gen 20507
mp 483 19958 20508
intro 20509
* 14871 5
* 15481 1
s 20512
= 20511 20513
imp 20514 89
all 20515
imp 20516 89
imp 20517 89
all 20518
imp 20519 89
= 58 435
imp 20521 89
all 20522
spec 16236 193 2989
spec 306 1 2989
mp 306 20524 20525
imp 706 186
imp 4431 20527
spec 19624 17 19625
spec 20528 112 20529
+ 193 5
= 20531 17
spec 492 5 2989
+ 6 17
= 20534 1
+ 51 13
+ 168 5
= 1 20537
= 20537 1
+ 2995 5
= 20540 1
+ 51 18
= 20542 302
refl 9988
law 20544
subst 20543 8 13 18287 20545
+ 2995 1
+ 51 25
= 20547 20548
spec 9990 5 9991
spec 20549 1 20550
subst 20541 9988 20536 20546 20551
= 20537 13
= 168 1
+ 5 51
spec 17466 51 17467
+ 17 51
= 1 20557
= 20557 1
s 4762
s 7600
= 20561 193
refl 20560
law 20563
subst 20562 4762 5 7833 20564
addS 5 0
law 20566
subst 20559 20560 6 20565 20567
refl 20555
law 20569
subst 20558 20555 6 20568 20570
subst 20554 20555 4481 20556 20571
refl 7
law 20573
subst 20553 6 4481 20572 20574
subst 20539 9987 20536 20552 20575
subst 20538 7 20536 20576 20574
+ 302 5
spec 9990 1 9991
spec 9989 5 20579
= 20534 42
= 6 1
+ 1 51
spec 15 1 2989
spec 14 51 20584
= 1 20555
= 20555 1
s 4754
= 20560 193
refl 20588
law 20590
subst 20589 4754 1 4769 20591
addS 1 0
law 20593
subst 20587 20588 193 20592 20594
refl 20583
law 20596
subst 20586 20583 193 20595 20597
subst 20582 20583 302 20585 20598
refl 20531
law 20600
subst 20581 193 302 20599 20601
subst 20535 20578 20536 20580 20602
subst 20535 20536 7 20577 20603
subst 20535 7 17 2989 20604
mp 20532 20533 20605
intro 20606
mp 494 20530 20607
mp 1770 20608 2989
mp 2349 20526 20609
* 16382 5
s 19881
= 20611 20612
imp 20613 89
all 20614
imp 20615 89
imp 20616 89
all 20617
imp 20618 89
* 14871 1
* 14870 14870
* 14870 20621
s 20622
= 20620 20623
imp 20624 89
all 20625
= 302 14870
imp 20627 89
all 20628
imp 20629 89
spec 417 451 2989
spec 8979 435 8980
mp 8969 20632 8982
mp 16283 20633 2989
mp 20630 20631 20634
* 634 761
s 20636
* 20637 5
s 19866
= 20638 20639
imp 20640 89
all 20641
imp 20642 89
imp 20643 89
all 20644
imp 20645 89
* 632 17
* 632 16381
* 20647 20648
+ 20649 5
* 16382 20650
= 20651 20612
imp 20652 89
all 20653
imp 20654 89
* 369 14870
* 13043 20656
+ 20657 1
spec 20644 20658 2989
* 14871 20658
* 15481 20657
s 20661
= 20660 20662
spec 20653 20657 2989
= 20651 1
* 14871 20657
+ 20666 20620
* 16382 20649
+ 20668 20611
= 20669 1
+ 20666 20623
* 16381 16381
* 16381 20672
s 20673
+ 20668 20674
= 20675 1
* 584 20657
s 20677
+ 20666 20678
* 15419 20649
s 20680
+ 20668 20681
= 20682 1
+ 14871 584
* 20684 20657
s 20685
+ 16382 15419
* 20687 20649
s 20688
* 1 20649
s 20690
= 20689 20691
= 1 15510
= 15510 1
+ 369 168
* 20695 583
s 20696
+ 632 369
* 20698 590
s 20699
= 20700 1
+ 14870 584
s 20702
= 1 20687
+ 16382 1
+ 16381 1
s 20706
= 20705 20707
spec 11 14870 2989
spec 20708 584 20709
refl 20684
law 20711
subst 20704 20684 20703 20710 20712
= 20700 193
* 20698 1
+ 642 374
= 20715 20716
+ 634 5
* 20718 1
+ 9108 59
= 20719 20720
all 20721
spec 80 369 2989
spec 20722 168 20723
spec 20717 583 20724
refl 20697
law 20726
subst 20714 20696 20702 20725 20727
subst 20701 20703 20684 20713 20728
s 8778
= 15510 20730
s 1455
= 1 20698
addS 369 17
law 20734
refl 20695
law 20736
subst 20733 20695 20732 20735 20737
= 634 193
+ 632 112
= 1 20740
refl 1455
law 20742
subst 20741 1455 127 2989 20743
refl 632
law 20745
subst 20739 127 1455 20744 20746
subst 18255 20732 20695 20738 20747
refl 15481
law 20749
subst 20731 632 20695 20748 20750
subst 20694 20697 20684 20729 20751
subst 20693 15481 20684 20752 20750
refl 20686
law 20754
subst 20692 20684 15481 20753 20755
+ 20666 20677
s 20757
+ 20668 20680
s 20759
= 20760 193
= 1 20688
* 20687 1
* 16382 1
* 15419 1
+ 20764 20765
= 20763 20766
+ 20637 5
* 20768 1
* 20637 1
+ 20770 59
= 20769 20771
all 20772
spec 80 14871 2989
spec 20773 584 20774
spec 20767 20657 20775
refl 20685
law 20777
subst 20762 20685 20757 20776 20778
refl 20758
law 20780
subst 20761 20757 20685 20779 20781
addS 20666 20677
law 20783
subst 20683 20758 20686 20782 20784
subst 20683 20686 20662 20756 20785
+ 20668 193
= 20675 20787
= 1 20680
= 20680 1
* 168 13043
* 583 20656
* 20791 20792
* 590 20648
* 1 20794
= 20795 20673
* 369 20647
= 1 20797
= 20797 1
* 369 267
* 632 14635
= 20801 642
refl 20800
law 20803
subst 20802 267 583 2989 20804
+ 20320 10922
+ 7979 20806
+ 5 20807
= 1 20801
= 20801 1
+ 5 7979
* 18827 20811
* 18234 18688
= 20813 1
+ 20811 20806
+ 18688 1
+ 17 20027
= 20816 20817
spec 18007 7979 18008
spec 20818 20806 20819
* 51 20811
* 112 20811
+ 20821 20822
* 51 18688
* 127 18688
+ 20824 20825
= 20826 1
+ 20811 20822
+ 18688 20825
= 20829 20816
= 20825 1
+ 10922 20320
+ 1 10968
= 19999 20833
spec 15 10922 2989
spec 20834 20320 20835
* 112 7979
+ 148 20837
* 127 7981
+ 146 20839
= 20840 1
+ 10922 20837
+ 10968 20839
= 20843 19999
= 20839 1
* 5 419
* 17 3919
= 20847 70
refl 20846
law 20849
subst 20848 419 7981 19061 20850
* 10922 17
* 10968 1
* 17 4007
= 20853 20854
spec 8005 112 8006
spec 20855 17 20856
* 148 17
* 146 112
= 20859 8013
refl 20858
law 20861
subst 20860 148 10922 19393 20862
= 1 20859
* 146 1
* 127 70
= 20865 20866
spec 11420 5 11421
spec 20867 17 20868
subst 20864 20858 20837 20869 20862
subst 20845 20858 20852 20863 20870
subst 20845 20852 20846 20857 20871
subst 20845 20846 20320 20851 20872
refl 20842
law 20874
subst 20844 20837 20320 20873 20875
+ 1 20839
= 20840 20877
refl 20838
law 20879
subst 20878 148 10922 19393 20880
subst 20841 20842 20832 20876 20881
* 127 25
+ 146 4007
= 20883 20884
* 435 8
+ 8009 11471
= 20886 20887
all 20888
spec 74 112 2989
spec 20889 5 20890
spec 20885 7979 20891
subst 20831 20838 20832 20882 20892
subst 20831 20832 20806 20836 20893
refl 20828
law 20895
subst 20830 20822 20806 20894 20896
+ 1 20825
= 20826 20898
= 20824 1
* 51 7979
+ 233 20901
+ 10288 19438
= 20903 1
+ 5 20901
+ 17 19438
= 20906 25
spec 56 7979 2989
refl 20905
law 20909
subst 20907 20901 7979 20908 20910
+ 1 19438
= 20903 20912
refl 20902
law 20914
subst 20913 233 5 11756 20915
subst 20904 20905 20811 20911 20916
spec 19458 7979 19459
subst 20900 20902 20811 20917 20918
refl 20823
law 20920
subst 20899 20821 20811 20919 20921
subst 20827 20828 20815 20897 20922
spec 19553 20811 19554
subst 20814 20823 20815 20923 20924
subst 20814 20815 20808 20820 20925
* 18827 267
* 18234 14635
= 20928 19551
= 14635 1
* 2995 5
* 18827 17
= 20932 1
+ 233 69
+ 10288 419
= 20935 1
+ 5 69
+ 17 419
= 20938 25
refl 20937
law 20940
subst 20939 69 7979 8038 20941
= 20935 20345
refl 20934
law 20944
subst 20943 233 5 11756 20945
subst 20936 20937 20811 20942 20946
= 19532 19535
spec 10352 17 10353
spec 20948 5 20949
subst 20933 20934 20811 20947 20950
= 14635 11698
= 369 1
spec 15919 51 15920
= 1 19016
= 19016 1
= 19020 193
add0 17
law 20958
refl 20561
law 20960
subst 20957 7600 17 20959 20961
addS 17 0
law 20963
subst 20956 20561 168 20962 20964
refl 20557
law 20966
subst 20955 20557 168 20965 20967
subst 20953 20557 2995 20954 20968
refl 267
law 20970
subst 20952 168 2995 20969 20971
subst 20930 20931 20811 20951 20972
refl 20927
law 20974
subst 20929 267 20811 20973 20975
* 1 14635
= 20801 20977
subst 20978 369 18827 19033 20804
subst 20810 20927 20812 20976 20979
subst 20810 20812 20808 20926 20980
subst 20809 20800 20808 20981 20804
+ 5 10922
* 2995 20983
+ 17 10968
* 18827 20985
= 20986 1
+ 7979 20320
+ 20983 20988
+ 7981 20419
+ 20985 20990
= 20991 1
+ 10922 20988
+ 5 20993
+ 10968 20990
+ 17 20995
= 20996 25
= 20995 1
+ 7979 20832
+ 10968 20419
+ 7981 21000
= 21001 20027
refl 20999
law 21003
subst 21002 20832 20806 20836 21004
+ 10968 20027
+ 7981 19999
= 21006 21007
+ 10924 8
+ 10924 1
+ 5 21010
= 21009 21011
all 21012
spec 34 10922 2989
spec 21013 7979 21014
spec 21008 20320 21015
subst 20998 20999 20807 21005 21016
refl 20994
law 21018
subst 20997 20993 20807 21017 21019
+ 20985 1
+ 17 19999
= 21021 21022
spec 18007 10922 18008
spec 21023 20988 21024
subst 20992 20994 20808 21020 21025
* 51 20983
* 17 20983
+ 21027 21028
* 51 20985
* 112 20985
+ 21030 21031
= 21032 1
+ 20983 21028
+ 20985 21031
= 21035 21021
= 21031 1
+ 69 20455
* 112 10968
+ 419 21039
= 21040 1
+ 7979 20455
+ 7981 21039
= 21043 20027
= 21039 1
* 7979 112
spec 8047 112 8048
* 419 127
= 21048 11512
refl 20465
law 21050
subst 21049 69 7979 8038 21051
= 1 21048
spec 20363 112 20364
subst 21053 20465 20455 21054 21051
subst 21045 20465 21046 21052 21055
subst 21045 21046 20320 21047 21056
refl 21042
law 21058
subst 21044 20455 20320 21057 21059
+ 1 21039
= 21040 21061
refl 21038
law 21063
subst 21062 69 7979 8038 21064
subst 21041 21042 20988 21060 21065
* 112 25
+ 419 324
= 21067 21068
spec 18886 5 18887
spec 21069 10922 21070
subst 21037 21038 20988 21066 21071
refl 21034
law 21073
subst 21036 21028 20988 21072 21074
+ 1 21031
= 21032 21076
= 21030 1
+ 233 20124
* 51 10968
+ 10288 21080
= 21081 1
+ 5 20124
+ 17 21080
= 21084 25
spec 56 10922 2989
refl 21083
law 21087
subst 21085 20124 10922 21086 21088
+ 1 21080
= 21081 21090
refl 21079
law 21092
subst 21091 233 5 11756 21093
subst 21082 21083 20983 21089 21094
spec 19458 10922 19459
subst 21078 21079 20983 21095 21096
refl 21029
law 21098
subst 21077 21027 20983 21097 21099
subst 21033 21034 20989 21075 21100
spec 20948 20983 20949
subst 20987 21029 20989 21101 21102
subst 20987 20989 20808 21026 21103
* 2995 13043
* 18827 20647
= 21106 19532
= 20647 1
* 18827 5
* 18234 17
= 21110 1
+ 233 148
+ 10288 146
= 21113 1
+ 5 148
+ 17 146
= 21116 25
refl 21115
law 21118
subst 21117 148 10922 19393 21119
+ 1 146
= 21113 21121
refl 21112
law 21123
subst 21122 233 5 11756 21124
subst 21114 21115 20983 21120 21125
spec 19553 5 19554
subst 21111 21112 20983 21126 21127
= 20647 11698
refl 13043
law 21130
subst 21129 369 18827 19033 21131
subst 21108 21109 20983 21128 21132
refl 21105
law 21134
subst 21107 13043 20983 21133 21135
* 1 20647
= 20797 21137
refl 20791
law 21139
subst 21138 168 2995 20969 21140
subst 20799 21105 20984 21136 21141
subst 20799 20984 20808 21104 21142
subst 20799 20808 20800 20982 21143
subst 20799 20800 14870 20805 21144
subst 20798 20791 14870 21145 21140
* 16381 1
= 21147 20673
= 1 20794
= 20794 1
* 583 369
* 21151 14870
* 590 632
* 21153 16381
* 1 16381
= 21154 21155
spec 8792 369 8793
refl 21152
law 21158
subst 21156 21151 14870 21157 21159
= 1 21154
* 21153 1
* 590 642
= 21162 21163
spec 8823 369 8824
spec 21164 14870 21165
subst 21161 21152 20792 21166 21159
subst 21150 21152 20621 21160 21167
refl 20792
law 21169
subst 21149 20792 20621 21168 21170
refl 20622
law 21172
subst 21148 20621 20792 21171 21173
subst 20796 14870 20791 21146 21174
* 20647 1
* 15419 21176
* 20797 7962
= 21177 21178
* 15465 59
* 639 11971
= 21180 21181
all 21182
* 10263 59
* 1376 70
= 21184 21185
all 21186
all 21187
spec 425 168 2989
spec 21188 583 21189
spec 21183 13043 21190
spec 21179 20656 21191
subst 20790 20793 20622 21175 21192
refl 20677
law 21194
subst 20789 20677 20622 21193 21195
refl 20671
law 21197
subst 20788 20622 20677 21196 21198
subst 20676 20679 20662 20786 21199
+ 20668 1
= 20669 21201
refl 20667
law 21203
subst 21202 20620 20623 2989 21204
subst 20670 20671 20662 21200 21205
+ 20649 1
* 16382 21207
+ 20668 20764
= 21208 21209
* 20637 8
+ 20638 20770
= 21211 21212
all 21213
spec 74 14871 2989
spec 21214 20657 21215
spec 21210 1 21216
subst 20665 20667 20662 21206 21217
mp 20663 20664 21218
intro 21219
mp 20655 20659 21220
intro 21221
mp 20646 2989 21222
intro 21223
gen 21224
mp 20626 20635 21225
intro 21226
dne 21227
mp 20619 2989 21228
intro 21229
gen 21230
mp 20523 20610 21231
intro 21232
dne 21233
mp 20520 2989 21234
intro 21235
gen 21236
mp 449 2989 21237
intro 21238
dne 21239
intro 21240
intro 21241
intro 21242
intro 21243
gen 21244
gen 21245
gen 21246
gen 21247
mp 472 20510 21248
intro 21249
* 3919 69
= 21251 1
* 112 83
* 112 69
* 127 21254
= 21255 1
* 112 11654
* 146 148
= 1 21258
spec 20867 70 20868
refl 421
law 21261
subst 21259 421 21257 21260 21262
= 21255 4007
= 21254 1
* 17 148
= 1 21266
= 21266 1
= 21266 70
refl 11654
law 21270
subst 21269 70 11698 20076 21271
subst 21268 20453 20316 20474 21272
subst 21267 11654 20316 21273 21271
* 17 64
= 20837 1
* 1 69
= 20846 59
refl 21277
law 21279
subst 21278 69 7979 8038 21280
* 11698 5
spec 20070 5 20071
* 70 5
= 20858 11698
refl 21284
law 21286
subst 21285 70 11698 20076 21287
= 1 20858
spec 8004 5 20081
subst 21289 21284 21275 21290 21287
subst 21276 21284 21282 21288 21291
subst 21276 21282 21277 21283 21292
subst 21276 21277 20316 21281 21293
= 21254 324
refl 83
law 21296
subst 21295 59 64 11701 21297
subst 21265 21275 20316 21294 21298
subst 21265 20316 11654 21274 21299
refl 21253
law 21301
subst 21264 83 11654 21300 21302
subst 21256 21257 421 21263 21303
spec 19369 59 19370
subst 21252 21253 421 21304 21305
gen 21306
gen 21307
gen 21308
gen 21309
mp 426 21250 21310
intro 21311
spec 408 1 2989
mp 315 21313 2989
* 17 19965
s 21315
= 1403 21316
imp 21317 89
all 21318
imp 21319 89
s 59
* 6 21321
= 21322 412
spec 21318 21321 2989
s 64
* 193 21325
* 1 1
* 1 21327
s 21328
= 21326 21329
subst 3921 5 193 2989 4005
* 6 5
s 21332
* 15107 21333
= 21334 1
+ 21327 21328
+ 21327 21336
+ 21327 21337
+ 1 21338
+ 1 21339
+ 1 21340
+ 51 21341
+ 51 21342
* 193 193
* 193 21344
s 21345
* 6 6
* 6 21347
s 21348
= 1 21349
= 21349 1
+ 21342 51
+ 410 411
+ 410 21353
+ 410 21354
+ 5 21355
+ 5 21356
+ 5 21357
+ 51 21358
+ 21359 51
= 21360 1
+ 21341 51
+ 51 21362
+ 21358 51
+ 51 21364
= 21365 302
= 21364 1
+ 51 21340
+ 1 21368
spec 19488 21340 19490
+ 21340 51
+ 1 21371
+ 21357 51
+ 5 21373
= 21374 8
= 21373 1
+ 51 21339
+ 1 21377
spec 19488 21339 19490
+ 21339 51
+ 1 21380
+ 21356 51
+ 5 21382
= 21383 8
= 21382 1
+ 51 21338
+ 1 21386
spec 19488 21338 19490
+ 21338 51
+ 1 21389
+ 21355 51
+ 5 21391
= 21392 8
= 21391 1
+ 51 21337
+ 21327 21395
+ 410 302
+ 410 1
+ 51 21398
= 21397 21399
+ 19965 8
+ 19965 1
+ 5 21402
= 21401 21403
all 21404
spec 34 21327 2989
spec 21405 51 21406
spec 21400 21337 21407
+ 21337 51
+ 21327 21409
+ 21354 51
+ 410 21411
= 21412 21398
= 21411 1
+ 51 21336
+ 21327 21415
spec 21400 21336 21407
+ 21336 51
+ 21327 21418
+ 21353 51
+ 410 21420
= 21421 21398
= 21420 1
+ 51 21328
+ 21327 21424
spec 21400 21328 21407
+ 21328 51
+ 21327 21427
+ 411 51
+ 410 21429
= 21430 21398
+ 411 1
+ 1 411
= 21432 21433
spec 15 21328 2989
spec 21434 51 21435
refl 21428
law 21437
subst 21431 21427 21424 21436 21438
+ 21353 1
+ 410 21432
= 21440 21441
+ 19965 5
+ 21443 1
= 21444 21401
all 21445
spec 23 21327 2989
spec 21446 21328 21447
spec 21442 51 21448
subst 21423 21428 21425 21439 21449
subst 21423 21425 21415 21426 21450
refl 21419
law 21452
subst 21422 21418 21415 21451 21453
+ 21354 1
+ 410 21440
= 21455 21456
spec 21446 21336 21447
spec 21457 51 21458
subst 21414 21419 21416 21454 21459
subst 21414 21416 21395 21417 21460
refl 21410
law 21462
subst 21413 21409 21395 21461 21463
+ 21355 1
+ 410 21455
= 21465 21466
spec 21446 21337 21447
spec 21467 51 21468
subst 21394 21410 21396 21464 21469
subst 21394 21396 21386 21408 21470
refl 21390
law 21472
subst 21393 21389 21386 21471 21473
+ 21356 1
+ 5 21465
= 21475 21476
spec 22 21338 18048
spec 21477 51 21478
subst 21385 21390 21387 21474 21479
subst 21385 21387 21377 21388 21480
refl 21381
law 21482
subst 21384 21380 21377 21481 21483
+ 21357 1
+ 5 21475
= 21485 21486
spec 22 21339 18048
spec 21487 51 21488
subst 21376 21381 21378 21484 21489
subst 21376 21378 21368 21379 21490
refl 21372
law 21492
subst 21375 21371 21368 21491 21493
+ 21358 1
+ 5 21485
= 21495 21496
spec 22 21340 18048
spec 21497 51 21498
subst 21367 21372 21369 21494 21499
subst 21367 21369 21342 21370 21500
refl 21363
law 21502
subst 21366 21362 21342 21501 21503
+ 21359 1
+ 51 21495
= 21505 21506
spec 9990 21341 9991
spec 21507 51 21508
subst 21361 21363 21343 21504 21509
s 21342
= 1 21360
+ 21342 0
s 21513
+ 21359 0
s 21515
= 21516 193
add0 21342
law 21518
refl 21514
law 21520
subst 21517 21513 21342 21519 21521
addS 21342 0
law 21523
subst 21361 21514 21511 21522 21524
refl 21352
law 21526
subst 21512 21352 21511 21525 21527
= 21349 193
= 21348 1
+ 1 21327
+ 1 21531
+ 51 21532
* 302 21533
+ 5 410
+ 5 21535
+ 51 21536
* 4481 21537
= 21538 1
+ 1 21337
+ 21533 21540
+ 5 21354
+ 21537 21542
= 21543 1
+ 21532 21540
+ 51 21545
+ 21536 21542
+ 51 21547
= 21548 302
= 21547 1
+ 21531 21540
+ 1 21551
+ 21535 21542
+ 5 21553
= 21554 8
= 21553 1
+ 21327 21540
+ 1 21557
+ 410 21542
+ 5 21559
= 21560 8
+ 410 8
+ 5 21398
= 21562 21563
spec 21405 1 21406
spec 21564 21337 21565
refl 21558
law 21567
subst 21561 21557 21339 21566 21568
+ 21535 1
= 21570 21563
spec 22 21327 18048
spec 21571 21540 21572
subst 21556 21558 21340 21569 21573
refl 21552
law 21575
subst 21555 21551 21340 21574 21576
+ 21536 1
+ 5 21570
= 21578 21579
spec 22 21531 18048
spec 21580 21540 21581
subst 21550 21552 21341 21577 21582
refl 21546
law 21584
subst 21549 21545 21341 21583 21585
+ 21537 1
+ 51 21578
= 21587 21588
spec 9990 21532 9991
spec 21589 21540 21590
subst 21544 21546 21342 21586 21591
* 51 21533
* 1 21533
+ 21593 21594
* 51 21537
* 5 21537
+ 21596 21597
= 21598 1
+ 21533 21594
+ 21537 21597
= 21601 21587
= 21597 1
* 1 21532
+ 52 21604
* 5 21536
+ 7838 21606
= 21607 1
+ 1 21604
+ 5 21606
= 21610 8
= 21606 1
* 1 21531
+ 21327 21613
* 5 21535
+ 410 21615
= 21616 21398
* 5 8
+ 410 59
= 21618 21619
spec 73 1 18147
spec 21620 21327 21621
refl 21614
law 21623
subst 21617 21613 21336 21622 21624
spec 21620 21531 21621
subst 21612 21614 21337 21625 21626
refl 21609
law 21628
subst 21611 21604 21337 21627 21629
+ 1 21606
= 21607 21631
refl 21605
law 21633
subst 21632 52 1 7841 21634
subst 21608 21609 21540 21630 21635
spec 18161 21532 18162
subst 21603 21605 21540 21636 21637
refl 21600
law 21639
subst 21602 21594 21540 21638 21640
+ 1 21597
= 21598 21642
= 21596 1
* 51 21532
+ 20121 21645
* 51 21536
+ 20121 21647
= 21648 1
+ 51 21645
+ 51 21647
= 21651 302
= 21647 1
* 51 21531
+ 55 21654
* 51 21535
+ 233 21656
= 21657 1
+ 1 21654
+ 5 21656
= 21660 8
= 21656 1
* 51 21327
+ 55 21663
* 51 410
+ 233 21665
= 21666 1
+ 1 21663
+ 5 21665
= 21669 8
spec 56 21327 2989
refl 21668
law 21672
subst 21670 21663 21327 21671 21673
+ 1 21665
= 21666 21675
refl 21664
law 21677
subst 21676 55 1 12137 21678
subst 21667 21668 21531 21674 21679
spec 11589 1 11590
spec 11588 21327 21681
subst 21662 21664 21531 21680 21682
refl 21659
law 21684
subst 21661 21654 21531 21683 21685
+ 1 21656
= 21657 21687
refl 21655
law 21689
subst 21688 55 1 12137 21690
subst 21658 21659 21532 21686 21691
spec 11588 21531 21681
subst 21653 21655 21532 21692 21693
refl 21650
law 21695
subst 21652 21645 21532 21694 21696
+ 1 21647
= 21648 21698
refl 21646
law 21700
subst 21699 20121 51 20136 21701
subst 21649 21650 21533 21697 21702
spec 20143 21532 20144
subst 21644 21646 21533 21703 21704
refl 21595
law 21706
subst 21643 21593 21533 21705 21707
subst 21599 21600 21541 21641 21708
spec 10352 1 10353
spec 10351 21533 21710
subst 21539 21595 21541 21709 21711
subst 21539 21541 21342 21592 21712
* 302 21344
* 4481 21347
= 21715 10349
= 21347 1
* 302 302
* 4481 4481
= 21719 1
+ 302 21531
spec 9989 21531 20579
* 1 302
+ 20141 21723
* 51 4481
* 5 4481
+ 21725 21726
= 21727 1
+ 302 21723
+ 4481 21726
= 21730 9987
= 21726 1
+ 52 21327
+ 7838 410
+ 1 410
= 21734 21735
refl 21733
law 21737
subst 21736 52 1 7841 21738
spec 18161 1 18162
subst 21732 21733 21531 21739 21740
refl 21729
law 21742
subst 21731 21723 21531 21741 21743
+ 1 21726
= 21727 21745
= 21725 1
+ 20121 233
= 21748 1
+ 51 55
+ 51 233
= 21751 302
refl 21750
law 21753
subst 21752 55 1 12137 21754
+ 1 233
= 21748 21756
refl 20142
law 21758
subst 21757 20121 51 20136 21759
subst 21749 21750 302 21755 21760
spec 20143 1 20144
subst 21747 20142 302 21761 21762
refl 21724
law 21764
subst 21746 20141 302 21763 21765
subst 21728 21729 21721 21744 21766
spec 10351 302 21710
subst 21720 21724 21721 21767 21768
subst 21720 21721 21533 21722 21769
* 302 193
* 4481 6
= 21772 10349
refl 21771
law 21774
subst 21773 193 302 20599 21775
* 1 6
= 21347 21777
refl 21344
law 21779
subst 21778 193 302 20599 21780
subst 21717 21771 21718 21776 21781
subst 21717 21718 21533 21770 21782
refl 21714
law 21784
subst 21716 21344 21533 21783 21785
* 1 21347
= 21348 21787
refl 21345
law 21789
subst 21788 193 302 20599 21790
subst 21530 21714 21534 21786 21791
subst 21530 21534 21342 21713 21792
refl 21346
law 21794
subst 21529 21345 21342 21793 21795
subst 21351 21511 21352 21528 21796
subst 21351 21352 21343 21510 21797
subst 21350 21346 21343 21798 21795
+ 51 302
+ 51 21531
* 21800 21801
+ 51 4481
+ 51 21535
* 21803 21804
= 21805 1
+ 1 21540
+ 51 21807
+ 21801 21808
+ 5 21542
+ 51 21810
+ 21804 21811
= 21812 1
+ 21531 21808
+ 51 21814
+ 21535 21811
+ 51 21816
= 21817 302
= 21816 1
+ 21327 21808
+ 1 21820
+ 410 21811
+ 5 21822
= 21823 8
= 21822 1
+ 21327 21807
+ 51 21826
+ 410 21810
+ 51 21828
= 21829 302
= 21828 1
spec 21564 21540 21565
subst 21831 21558 21340 21569 21832
refl 21827
law 21834
subst 21830 21826 21340 21833 21835
spec 21400 21807 21407
subst 21825 21827 21368 21836 21837
refl 21821
law 21839
subst 21824 21820 21368 21838 21840
spec 21571 21808 21572
subst 21819 21821 21369 21841 21842
subst 21819 21369 21342 21370 21843
refl 21815
law 21845
subst 21818 21814 21342 21844 21846
+ 21804 1
+ 51 21570
= 21848 21849
spec 9990 21531 9991
spec 21850 21808 21851
subst 21813 21815 21343 21847 21852
* 51 21801
* 302 21801
+ 21854 21855
* 51 21804
* 4481 21804
+ 21857 21858
= 21859 1
+ 21801 21855
+ 21804 21858
= 21862 21848
= 21858 1
+ 1 21336
+ 21801 21865
+ 5 21353
+ 21804 21867
= 21868 1
+ 21531 21865
+ 51 21870
+ 21535 21867
+ 51 21872
= 21873 302
= 21872 1
+ 21327 21865
+ 1 21876
+ 410 21867
+ 5 21878
= 21879 8
spec 21564 21336 21565
refl 21877
law 21882
subst 21880 21876 21540 21881 21883
spec 21571 21865 21572
subst 21875 21877 21807 21884 21885
refl 21871
law 21887
subst 21874 21870 21807 21886 21888
spec 21850 21865 21851
subst 21869 21871 21808 21889 21890
* 1 21801
+ 21854 21892
* 5 21804
+ 21857 21894
= 21895 1
+ 21801 21892
+ 21804 21894
= 21898 21848
= 21894 1
+ 52 21613
+ 7838 21615
= 21902 1
+ 1 21613
+ 5 21615
= 21905 8
refl 21904
law 21907
subst 21906 21613 21336 21622 21908
+ 1 21615
= 21902 21910
refl 21901
law 21912
subst 21911 52 1 7841 21913
subst 21903 21904 21865 21909 21914
spec 18161 21531 18162
subst 21900 21901 21865 21915 21916
refl 21897
law 21918
subst 21899 21892 21865 21917 21919
+ 1 21894
= 21895 21921
= 21857 1
+ 20121 21654
+ 20121 21656
= 21925 1
+ 51 21654
+ 51 21656
= 21928 302
refl 21927
law 21930
subst 21929 21654 21531 21683 21931
= 21925 21687
refl 21924
law 21934
subst 21933 20121 51 20136 21935
subst 21926 21927 21801 21932 21936
spec 20143 21531 20144
subst 21923 21924 21801 21937 21938
refl 21893
law 21940
subst 21922 21854 21801 21939 21941
subst 21896 21897 21866 21920 21942
spec 10351 21801 21710
subst 21864 21893 21866 21943 21944
subst 21864 21866 21808 21891 21945
refl 21861
law 21947
subst 21863 21855 21808 21946 21948
+ 1 21858
= 21859 21950
refl 21856
law 21952
subst 21951 21854 21801 21939 21953
subst 21860 21861 21809 21949 21954
* 21803 1
+ 55 10349
= 21956 21957
spec 10352 302 10353
spec 21958 21801 21959
subst 21806 21856 21809 21955 21960
subst 21806 21809 21343 21853 21961
* 193 1
s 21963
* 21800 21964
* 21803 21333
= 21966 21956
= 21333 1
+ 21531 51
+ 21535 51
= 21970 1
+ 51 21327
+ 1 21972
spec 19488 21327 19490
+ 21327 51
+ 1 21975
+ 410 51
+ 5 21977
= 21978 8
= 21398 21735
spec 15 21327 2989
spec 21980 51 21981
refl 21976
law 21983
subst 21979 21975 21972 21982 21984
spec 21571 51 21572
subst 21971 21976 21973 21985 21986
subst 21971 21973 21801 21974 21987
s 21531
= 1 21970
+ 21531 0
s 21991
+ 21535 0
s 21993
= 21994 193
add0 21531
law 21996
refl 21992
law 21998
subst 21995 21991 21531 21997 21999
addS 21531 0
law 22001
subst 21971 21992 21989 22000 22002
refl 21969
law 22004
subst 21990 21969 21989 22003 22005
= 21333 193
= 21332 1
* 302 1
* 4481 5
= 22010 1
+ 55 21327
+ 233 410
= 22013 21735
refl 22012
law 22015
subst 22014 55 1 12137 22016
spec 10351 1 21710
subst 22011 22012 21531 22017 22018
= 21332 64
refl 21963
law 22021
subst 22020 193 302 20599 22022
subst 22008 22009 21531 22019 22023
refl 21964
law 22025
subst 22007 21963 21531 22024 22026
subst 21968 21989 21969 22006 22027
subst 21968 21969 21801 21988 22028
refl 21965
law 22030
subst 21967 21964 21801 22029 22031
* 1 21333
= 21334 22033
s 193
= 15107 1
+ 302 51
+ 4481 51
= 22038 1
+ 51 20583
+ 51 20555
= 22041 302
refl 22040
law 22043
subst 22042 20583 302 20585 22044
spec 9989 51 20579
subst 22039 22040 21800 22045 22046
s 302
= 1 22038
+ 302 0
s 22050
+ 4481 0
s 22052
= 22053 193
add0 302
law 22055
refl 22051
law 22057
subst 22054 22050 302 22056 22058
addS 302 0
law 22060
subst 22039 22051 22048 22059 22061
refl 22037
law 22063
subst 22049 22037 22048 22062 22064
= 15107 193
refl 22035
law 22067
subst 22066 193 302 20599 22068
subst 22036 22048 22037 22065 22069
subst 22036 22037 21800 22047 22070
* 22035 21964
refl 22072
law 22073
subst 22034 22035 21800 22071 22074
subst 21335 21965 21802 22032 22075
subst 21335 21802 21343 21962 22076
subst 21335 21343 21346 21799 22077
subst 21330 193 5 21331 22078
mp 21323 21324 22079
intro 22080
mp 21320 2989 22081
intro 22082
gen 22083
mp 196 21314 22084
intro 22085
dne 22086
intro 22087
gen 22088
mp 418 21312 22089
intro 22090
spec 7893 1 7894
mp 315 22092 2989
mp 5626 22093 5666
intro 22094
mp 192 5678 22095
intro 22096
gen 22097
mp 409 22091 22098
intro 22099
imp 396 89
all 22101
= 16764 17
imp 22103 89
all 22104
imp 22105 89
imp 22106 89
imp 687 22107
imp 22108 89
imp 22109 89
all 22110
imp 22111 89
* 193 5
spec 386 22113 2989
spec 22112 17 22114
imp 695 89
all 22116
imp 22117 89
spec 22116 1 2989
imp 16771 695
* 452 1
+ 22121 5
= 22122 583
imp 22123 89
all 22124
imp 22125 89
imp 22126 89
imp 14600 22127
imp 22128 89
imp 22129 14609
all 22130
= 389 590
imp 22132 89
all 22133
imp 22134 89
imp 22135 89
imp 257 22136
imp 22137 89
= 590 259
imp 22139 89
all 22140
imp 22141 89
imp 22142 89
imp 257 22143
imp 22144 89
imp 22138 22145
all 22146
all 22147
spec 400 112 2989
spec 22148 17 22149
spec 22131 5 22150
spec 22120 1 22151
mp 396 22152 2989
mp 266 22119 22153
intro 22154
mp 22118 2989 22155
intro 22156
gen 22157
mp 22102 22115 22158
intro 22159
dne 22160
gen 22161
gen 22162
gen 22163
mp 407 22100 22164
intro 22165
mp 395 2989 16910
intro 22167
dne 22168
mp 257 2989 22169
mp 393 2989 2989
intro 22171
intro 22172
mp 395 2989 22173
intro 22174
dne 22175
spec 535 1 2989
= 1 16923
subst 22178 389 127 2989 16931
subst 3918 389 259 16932 22179
mp 260 22177 22180
intro 22181
mp 537 2989 22182
intro 22183
gen 22184
mp 392 22176 22185
intro 22186
dne 22187
mp 263 22170 22188
intro 22189
intro 22190
gen 22191
gen 22192
gen 22193
gen 22194
mp 401 22166 22195
intro 22196
= 375 168
imp 22198 89
all 22199
imp 22200 89
imp 22201 89
imp 373 22202
imp 22203 89
imp 22204 89
all 22205
imp 22206 89
imp 385 22207
all 22208
= 7 168
imp 22210 89
all 22211
imp 22212 89
+ 1403 5
= 22214 0
imp 22215 89
all 22216
imp 22217 89
imp 22218 89
imp 22213 22219
imp 22220 89
imp 22221 89
all 22222
imp 22223 89
ind 385
+ 58 0
= 22226 0
imp 22227 89
all 22228
imp 22229 89
imp 22230 89
imp 306 22231
imp 22232 89
spec 22222 0 2989
mp 306 2989 20525
* 193 0
+ 22236 0
= 22237 0
spec 22228 0 2989
* 6 0
+ 22240 0
= 22241 1
mul0 193
law 22243
add0 22236
law 22245
subst 22242 22236 0 22244 22246
mp 22238 22239 22247
intro 22248
mp 22230 22235 22249
intro 22250
mp 22233 22234 22251
intro 22252
mp 22224 22225 22253
+ 642 5
= 22255 369
imp 22256 89
all 22257
imp 22258 89
imp 22259 89
imp 7415 22260
imp 22261 89
imp 22262 89
all 22263
imp 22264 89
mp 379 2989 2989
intro 22266
intro 22267
mp 381 2989 22268
intro 22269
dne 22270
+ 9108 5
= 22272 632
imp 22273 89
all 22274
imp 22275 89
imp 22276 89
imp 19729 22277
imp 22278 89
imp 22279 89
all 22280
imp 22281 89
= 6 369
imp 22283 89
= 6473 632
imp 22285 89
all 22286
imp 22287 89
+ 642 168
= 22289 369
imp 22290 89
all 22291
imp 22292 89
imp 22293 89
imp 22288 22294
imp 22295 89
spec 22280 6 2989
imp 20554 89
imp 22298 6543
imp 13628 22299
spec 210 6 2989
spec 22300 369 22301
mp 16117 22302 2989
mp 22284 22303 2989
mp 22288 2989 22304
+ 374 6
= 22306 168
spec 22291 1 2989
+ 639 168
= 22309 1
s 375
s 16953
= 22312 193
refl 22311
law 22314
subst 22313 375 17 2989 22315
addS 374 5
law 22317
subst 22310 22311 168 22316 22318
mp 22307 22308 22319
intro 22320
mp 22293 22305 22321
intro 22322
mp 22296 22297 22323
intro 22324
mp 22282 2989 22325
intro 22326
+ 642 0
= 22328 369
imp 22329 89
all 22330
imp 22331 89
imp 22332 89
imp 8973 22333
imp 22334 89
spec 22280 0 2989
spec 306 112 2989
mp 8973 2989 22337
* 369 193
+ 22339 0
= 22340 168
spec 22330 193 2989
+ 17356 0
= 22343 1
+ 374 369
= 17201 1
+ 64 1
+ 64 168
= 22347 22348
= 1 632
= 1 168
refl 6
law 22352
subst 22351 6 369 2989 22353
refl 369
law 22355
subst 22350 369 6 22354 22356
+ 58 6
refl 22358
law 22359
subst 22349 6 369 22357 22360
subst 22346 22306 168 22319 22361
mulS 369 1
law 22363
add0 22339
law 22365
subst 22344 22339 22345 22364 22366
subst 22344 22345 168 22362 22367
mp 22341 22342 22368
intro 22369
mp 22332 22338 22370
intro 22371
mp 22335 22336 22372
intro 22373
mp 22282 2989 22374
intro 22375
mp 22284 22327 22376
intro 22377
dne 22378
mp 22282 2989 22379
intro 22380
gen 22381
mp 378 22271 22382
intro 22383
dne 22384
intro 22385
mp 381 2989 17092
intro 22387
dne 22388
mp 373 22386 22389
mp 22265 2989 22390
intro 22391
gen 22392
mp 384 2989 22393
intro 22394
dne 22395
intro 22396
gen 22397
mp 22209 22254 22398
gen 22399
mp 387 22197 22400
intro 22401
imp 6548 354
imp 315 22403
all 22404
imp 22405 358
imp 22406 89
imp 22407 89
imp 315 22408
imp 22409 89
imp 22410 89
all 22411
imp 22412 89
imp 366 22413
all 22414
imp 5599 354
imp 315 22416
all 22417
imp 22418 200
imp 22419 89
imp 22420 89
imp 315 22421
imp 22422 89
imp 22423 89
all 22424
imp 22425 89
ind 366
= 59 168
imp 22428 89
all 22429
imp 22430 89
imp 5599 22431
imp 315 22432
all 22433
imp 102 89
imp 22434 22435
imp 22436 89
imp 22437 89
imp 306 22438
imp 22439 89
spec 22424 193 2989
= 302 0
imp 22442 89
all 22443
imp 22444 89
spec 181 0 2989
imp 108 315
imp 311 22447
all 22448
spec 125 51 2989
spec 22449 1 22450
spec 22448 0 22451
mp 315 22452 2989
mp 5599 22453 2989
mp 22445 22446 22454
intro 22455
dne 22456
intro 22457
intro 22458
gen 22459
mp 22434 2989 22460
mp 102 22461 16746
intro 22462
mp 22437 22235 22463
intro 22464
mp 22440 22441 22465
intro 22466
mp 22426 22427 22467
= 8 632
imp 22469 89
all 22470
imp 22471 89
imp 22472 354
imp 315 22473
all 22474
imp 706 89
imp 22475 22476
imp 22477 89
imp 22478 89
imp 315 22479
imp 22480 89
imp 22481 89
all 22482
imp 22483 89
* 5 168
= 302 22485
imp 22486 89
all 22487
imp 22488 89
* 17 369
= 59 22490
imp 22491 89
all 22492
imp 22493 89
imp 6548 22494
imp 315 22495
all 22496
= 113 22485
imp 22498 89
all 22499
imp 22500 89
imp 22501 89
imp 22497 22502
imp 22503 89
imp 22504 89
imp 22489 22505
imp 22506 89
spec 22482 21777 2989
= 302 168
imp 22509 89
all 22510
imp 22511 89
spec 322 1 2989
spec 321 6 22513
mp 315 22514 2989
spec 306 5 2989
mp 22512 22515 22516
mp 22489 2989 22517
imp 22351 89
= 70 112
imp 22520 89
all 22521
imp 22522 89
= 70 148
imp 22524 89
all 22525
imp 22526 89
imp 22523 22527
spec 335 1 2989
spec 334 5 22529
spec 22528 168 22530
imp 434 487
imp 315 22532
spec 22533 1 2989
mp 315 22534 2989
spec 337 17 19847
spec 209 168 17444
mp 6548 22537 2989
mp 22519 22538 2989
mp 373 22536 22539
mp 350 22535 22540
mp 354 22531 22541
mp 22494 2989 22542
intro 22543
= 64 22485
spec 22492 5 2989
= 11698 22490
subst 4009 1 168 2989 4121
* 1 369
= 374 22549
spec 66 168 2989
spec 22550 5 22551
subst 22547 168 1 22548 22552
mp 22545 22546 22553
intro 22554
mp 22494 2989 22555
intro 22556
mp 22519 22544 22557
intro 22558
dne 22559
intro 22560
intro 22561
gen 22562
mp 22497 2989 22563
= 8 22485
imp 22565 89
all 22566
imp 22567 89
spec 15912 1 15913
spec 17591 21777 22569
mp 121 22570 2989
spec 345 1 2989
spec 344 6 22572
mp 22512 22573 22516
mp 22568 22571 22574
mp 22501 22564 22575
intro 22576
mp 22504 22518 22577
intro 22578
mp 22507 22508 22579
intro 22580
intro 22581
mp 121 2989 2989
intro 22583
intro 22584
mp 359 2989 22585
intro 22586
dne 22587
mp 121 22582 22588
intro 22589
mp 357 2989 2989
intro 22591
intro 22592
mp 359 2989 22593
intro 22594
dne 22595
mp 357 22590 22596
intro 22597
mp 360 2989 2989
intro 22599
intro 22600
mp 362 2989 22601
intro 22602
dne 22603
mp 360 22598 22604
intro 22605
mp 362 2989 16082
intro 22607
dne 22608
mp 315 22606 22609
intro 22610
mp 363 22611 2989
mp 22484 2989 22612
intro 22613
gen 22614
mp 365 2989 22615
intro 22616
dne 22617
intro 22618
gen 22619
mp 22415 22468 22620
gen 22621
mp 368 22402 22622
intro 22623
+ 18101 1
= 22625 69
imp 22626 89
all 22627
imp 22628 89
= 25 18101
imp 22630 89
all 22631
imp 22632 89
= 113 18872
imp 22634 89
all 22635
imp 22636 89
+ 18872 1
= 22638 5
imp 22639 89
all 22640
imp 22641 89
imp 22642 121
imp 22637 22643
spec 17592 7838 17593
spec 22644 59 22645
= 5 7838
spec 17447 7838 17448
= 1 18101
refl 7838
law 22650
subst 22649 7838 5 18119 22651
mp 22647 22648 22652
mp 22633 22646 22653
= 22638 148
imp 22655 89
all 22656
imp 22657 89
imp 315 22658
imp 7178 22659
= 147 18883
imp 22661 89
all 22662
imp 22663 89
imp 108 22664
imp 7234 22665
all 22666
+ 7984 1
= 22668 148
imp 22669 89
all 22670
imp 22671 89
imp 108 22672
imp 2658 22673
all 22674
all 22675
spec 157 5 2989
spec 22676 5 22677
spec 22667 51 22678
spec 22660 1 22679
mp 7571 22680 16111
mp 315 22681 2989
mp 22629 22654 22682
intro 22683
gen 22684
gen 22685
mp 346 22624 22686
intro 22687
+ 20557 1
= 22689 20555
imp 22690 89
all 22691
imp 22692 89
= 10424 18
imp 22694 89
all 22695
imp 22696 89
imp 22697 4436
all 22698
spec 166 5 2989
spec 22699 1 22700
spec 164 51 22701
= 169 20555
imp 22703 89
all 22704
imp 22705 89
= 22689 168
imp 22707 89
all 22708
imp 22709 89
+ 19016 1
= 22711 369
imp 22712 89
all 22713
imp 22714 89
= 22711 5
imp 22716 89
all 22717
imp 22718 89
imp 13628 22719
imp 22715 22720
+ 18256 1
= 22722 17
imp 22723 89
all 22724
imp 22725 89
= 22722 5
imp 22727 89
all 22728
imp 22729 89
imp 108 22730
imp 22726 22731
all 22732
spec 125 20555 2989
spec 22733 6 22734
spec 22721 20583 22735
= 20555 6
imp 20559 22719
spec 110 20555 2989
spec 22738 6 22739
subst 22351 6 4481 20572 22353
subst 20559 4481 6 22741 20556
mp 22737 22740 22742
mp 22710 22736 22743
= 7 20555
imp 22745 89
all 22746
imp 22747 89
= 736 168
imp 22749 89
all 22750
imp 22751 89
imp 186 13628
imp 22752 22753
spec 13633 193 13634
spec 22754 20583 22755
mp 173 22756 2989
= 193 20583
imp 20582 186
spec 110 193 2989
spec 22759 20583 22760
subst 20586 20583 302 20585 20597
subst 20582 302 20583 22762 20599
mp 22758 22761 22763
mp 22748 22757 22764
mp 22706 22744 22765
mp 22693 22702 22766
intro 22767
gen 22768
gen 22769
mp 339 22688 22770
intro 22771
= 4007 419
imp 22773 89
all 22774
imp 22775 89
* 112 64
= 22777 69
spec 22774 64 2989
* 127 7979
= 22780 1
* 324 5
* 18883 17
= 22783 11698
refl 22782
law 22785
subst 22784 324 17 2989 22786
= 1 22783
spec 11420 1 11421
spec 18918 5 22789
subst 22788 22782 22777 22790 22786
subst 22781 22782 69 22787 22791
mp 22778 22779 22792
intro 22793
mp 22776 2989 22794
intro 22795
gen 22796
mp 327 2989 22797
intro 22798
dne 22799
intro 22800
gen 22801
gen 22802
gen 22803
mp 336 22772 22804
intro 22805
+ 20121 1
= 22807 69
imp 22808 89
all 22809
imp 22810 89
= 302 20121
imp 22812 89
all 22813
imp 22814 89
= 22807 5
imp 22816 89
all 22817
imp 22818 89
imp 22819 315
imp 22815 22820
spec 22449 20121 22450
spec 22821 59 22822
= 51 20121
= 51 1
imp 22825 315
spec 110 51 2989
spec 22826 20121 22827
= 1 20121
refl 20121
law 22830
subst 22829 20121 51 20136 22831
mp 22824 22828 22832
mp 22815 22823 22833
= 22807 148
imp 22835 89
all 22836
imp 22837 89
imp 315 22838
imp 564 22839
= 17649 18883
imp 22841 89
all 22842
imp 22843 89
imp 108 22844
imp 430 22845
all 22846
spec 17664 5 17665
spec 22847 51 22848
spec 22840 1 22849
mp 311 22850 2989
mp 315 22851 2989
mp 22811 22834 22852
intro 22853
intro 22854
gen 22855
gen 22856
mp 323 22806 22857
intro 22858
imp 97 306
spec 175 0 2989
spec 22860 1 22861
mp 97 22862 5632
gen 22863
mp 307 22859 22864
intro 22865
= 51 240
imp 22867 89
all 22868
imp 22869 89
imp 22870 89
imp 238 22871
imp 22872 89
= 51 259
imp 22874 89
all 22875
imp 22876 89
imp 22877 89
imp 257 22878
imp 22879 89
= 51 278
imp 22881 89
all 22882
imp 22883 89
imp 22884 89
imp 276 22885
imp 22886 89
imp 22880 22887
imp 251 22888
all 22889
all 22890
imp 22873 89
imp 22891 22892
imp 22893 89
imp 22894 89
imp 22873 22895
imp 22896 89
imp 22897 89
all 22898
imp 22899 89
spec 299 51 2989
s 20121
= 232 22902
imp 22903 89
all 22904
imp 22905 89
* 1 22902
+ 22907 51
= 51 22908
imp 22909 89
all 22910
imp 22911 89
imp 22912 89
imp 22906 22913
imp 22914 89
* 168 51
s 22916
= 7 22917
imp 22918 89
all 22919
imp 22920 89
* 1 22917
+ 22922 5
= 51 22923
imp 22924 89
all 22925
imp 22926 89
imp 22927 89
imp 22921 22928
imp 22929 89
* 270 51
s 22931
= 269 22932
imp 22933 89
all 22934
imp 22935 89
* 1 22932
+ 22937 267
= 51 22938
imp 22939 89
all 22940
imp 22941 89
imp 22942 89
imp 22936 22943
imp 22944 89
imp 22930 22945
imp 251 22946
all 22947
all 22948
imp 22915 89
imp 22949 22950
imp 22951 89
imp 22952 89
imp 22915 22953
imp 22954 89
spec 22898 51 2989
+ 231 0
= 22957 22902
spec 22904 0 2989
= 22957 1
+ 51 51
= 1 22902
= 22902 1
= 1 22961
= 22961 1
+ 51 0
s 22966
= 22967 193
refl 22967
law 22969
subst 22968 22966 51 7423 22970
addS 51 0
law 22972
subst 22965 22967 231 22971 22973
refl 22961
law 22975
subst 22964 22961 231 22974 22976
= 22902 193
refl 22902
law 22979
subst 22978 20121 51 20136 22980
subst 22963 231 22961 22977 22981
subst 22962 22902 22961 22982 22980
+ 22961 0
add0 22961
law 22985
= 22957 4754
refl 22957
law 22988
subst 22987 231 22961 22977 22989
subst 22960 22984 22961 22986 22990
subst 22960 22961 22902 22983 22991
mp 22958 22959 22992
intro 22993
mp 22906 2989 22994
* 0 22902
+ 22996 51
= 51 22997
spec 22910 0 2989
= 1 22997
= 22997 1
+ 0 51
spec 3 51 2989
= 22997 20583
= 22996 1
* 0 22961
spec 49 22961 2989
= 22996 48
refl 22996
law 23009
subst 23008 22902 22961 22982 23010
subst 23005 23006 0 23007 23011
refl 22997
law 23013
subst 23004 22996 0 23012 23014
subst 23001 23002 51 23003 23015
subst 23000 22997 51 23016 23014
mp 22998 22999 23017
intro 23018
mp 22912 22995 23019
intro 23020
mp 22915 2989 23021
mp 22949 2989 16160
mp 22915 23023 23021
intro 23024
mp 22952 23022 23025
intro 23026
mp 22955 22956 23027
intro 23028
mp 22900 22901 23029
intro 23030
mp 301 22866 23031
intro 23032
imp 117 89
= 221 220
* 112 193
= 220 23036
imp 23037 6588
imp 1770 23038
= 23036 221
imp 23040 4560
imp 4436 23041
all 23042
spec 226 5 2989
spec 23043 17 23044
spec 23039 1 23045
imp 22476 434
spec 206 17 2989
spec 23047 5 23048
mp 23034 23049 2989
mp 446 23046 23050
* 112 6
= 1 23052
refl 220
law 23054
subst 23053 220 221 2989 23055
mp 23035 23051 23056
subst 3921 5 17 23057 4005
mp 37 2989 23058
intro 23059
= 23036 220
imp 23061 4827
imp 132 23062
* 127 193
= 23064 221
= 127 5
imp 23065 23066
imp 4188 23067
all 23068
spec 226 17 2989
spec 23069 5 23070
spec 23063 1 23071
mp 117 23072 2989
mp 222 23073 2989
mp 37 2989 23074
intro 23075
mp 23034 23060 23076
intro 23077
dne 23078
intro 23079
gen 23080
gen 23081
gen 23082
mp 230 23033 23083
intro 23084
= 21777 0
= 127 128
= 1 7665
refl 7608
law 23089
subst 23088 7608 112 19023 23090
subst 23087 0 1 5666 23091
subst 4828 113 17 2989 23092
intro 23093
= 22347 0
= 11687 0
imp 23096 191
spec 218 64 2989
spec 23097 1 23098
+ 7979 5
= 23100 1
= 1 22485
mulS 1 5
law 23103
refl 21777
law 23105
subst 23102 21777 22347 23104 23106
subst 23101 21777 0 2989 23107
mp 23095 23099 23108
mp 191 23094 23109
intro 23110
+ 23052 21777
+ 23052 0
= 23112 23113
+ 1 22485
= 23115 4754
= 22485 0
imp 23116 23117
+ 1 22490
= 23119 13
= 22490 5
imp 23120 23121
all 23122
spec 46 21777 2989
spec 23123 0 23124
spec 23118 23052 23125
* 127 168
+ 23127 22485
= 23128 1
* 113 6
* 10423 168
= 23131 1
* 17 6
* 112 168
= 23134 1
+ 23127 0
= 1 23136
add0 23052
law 23138
refl 23113
law 23140
subst 23137 23113 23052 23139 23141
= 1 23127
refl 23052
law 23144
subst 23143 23052 23133 2989 23145
subst 23135 23052 23113 23142 23146
* 1 168
= 23131 23148
refl 23130
law 23150
subst 23149 113 17 2989 23151
subst 23132 23133 23113 23147 23152
+ 10922 112
+ 64 23154
+ 1 23155
= 1 23131
* 4558 4481
+ 5 127
* 23159 2995
= 23160 1
+ 1 64
+ 23162 23154
+ 20811 1
+ 5 11687
= 23164 23165
spec 22 64 18048
spec 23166 23154 23167
* 1 4481
* 112 4481
+ 23169 23170
* 5 2995
* 127 2995
+ 23172 23173
= 23174 1
+ 23162 23170
+ 20811 23173
= 23177 23164
= 23173 1
+ 112 10922
spec 18474 10922 18475
+ 18872 148
* 127 51
+ 23183 146
= 23184 1
+ 112 148
+ 127 146
= 23187 128
refl 23186
law 23189
subst 23188 148 10922 19393 23190
= 23184 21121
spec 53 112 2989
refl 23182
law 23194
subst 23192 18872 112 23193 23195
subst 23185 23186 23180 23191 23196
* 127 302
+ 23183 4007
= 23198 23199
spec 20889 51 20890
spec 23200 5 23201
subst 23179 23182 23180 23197 23202
subst 23179 23180 23154 23181 23203
refl 23176
law 23205
subst 23178 23170 23154 23204 23206
+ 1 23173
= 23174 23208
= 23172 1
+ 52 64
+ 7838 7979
+ 1 7979
= 23212 23213
refl 23211
law 23215
subst 23214 52 1 7841 23216
spec 18161 5 18162
subst 23210 23211 23162 23217 23218
refl 23171
law 23220
subst 23209 23169 23162 23219 23221
subst 23175 23176 23163 23207 23222
* 23159 1
+ 59 4007
= 23224 23225
spec 79 112 18172
spec 23226 4481 23227
subst 23161 23171 23163 23223 23228
subst 23161 23163 23156 23168 23229
* 4558 6
* 23159 168
= 23232 23224
refl 23231
law 23234
subst 23233 6 4481 20572 23235
spec 18474 1 18475
subst 23149 113 4558 23237 23151
subst 23132 23231 23158 23236 23238
subst 23132 23158 23156 23230 23239
subst 23157 23130 23156 23240 23151
+ 23154 23162
+ 10968 127
+ 23243 20811
= 23244 1
+ 64 112
+ 1 23246
+ 10922 23247
+ 7979 127
+ 5 23249
+ 10968 23250
= 23251 1
+ 10922 23246
+ 1 23253
+ 10968 23249
+ 5 23255
= 23256 8
+ 10968 11687
+ 7979 19999
= 23258 23259
spec 21013 64 21014
spec 23260 112 23261
refl 23254
law 23263
subst 23257 23253 23155 23262 23264
spec 21013 1 21014
spec 20001 23246 23266
subst 23252 23254 23156 23265 23267
+ 112 23162
+ 10922 23269
+ 127 20811
+ 10968 23271
= 23272 19999
= 23271 1
+ 112 64
+ 1 23275
+ 127 7979
+ 5 23277
= 23278 8
spec 18474 64 18475
refl 23276
law 23281
subst 23279 23275 23246 23280 23282
spec 18495 64 18496
subst 23274 23276 23247 23283 23284
refl 23270
law 23286
subst 23273 23269 23247 23285 23287
+ 23243 1
+ 10968 128
= 23289 23290
+ 10924 5
+ 23292 1
= 23293 21009
all 23294
spec 23 10922 2989
spec 23295 112 23296
spec 23291 23162 23297
subst 23245 23270 23248 23288 23298
subst 23245 23248 23156 23268 23299
+ 23154 21777
+ 23243 22485
= 23302 23289
= 22485 1
= 22485 59
subst 23305 6 4481 20572 23106
subst 23304 23169 23162 23219 23306
refl 23301
law 23308
subst 23303 21777 23162 23307 23309
= 23128 23115
= 23127 1
= 23127 4007
subst 23313 6 4481 20572 23145
subst 23312 23170 23154 23204 23314
refl 23112
law 23316
subst 23311 23052 23154 23315 23317
subst 23129 23301 23242 23310 23318
subst 23129 23242 23156 23300 23319
subst 23129 23156 23130 23241 23320
subst 23129 23130 23113 23153 23321
mp 23114 23126 23322
mp 23086 23111 23323
mp 4827 2989 23324
intro 23325
gen 23326
mp 116 2989 23327
intro 23328
dne 23329
intro 23330
intro 23331
gen 23332
gen 23333
gen 23334
mp 227 23085 23335
intro 23336
+ 5 193
= 23338 0
= 193 0
imp 23339 23340
imp 217 23341
all 23342
= 4754 0
imp 23344 890
ind 217
mp 23345 23346 4775
= 9 0
nz 8
law 23349
s 18
= 23351 1
+ 17 6
= 1 23353
addS 5 1
law 23355
refl 23338
law 23357
subst 23354 23338 9 23356 23358
subst 23352 23338 0 2989 23359
mp 23348 23350 23360
intro 23361
dne 23362
intro 23363
intro 23364
gen 23365
mp 23343 23347 23366
gen 23367
mp 219 23337 23368
intro 23369
spec 15088 1 15089
mp 108 23371 2989
mp 187 23372 2989
mp 186 14468 23373
mp 204 23374 2989
mp 7566 14464 23375
intro 23376
dne 23377
intro 23378
intro 23379
gen 23380
gen 23381
mp 215 23370 23382
intro 23383
spec 1763 1 2989
= 6685 1
= 1 133
refl 135
law 23388
subst 23387 135 17 2989 23389
subst 4829 17 135 23390 5217
= 6685 128
+ 51 4558
+ 112 193
+ 127 6
= 1 23395
= 23395 1
+ 112 302
+ 127 4481
= 23399 1
+ 51 113
+ 51 10423
= 23402 302
refl 23401
law 23404
subst 23403 113 4558 23237 23405
+ 127 302
+ 51 128
= 23407 23408
spec 18486 51 18487
spec 23409 1 23410
subst 23400 23401 23393 23406 23411
= 23395 128
refl 23394
law 23414
subst 23413 193 302 20599 23415
subst 23397 23398 23393 23412 23416
subst 23396 23394 23393 23417 23415
+ 18827 1
+ 18234 5
= 23420 1
+ 18234 1
= 23422 23408
spec 9990 112 9991
spec 23423 1 23424
subst 23421 23401 23393 23406 23425
= 6685 13
refl 736
law 23428
subst 23427 369 18827 19033 23429
subst 23386 23419 23393 23426 23430
subst 23386 23393 23394 23418 23431
subst 23392 193 5 21331 23432
subst 23386 135 17 23391 23433
mp 1728 23385 23434
intro 23435
mp 1765 2989 23436
intro 23437
gen 23438
mp 196 5679 23439
intro 23440
dne 23441
mp 1731 2989 23442
intro 23443
= 112 113
= 1 7608
refl 7600
law 23447
subst 23446 7600 17 20959 23448
subst 23445 0 1 5666 23449
subst 4236 25 5 2989 23450
mp 37 2989 23451
intro 23452
dne 23453
mp 1731 2989 23454
intro 23455
mp 192 23444 23456
intro 23457
dne 23458
mp 1731 2989 23459
intro 23460
gen 23461
mp 107 2989 23462
intro 23463
dne 23464
intro 23465
intro 23466
gen 23467
gen 23468
mp 211 23384 23469
intro 23470
imp 1314 6482
all 23472
imp 206 23473
all 23474
imp 97 89
imp 23476 5599
all 23477
ind 206
mp 97 2989 5632
intro 23480
dne 23481
intro 23482
gen 23483
mp 23478 23479 23484
spec 175 1 2989
spec 174 17 23486
spec 23047 1 2989
= 633 6
imp 23489 89
all 23490
imp 23491 89
imp 706 23492
spec 175 17 2989
spec 23493 1 23494
mp 121 23495 2989
subst 6594 193 5 21331 23496
mp 1731 2989 23497
intro 23498
mp 358 23488 23499
mp 350 23487 23500
subst 22472 193 5 21331 23501
mp 5487 2989 23502
intro 23503
gen 23504
mp 196 5679 23505
intro 23506
dne 23507
mp 6482 2989 23508
intro 23509
spec 97 6 2989
subst 6548 0 1 5666 23511
mp 6482 2989 23512
intro 23513
mp 192 23510 23514
intro 23515
dne 23516
intro 23517
gen 23518
intro 23519
gen 23520
mp 23475 23485 23521
mp 207 23471 23522
intro 23523
imp 23340 89
= 6 193
imp 23526 89
all 23527
imp 23528 89
imp 23525 23529
imp 198 23530
all 23531
imp 890 89
= 0 193
imp 23534 89
all 23535
imp 23536 89
imp 23533 23537
ind 198
mp 890 2989 4774
intro 23540
dne 23541
intro 23542
mp 23538 23539 23543
= 193 193
spec 23527 1 2989
refl 193
law 23547
mp 23545 23546 23548
intro 23549
intro 23550
intro 23551
gen 23552
mp 23532 23544 23553
mp 199 23524 23554
intro 23555
spec 110 1 2989
spec 109 5 23557
subst 3921 5 1 2989 4005
mp 4009 23558 23559
mp 204 14469 23560
mp 7566 14464 23561
intro 23562
intro 23563
gen 23564
gen 23565
mp 190 23556 23566
intro 23567
nz 1
law 23569
= 23338 4762
+ 1 6
= 23572 4754
= 6 0
imp 23573 23574
+ 1 168
= 23576 13
= 168 5
imp 23577 23578
all 23579
spec 46 193 2989
spec 23580 0 23581
spec 23575 5 23582
= 23353 1
= 1 7600
refl 4762
law 23586
subst 23585 4762 5 7833 23587
subst 20539 5 4762 23588 2989
+ 17 4481
= 23590 1
+ 17 302
= 23592 20548
spec 18329 51 18330
spec 23593 1 23594
subst 23591 9988 20536 20546 23595
= 23353 25
subst 23597 193 302 20599 23358
subst 23584 19487 20536 23596 23598
subst 23584 20536 7 20577 23599
subst 23584 7 4762 23589 23600
mp 23571 23583 23601
mp 23340 23570 23602
mp 89 2989 23603
intro 23604
gen 23605
mp 179 2989 23606
intro 23607
dne 23608
intro 23609
gen 23610
mp 182 23568 23611
intro 23612
spec 22750 1 2989
+ 369 5
= 23615 193
subst 4567 25 5 2989 4585
subst 3921 5 25 23617 4005
= 23615 1
+ 51 42
s 25
s 135
= 1 23622
= 23622 1
+ 42 51
+ 5 112
+ 23626 51
= 23627 1
+ 1 2995
spec 19488 17 19490
+ 1 20557
+ 5 19016
= 23632 8
refl 23631
law 23634
subst 23633 20557 2995 20954 23635
+ 23626 1
= 23637 18327
spec 22 17 18048
spec 23638 51 23639
subst 23628 23631 23629 23636 23640
subst 23628 23629 23620 23630 23641
s 42
= 1 23627
+ 42 0
s 23645
+ 23626 0
s 23647
= 23648 193
add0 42
law 23650
refl 23646
law 23652
subst 23649 23645 42 23651 23653
addS 42 0
law 23655
subst 23628 23646 23643 23654 23656
refl 23625
law 23658
subst 23644 23625 23643 23657 23659
= 23622 193
spec 15919 1 15920
refl 23621
law 23663
subst 23661 25 42 23662 23664
subst 23624 23643 23625 23660 23665
subst 23624 23625 23620 23642 23666
subst 23623 23621 23620 23667 23664
+ 18827 5
= 23669 1
+ 51 135
= 23671 302
refl 20548
law 23673
subst 23672 25 42 23662 23674
= 23419 23401
spec 9990 17 9991
spec 23676 1 23677
subst 23670 20548 23620 23675 23678
= 23615 13
refl 169
law 23681
subst 23680 168 2995 20969 23682
subst 23619 20547 23620 23679 23683
subst 23619 23620 23621 23668 23684
subst 23616 25 5 23618 23685
mp 170 23614 23686
intro 23687
mp 22752 2989 23688
intro 23689
gen 23690
mp 107 2989 23691
intro 23692
dne 23693
intro 23694
gen 23695
gen 23696
mp 176 23613 23697
intro 23698
spec 130 1 2989
+ 113 5
= 23701 18
= 10424 113
= 10423 112
imp 23703 23704
= 15627 8
= 15626 5
imp 23706 23707
all 23708
spec 40 113 2989
spec 23709 17 23710
spec 23705 5 23711
+ 10423 17
= 23713 1
+ 1 23626
+ 133 5
= 1 23716
= 23716 1
+ 17 127
+ 23719 5
= 23720 1
+ 5 4558
spec 32 112 18345
+ 17 10423
= 23724 25
refl 18327
law 23726
subst 23725 113 4558 23237 23727
+ 23719 1
+ 17 128
= 23729 23730
spec 18007 112 18008
spec 23731 1 23732
subst 23721 18327 23722 23728 23733
subst 23721 23722 23715 23723 23734
= 23716 13
spec 18474 5 18475
refl 159
law 23738
subst 23736 135 23626 23737 23739
subst 23718 23637 23715 23735 23740
subst 23717 159 23715 23741 23739
+ 4558 5
+ 23159 17
= 23744 1
+ 1 135
+ 5 133
= 23747 8
refl 23746
law 23749
subst 23748 135 23626 23737 23750
+ 23159 1
= 23752 18494
spec 22 112 18048
spec 23753 5 23754
subst 23745 23746 23715 23751 23755
= 23713 42
refl 23701
law 23758
subst 23757 113 4558 23237 23759
subst 23714 23743 23715 23756 23760
subst 23714 23715 159 23742 23761
subst 23714 159 18 2989 23762
mp 23702 23712 23763
mp 114 23700 23764
intro 23765
mp 132 2989 23766
intro 23767
gen 23768
mp 162 2989 23769
intro 23770
dne 23771
intro 23772
gen 23773
gen 23774
gen 23775
mp 167 23699 23776
intro 23777
+ 11424 1
= 23779 146
imp 23780 89
all 23781
imp 23782 89
+ 11426 1
= 23784 11424
imp 23785 89
all 23786
imp 23787 89
+ 10922 4007
+ 11424 23789
= 23790 146
spec 23786 23789 2989
+ 10968 64
+ 11426 23793
= 23794 8013
= 1 17905
refl 546
law 23797
subst 23796 546 127 2989 23798
subst 12958 127 546 23799 13095
* 17905 5
+ 10968 23801
+ 11426 23802
* 17905 1
= 23803 23804
= 1 10423
refl 113
law 23807
subst 23806 113 17 2989 23808
subst 4829 17 113 23809 5217
= 23803 1
+ 10922 10924
+ 11463 23812
+ 64 23813
* 546 113
* 17905 10423
= 1 23816
= 23816 1
+ 5 435
* 23819 4558
+ 17 583
* 23821 23159
= 23822 1
+ 64 10922
+ 11463 10924
+ 23824 23825
+ 7979 10968
+ 8798 10941
+ 23827 23828
= 23829 1
+ 10922 23825
+ 64 23831
+ 10968 23828
+ 7979 23833
= 23834 11687
+ 10968 17979
+ 8798 19999
= 23836 23837
spec 21013 11463 21014
spec 23838 10924 23839
refl 23832
law 23841
subst 23835 23831 23813 23840 23842
+ 23827 1
= 23844 23259
spec 12600 10922 12601
spec 23845 23825 23846
subst 23830 23832 23814 23843 23847
* 5 4558
* 435 4558
+ 23849 23850
* 17 23159
* 583 23159
+ 23852 23853
= 23854 1
+ 23824 23850
+ 23827 23853
= 23857 23844
= 23853 1
+ 11471 11424
+ 8806 11426
= 23861 1
+ 11463 11424
+ 8798 11426
= 23864 17979
refl 23863
law 23866
subst 23865 11424 10924 11429 23867
+ 1 11426
= 23861 23869
refl 23860
law 23871
subst 23870 11471 11463 11476 23872
subst 23862 23863 23825 23868 23873
* 583 8
+ 8806 7963
= 23875 23876
spec 11551 1 11552
spec 23877 112 23878
subst 23859 23860 23825 23874 23879
refl 23856
law 23881
subst 23858 23850 23825 23880 23882
+ 1 23853
= 23854 23884
= 23852 1
+ 59 10922
+ 69 10968
= 23888 20833
refl 23887
law 23890
subst 23889 59 64 11701 23891
spec 72 112 12121
subst 23886 23887 23824 23892 23893
refl 23851
law 23895
subst 23885 23849 23824 23894 23896
subst 23855 23856 23826 23883 23897
* 23821 1
+ 70 7963
= 23899 23900
spec 11735 435 11736
spec 23901 4558 23902
subst 23823 23851 23826 23898 23903
subst 23823 23826 23814 23848 23904
* 23819 113
* 23821 10423
= 23907 23899
refl 23906
law 23909
subst 23908 113 4558 23237 23910
* 1 10423
= 23816 23912
spec 10091 5 10092
refl 23815
law 23915
subst 23913 546 23819 23914 23916
subst 23818 23906 23820 23911 23917
subst 23818 23820 23814 23905 23918
subst 23817 23815 23814 23919 23916
+ 11463 10922
+ 64 23921
+ 10924 23922
+ 8798 10968
+ 7979 23924
+ 10941 23925
= 23926 1
+ 10924 23921
+ 64 23928
+ 10941 23924
+ 7979 23930
= 23931 11687
= 23930 1
+ 10924 10922
+ 11463 23934
+ 10941 10968
+ 8798 23936
= 23937 17979
+ 10941 1
+ 1 10941
= 23939 23940
spec 15 10924 2989
spec 23941 10922 23942
refl 23935
law 23944
subst 23938 23934 23812 23943 23945
+ 10941 17979
+ 8798 23939
= 23947 23948
+ 10962 8
+ 10962 1
+ 5 23951
= 23950 23952
all 23953
spec 34 10924 2989
spec 23954 11463 23955
spec 23949 10922 23956
subst 23933 23935 23813 23946 23957
refl 23929
law 23959
subst 23932 23928 23813 23958 23960
+ 10941 11687
+ 7979 23939
= 23962 23963
spec 23954 64 23955
spec 23964 23921 23965
subst 23927 23929 23814 23961 23966
* 546 1
+ 10922 23968
+ 10924 23969
+ 10941 23802
= 23971 23939
= 23802 1
+ 64 11463
+ 10922 23974
+ 7979 8798
+ 10968 23976
= 23977 1
+ 10922 11463
+ 64 23979
+ 10968 8798
+ 7979 23981
= 23982 11687
spec 20834 11463 20835
refl 23980
law 23985
subst 23983 23979 23921 23984 23986
spec 23260 11463 23261
subst 23978 23980 23922 23987 23988
= 23802 19999
= 23801 1
* 23819 1
* 23821 5
= 23993 1
+ 59 11471
+ 69 8806
= 23996 1
+ 64 11471
+ 7979 8806
= 23999 11687
refl 23998
law 24001
subst 24000 11471 11463 11476 24002
= 23996 12135
refl 23995
law 24005
subst 24004 59 64 11701 24006
subst 23997 23998 23974 24003 24007
spec 23901 1 23902
subst 23994 23995 23974 24008 24009
= 23801 64
refl 23968
law 24012
subst 24011 546 23819 23914 24013
subst 23991 23992 23974 24010 24014
refl 23969
law 24016
subst 23990 23968 23974 24015 24017
subst 23973 23975 23922 23989 24018
refl 23970
law 24020
subst 23972 23969 23922 24019 24021
+ 1 23802
= 23803 24023
+ 11424 23969
refl 24025
law 24026
subst 24024 11424 10924 11429 24027
subst 23811 23970 23923 24022 24028
subst 23811 23923 23814 23967 24029
subst 23811 23814 23815 23920 24030
subst 23805 113 17 23810 24031
subst 23795 546 127 23800 24032
mp 23791 23792 24033
intro 24034
mp 23788 2989 24035
intro 24036
gen 24037
mp 116 2989 24038
intro 24039
dne 24040
mp 23783 2989 24041
intro 24042
gen 24043
mp 131 2989 24044
intro 24045
dne 24046
intro 24047
intro 24048
gen 24049
gen 24050
gen 24051
gen 24052
mp 158 23778 24053
intro 24054
+ 1033 1
= 24056 133
imp 24057 89
all 24058
imp 24059 89
+ 6121 1
= 24061 1033
imp 24062 89
all 24063
imp 24064 89
+ 1033 8
= 24066 133
spec 24063 8 2989
+ 6121 18
= 24069 4558
+ 17905 1
= 24069 24071
= 24069 1
+ 112 435
+ 5 24074
+ 1 24075
+ 546 113
+ 17905 10423
= 1 24078
= 24078 1
+ 23819 4558
+ 23821 23159
= 24082 1
+ 1 24074
+ 5 24084
spec 32 24074 18345
+ 435 4558
+ 5 24087
+ 583 23159
+ 17 24089
= 24090 25
= 24089 1
+ 1 1033
+ 5 6121
= 24094 8
spec 10091 112 10092
refl 24093
law 24097
subst 24095 1033 24074 24096 24098
+ 583 8
+ 5 1104
= 24100 24101
spec 9953 1 9954
spec 24102 112 24103
subst 24092 24093 24084 24099 24104
refl 24088
law 24106
subst 24091 24087 24084 24105 24107
+ 23821 1
+ 17 1104
= 24109 24110
spec 18007 435 18008
spec 24111 4558 24112
subst 24083 24088 24085 24108 24113
subst 24083 24085 24076 24086 24114
+ 23819 113
+ 23821 10423
= 24117 24109
refl 24116
law 24119
subst 24118 113 4558 23237 24120
+ 1 10423
= 24078 24122
refl 24077
law 24124
subst 24123 546 23819 23914 24125
subst 24080 24116 24081 24121 24126
subst 24080 24081 24076 24115 24127
subst 24079 24077 24076 24128 24125
+ 24074 13
+ 127 583
+ 24131 18057
= 24132 1
+ 1 23819
+ 112 24134
+ 5 23821
+ 127 24136
= 24137 1
+ 112 23819
+ 1 24139
+ 127 23821
+ 5 24141
= 24142 8
+ 127 25
= 24144 23730
spec 18486 5 18487
spec 24145 435 24146
refl 24140
law 24148
subst 24143 24139 24075 24147 24149
spec 18495 23819 18496
subst 24138 24140 24076 24150 24151
+ 435 13
+ 112 24153
+ 583 18057
+ 127 24155
= 24156 128
= 24155 1
+ 1 546
+ 5 17905
= 24160 8
refl 24159
law 24162
subst 24161 546 23819 23914 24163
spec 24102 5 24103
subst 24158 24159 24134 24164 24165
refl 24154
law 24167
subst 24157 24153 24134 24166 24168
+ 24131 1
+ 127 1104
= 24170 24171
+ 546 1
= 24173 18483
all 24174
spec 23 112 2989
spec 24175 435 24176
spec 24172 13 24177
subst 24133 24154 24135 24169 24178
subst 24133 24135 24076 24152 24179
+ 24074 8
+ 24131 18
= 24182 24170
refl 24181
law 24184
subst 24183 8 13 18287 24185
+ 1 18
= 24069 24187
refl 24066
law 24189
subst 24188 1033 24074 24096 24190
subst 24073 24181 24130 24186 24191
subst 24073 24130 24076 24180 24192
subst 24073 24076 24077 24129 24193
subst 24072 113 17 23810 24194
subst 24070 546 127 23800 24195
mp 24067 24068 24196
intro 24197
mp 24065 2989 24198
intro 24199
gen 24200
mp 116 2989 24201
intro 24202
dne 24203
mp 24060 2989 24204
intro 24205
gen 24206
mp 131 2989 24207
intro 24208
dne 24209
intro 24210
intro 24211
gen 24212
gen 24213
gen 24214
gen 24215
mp 145 24055 24216
intro 24217
= 10425 17
spec 2656 8 2989
+ 435 18
= 24221 1
= 24221 13
= 1 15626
subst 24224 10423 112 2989 15747
subst 6018 112 10423 24225 6020
+ 1 23159
+ 15626 5
= 1 24228
= 24228 1
+ 15916 5
= 24231 1
+ 5 13072
spec 32 127 18345
+ 17 546
= 24235 25
spec 12580 1 12581
refl 18494
law 24238
subst 24236 128 13072 24237 24239
+ 15916 1
+ 17 2145
= 24241 24242
spec 18007 127 18008
spec 24243 1 24244
subst 24232 18494 24233 24240 24245
subst 24232 24233 24227 24234 24246
= 24228 13
spec 12580 5 12581
refl 10424
law 24250
subst 24248 10423 23159 24249 24251
subst 24230 23752 24227 24247 24252
subst 24229 10424 24227 24253 24251
+ 127 13
+ 435 18057
= 24256 1
+ 5 15626
= 24258 8
refl 24122
law 24260
subst 24259 10423 23159 24249 24261
all 24102
spec 34 127 2989
spec 24263 1 24264
spec 18485 5 24265
subst 24257 24122 24227 24262 24266
= 24221 2145
refl 10425
law 24269
subst 24268 8 13 18287 24270
subst 24222 24255 24227 24267 24271
subst 24222 24227 10424 24254 24272
subst 24223 10423 112 24226 24273
subst 24222 113 17 23810 24274
mp 24219 24220 24275
intro 24276
mp 2658 2989 24277
intro 24278
gen 24279
mp 116 2989 24280
intro 24281
dne 24282
mp 4436 2989 24283
intro 24284
gen 24285
mp 116 2989 24286
intro 24287
dne 24288
intro 24289
intro 24290
gen 24291
gen 24292
gen 24293
mp 126 24218 24294
intro 24295
spec 106 0 2989
= 7600 1
subst 24298 5 1 2989 7833
mp 4763 24297 24299
intro 24300
intro 24301
gen 24302
gen 24303
mp 111 24296 24304
intro 24305
= 20583 193
spec 100 51 2989
= 1 6
subst 24309 193 302 20599 23548
subst 20587 302 193 24310 20585
mp 24307 24308 24311
intro 24312
gen 24313
mp 103 24306 24314
intro 24315
spec 95 1 2989
spec 3 1 2989
mp 3 24317 24318
intro 24319
gen 24320
mp 98 24316 24321
intro 24322
= 4754 1
spec 90 0 2989
mp 24324 24325 4769
intro 24326
gen 24327
mp 93 24323 24328
intro 24329
* 69 193
* 17 221
= 24331 24332
imp 84 24333
all 24334
* 1 0
* 5 24336
= 1000 24337
ind 84
* 69 0
= 24340 1
* 5 0
* 17 0
= 24343 70
= 1 24342
mul0 1
law 24346
refl 24336
law 24348
subst 24345 24336 0 24347 24349
refl 24342
law 24351
subst 24344 0 24336 24350 24352
= 1 24343
mul0 5
law 24355
subst 24354 24342 0 24356 24352
subst 5626 24342 24337 24353 24357
mul0 59
law 24359
subst 24341 0 24337 24358 24360
mp 24338 24339 24361
* 419 6
= 24363 1
+ 82 69
* 419 5
+ 24366 419
= 24367 1
+ 83 69
+ 21254 419
= 24370 1
+ 59 5
* 17 24372
+ 69 17
* 112 24374
= 24375 324
= 1 23133
mulS 5 1
law 24378
refl 221
law 24380
subst 24377 221 24372 24379 24381
refl 24373
law 24383
subst 24376 24372 221 24382 24384
= 1 24375
+ 69 1
* 112 24387
+ 21254 324
= 24388 24389
spec 18886 59 18887
spec 24390 5 24391
subst 24386 24373 24369 24392 24384
subst 24371 24373 24332 24385 24393
= 24367 20345
refl 24365
law 24396
subst 24395 82 83 2989 24397
subst 24368 24369 24332 24394 24398
mulS 69 1
law 24400
subst 24364 24365 24332 24399 24401
intro 24402
gen 24403
mp 24335 24362 24404
gen 24405
gen 24406
mp 87 24330 24407
intro 24408
* 2269 5
= 24410 1
* 1 18
* 5 2269
= 24413 1
+ 11698 64
+ 10922 7979
= 24416 1
+ 70 64
+ 148 7979
+ 148 1
= 24419 24420
spec 66 1 2989
spec 65 5 24422
refl 24418
law 24424
subst 24421 64 59 24423 24425
= 24416 23213
spec 65 17 24422
refl 24415
law 24429
subst 24427 11698 70 24428 24430
subst 24417 24418 77 24426 24431
* 5 113
+ 10922 59
= 24433 24434
spec 73 17 18147
spec 24435 5 24436
subst 24414 24415 77 24432 24437
* 2269 1
* 1 2269
= 24439 24440
spec 66 18 2989
spec 24441 1 24442
subst 24411 24412 77 24438 24443
gen 24444
gen 24445
gen 24446
mp 81 24409 24447
intro 24448
* 17 23338
+ 69 220
= 24450 24451
imp 72 24452
all 24453
* 5 4754
+ 59 24342
= 24455 24456
ind 72
* 17 4762
= 24459 1
= 69 1
+ 59 0
+ 69 0
= 24463 24387
refl 24462
law 24465
subst 24464 0 24342 24357 24466
= 1 24463
add0 59
law 24469
subst 24468 24462 59 24470 24466
subst 24461 24462 24456 24467 24471
= 24459 70
refl 24455
law 24474
subst 24473 4754 1 4769 24475
subst 24460 59 24456 24472 24476
mp 24457 24458 24477
* 112 23353
= 24479 1
* 17 9
* 112 23351
= 24482 1
+ 68 17
* 112 18
+ 24485 112
= 24486 1
+ 71 17
+ 419 148
+ 24489 112
= 24490 1
+ 70 17
+ 69 24492
+ 148 112
+ 419 24494
+ 419 1
= 24495 24496
mulS 17 1
law 24498
subst 23053 220 24492 24499 23055
refl 24493
law 24501
subst 24497 24492 220 24500 24502
+ 24489 1
+ 419 24420
= 24504 24505
+ 3919 5
+ 24507 1
+ 3919 8
= 24508 24509
all 24510
spec 23 69 2989
spec 24511 70 24512
spec 24506 17 24513
subst 24491 24493 24451 24503 24514
= 24486 4558
refl 24484
law 24517
subst 24516 68 71 2989 24518
subst 24487 24488 24451 24515 24519
mulS 17 8
law 24521
subst 24483 24484 24451 24520 24522
= 24479 324
refl 24450
law 24525
subst 24524 23338 9 23356 24526
subst 24480 24481 24451 24523 24527
intro 24528
gen 24529
mp 24454 24478 24530
gen 24531
gen 24532
mp 75 24449 24533
intro 24534
= 221 22113
imp 65 24536
all 24537
= 24336 48
ind 65
= 24342 1
* 0 5
= 1 24542
spec 49 1 2989
refl 48
law 24545
subst 24543 48 0 24544 24546
subst 24541 0 48 24547 24347
mp 24539 24540 24548
= 23133 1
= 24374 1
+ 64 5
= 1 15104
spec 62 1 2989
spec 61 5 24554
refl 22113
law 24556
subst 24553 22113 24552 24555 24557
= 24374 42
refl 24372
law 24560
subst 24559 59 64 2989 24561
subst 24551 24552 22113 24558 24562
subst 24550 24372 22113 24563 24379
intro 24564
gen 24565
mp 24538 24549 24566
gen 24567
mp 67 24535 24568
intro 24569
* 6 193
+ 221 193
= 24571 24572
imp 61 24573
all 24574
+ 24336 0
= 22236 24576
ind 61
= 22240 1
+ 24342 0
= 1 24580
add0 24336
law 24582
refl 24576
law 24584
subst 24581 24576 24336 24583 24585
subst 5626 24336 24576 24586 24350
subst 24579 0 24576 24587 22244
mp 24577 24578 24588
* 168 6
= 24590 1
+ 267 168
= 24592 1
+ 60 6
+ 69 5
+ 24595 168
= 24596 1
+ 60 5
s 24598
+ 24595 17
s 24600
= 24601 1
+ 24372 1
s 24603
+ 24374 5
s 24605
= 24606 1
+ 24372 193
+ 24374 6
= 24609 23572
refl 24608
law 24611
subst 24610 24372 221 24382 24612
= 1 24609
addS 24372 1
law 24615
subst 24614 24608 24604 24616 24612
subst 24607 24608 24572 24613 24617
= 24601 193
+ 24595 1
+ 24387 5
= 24620 24621
+ 516 1
+ 24496 5
= 24623 24624
all 24625
spec 29 59 2989
spec 24626 1 24627
spec 24622 5 24628
refl 24599
law 24630
subst 24619 24598 24603 24629 24631
subst 24602 24604 24572 24618 24632
addS 60 5
law 24634
subst 24597 24599 24572 24633 24635
= 24592 23576
subst 24637 58 60 2989 22360
subst 24593 24594 24572 24636 24638
mulS 6 1
law 24640
subst 24591 22358 24572 24639 24641
intro 24642
gen 24643
mp 24575 24589 24644
gen 24645
mp 63 24570 24646
intro 24647
* 51 193
= 24649 193
imp 56 24650
all 24651
* 51 0
= 24653 0
ind 56
mul0 51
law 24656
mp 24654 24655 24657
* 51 6
= 24659 1
+ 55 51
+ 233 51
= 24662 1
+ 55 0
s 24664
+ 233 0
s 24666
= 24667 1
s 55
= 234 193
refl 24669
law 24671
subst 24670 55 1 2989 24672
= 24667 193
add0 55
law 24675
refl 24665
law 24677
subst 24674 24664 55 24676 24678
subst 24668 24669 193 24673 24679
addS 55 0
law 24681
subst 24663 24665 193 24680 24682
mulS 51 1
law 24684
subst 24660 24661 193 24683 24685
intro 24686
gen 24687
mp 24652 24658 24688
mp 57 24648 24689
intro 24690
= 7838 1
+ 24336 1
+ 24342 5
= 24694 1
= 24694 13
refl 24693
law 24697
subst 24696 24336 0 24347 24698
subst 24695 2 1 24318 24699
mulS 1 0
law 24701
subst 24692 24693 1 24700 24702
gen 24703
mp 54 24691 24704
intro 24705
* 0 193
= 24707 0
imp 49 24708
all 24709
* 0 0
= 24711 0
ind 49
mul0 0
law 24714
mp 24712 24713 24715
* 0 6
= 24717 1
+ 48 0
+ 24542 0
= 24720 1
add0 48
law 24722
subst 24721 48 0 2989 24723
mulS 0 1
law 24725
subst 24718 24719 0 24724 24726
intro 24727
gen 24728
mp 24710 24716 24729
mp 50 24706 24730
intro 24731
= 113 25
imp 24733 4827
= 128 8
imp 24735 23066
all 24736
spec 40 17 2989
spec 24737 5 24738
spec 24734 1 24739
= 135 1
= 23626 1
spec 14 5 20584
subst 24742 13 8 24743 2989
subst 24741 42 8 24744 23662
mp 36 24740 24745
intro 24746
gen 24747
gen 24748
gen 24749
mp 47 24732 24750
intro 24751
+ 17 193
= 24753 23338
imp 24754 37
imp 38 24755
all 24756
= 4762 4754
imp 24758 104
ind 38
subst 24298 4754 1 4769 2989
subst 2807 4762 1 24761 23588
intro 24762
mp 24759 24760 24763
= 23621 9
inj 25 8
law 24766
+ 112 6
= 24768 1
subst 24769 23338 9 23356 2989
= 1 24768
addS 17 1
law 24772
refl 24753
law 24774
subst 24771 24753 23621 24773 24775
subst 23624 24753 9 24770 24776
mp 24765 24767 24777
mp 36 2989 24778
intro 24779
intro 24780
gen 24781
mp 24757 24764 24782
gen 24783
gen 24784
mp 41 24752 24785
intro 24786
+ 112 18
= 24788 1
+ 2269 5
= 24790 1
+ 18057 1
+ 17 112
+ 24793 1
= 24794 18746
spec 18007 17 18008
spec 24795 1 24796
= 24790 13
spec 15919 5 15920
refl 19
law 24800
subst 24798 18 18057 24799 24801
subst 24791 24792 31 24797 24802
= 1 24790
= 4632 18745
spec 10427 5 10428
spec 24805 1 24806
subst 24804 19 20 24807 24801
subst 24789 19 31 24803 24808
gen 24809
gen 24810
gen 24811
mp 35 24787 24812
intro 24813
+ 17 13
+ 135 17
= 1 24816
spec 10427 1 10428
spec 18006 5 24818
refl 26
law 24820
subst 24817 26 24815 24819 24821
= 24788 113
refl 20
law 24824
subst 24823 8 13 18287 24825
subst 24789 24815 26 24822 24826
subst 24791 20 26 24827 24807
gen 24828
gen 24829
gen 24830
mp 30 24814 24831
intro 24832
+ 18 193
+ 17 23338
= 24834 24835
imp 21 24836
all 24837
+ 8 0
+ 5 4754
= 24839 24840
ind 21
+ 18 0
= 24843 1
= 1 4762
refl 4754
law 24846
subst 24845 4754 1 4769 24847
subst 4557 1 4754 24848 7427
add0 8
law 24850
subst 24844 8 24840 24849 24851
mp 24841 24842 24852
+ 2269 6
= 24854 1
s 19
s 24790
= 24857 1
s 20
s 24788
= 24860 1
+ 17 9
+ 112 23351
= 24863 113
refl 24862
law 24865
subst 24864 9 23338 23359 24866
= 1 24863
addS 17 8
law 24869
subst 24868 24862 24859 24870 24866
subst 24861 24862 24835 24867 24871
= 24857 193
refl 24856
law 24874
subst 24873 19 20 2989 24875
subst 24858 24859 24835 24872 24876
addS 18 1
law 24878
subst 24855 24856 24835 24877 24879
intro 24880
gen 24881
mp 24838 24853 24882
gen 24883
gen 24884
mp 24 24833 24885
intro 24886
= 23338 20531
imp 14 24888
all 24889
= 4754 2
ind 14
= 1 14061
refl 2
law 24894
subst 24893 2 1 24318 24895
subst 4763 1 2 24896 4769
mp 24891 24892 24897
s 13
= 1 20534
spec 11 1 2989
spec 10 5 24901
subst 24900 20531 24899 24902 20601
= 23351 193
refl 9
law 24905
subst 24904 8 13 2989 24906
subst 23352 24899 20531 24903 24907
subst 23584 9 20531 24908 23356
intro 24909
gen 24910
mp 24890 24898 24911
gen 24912
mp 16 24887 24913
intro 24914
+ 6 193
s 23338
= 24916 24917
imp 10 24918
all 24919
+ 193 0
= 24921 20588
ind 10
+ 6 0
= 24924 1
subst 23526 1 4754 24848 23548
add0 193
law 24927
subst 24925 193 20588 24926 24928
mp 24922 24923 24929
+ 168 6
= 24931 1
s 7
s 20537
= 24934 1
s 9
s 23351
= 24937 193
refl 24936
law 24939
subst 24938 9 23338 23359 24940
= 24934 193
refl 24933
law 24943
subst 24942 7 9 2989 24944
subst 24935 24936 24917 24941 24945
addS 6 1
law 24947
subst 24932 24933 24917 24946 24948
intro 24949
gen 24950
mp 24920 24930 24951
gen 24952
mp 12 24915 24953
intro 24954
+ 0 193
= 24956 193
imp 3 24957
all 24958
+ 0 0
= 24960 0
ind 3
mp 24961 24962 7501
+ 0 6
= 24964 1
s 2
s 14061
= 24967 193
refl 24966
law 24969
subst 24968 2 1 2989 24970
addS 0 1
law 24972
subst 24965 24966 193 24971 24973
intro 24974
gen 24975
mp 24959 24963 24976
mp 4 24955 24977"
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
noncomputable def part12 := take Peanis.Theory.pa part11.rest 7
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
    (link Peanis.Theory.pa target part11.rest 7 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (n0 + n1)) → False)) → False) → (((Nat.succ 0) + n2) = (n0 + n1))) → ((((∀ n5 : Nat, ((((n0 + n1) + n5) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = n1) → False)) → False) → (n6 = 0)) → ((((∀ n7 : Nat, (((n1 + n7) = n2) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n1 + n7) = n2) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n2) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n2) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n6) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n3 = (n5 * n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (n0 + n1)) → False)) → False) → (((Nat.succ 0) + n7) = (n0 + n1))) → ((((∀ n8 : Nat, ((((n0 + n1) + n8) = (Nat.succ 0)) → False)) → False) → (n7 = 0)) → False)) → False) → ((((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n1) → False)) → False) → (n6 = 0)) → ((((∀ n8 : Nat, (((n1 + n8) = n7) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((n1 + n8) = n7) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n7) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n7) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n7) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n1) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n1) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n1) * n13))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n10 * n11) * n6) = n9) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((n4 = (n5 * n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = n4))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, (((Nat.succ 0) + n5) = (n0 + n1))) → (((Nat.succ 0) + n2) = (n0 + n1))) ∧ ((∃ n5 : Nat, (((n0 + n1) + n5) = (Nat.succ 0))) → (n2 = 0))) → ((∃ n5 : Nat, (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)))))))) ∧ ((((∃ n7 : Nat, (((Nat.succ n2) + n7) = n1)) → (n6 = 0)) ∧ ((∃ n7 : Nat, ((n1 + n7) = n2)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n1 + n7) = n2) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n2)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n2) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n6) = n8))))))))))) ∧ (n3 = (n5 * n6)))))) → ((∃ n5 : Nat, (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)))))))) ∧ ((∃ n7 : Nat, ((((∃ n8 : Nat, (((Nat.succ 0) + n8) = (n0 + n1))) → (((Nat.succ 0) + n7) = (n0 + n1))) ∧ ((∃ n8 : Nat, (((n0 + n1) + n8) = (Nat.succ 0))) → (n7 = 0))) ∧ (((∃ n8 : Nat, (((Nat.succ n7) + n8) = n1)) → (n6 = 0)) ∧ ((∃ n8 : Nat, ((n1 + n8) = n7)) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((n1 + n8) = n7) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n7)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n7) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n7) * n13))) + n9)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n1)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n1) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n1) * n13))) + n10)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ (((n10 * n11) * n6) = n9))))))))))))) ∧ (n4 = (n5 * n6)))))) → (n3 = n4))))))))) :=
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
