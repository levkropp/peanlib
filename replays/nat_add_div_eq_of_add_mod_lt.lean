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
  peanis_table% "v n2
z
= 0 1
v n1
v n4
= 3 4
imp 2 5
s 1
v n0
+ 7 8
v n3
= 9 10
bot
imp 11 12
all 13
imp 14 12
s 0
+ 16 8
= 17 10
imp 18 12
all 19
imp 20 12
* 10 8
+ 22 0
v n5
= 23 24
imp 25 12
all 26
imp 27 12
imp 28 12
imp 21 29
imp 30 12
imp 15 31
imp 32 12
imp 6 33
imp 34 12
= 8 10
imp 2 36
s 3
+ 38 8
= 39 10
imp 40 12
all 41
imp 42 12
+ 22 3
= 44 4
imp 45 12
all 46
imp 47 12
imp 48 12
imp 43 49
imp 50 12
imp 15 51
imp 52 12
imp 37 53
imp 54 12
+ 0 3
s 56
+ 57 8
= 58 10
imp 59 12
all 60
imp 61 12
imp 55 62
imp 35 63
all 64
all 65
= 10 1
imp 67 2
= 9 4
imp 69 12
all 70
imp 71 12
= 39 24
imp 73 12
all 74
imp 75 12
* 4 10
+ 77 8
v n6
+ 79 24
= 78 80
imp 81 12
imp 76 82
imp 83 12
imp 84 12
all 85
imp 86 12
imp 72 87
imp 88 12
imp 68 89
imp 90 12
= 3 1
imp 67 92
* 4 0
+ 94 8
= 95 79
imp 96 12
imp 76 97
imp 98 12
imp 99 12
all 100
imp 101 12
imp 72 102
imp 103 12
imp 93 104
imp 105 12
= 8 1
imp 67 107
* 4 3
+ 109 8
= 110 24
imp 111 12
imp 76 112
imp 113 12
imp 114 12
all 115
imp 116 12
imp 72 117
imp 118 12
imp 108 119
imp 120 12
+ 3 8
= 0 122
imp 121 123
imp 106 124
imp 91 125
all 126
all 127
all 128
imp 66 129
all 130
all 131
all 132"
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
= 190 6
imp 197 76
all 198
imp 199 76
all 200
s 94
= 7 202
imp 203 76
all 204
imp 205 76
* 202 1
+ 207 5
= 208 17
imp 209 76
all 210
imp 211 76
imp 212 76
imp 206 213
imp 214 76
imp 215 76
all 216
imp 217 76
all 218
all 219
= 7 94
imp 221 76
all 222
imp 223 76
+ 62 1
= 225 94
imp 226 76
imp 224 227
imp 228 76
imp 229 76
all 230
imp 231 76
imp 232 76
all 233
imp 234 76
imp 194 235
all 236
all 237
= 17 0
= 1 94
imp 239 240
= 190 94
imp 242 76
all 243
imp 244 76
* 94 1
+ 246 5
= 247 109
imp 248 76
all 249
imp 250 76
imp 251 76
imp 224 252
imp 253 76
imp 245 254
imp 255 76
imp 241 256
imp 257 76
imp 229 258
all 259
all 260
all 261
all 262
= 5 0
= 1 17
imp 264 265
= 190 17
imp 267 76
all 268
imp 269 76
= 7 17
imp 271 76
all 272
imp 273 76
+ 63 5
= 275 94
imp 276 76
all 277
imp 278 76
imp 279 76
imp 274 280
imp 281 76
imp 270 282
imp 283 76
imp 266 284
imp 285 76
imp 286 76
all 287
imp 288 76
all 289
all 290
imp 173 274
all 292
all 293
s 109
+ 295 1
v n5
s 297
= 296 298
imp 299 76
all 300
imp 301 76
* 295 5
+ 303 94
= 304 297
* 295 1
+ 306 17
= 307 297
imp 308 177
imp 305 309
imp 302 310
all 311
all 312
all 313
all 314
all 315
all 316
+ 202 1
= 318 297
imp 319 76
all 320
imp 321 76
* 109 94
+ 323 17
= 324 297
imp 325 76
imp 322 326
imp 327 76
= 7 297
imp 329 76
all 330
imp 331 76
* 109 5
+ 333 1
= 334 297
imp 335 76
imp 332 336
imp 337 76
= 94 5
= 17 1
imp 340 76
imp 339 341
imp 342 76
imp 338 343
imp 328 344
all 345
all 346
all 347
all 348
all 349
all 350
imp 239 264
= 7 109
imp 353 76
all 354
imp 355 76
* 94 17
+ 357 1
= 358 109
imp 359 76
imp 356 360
imp 361 76
imp 362 76
all 363
imp 364 76
imp 245 365
imp 366 76
imp 352 367
imp 368 76
imp 239 164
+ 130 1
= 371 109
imp 372 76
imp 356 373
imp 374 76
imp 375 76
all 376
imp 377 76
imp 245 378
imp 379 76
imp 370 380
imp 381 76
imp 382 86
imp 369 383
all 384
all 385
all 386
all 387
imp 229 369
all 389
all 390
all 391
all 392
imp 258 229
imp 369 394
imp 245 395
all 396
all 397
all 398
all 399
imp 258 226
imp 369 401
all 402
all 403
all 404
all 405
= 109 0
v n6
= 94 408
imp 407 409
= 190 297
imp 411 76
all 412
imp 413 76
= 296 297
imp 415 76
all 416
imp 417 76
* 297 1
+ 419 109
v n7
= 420 421
imp 422 76
all 423
imp 424 76
imp 425 76
imp 418 426
imp 427 76
imp 414 428
imp 429 76
imp 410 430
imp 431 76
= 17 297
imp 407 433
+ 419 94
= 435 408
imp 436 76
all 437
imp 438 76
imp 439 76
imp 322 440
imp 441 76
imp 414 442
imp 443 76
imp 434 444
imp 445 76
imp 407 264
= 7 408
imp 448 76
all 449
imp 450 76
* 297 17
+ 452 1
= 453 421
imp 454 76
imp 451 455
imp 456 76
imp 457 76
all 458
imp 459 76
imp 414 460
imp 461 76
imp 447 462
imp 463 76
imp 407 164
* 297 5
+ 466 1
= 467 408
imp 468 76
imp 451 469
imp 470 76
imp 471 76
all 472
imp 473 76
imp 414 474
imp 475 76
imp 465 476
imp 477 76
+ 109 94
s 479
+ 480 1
= 481 297
imp 482 76
all 483
imp 484 76
* 109 8
+ 94 17
+ 486 487
+ 408 297
= 488 489
imp 490 76
imp 485 491
imp 492 76
imp 485 493
imp 478 494
imp 464 495
imp 446 496
imp 432 497
all 498
all 499
all 500
all 501
all 502
all 503
all 504
= 1 408
imp 407 506
+ 419 5
= 508 421
imp 509 76
all 510
imp 511 76
imp 512 76
imp 332 513
imp 514 76
imp 414 515
imp 516 76
imp 507 517
imp 518 76
imp 519 76
all 520
= 1 421
imp 264 522
v n8
= 275 524
imp 525 76
all 526
imp 527 76
imp 528 76
imp 274 529
imp 530 76
imp 270 531
imp 532 76
imp 523 533
imp 534 76
imp 535 76
all 536
imp 537 76
hyp
spec 290 297 539
spec 538 94 540
= 94 18
= 297 0
imp 543 506
= 190 408
imp 545 76
all 546
imp 547 76
* 408 1
+ 549 5
= 550 421
imp 551 76
all 552
imp 553 76
imp 554 76
imp 451 555
imp 556 76
imp 548 557
imp 558 76
imp 544 559
imp 560 76
imp 561 76
all 562
spec 538 109 540
= 109 487
s 18
+ 566 1
= 567 408
imp 568 76
all 569
imp 570 76
= 487 0
imp 543 572
= 7 421
imp 574 76
all 575
imp 576 76
* 408 479
+ 578 1
+ 524 421
= 579 580
imp 581 76
imp 577 582
imp 583 76
imp 584 76
all 585
imp 586 76
imp 548 587
imp 588 76
imp 573 589
imp 590 76
imp 543 407
* 408 297
+ 593 1
= 594 580
imp 595 76
imp 577 596
imp 597 76
imp 598 76
all 599
imp 600 76
imp 548 601
imp 602 76
imp 592 603
imp 604 76
= 408 0
imp 606 543
= 190 421
imp 608 76
all 609
imp 610 76
= 7 524
imp 612 76
all 613
imp 614 76
* 421 408
+ 616 1
v n9
+ 618 524
= 617 619
imp 620 76
imp 615 621
imp 622 76
imp 623 76
all 624
imp 625 76
imp 611 626
imp 627 76
imp 607 628
imp 629 76
imp 606 164
* 421 5
+ 632 1
= 633 619
imp 634 76
imp 615 635
imp 636 76
imp 637 76
all 638
imp 639 76
imp 611 640
imp 641 76
imp 631 642
imp 643 76
= 297 1
imp 644 645
imp 630 646
= 421 0
imp 648 264
= 190 524
imp 650 76
all 651
imp 652 76
= 7 618
imp 654 76
all 655
imp 656 76
* 524 17
+ 658 1
v n10
+ 660 618
= 659 661
imp 662 76
imp 657 663
imp 664 76
imp 665 76
all 666
imp 667 76
imp 653 668
imp 669 76
imp 649 670
imp 671 76
imp 648 164
* 524 5
+ 674 1
= 675 661
imp 676 76
imp 657 677
imp 678 76
imp 679 76
all 680
imp 681 76
imp 653 682
imp 683 76
imp 673 684
imp 685 76
imp 686 86
imp 672 687
all 688
v n11
+ 690 660
= 358 691
imp 692 76
imp 356 693
imp 694 76
imp 695 76
all 696
imp 697 76
imp 245 698
imp 699 76
imp 352 700
imp 701 76
= 371 691
imp 703 76
imp 356 704
imp 705 76
imp 706 76
all 707
imp 708 76
imp 245 709
imp 710 76
imp 370 711
imp 712 76
imp 713 86
imp 702 714
all 715
all 716
+ 421 408
spec 387 718 539
spec 717 297 719
spec 689 109 720
spec 647 487 721
mp 605 722 539
* 297 487
+ 724 8
= 725 718
imp 726 76
imp 571 727
imp 728 76
= 479 0
imp 606 730
+ 297 109
* 421 732
+ 733 1
= 734 619
imp 735 76
imp 615 736
imp 737 76
imp 738 76
all 739
imp 740 76
imp 611 741
imp 742 76
imp 731 743
imp 744 76
imp 584 745
imp 637 672
all 747
= 225 661
imp 749 76
imp 224 750
imp 751 76
imp 752 702
all 753
all 754
spec 392 718 539
spec 755 297 756
spec 748 487 757
spec 746 8 758
imp 543 239
* 408 94
+ 761 1
= 762 421
imp 763 76
imp 577 764
imp 765 76
imp 766 76
all 767
imp 768 76
imp 548 769
imp 770 76
imp 760 771
imp 772 76
= 94 0
imp 543 774
* 408 109
+ 776 1
= 777 524
imp 778 76
imp 577 779
imp 780 76
imp 781 76
all 782
imp 783 76
imp 548 784
imp 785 76
imp 775 786
imp 787 76
= 5 421
imp 543 789
= 142 408
imp 791 76
all 792
imp 793 76
+ 549 17
= 795 524
imp 796 76
all 797
imp 798 76
imp 799 76
imp 794 800
imp 801 76
imp 548 802
imp 803 76
imp 790 804
imp 805 76
= 17 524
imp 606 807
= 318 421
imp 809 76
all 810
imp 811 76
* 421 1
+ 813 94
= 814 618
imp 815 76
all 816
imp 817 76
imp 818 76
imp 812 819
imp 820 76
imp 611 821
imp 822 76
imp 808 823
imp 824 76
imp 606 789
= 142 421
imp 827 76
all 828
imp 829 76
+ 813 17
= 831 524
imp 832 76
all 833
imp 834 76
imp 835 76
imp 830 836
imp 837 76
imp 611 838
imp 839 76
imp 826 840
imp 841 76
imp 606 407
* 421 297
+ 844 1
= 845 618
imp 846 76
imp 615 847
imp 848 76
imp 849 76
all 850
imp 851 76
imp 611 852
imp 853 76
imp 843 854
imp 855 76
= 633 524
imp 857 76
imp 615 858
imp 859 76
imp 860 76
all 861
imp 862 76
imp 611 863
imp 864 76
imp 631 865
imp 866 76
s 487
+ 868 1
= 869 421
imp 870 76
all 871
imp 872 76
* 408 110
+ 874 18
= 875 580
imp 876 76
imp 873 877
imp 878 76
imp 873 879
imp 867 880
imp 856 881
imp 842 882
imp 825 883
= 94 618
imp 648 885
= 296 524
imp 887 76
all 888
imp 889 76
* 524 1
+ 891 109
= 892 660
imp 893 76
all 894
imp 895 76
imp 896 76
imp 890 897
imp 898 76
imp 653 899
imp 900 76
imp 886 901
imp 902 76
imp 648 807
= 318 524
imp 905 76
all 906
imp 907 76
+ 891 94
= 909 618
imp 910 76
all 911
imp 912 76
imp 913 76
imp 908 914
imp 915 76
imp 653 916
imp 917 76
imp 904 918
imp 919 76
= 659 660
imp 921 76
imp 657 922
imp 923 76
imp 924 76
all 925
imp 926 76
imp 653 927
imp 928 76
imp 649 929
imp 930 76
= 675 618
imp 932 76
imp 657 933
imp 934 76
imp 935 76
all 936
imp 937 76
imp 653 938
imp 939 76
imp 673 940
imp 941 76
= 481 524
imp 943 76
all 944
imp 945 76
* 421 8
+ 947 487
= 948 619
imp 949 76
imp 946 950
imp 951 76
imp 946 952
imp 942 953
imp 931 954
imp 920 955
imp 903 956
all 957
= 524 0
= 109 660
imp 959 960
= 190 618
imp 962 76
all 963
imp 964 76
+ 298 1
= 966 618
imp 967 76
all 968
imp 969 76
* 618 1
+ 971 297
= 972 690
imp 973 76
all 974
imp 975 76
imp 976 76
imp 970 977
imp 978 76
imp 965 979
imp 980 76
imp 961 981
imp 982 76
= 17 618
imp 959 984
= 318 618
imp 986 76
all 987
imp 988 76
+ 971 94
= 990 660
imp 991 76
all 992
imp 993 76
imp 994 76
imp 989 995
imp 996 76
imp 965 997
imp 998 76
imp 985 999
imp 1000 76
imp 959 264
= 7 660
imp 1003 76
all 1004
imp 1005 76
* 618 17
+ 1007 1
= 1008 690
imp 1009 76
imp 1006 1010
imp 1011 76
imp 1012 76
all 1013
imp 1014 76
imp 965 1015
imp 1016 76
imp 1002 1017
imp 1018 76
imp 959 164
* 618 5
+ 1021 1
= 1022 660
imp 1023 76
imp 1006 1024
imp 1025 76
imp 1026 76
all 1027
imp 1028 76
imp 965 1029
imp 1030 76
imp 1020 1031
imp 1032 76
+ 297 94
s 1034
+ 1035 1
= 1036 618
imp 1037 76
all 1038
imp 1039 76
* 524 8
+ 1041 115
= 1042 661
imp 1043 76
imp 1040 1044
imp 1045 76
imp 1040 1046
imp 1033 1047
imp 1019 1048
imp 1001 1049
imp 983 1050
all 1051
all 1052
= 618 0
= 94 690
imp 1054 1055
= 190 660
imp 1057 76
all 1058
imp 1059 76
= 296 660
imp 1061 76
all 1062
imp 1063 76
* 660 1
+ 1065 109
v n12
= 1066 1067
imp 1068 76
all 1069
imp 1070 76
imp 1071 76
imp 1064 1072
imp 1073 76
imp 1060 1074
imp 1075 76
imp 1056 1076
imp 1077 76
= 17 660
imp 1054 1079
= 318 660
imp 1081 76
all 1082
imp 1083 76
+ 1065 94
= 1085 690
imp 1086 76
all 1087
imp 1088 76
imp 1089 76
imp 1084 1090
imp 1091 76
imp 1060 1092
imp 1093 76
imp 1080 1094
imp 1095 76
imp 1054 264
= 7 690
imp 1098 76
all 1099
imp 1100 76
* 660 17
+ 1102 1
= 1103 1067
imp 1104 76
imp 1101 1105
imp 1106 76
imp 1107 76
all 1108
imp 1109 76
imp 1060 1110
imp 1111 76
imp 1097 1112
imp 1113 76
imp 1054 164
* 660 5
+ 1116 1
= 1117 690
imp 1118 76
imp 1101 1119
imp 1120 76
imp 1121 76
all 1122
imp 1123 76
imp 1060 1124
imp 1125 76
imp 1115 1126
imp 1127 76
= 481 660
imp 1129 76
all 1130
imp 1131 76
* 618 8
+ 1133 487
= 1134 691
imp 1135 76
imp 1132 1136
imp 1137 76
imp 1132 1138
imp 1128 1139
imp 1114 1140
imp 1096 1141
imp 1078 1142
all 1143
all 1144
all 1145
= 94 1067
imp 407 1147
v n13
= 420 1149
imp 1150 76
all 1151
imp 1152 76
imp 1153 76
imp 418 1154
imp 1155 76
imp 414 1156
imp 1157 76
imp 1148 1158
imp 1159 76
= 17 690
imp 407 1161
= 435 1067
imp 1163 76
all 1164
imp 1165 76
imp 1166 76
imp 322 1167
imp 1168 76
imp 414 1169
imp 1170 76
imp 1162 1171
imp 1172 76
= 453 1149
imp 1174 76
imp 451 1175
imp 1176 76
imp 1177 76
all 1178
imp 1179 76
imp 414 1180
imp 1181 76
imp 447 1182
imp 1183 76
= 467 1067
imp 1185 76
imp 451 1186
imp 1187 76
imp 1188 76
all 1189
imp 1190 76
imp 414 1191
imp 1192 76
imp 465 1193
imp 1194 76
+ 1067 690
= 488 1196
imp 1197 76
imp 485 1198
imp 1199 76
imp 485 1200
imp 1195 1201
imp 1184 1202
imp 1173 1203
imp 1160 1204
all 1205
all 1206
all 1207
all 1208
= 94 1149
imp 407 1210
v n14
= 420 1212
imp 1213 76
all 1214
imp 1215 76
imp 1216 76
imp 418 1217
imp 1218 76
imp 414 1219
imp 1220 76
imp 1211 1221
imp 1222 76
= 453 1212
imp 1224 76
imp 451 1225
imp 1226 76
imp 1227 76
all 1228
imp 1229 76
imp 414 1230
imp 1231 76
imp 447 1232
imp 1233 76
+ 1149 297
= 488 1235
imp 1236 76
imp 485 1237
imp 1238 76
imp 485 1239
imp 478 1240
imp 1234 1241
imp 446 1242
imp 1223 1243
all 1244
all 1245
all 1246
all 1247
all 1248
spec 504 421 539
spec 1249 408 1250
spec 1209 297 1251
spec 1146 5 1252
spec 1053 1 1253
spec 958 94 1254
spec 884 17 1255
mp 806 1256 539
mp 561 1257 539
mp 788 1258 539
mp 773 1259 539
mp 571 1260 539
mp 729 759 1261
mp 591 723 1262
intro 1263
imp 606 522
+ 813 5
= 1266 524
imp 1267 76
all 1268
imp 1269 76
imp 1270 76
imp 577 1271
imp 1272 76
imp 611 1273
imp 1274 76
imp 1265 1275
imp 1276 76
s 117
+ 1278 1
= 1279 421
imp 1280 76
all 1281
imp 1282 76
imp 1277 1283
imp 825 1284
= 5 618
imp 648 1286
= 142 524
imp 1288 76
all 1289
imp 1290 76
+ 891 17
= 1292 660
imp 1293 76
all 1294
imp 1295 76
imp 1296 76
imp 1291 1297
imp 1298 76
imp 653 1299
imp 1300 76
imp 1287 1301
imp 1302 76
= 1 524
imp 648 1304
+ 891 5
= 1306 618
imp 1307 76
all 1308
imp 1309 76
imp 1310 76
imp 615 1311
imp 1312 76
imp 653 1313
imp 1314 76
imp 1305 1315
imp 1316 76
= 567 524
imp 1318 76
all 1319
imp 1320 76
imp 1317 1321
imp 1303 1322
all 1323
spec 1324 5 539
spec 1285 1 1325
mp 806 1326 539
mp 561 1327 539
mp 571 1264 1328
mp 565 539 1329
intro 1330
gen 1331
mp 563 564 1332
intro 1333
dne 1334
mp 542 539 1335
intro 1336
gen 1337
mp 521 541 1338
intro 1339
dne 1340
intro 1341
intro 1342
intro 1343
gen 1344
gen 1345
gen 1346
intro 1347
gen 1348
gen 1349
gen 1350
intro 1351
mp 485 539 539
* 297 18
+ 1354 479
= 1355 1
+ 333 94
* 109 1
+ 1358 17
+ 1357 1359
+ 452 109
+ 466 94
+ 1361 1362
= 1363 1
+ 408 1359
+ 421 1362
+ 421 1
= 1366 1367
imp 543 264
* 408 17
+ 1370 1
= 1371 421
imp 1372 76
imp 577 1373
imp 1374 76
imp 1375 76
all 1376
imp 1377 76
imp 548 1378
imp 1379 76
imp 1369 1380
imp 1381 76
imp 561 468
imp 1382 1383
imp 606 264
* 421 17
+ 1386 1
= 1387 524
imp 1388 76
imp 615 1389
imp 1390 76
imp 1391 76
all 1392
imp 1393 76
imp 611 1394
imp 1395 76
imp 1385 1396
imp 1397 76
* 408 5
+ 1399 1
= 1400 421
imp 1277 1401
imp 1398 1402
all 1403
= 358 618
imp 1405 76
imp 356 1406
imp 1407 76
imp 1408 76
all 1409
imp 1410 76
imp 245 1411
imp 1412 76
imp 352 1413
imp 1414 76
imp 239 1304
= 247 618
imp 1417 76
all 1418
imp 1419 76
imp 1420 76
imp 224 1421
imp 1422 76
imp 245 1423
imp 1424 76
imp 1416 1425
imp 1426 76
= 225 524
imp 1427 1428
imp 1415 1429
all 1430
all 1431
spec 405 297 539
spec 1432 109 1433
spec 1404 1 1434
spec 1384 17 1435
mp 478 1436 539
mp 446 1437 539
refl 1365
law 1439
subst 1368 1359 297 1438 1440
+ 1 1362
= 1363 1442
= 762 524
imp 1444 76
imp 577 1445
imp 1446 76
imp 1447 76
all 1448
imp 1449 76
imp 548 1450
imp 1451 76
imp 760 1452
imp 1453 76
imp 543 522
= 550 524
imp 1456 76
all 1457
imp 1458 76
imp 1459 76
imp 451 1460
imp 1461 76
imp 548 1462
imp 1463 76
imp 1455 1464
imp 1465 76
imp 1466 454
imp 1454 1467
= 1387 618
imp 1469 76
imp 615 1470
imp 1471 76
imp 1472 76
all 1473
imp 1474 76
imp 611 1475
imp 1476 76
imp 1385 1477
imp 1478 76
imp 606 1304
= 1266 618
imp 1481 76
all 1482
imp 1483 76
imp 1484 76
imp 577 1485
imp 1486 76
imp 611 1487
imp 1488 76
imp 1480 1489
imp 1490 76
= 1400 524
imp 1491 1492
imp 1479 1493
all 1494
= 358 660
imp 1496 76
imp 356 1497
imp 1498 76
imp 1499 76
all 1500
imp 1501 76
imp 245 1502
imp 1503 76
imp 352 1504
imp 1505 76
= 1 618
imp 239 1507
= 247 660
imp 1509 76
all 1510
imp 1511 76
imp 1512 76
imp 224 1513
imp 1514 76
imp 245 1515
imp 1516 76
imp 1508 1517
imp 1518 76
= 225 618
imp 1519 1520
imp 1506 1521
all 1522
all 1523
spec 405 408 539
spec 1524 109 1525
spec 1495 5 1526
spec 1468 94 1527
mp 464 1528 539
mp 432 1529 539
refl 1360
law 1531
subst 1443 1357 408 1530 1532
subst 1364 1365 489 1441 1533
* 1 109
* 5 109
+ 17 94
+ 1536 1537
+ 1535 1538
= 1 1363
+ 1536 94
+ 1535 17
+ 1541 1542
* 17 297
+ 1544 109
* 5 297
+ 1546 94
+ 1545 1547
= 1548 1
+ 1535 1537
+ 1536 1550
+ 1546 1
+ 1544 1552
+ 1544 1
+ 1546 1554
= 1553 1555
* 94 408
+ 1557 8
+ 1557 1
+ 5 1559
= 1558 1560
all 1561
spec 34 1536 539
spec 1562 1535 1563
spec 1556 1537 1564
+ 94 1542
+ 1536 1566
+ 109 1547
+ 1544 1568
= 1569 1554
= 1568 1
+ 1535 487
+ 1546 479
= 1573 1552
+ 1 109
= 110 1575
spec 15 94 539
spec 1576 17 1577
refl 1572
law 1579
subst 1574 487 1537 1578 1580
+ 109 1552
+ 1546 110
= 1582 1583
+ 297 8
+ 297 1
+ 5 1586
= 1585 1587
all 1588
spec 34 94 539
spec 1589 1535 1590
spec 1584 17 1591
subst 1571 1572 1550 1581 1592
refl 1567
law 1594
subst 1570 1566 1550 1593 1595
+ 1545 1
+ 1544 110
= 1597 1598
+ 1557 5
+ 1600 1
= 1601 1558
all 1602
spec 23 1536 539
spec 1603 94 1604
spec 1599 1542 1605
subst 1549 1567 1551 1596 1606
subst 1549 1551 1539 1565 1607
+ 1541 1359
+ 1545 1362
= 1610 1597
+ 1 94
= 1362 1612
* 1 297
= 419 1614
spec 59 109 539
spec 1615 1 1616
refl 1359
law 1618
subst 1613 1358 1535 1617 1619
refl 1609
law 1621
subst 1611 1359 1542 1620 1622
= 1361 1575
spec 1615 5 1616
refl 1357
law 1626
subst 1624 333 1536 1625 1627
subst 1443 1357 1541 1628 1532
subst 1364 1609 1543 1623 1629
subst 1364 1543 1539 1608 1630
subst 1540 1360 1539 1631 1532
+ 1535 1536
+ 1633 1537
+ 1546 1544
+ 1635 1
= 1636 1555
* 17 408
+ 1638 5
+ 1639 1
+ 1638 8
= 1640 1641
all 1642
spec 23 1535 539
spec 1643 1536 1644
spec 1637 1537 1645
+ 1633 487
+ 1635 479
= 1648 1636
refl 1647
law 1650
subst 1649 487 1537 1578 1651
+ 1 479
= 1355 1653
= 1354 1
* 109 13
+ 5 17
* 297 1657
= 1658 1
+ 1358 333
+ 466 452
= 1661 1
+ 1535 333
+ 1546 452
= 1664 1552
refl 1663
law 1666
subst 1665 333 1536 1625 1667
+ 1 452
= 1661 1669
refl 1660
law 1671
subst 1670 1358 1535 1617 1672
subst 1662 1663 1633 1668 1673
* 297 8
+ 466 419
= 1675 1676
* 408 8
+ 1399 549
= 1678 1679
all 1680
spec 67 109 539
spec 1681 1 1682
spec 1677 5 1683
subst 1659 1660 1633 1674 1684
= 1354 419
= 25 42
spec 15 5 539
spec 1687 1 1688
refl 486
law 1690
subst 1686 8 13 1689 1691
subst 1655 1656 1633 1685 1692
refl 488
law 1694
subst 1654 486 1633 1693 1695
subst 1356 1647 1634 1652 1696
subst 1356 1634 1539 1646 1697
subst 1356 1539 1360 1632 1698
subst 1356 1360 489 1534 1699
mp 490 1353 1700
intro 1701
intro 1702
intro 1703
intro 1704
intro 1705
intro 1706
gen 1707
gen 1708
gen 1709
gen 1710
gen 1711
gen 1712
gen 1713
mp 505 1352 1714
intro 1715
imp 239 76
= 190 109
imp 1718 76
all 1719
imp 1720 76
imp 774 239
+ 323 1
= 1723 297
imp 1724 76
imp 332 1725
imp 1726 76
imp 1727 76
all 1728
imp 1729 76
imp 1721 1730
imp 1731 76
imp 1722 1732
imp 1733 76
= 1 109
imp 774 1735
+ 1358 5
= 1737 297
imp 1738 76
all 1739
imp 1740 76
imp 1741 76
imp 356 1742
imp 1743 76
imp 1721 1744
imp 1745 76
imp 1736 1746
imp 1747 76
imp 1748 362
imp 1734 1749
imp 1721 1750
= 453 408
imp 1752 76
imp 451 1753
imp 1754 76
imp 1755 76
all 1756
imp 1757 76
imp 414 1758
imp 1759 76
imp 447 1760
imp 1761 76
= 1 297
imp 407 1763
= 508 408
imp 1765 76
all 1766
imp 1767 76
imp 1768 76
imp 332 1769
imp 1770 76
imp 414 1771
imp 1772 76
imp 1764 1773
imp 1774 76
imp 1775 338
imp 1762 1776
imp 414 1777
all 1778
= 358 421
imp 1780 76
imp 356 1781
imp 1782 76
imp 1783 76
all 1784
imp 1785 76
imp 245 1786
imp 1787 76
imp 352 1788
imp 1789 76
imp 239 506
= 247 421
imp 1792 76
all 1793
imp 1794 76
imp 1795 76
imp 224 1796
imp 1797 76
imp 245 1798
imp 1799 76
imp 1791 1800
imp 1801 76
= 225 408
imp 1803 76
imp 224 1804
imp 1805 76
imp 1802 1806
imp 1790 1807
imp 245 1808
all 1809
all 1810
spec 399 94 539
spec 1811 17 1812
spec 1779 5 1813
spec 1751 1 1814
= 0 17
imp 1816 76
= 2 94
imp 1818 76
all 1819
imp 1820 76
= 0 1
imp 1822 76
imp 1823 194
imp 84 1824
spec 183 0 539
spec 1825 17 1826
spec 84 17 539
mp 1821 1827 1828
refl 0
law 1830
subst 164 0 17 539 1831
mp 239 539 1832
intro 1833
mp 1817 1829 1834
mp 245 1815 1835
mp 369 1836 539
mp 258 1837 539
mp 226 539 539
intro 1839
intro 1840
mp 228 1838 1841
intro 1842
dne 1843
mp 226 539 1844
intro 1845
+ 357 5
= 1847 1
mp 241 539 539
intro 1849
intro 1850
mp 257 539 1851
intro 1852
dne 1853
mp 239 1854 539
spec 3 1 539
= 1847 13
= 357 1
* 0 5
spec 49 5 539
* 1 17
= 357 1861
refl 62
law 1863
subst 1862 17 0 539 1864
subst 1858 1859 0 1860 1865
refl 225
law 1867
subst 1857 62 0 1866 1868
subst 1848 2 1 1856 1869
subst 1848 1 94 1855 1870
mp 226 539 1871
intro 1872
mp 1717 1846 1873
intro 1874
dne 1875
intro 1876
intro 1877
gen 1878
gen 1879
gen 1880
gen 1881
mp 406 1716 1882
intro 1883
mp 366 539 539
intro 1885
intro 1886
mp 368 539 1887
intro 1888
dne 1889
mp 245 1890 539
= 142 109
imp 1892 76
all 1893
imp 1894 76
= 1847 109
imp 1896 76
imp 1895 1897
imp 1898 76
= 1359 297
imp 1900 76
all 1901
imp 1902 76
imp 1903 76
imp 1895 1904
imp 1905 76
imp 322 1901
imp 1907 76
* 297 109
+ 1909 1
= 1910 408
imp 1911 76
imp 451 1912
imp 1913 76
= 94 1
= 5 17
imp 1916 76
imp 1915 1917
= 142 297
imp 1919 76
all 1920
imp 1921 76
+ 323 5
= 1923 297
imp 1924 76
imp 1922 1925
imp 1926 76
= 318 408
imp 1928 76
all 1929
imp 1930 76
+ 1909 17
= 1932 408
imp 1933 76
imp 1931 1934
imp 1935 76
= 109 5
imp 1937 341
imp 1938 76
imp 471 1939
imp 1936 1940
= 296 421
imp 1942 76
all 1943
imp 1944 76
+ 593 94
= 1946 421
imp 1947 76
imp 1945 1948
imp 1949 76
imp 1401 76
imp 577 1951
imp 1952 76
= 297 5
imp 1915 76
imp 1954 1955
imp 1956 76
imp 1953 1957
imp 1950 1958
all 1959
+ 616 17
= 1961 524
imp 1962 76
imp 908 1963
imp 1964 76
= 408 5
imp 1966 341
imp 1967 76
imp 860 1968
imp 1965 1969
all 1970
all 1971
* 524 94
+ 1973 17
= 1974 618
imp 1975 76
imp 989 1976
imp 1977 76
imp 935 343
imp 1978 1979
all 1980
all 1981
all 1982
= 324 660
imp 1984 76
imp 322 1985
imp 1986 76
= 334 660
imp 1988 76
imp 332 1989
imp 1990 76
imp 1991 343
imp 1987 1992
all 1993
all 1994
all 1995
all 1996
spec 350 297 539
spec 1997 109 1998
spec 1983 94 1999
spec 1972 5 2000
spec 1960 1 2001
spec 1941 17 2002
mp 1927 2003 539
mp 1908 2004 539
mp 1916 539 539
intro 2006
intro 2007
mp 1918 2005 2008
intro 2009
dne 2010
subst 1914 5 17 2011 539
intro 2012
mp 322 539 539
mp 1900 2014 539
intro 2015
mp 1908 2013 2016
mp 328 539 2017
intro 2018
gen 2019
mp 1902 539 2020
intro 2021
dne 2022
intro 2023
mp 1903 539 539
intro 2025
intro 2026
mp 1905 539 2027
intro 2028
dne 2029
mp 1903 2024 2030
intro 2031
mp 1895 539 539
intro 2033
intro 2034
mp 1905 539 2035
intro 2036
dne 2037
mp 1895 2032 2038
intro 2039
= 5 109
imp 774 2041
imp 1721 1906
imp 2043 76
imp 2042 2044
mp 2043 539 539
intro 2046
intro 2047
mp 2045 539 2048
intro 2049
dne 2050
mp 1721 2051 539
mp 1906 2040 2052
intro 2053
mp 359 539 539
intro 2055
intro 2056
mp 361 539 2057
intro 2058
dne 2059
mp 359 2054 2060
intro 2061
mp 356 539 539
intro 2063
intro 2064
mp 361 539 2065
intro 2066
dne 2067
mp 356 2062 2068
intro 2069
mp 362 2070 539
mp 1899 539 2071
intro 2072
gen 2073
mp 364 1891 2074
intro 2075
dne 2076
intro 2077
intro 2078
intro 2079
gen 2080
gen 2081
gen 2082
gen 2083
mp 400 1884 2084
intro 2085
imp 194 1823
spec 162 0 539
spec 2087 17 2088
= 190 141
imp 2090 76
all 2091
imp 2092 76
imp 159 194
imp 2093 2094
imp 90 194
imp 270 2096
all 2097
spec 107 189 539
spec 2098 166 2099
spec 2095 17 2100
imp 84 200
spec 148 0 539
spec 2102 1 2103
spec 84 1 539
mp 84 2104 2105
mp 200 2101 2106
mp 224 539 539
intro 2108
intro 2109
mp 228 539 2110
intro 2111
dne 2112
mp 224 2107 2113
mp 245 2089 2114
refl 17
law 2116
subst 240 17 0 539 2117
mp 1816 2115 2118
intro 2119
dne 2120
intro 2121
mp 352 539 2122
spec 363 1 539
mp 229 2124 539
intro 2125
intro 2126
mp 366 2123 2127
intro 2128
intro 2129
gen 2130
gen 2131
gen 2132
gen 2133
mp 393 2086 2134
intro 2135
mp 245 1890 1835
= 129 297
imp 2138 76
imp 332 2139
imp 2140 76
imp 2141 76
all 2142
imp 774 264
imp 2143 76
imp 1721 2145
imp 2146 76
imp 2144 2147
mp 2146 539 539
intro 2149
intro 2150
mp 2148 539 2151
intro 2152
dne 2153
= 0 94
imp 2155 76
= 2 109
imp 2157 76
all 2158
imp 2159 76
spec 1825 94 1826
spec 84 94 539
mp 2160 2161 2162
subst 164 0 94 539 1831
mp 774 539 2164
intro 2165
mp 2156 2163 2166
mp 1721 2154 2167
= 94 17
imp 2169 160
* 297 94
+ 2171 1
= 2172 408
imp 2173 76
imp 451 2174
imp 2175 76
= 109 94
imp 2177 341
imp 2178 76
imp 2176 2179
imp 1936 2180
spec 1960 17 2001
spec 2181 1 2182
mp 1927 2183 539
mp 2141 2184 539
mp 2169 539 539
intro 2186
intro 2187
mp 2170 2185 2188
intro 2189
dne 2190
intro 2191
mp 2138 539 539
intro 2193
intro 2194
mp 2140 539 2195
intro 2196
dne 2197
mp 2138 2192 2198
intro 2199
mp 332 539 539
intro 2201
intro 2202
mp 2140 539 2203
intro 2204
dne 2205
mp 332 2200 2206
intro 2207
mp 2141 2208 539
mp 2169 539 2209
intro 2210
gen 2211
mp 2143 2168 2212
intro 2213
dne 2214
intro 2215
mp 359 2216 2060
intro 2217
mp 356 2218 2068
intro 2219
mp 362 2220 539
mp 37 539 2221
intro 2222
gen 2223
mp 364 2137 2224
intro 2225
dne 2226
mp 86 539 2227
intro 2228
= 1 5
mp 370 539 539
intro 2231
intro 2232
mp 381 539 2233
intro 2234
dne 2235
mp 239 2236 539
refl 1
law 2238
subst 2230 1 0 2237 2239
mp 352 539 539
intro 2241
intro 2242
mp 368 539 2243
intro 2244
dne 2245
mp 239 2246 539
subst 340 0 1 2240 2247
mp 86 539 2248
intro 2249
mp 1717 2229 2250
intro 2251
dne 2252
intro 2253
intro 2254
gen 2255
gen 2256
gen 2257
gen 2258
mp 388 2136 2259
intro 2260
= 297 166
imp 2262 76
all 2263
spec 195 109 539
= 190 202
imp 2266 76
all 2267
imp 2268 76
= 190 295
imp 2270 76
all 2271
imp 2272 76
= 296 5
imp 2274 76
all 2275
imp 2276 76
imp 2277 194
imp 2273 2278
spec 2098 141 2099
spec 2279 109 2280
spec 2102 17 2103
mp 1821 2282 1828
mp 2269 2281 2283
intro 2014
intro 2285
mp 327 539 2286
intro 2287
dne 2288
mp 322 2284 2289
mp 414 2265 2290
= 109 17
imp 339 76
imp 2292 2293
imp 2294 76
= 296 6
imp 2296 76
all 2297
imp 2298 76
* 166 109
+ 2300 94
= 2301 408
imp 2302 76
imp 2299 2303
imp 2304 76
* 166 17
+ 2306 5
= 2307 408
imp 2308 76
imp 146 2309
imp 2310 76
= 95 297
imp 2312 76
all 2313
imp 2314 76
= 1586 94
imp 2316 76
all 2317
imp 2318 76
+ 408 1
= 2320 5
imp 2321 76
all 2322
imp 2323 76
= 8 408
imp 2325 76
all 2326
imp 2327 76
imp 2328 645
imp 2324 2329
spec 187 109 539
spec 2330 17 2331
= 318 141
imp 2333 76
all 2334
imp 2335 76
* 6 94
+ 2337 17
= 2338 421
+ 51 109
= 2340 421
= 8 109
imp 2342 76
all 2343
imp 2344 76
imp 2341 2345
imp 2339 2346
imp 2336 2347
= 296 202
imp 2349 76
all 2350
imp 2351 76
* 141 5
+ 2353 94
= 2354 524
* 141 1
+ 2356 297
= 2357 524
imp 2358 177
imp 2355 2359
imp 2352 2360
all 2361
= 966 295
imp 2363 76
all 2364
imp 2365 76
* 202 5
+ 2367 109
= 2368 618
+ 207 17
= 2370 618
imp 2371 177
imp 2369 2372
imp 2366 2373
all 2374
all 2375
= 304 660
= 307 660
imp 2378 177
imp 2377 2379
imp 302 2380
all 2381
all 2382
all 2383
= 304 690
= 307 690
imp 2386 177
imp 2385 2387
imp 302 2388
all 2389
all 2390
all 2391
all 2392
spec 316 408 539
spec 2393 1 2394
spec 2384 5 2395
spec 2376 94 2396
spec 2362 17 2397
spec 2348 109 2398
mp 146 2399 539
mp 2308 2400 539
mp 2302 2401 539
mp 2319 2332 2402
= 966 141
imp 2404 76
all 2405
imp 2406 76
* 6 297
+ 2408 109
= 2409 421
+ 51 17
= 2411 421
imp 2412 2328
imp 2410 2413
imp 2407 2414
s 408
+ 2416 1
= 2417 202
imp 2418 76
all 2419
imp 2420 76
+ 2353 297
= 2422 524
+ 2356 94
= 2424 524
imp 2425 177
imp 2423 2426
imp 2421 2427
all 2428
s 421
+ 2430 1
= 2431 295
imp 2432 76
all 2433
imp 2434 76
+ 2367 408
= 2436 618
imp 2437 2372
imp 2435 2438
all 2439
all 2440
spec 2384 94 2395
spec 2441 5 2442
spec 2429 109 2443
spec 2415 17 2444
mp 2299 2445 539
mp 2302 2446 539
mp 2308 2447 539
mp 2315 2403 2448
mp 2292 539 2449
+ 2300 5
= 2301 2451
= 1575 42
imp 2453 2292
+ 1 297
= 2455 13
imp 2456 1954
all 2457
spec 46 94 539
spec 2458 5 2459
spec 2454 2300 2460
= 2409 1
= 421 1
= 2338 2411
refl 109
law 2465
subst 1763 109 17 2449 2466
refl 2307
law 2468
subst 2464 17 109 2467 2469
= 1 2338
subst 2471 2307 408 539 2469
subst 2463 2307 2451 2470 2472
subst 2462 408 2451 2473 539
mp 2452 2461 2474
mp 339 2450 2475
intro 2476
intro 2477
mp 2308 539 539
intro 2479
intro 2480
mp 2310 539 2481
intro 2482
dne 2483
mp 2308 2478 2484
intro 2485
mp 146 539 539
intro 2487
intro 2488
mp 2310 539 2489
intro 2490
dne 2491
mp 146 2486 2492
intro 2493
= 318 5
imp 2495 76
all 2496
imp 2497 76
* 1 94
+ 2499 17
= 2500 421
imp 2501 76
imp 2498 2502
imp 2503 76
subst 2504 297 166 539 539
mp 2311 2494 2505
intro 2506
mp 2302 539 539
intro 2508
intro 2509
mp 2304 539 2510
intro 2511
dne 2512
mp 2302 2507 2513
intro 2514
mp 2299 539 539
intro 2516
intro 2517
mp 2304 539 2518
intro 2519
dne 2520
mp 2299 2515 2521
intro 2522
= 966 5
imp 2524 76
all 2525
imp 2526 76
+ 1614 109
= 2528 421
imp 2529 76
imp 2527 2530
imp 2531 76
subst 2532 297 166 539 539
mp 2305 2523 2533
mp 2295 539 2534
intro 2535
gen 2536
mp 2264 2291 2537
intro 2538
dne 2539
intro 2540
intro 2541
gen 2542
gen 2543
gen 2544
gen 2545
gen 2546
gen 2547
mp 351 2261 2548
intro 2549
* 298 17
+ 2551 109
s 2552
+ 2553 1
= 2554 2552
imp 2555 76
all 2556
imp 2557 76
spec 154 304 539
* 298 5
+ 2560 94
+ 2561 1
= 2562 2552
imp 2563 76
all 2564
imp 2565 76
= 2554 2561
imp 2567 76
all 2568
imp 2569 76
* 2416 94
+ 2571 297
s 2572
+ 2573 1
* 2416 17
+ 2575 109
= 2574 2576
imp 2577 76
all 2578
imp 2579 76
+ 2576 1
= 2581 5
imp 2582 76
all 2583
imp 2584 76
= 2574 5
imp 2586 76
all 2587
imp 2588 76
imp 2585 2589
imp 2580 2590
* 2430 109
+ 2592 408
s 2593
+ 2594 1
= 2595 17
imp 2596 76
all 2597
imp 2598 76
= 2595 5
imp 2600 76
all 2601
imp 2602 76
imp 90 2603
imp 2599 2604
all 2605
s 304
spec 107 2607 539
spec 2606 307 2608
spec 2591 304 2609
+ 2551 298
+ 2611 1
= 2612 2561
imp 2613 76
all 2614
imp 2615 76
= 2554 2611
imp 2617 76
all 2618
imp 2619 76
+ 2571 2416
= 2574 2621
imp 2622 76
all 2623
imp 2624 76
+ 2621 1
= 2626 5
imp 2627 76
all 2628
imp 2629 76
imp 2630 2589
imp 2625 2631
+ 303 295
spec 2606 2633 2608
spec 2632 307 2634
+ 2551 295
+ 2636 1
= 2637 2611
imp 2638 76
all 2639
imp 2640 76
= 2554 2636
imp 2642 76
all 2643
imp 2644 76
+ 2571 298
= 2574 2646
imp 2647 76
all 2648
imp 2649 76
+ 2646 1
= 2651 5
imp 2652 76
all 2653
imp 2654 76
imp 2655 2589
imp 2650 2656
+ 303 202
spec 2606 2658 2608
spec 2657 2633 2659
= 2607 2658
= 2553 1
imp 2662 2589
spec 92 2607 539
spec 2663 2658 2664
= 1 2636
addS 303 94
law 2667
refl 2658
law 2669
subst 2666 2658 2607 2668 2670
mp 2661 2665 2671
mp 2645 2660 2672
+ 2551 1
= 2674 2551
imp 2675 76
all 2676
imp 2677 76
+ 2571 1
= 2679 2571
imp 2680 76
all 2681
imp 2682 76
+ 2571 5
= 2651 2684
imp 2685 76
all 2686
imp 2687 76
imp 2527 2688
imp 2683 2689
+ 2592 1
= 2691 2592
imp 2692 76
all 2693
imp 2694 76
+ 2592 17
+ 2696 1
+ 2592 5
= 2697 2698
imp 2699 76
all 2700
imp 2701 76
imp 90 2702
imp 2695 2703
all 2704
s 524
* 2706 297
+ 2707 1
= 2708 94
imp 2709 76
all 2710
imp 2711 76
+ 2707 17
+ 2713 1
= 2714 117
imp 2715 76
all 2716
imp 2717 76
imp 90 2718
imp 2712 2719
all 2720
all 2721
spec 126 303 539
spec 2722 303 2723
spec 2705 202 2724
spec 2690 295 2725
spec 79 303 539
mp 2678 2726 2727
mp 302 2728 539
mp 2641 2673 2729
mp 2620 2635 2730
+ 2560 1
= 2732 2561
imp 2733 76
all 2734
imp 2735 76
= 2612 2560
imp 2737 76
all 2738
imp 2739 76
= 2626 2575
imp 2741 76
all 2742
imp 2743 76
+ 2575 1
= 2745 5
imp 2746 76
all 2747
imp 2748 76
imp 2749 2630
imp 2744 2750
+ 2592 2430
+ 2752 1
= 2753 17
imp 2754 76
all 2755
imp 2756 76
= 2753 5
imp 2758 76
all 2759
imp 2760 76
imp 90 2761
imp 2757 2762
all 2763
spec 107 2633 539
spec 2764 306 2765
spec 2751 307 2766
* 298 141
+ 2768 1
= 2769 2560
imp 2770 76
all 2771
imp 2772 76
= 2612 2768
imp 2774 76
all 2775
imp 2776 76
* 2416 202
= 2626 2778
imp 2779 76
all 2780
imp 2781 76
+ 2778 1
= 2783 5
imp 2784 76
all 2785
imp 2786 76
imp 2787 2630
imp 2782 2788
* 295 6
spec 2764 2790 2765
spec 2789 306 2791
= 2633 2790
= 2611 1
imp 2794 2630
spec 92 2633 539
spec 2795 2790 2796
= 1 2768
mulS 295 5
law 2799
refl 2790
law 2801
subst 2798 2790 2633 2800 2802
mp 2793 2797 2803
mp 2777 2792 2804
= 966 298
imp 2806 76
all 2807
imp 2808 76
= 2417 2416
imp 2810 76
all 2811
imp 2812 76
* 2416 5
= 2783 2814
imp 2815 76
all 2816
imp 2817 76
imp 2498 2818
imp 2813 2819
= 2431 2430
imp 2821 76
all 2822
imp 2823 76
* 2430 17
+ 2825 1
* 2430 5
= 2826 2827
imp 2828 76
all 2829
imp 2830 76
imp 90 2831
imp 2824 2832
all 2833
+ 2706 1
= 2835 94
imp 2836 76
all 2837
imp 2838 76
* 2706 17
+ 2840 1
= 2841 130
imp 2842 76
all 2843
imp 2844 76
imp 90 2845
imp 2839 2846
all 2847
all 2848
spec 139 295 539
spec 2849 295 2850
spec 2834 6 2851
spec 2820 1 2852
spec 79 295 539
mp 2809 2853 2854
mp 159 2855 539
mp 2773 2805 2856
mp 2740 2767 2857
= 307 307
spec 2734 17 539
refl 307
law 2861
mp 2859 2860 2862
intro 2863
mp 2736 2858 2864
mp 2616 2731 2865
mp 2570 2610 2866
= 307 304
= 2561 1
imp 2869 2585
spec 92 307 539
spec 2870 304 2871
= 1 2552
refl 304
law 2874
subst 2873 304 297 539 2875
subst 2869 297 304 2876 539
mp 2868 2872 2877
mp 2566 2867 2878
mp 2558 2559 2879
intro 2880
imp 177 76
spec 293 1 539
spec 292 5 2883
mp 2882 2884 539
mp 159 2881 2885
intro 2886
dne 2887
intro 2888
intro 2889
intro 2890
gen 2891
gen 2892
gen 2893
gen 2894
gen 2895
gen 2896
mp 317 2550 2897
intro 2898
imp 2230 76
spec 183 1 539
spec 182 5 2901
imp 103 76
= 8 94
imp 2904 76
all 2905
imp 2906 76
imp 2903 2907
spec 179 5 539
spec 2908 1 2909
mp 173 2910 539
mp 177 2902 2911
imp 340 103
spec 92 5 539
spec 2913 1 2914
subst 2230 1 5 539 2239
mp 86 2915 2916
mp 90 539 2917
intro 2918
mp 2900 2912 2919
intro 2920
gen 2921
gen 2922
mp 294 2899 2923
intro 2924
= 225 109
imp 2926 76
imp 224 2927
imp 2928 76
imp 2929 76
all 2930
imp 2931 76
imp 2932 76
all 2933
imp 2934 76
imp 194 2935
spec 237 5 539
spec 2936 1 2937
spec 1825 1 1826
mp 84 2939 2105
subst 164 0 1 539 1831
mp 164 539 2941
intro 2942
mp 1823 2940 2943
mp 194 2938 2944
imp 258 76
all 2946
imp 2947 76
imp 1748 76
all 2949
imp 2950 76
spec 2949 1 539
imp 362 1748
imp 338 1775
all 2954
imp 1806 1802
all 2956
all 2957
spec 262 94 539
spec 2958 17 2959
spec 2955 5 2960
spec 2953 1 2961
mp 229 2962 539
mp 258 2952 2963
intro 2964
mp 2951 539 2965
intro 2966
gen 2967
mp 231 539 2968
intro 2969
dne 2970
mp 2948 539 2971
intro 2972
gen 2973
mp 234 2945 2974
intro 2975
dne 2976
mp 289 539 2977
intro 2978
= 5 5
imp 164 2980
+ 52 17
= 2982 17
imp 2983 76
all 2984
imp 2985 76
imp 2986 76
imp 159 2987
imp 2988 76
imp 194 2989
imp 2990 76
imp 2981 2991
imp 2992 76
spec 287 5 539
refl 5
law 2995
intro 2996
mp 2981 539 2997
spec 2087 1 2088
mp 194 2999 539
subst 2230 1 0 539 2239
mp 1822 3000 3001
intro 3002
dne 3003
intro 3004
mp 2990 2998 3005
intro 3006
mp 2993 2994 3007
intro 3008
mp 289 539 3009
intro 3010
mp 165 2979 3011
intro 3012
dne 3013
gen 3014
gen 3015
mp 291 2925 3016
intro 3017
mp 241 539 2122
mp 224 539 2113
spec 249 5 539
mp 228 539 1841
intro 3022
dne 3023
mp 226 3021 3024
intro 3025
mp 251 3020 3026
intro 3027
intro 3028
mp 255 3019 3029
intro 3030
intro 3031
gen 3032
gen 3033
gen 3034
gen 3035
mp 263 3018 3036
intro 3037
spec 195 1 539
mp 194 3039 539
imp 378 76
all 3041
imp 3042 76
= 225 297
imp 3044 76
imp 224 3045
imp 3046 76
imp 3047 76
all 3048
imp 3049 76
imp 3050 76
all 3051
imp 3052 76
subst 265 5 166 539 2996
= 7 141
imp 3055 76
all 3056
imp 3057 76
+ 2356 5
= 3059 109
imp 3060 76
all 3061
imp 3062 76
imp 3063 76
imp 3058 3064
imp 3065 76
imp 3066 76
all 3067
spec 219 1 539
spec 218 17 3069
= 7 295
imp 3071 76
all 3072
imp 3073 76
+ 2367 1
= 3075 297
imp 3076 76
imp 3074 3077
imp 3078 76
imp 3079 76
all 3080
imp 3081 76
imp 3082 76
all 3083
imp 3084 76
= 7 298
imp 3086 76
all 3087
imp 3088 76
+ 303 1
= 3090 408
imp 3091 76
imp 3089 3092
imp 3093 76
imp 3094 76
all 3095
imp 3096 76
imp 3097 76
all 3098
imp 3099 76
spec 3098 1 539
= 142 202
imp 3102 76
all 3103
imp 3104 76
imp 3105 3061
imp 3106 76
spec 3080 5 539
mp 3105 539 539
mp 3060 3109 539
intro 3110
mp 3107 3108 3111
intro 3112
mp 3082 3101 3113
intro 3114
mp 3100 539 3115
intro 3116
gen 3117
mp 3062 539 3118
intro 3119
dne 3120
intro 3121
mp 3063 539 539
intro 3123
intro 3124
mp 3065 539 3125
intro 3126
dne 3127
mp 3063 3122 3128
intro 3129
mp 3058 539 539
intro 3131
intro 3132
mp 3065 539 3133
intro 3134
dne 3135
mp 3058 3130 3136
intro 3137
mp 3066 3138 539
mp 3085 539 3139
intro 3140
gen 3141
mp 3068 3070 3142
intro 3143
dne 3144
subst 3053 166 5 3054 3145
mp 3043 539 3146
intro 3147
gen 3148
mp 169 3040 3149
intro 3150
dne 3151
intro 3152
gen 3153
gen 3154
mp 238 3038 3155
intro 3156
= 208 141
imp 3158 76
all 3159
imp 3160 76
imp 3161 76
imp 206 3162
imp 3163 76
imp 3164 76
all 3165
imp 3166 76
imp 218 3167
all 3168
= 3059 0
imp 3170 76
all 3171
imp 3172 76
imp 3173 76
imp 3058 3174
imp 3175 76
imp 3176 76
all 3177
imp 3178 76
ind 218
+ 51 0
= 3181 0
imp 3182 76
all 3183
imp 3184 76
imp 3185 76
imp 200 3186
imp 3187 76
spec 3177 0 539
spec 200 1 539
mp 200 539 3190
* 166 0
+ 3192 0
= 3193 0
spec 3183 0 539
* 6 0
+ 3196 0
= 3197 1
mul0 166
law 3199
add0 3192
law 3201
subst 3198 3192 0 3200 3202
mp 3194 3195 3203
intro 3204
mp 3185 3191 3205
intro 3206
mp 3188 3189 3207
intro 3208
mp 3179 3180 3209
+ 306 5
= 3211 202
imp 3212 76
all 3213
imp 3214 76
imp 3215 76
imp 3074 3216
imp 3217 76
imp 3218 76
all 3219
imp 3220 76
mp 212 539 539
intro 3222
intro 3223
mp 214 539 3224
intro 3225
dne 3226
* 298 1
+ 3228 5
= 3229 295
imp 3230 76
all 3231
imp 3232 76
imp 3233 76
imp 3089 3234
imp 3235 76
imp 3236 76
all 3237
imp 3238 76
= 6 202
imp 3240 76
s 141
+ 3242 1
= 3243 295
imp 3244 76
all 3245
imp 3246 76
+ 306 141
= 3248 202
imp 3249 76
all 3250
imp 3251 76
imp 3252 76
imp 3247 3253
imp 3254 76
spec 3237 6 539
= 142 295
imp 3257 76
all 3258
imp 3259 76
= 141 1
imp 3261 76
s 202
+ 3263 1
= 3264 5
imp 3265 76
all 3266
imp 3267 76
imp 3262 3268
imp 2498 3269
spec 183 6 539
spec 3270 202 3271
mp 3260 3272 539
mp 3241 3273 539
mp 3247 539 3274
+ 207 6
= 3276 141
spec 3250 1 539
+ 303 141
= 3279 1
s 208
+ 303 17
s 3282
= 3283 166
refl 3281
law 3285
subst 3284 208 17 539 3286
addS 207 5
law 3288
subst 3280 3281 141 3287 3289
mp 3277 3278 3290
intro 3291
mp 3252 3275 3292
intro 3293
mp 3255 3256 3294
intro 3295
mp 3239 539 3296
intro 3297
+ 306 0
= 3299 202
imp 3300 76
all 3301
imp 3302 76
imp 3303 76
imp 2273 3304
imp 3305 76
spec 3237 0 539
spec 200 94 539
mp 2273 539 3308
* 202 166
+ 3310 0
= 3311 141
spec 3301 166 539
+ 2790 0
= 3314 1
+ 207 202
= 2633 1
+ 57 1
+ 57 141
= 3318 3319
= 1 295
= 1 141
refl 6
law 3323
subst 3322 6 202 539 3324
refl 202
law 3326
subst 3321 202 6 3325 3327
+ 51 6
refl 3329
law 3330
subst 3320 6 202 3328 3331
subst 3317 3276 141 3290 3332
mulS 202 1
law 3334
add0 3310
law 3336
subst 3315 3310 3316 3335 3337
subst 3315 3316 141 3333 3338
mp 3312 3313 3339
intro 3340
mp 3303 3309 3341
intro 3342
mp 3306 3307 3343
intro 3344
mp 3239 539 3345
intro 3346
mp 3241 3298 3347
intro 3348
dne 3349
mp 3239 539 3350
intro 3351
gen 3352
mp 211 3227 3353
intro 3354
dne 3355
intro 3356
mp 206 539 539
intro 3358
intro 3359
mp 214 539 3360
intro 3361
dne 3362
mp 206 3357 3363
mp 3221 539 3364
intro 3365
gen 3366
mp 217 539 3367
intro 3368
dne 3369
intro 3370
gen 3371
mp 3169 3210 3372
gen 3373
mp 220 3157 3374
intro 3375
gen 2106
mp 201 3376 3377
intro 3378
spec 171 1 539
mp 165 3380 3003
intro 3381
gen 3382
mp 196 3379 3383
intro 3384
= 142 17
imp 3386 76
all 3387
imp 3388 76
spec 154 5 539
= 318 17
imp 3391 76
all 3392
imp 3393 76
imp 90 2498
imp 3394 3395
= 296 17
imp 3397 76
all 3398
imp 3399 76
imp 90 2277
imp 3400 3401
all 3402
spec 107 6 539
spec 3403 1 3404
spec 3396 5 3405
imp 341 2498
imp 103 3407
spec 183 5 539
spec 3408 1 3409
mp 90 3410 539
mp 160 3411 539
mp 159 3406 3412
mp 177 3413 539
mp 3389 3390 3414
intro 3415
dne 3416
intro 3417
intro 3418
gen 3419
gen 3420
mp 188 3385 3421
intro 3422
mp 165 3380 539
= 296 94
imp 3425 76
all 3426
imp 3427 76
spec 3426 1 539
+ 295 5
= 3430 1
= 1 115
refl 117
law 3433
subst 3432 117 17 539 3434
subst 240 17 117 3435 2117
= 3430 110
+ 189 1612
+ 94 166
+ 109 6
= 1 3440
= 3440 1
+ 94 190
+ 189 5
+ 109 3444
= 3445 1
+ 189 95
+ 109 5
+ 189 3448
= 3449 190
spec 1576 1 1577
refl 3447
law 3452
subst 3450 95 1612 3451 3453
+ 109 190
+ 189 110
= 3455 3456
spec 1589 189 1590
spec 3457 1 3458
subst 3446 3447 3438 3454 3459
= 3440 110
= 6 1
+ 1 189
spec 15 1 539
spec 14 189 3464
+ 5 189
= 1 3466
= 3466 1
+ 1 0
s 3469
+ 5 0
s 3471
= 3472 166
add0 1
law 3474
refl 3470
law 3476
subst 3473 3469 1 3475 3477
addS 1 0
law 3479
subst 3468 3470 166 3478 3480
refl 3463
law 3482
subst 3467 3463 166 3481 3483
subst 3462 3463 190 3465 3484
refl 3439
law 3486
subst 3461 166 190 3485 3487
subst 3442 3443 3438 3460 3488
subst 3441 3439 3438 3489 3487
+ 189 94
+ 3491 1
+ 189 109
+ 3493 5
= 3494 1
+ 3493 1
= 3496 3456
+ 3444 1
+ 189 8
= 3498 3499
all 3500
spec 23 189 539
spec 3501 94 3502
spec 3497 1 3503
subst 3495 3447 3438 3454 3504
= 3430 13
= 295 1
+ 94 189
spec 1576 189 1577
+ 109 189
= 1 3510
= 3510 1
+ 94 0
s 3513
+ 109 0
s 3515
= 3516 166
add0 94
law 3518
refl 3514
law 3520
subst 3517 3513 94 3519 3521
addS 94 0
law 3523
subst 3512 3514 202 3522 3524
refl 3508
law 3526
subst 3511 3508 202 3525 3527
subst 3507 3508 3491 3509 3528
refl 318
law 3530
subst 3506 202 3491 3529 3531
subst 3431 3492 3438 3505 3532
subst 3431 3438 3439 3490 3533
subst 3437 166 5 3054 3534
subst 3431 117 17 3436 3535
mp 3391 3429 3536
intro 3537
mp 3428 539 3538
intro 3539
gen 3540
mp 169 3424 3541
intro 3542
dne 3543
mp 3394 539 3544
intro 3545
= 94 95
= 1 3513
+ 17 0
add0 17
law 3550
refl 3549
law 3552
subst 3548 3549 17 3551 3553
subst 3547 0 1 3001 3554
subst 1915 25 5 539 3555
mp 37 539 3556
intro 3557
dne 3558
mp 3394 539 3559
intro 3560
mp 165 3546 3561
intro 3562
dne 3563
mp 3394 539 3564
intro 3565
gen 3566
mp 89 539 3567
intro 3568
dne 3569
intro 3570
intro 3571
gen 3572
gen 3573
mp 184 3423 3574
intro 3575
imp 159 76
= 8 141
imp 3578 76
all 3579
imp 3580 76
imp 3577 3581
all 3582
imp 179 3583
all 3584
imp 84 76
= 8 0
imp 3587 76
all 3588
imp 3589 76
imp 3586 3590
all 3591
ind 179
mp 84 539 2105
intro 3594
dne 3595
intro 3596
gen 3597
mp 3592 3593 3598
= 25 202
imp 3600 76
all 3601
imp 3602 76
= 8 295
imp 3604 76
all 3605
imp 3606 76
spec 148 1 539
spec 147 17 3608
= 110 5
imp 3610 76
all 3611
imp 3612 76
imp 3613 76
imp 3614 2345
spec 3615 1 539
imp 3613 2299
spec 148 17 539
spec 3617 1 3618
mp 103 3619 539
subst 2277 166 5 3054 3620
mp 3394 539 3621
intro 3622
mp 2903 3616 3623
mp 2907 3609 3624
subst 3607 166 5 3054 3625
mp 3603 539 3626
intro 3627
gen 3628
mp 169 3424 3629
intro 3630
dne 3631
mp 3581 539 3632
intro 3633
= 8 202
imp 3635 76
all 3636
imp 3637 76
spec 84 6 539
subst 3638 0 1 3001 3639
mp 3581 539 3640
intro 3641
mp 165 3634 3642
intro 3643
dne 3644
intro 3645
gen 3646
intro 3647
gen 3648
mp 3585 3599 3649
mp 180 3576 3650
intro 3651
= 166 0
imp 3653 76
= 6 166
imp 3655 76
all 3656
imp 3657 76
imp 3654 3658
imp 171 3659
all 3660
= 0 0
imp 3662 76
= 0 166
imp 3664 76
all 3665
imp 3666 76
imp 3663 3667
ind 171
mp 3662 539 1831
intro 3670
dne 3671
intro 3672
mp 3668 3669 3673
= 166 166
spec 3656 1 539
refl 166
law 3677
mp 3675 3676 3678
intro 3679
intro 3680
intro 3681
gen 3682
mp 3661 3674 3683
mp 172 3652 3684
intro 3685
mp 159 3406 539
spec 92 1 539
spec 91 5 3688
subst 265 5 1 539 2996
mp 2230 3689 3690
mp 177 3687 3691
mp 3389 3390 3692
intro 3693
intro 3694
gen 3695
gen 3696
mp 163 3686 3697
intro 3698
nz 1
law 3700
+ 5 166
= 3702 3471
+ 1 6
= 3704 3469
= 6 0
imp 3705 3706
+ 1 141
= 3708 13
= 141 5
imp 3709 3710
all 3711
spec 46 166 539
spec 3712 0 3713
spec 3707 5 3714
+ 17 6
= 3716 1
+ 141 5
= 3718 1
= 1 3549
add0 5
law 3721
refl 3471
law 3723
subst 3720 3471 5 3722 3724
subst 3719 5 3471 3725 539
+ 189 13
= 1 3718
+ 189 17
+ 3729 5
= 3730 1
+ 189 18
= 3732 190
refl 3499
law 3734
subst 3733 8 13 1689 3735
+ 3729 1
+ 189 25
= 3737 3738
spec 3501 5 3502
spec 3739 1 3740
subst 3731 3499 3727 3736 3741
= 3718 13
spec 1687 189 1688
+ 17 189
= 1 3745
= 3745 1
s 3549
= 3748 166
refl 3472
law 3750
subst 3749 3471 5 3722 3751
addS 5 0
law 3753
subst 3747 3472 6 3752 3754
refl 3466
law 3756
subst 3746 3466 6 3755 3757
subst 3261 3466 3444 3744 3758
refl 7
law 3760
subst 3743 6 3444 3759 3761
subst 3719 3498 3727 3742 3762
subst 3728 7 3727 3763 3761
+ 5 190
+ 17 3444
= 3766 1
+ 17 190
= 3768 3738
+ 94 8
+ 5 95
= 3770 3771
all 3772
spec 34 5 539
spec 3773 189 3774
spec 3769 1 3775
subst 3767 3499 3727 3736 3776
= 3716 25
refl 3702
law 3779
subst 3778 166 190 3485 3780
subst 3717 3765 3727 3777 3781
subst 3717 3727 7 3764 3782
subst 3717 7 3471 3726 3783
mp 3703 3715 3784
mp 3653 3701 3785
mp 76 539 3786
intro 3787
gen 3788
mp 152 539 3789
intro 3790
dne 3791
intro 3792
gen 3793
mp 155 3699 3794
intro 3795
spec 2334 1 539
+ 202 5
= 3798 166
= 1 117
refl 25
law 3801
subst 3800 25 5 539 3802
subst 265 5 25 3803 2996
= 3798 1
+ 189 42
s 25
= 1 1278
= 1278 1
+ 42 189
+ 5 94
+ 3811 189
= 3812 1
+ 1 3729
= 3765 3499
spec 34 1 539
spec 33 189 3816
spec 3815 17 3817
+ 1 3745
+ 5 3508
= 3820 8
= 95 1612
spec 15 17 539
spec 3822 189 3823
refl 3819
law 3825
subst 3821 3745 3729 3824 3826
+ 3811 1
= 3828 3771
spec 23 1 539
spec 22 17 3830
spec 3829 189 3831
subst 3813 3819 3814 3827 3832
subst 3813 3814 3806 3818 3833
s 42
= 1 3812
+ 42 0
s 3837
+ 3811 0
s 3839
= 3840 166
add0 42
law 3842
refl 3838
law 3844
subst 3841 3837 42 3843 3845
addS 42 0
law 3847
subst 3813 3838 3835 3846 3848
refl 3810
law 3850
subst 3836 3810 3835 3849 3851
= 1278 166
spec 3822 1 3823
refl 3807
law 3855
subst 3853 25 42 3854 3856
subst 3809 3835 3810 3852 3857
subst 3809 3810 3806 3834 3858
subst 3808 3807 3806 3859 3856
+ 3491 5
= 3861 1
+ 189 117
= 3863 190
refl 3738
law 3865
subst 3864 25 42 3854 3866
= 3492 3447
spec 3501 17 3502
spec 3868 1 3869
subst 3862 3738 3806 3867 3870
= 3798 13
= 202 1
= 1 3508
= 3508 1
= 3514 166
refl 3748
law 3877
subst 3876 3549 17 3551 3878
addS 17 0
law 3880
subst 3875 3748 141 3879 3881
refl 3745
law 3883
subst 3874 3745 141 3882 3884
subst 3873 3745 3729 3824 3885
refl 142
law 3887
subst 3872 141 3729 3886 3888
subst 3805 3737 3806 3871 3889
subst 3805 3806 3807 3860 3890
subst 3799 25 5 3804 3891
mp 143 3797 3892
intro 3893
mp 2336 539 3894
intro 3895
gen 3896
mp 89 539 3897
intro 3898
dne 3899
intro 3900
gen 3901
gen 3902
mp 149 3796 3903
intro 3904
= 2172 128
imp 3906 76
all 3907
imp 3908 76
= 777 2171
imp 3910 76
all 3911
imp 3912 76
* 5 94
+ 3914 1358
+ 2171 3915
= 3916 128
spec 3911 3915 539
* 17 109
+ 3919 57
+ 776 3920
= 3921 2499
+ 297 5
+ 408 17
= 1 3924
refl 3923
law 3926
subst 3925 3923 109 539 3927
subst 1763 109 3923 3928 2466
* 3924 5
+ 3919 3930
+ 776 3931
* 3924 1
= 3932 3933
= 1 3448
refl 95
law 3936
subst 3935 95 17 539 3937
subst 240 17 95 3938 2117
= 3932 1
* 94 297
+ 3914 3941
+ 1614 3942
+ 57 3943
* 3923 95
* 3924 3448
= 1 3946
= 3946 1
+ 5 297
* 3949 1612
+ 17 408
+ 5 109
* 3951 3952
= 3953 1
+ 57 3914
+ 1614 3941
+ 3955 3956
* 5 17
+ 3958 3919
* 5 408
* 109 408
+ 3960 3961
+ 3959 3962
= 3963 1
+ 3914 3956
+ 57 3965
+ 3919 3962
+ 3958 3967
+ 3958 1
= 3968 3969
+ 3960 1
+ 3919 3971
+ 3919 1
+ 3960 3973
= 3972 3974
+ 3941 8
+ 3941 1
+ 5 3977
= 3976 3978
all 3979
spec 34 3914 539
spec 3980 1614 3981
spec 3975 3941 3982
refl 3966
law 3984
subst 3970 3965 3943 3983 3985
+ 3959 1
+ 3958 3973
= 3987 3988
* 17 94
+ 3990 5
+ 3991 1
+ 3990 8
= 3992 3993
all 3994
spec 23 57 539
spec 3995 3914 3996
spec 3989 3956 3997
subst 3964 3966 3944 3986 3998
* 5 1612
* 297 1612
+ 4000 4001
* 17 3952
* 408 3952
+ 4003 4004
= 4005 1
+ 3955 4001
+ 3959 4004
= 4008 3987
= 4004 1
+ 419 2171
+ 1399 776
= 4012 1
+ 1614 2171
+ 3960 776
= 4015 3971
* 1 408
= 549 4017
spec 59 297 539
spec 4018 94 4019
refl 4014
law 4021
subst 4016 2171 3941 4020 4022
+ 1 776
= 4012 4024
spec 4018 1 4019
refl 4011
law 4027
subst 4025 419 1614 4026 4028
subst 4013 4014 3956 4023 4029
+ 632 813
= 947 4031
all 4032
spec 67 297 539
spec 4033 1 4034
spec 1680 94 4035
subst 4010 4011 3956 4030 4036
refl 4007
law 4038
subst 4009 4001 3956 4037 4039
+ 1 4004
= 4005 4041
= 4003 1
+ 52 3914
+ 62 3919
+ 1 3919
= 4045 4046
= 63 1861
spec 59 5 539
spec 4048 1 4049
refl 4044
law 4051
subst 4047 52 57 4050 4052
* 94 8
+ 130 246
= 4054 4055
all 4056
spec 67 5 539
spec 4057 1 4058
spec 65 94 4059
subst 4043 4044 3955 4053 4060
refl 4002
law 4062
subst 4042 4000 3955 4061 4063
subst 4006 4007 3957 4040 4064
* 3951 1
+ 63 549
= 4066 4067
* 117 1
+ 246 52
= 4069 4070
all 4071
spec 73 5 539
spec 4072 297 4073
spec 4068 1612 4074
subst 3954 4002 3957 4065 4075
subst 3954 3957 3944 3999 4076
* 3949 95
* 3951 3448
= 4079 4066
refl 4078
law 4081
subst 4080 95 1612 3451 4082
* 1 3448
= 3946 4084
+ 1 408
= 2320 4086
spec 15 297 539
spec 4087 5 4088
refl 3945
law 4090
subst 4085 3923 3949 4089 4091
subst 3948 4078 3950 4083 4092
subst 3948 3950 3944 4077 4093
subst 3947 3945 3944 4094 4091
+ 1614 3914
+ 57 4096
+ 3941 4097
+ 3960 3919
+ 3958 4099
+ 3961 4100
= 4101 1
+ 3941 4096
+ 57 4103
+ 3961 4099
+ 3958 4105
= 4106 3969
= 4105 1
+ 3941 3914
+ 1614 4109
+ 3961 3919
+ 3960 4111
= 4112 3971
+ 3961 1
+ 1 3961
= 4114 4115
spec 15 3941 539
spec 4116 3914 4117
refl 4110
law 4119
subst 4113 4109 3942 4118 4120
+ 3961 3971
+ 3960 4114
= 4122 4123
* 297 421
+ 4125 8
+ 4125 1
+ 5 4127
= 4126 4128
all 4129
spec 34 3941 539
spec 4130 1614 4131
spec 4124 3914 4132
subst 4108 4110 3943 4121 4133
refl 4104
law 4135
subst 4107 4103 3943 4134 4136
+ 3961 3969
+ 3958 4114
= 4138 4139
spec 4130 57 4131
spec 4140 4096 4141
subst 4102 4104 3944 4137 4142
* 3923 1
+ 3914 4144
+ 3941 4145
+ 3961 3931
= 4147 4114
= 3931 1
+ 57 1614
+ 3914 4150
+ 3958 3960
+ 3919 4152
= 4153 1
+ 3914 1614
+ 57 4155
+ 3919 3960
+ 3958 4157
= 4158 3969
= 3973 4046
spec 15 3914 539
spec 4160 1614 4161
refl 4156
law 4163
subst 4159 4155 4096 4162 4164
+ 3919 3969
= 4166 3988
spec 3980 57 3981
spec 4167 1614 4168
subst 4154 4156 4097 4165 4169
= 3931 3973
= 3930 1
* 3949 1
* 3951 5
= 4174 1
+ 52 419
+ 62 1399
= 4177 1
+ 57 419
+ 3958 1399
= 4180 3969
refl 4179
law 4182
subst 4181 419 1614 4026 4183
+ 1 1399
= 4177 4185
refl 4176
law 4187
subst 4186 52 57 4050 4188
subst 4178 4179 4150 4184 4189
spec 4068 1 4074
subst 4175 4176 4150 4190 4191
= 3930 57
refl 4144
law 4194
subst 4193 3923 3949 4089 4195
subst 4172 4173 4150 4192 4196
refl 4145
law 4198
subst 4171 4144 4150 4197 4199
subst 4149 4151 4097 4170 4200
refl 4146
law 4202
subst 4148 4145 4097 4201 4203
+ 1 3931
= 3932 4205
+ 2171 4145
refl 4207
law 4208
subst 4206 2171 3941 4020 4209
subst 3940 4146 4098 4204 4210
subst 3940 4098 3944 4143 4211
subst 3940 3944 3945 4095 4212
subst 3934 95 17 3939 4213
subst 3922 3923 109 3929 4214
mp 3917 3918 4215
intro 4216
mp 3913 539 4217
intro 4218
gen 4219
mp 98 539 4220
intro 4221
dne 4222
mp 3909 539 4223
intro 4224
gen 4225
mp 113 539 4226
intro 4227
dne 4228
intro 4229
intro 4230
gen 4231
gen 4232
gen 4233
gen 4234
mp 140 3905 4235
intro 4236
+ 1034 1
= 4238 115
imp 4239 76
all 4240
imp 4241 76
+ 408 109
+ 4243 1
= 4244 1034
imp 4245 76
all 4246
imp 4247 76
+ 1034 8
= 4249 115
spec 4246 8 539
+ 4243 18
= 4252 1612
+ 3924 1
= 4252 4254
= 4252 1
+ 94 297
+ 5 4257
+ 1 4258
+ 3923 95
+ 3924 3448
= 1 4261
= 4261 1
+ 3949 1612
+ 3951 3952
= 4265 1
+ 1 4257
+ 5 4267
spec 3773 1 3774
spec 32 4257 4269
+ 297 1612
+ 5 4271
+ 408 3952
+ 17 4273
= 4274 25
= 4273 1
+ 1 1034
+ 5 4243
= 4278 8
spec 4087 94 4088
refl 4277
law 4281
subst 4279 1034 4257 4280 4282
+ 408 8
+ 5 2320
= 4284 4285
+ 421 8
+ 5 1367
= 4287 4288
all 4289
spec 34 297 539
spec 4290 1 4291
spec 4286 94 4292
subst 4276 4277 4267 4283 4293
refl 4272
law 4295
subst 4275 4271 4267 4294 4296
+ 3951 1
+ 17 2320
= 4298 4299
+ 117 1
= 4301 3770
all 4302
spec 23 5 539
spec 4303 297 4304
spec 4300 1612 4305
subst 4266 4272 4268 4297 4306
subst 4266 4268 4259 4270 4307
+ 3949 95
+ 3951 3448
= 4310 4298
refl 4309
law 4312
subst 4311 95 1612 3451 4313
+ 1 3448
= 4261 4315
refl 4260
law 4317
subst 4316 3923 3949 4089 4318
subst 4263 4309 4264 4314 4319
subst 4263 4264 4259 4308 4320
subst 4262 4260 4259 4321 4318
+ 4257 13
+ 109 408
+ 4324 1657
= 4325 1
+ 1 3949
+ 94 4327
+ 5 3951
+ 109 4329
= 4330 1
+ 94 3949
+ 1 4332
+ 109 3951
+ 5 4334
= 4335 8
+ 109 25
+ 17 110
= 4337 4338
spec 1589 5 1590
spec 4339 297 4340
refl 4333
law 4342
subst 4336 4332 4258 4341 4343
+ 109 8
+ 5 110
= 4345 4346
spec 1589 1 1590
spec 4347 3949 4348
subst 4331 4333 4259 4344 4349
+ 297 13
+ 94 4351
+ 408 1657
+ 109 4353
= 4354 110
= 4353 1
+ 1 3923
+ 5 3924
= 4358 8
refl 4357
law 4360
subst 4359 3923 3949 4089 4361
spec 4286 5 4292
subst 4356 4357 4327 4362 4363
refl 4352
law 4365
subst 4355 4351 4327 4364 4366
+ 4324 1
+ 109 2320
= 4368 4369
+ 3923 1
= 4371 1585
all 4372
spec 23 94 539
spec 4373 297 4374
spec 4370 13 4375
subst 4326 4352 4328 4367 4376
subst 4326 4328 4259 4350 4377
+ 4257 8
+ 4324 18
= 4380 4368
refl 4379
law 4382
subst 4381 8 13 1689 4383
+ 1 18
= 4252 4385
refl 4249
law 4387
subst 4386 1034 4257 4280 4388
subst 4256 4379 4323 4384 4389
subst 4256 4323 4259 4378 4390
subst 4256 4259 4260 4322 4391
subst 4255 95 17 3939 4392
subst 4253 3923 109 3929 4393
mp 4250 4251 4394
intro 4395
mp 4248 539 4396
intro 4397
gen 4398
mp 98 539 4399
intro 4400
dne 4401
mp 4242 539 4402
intro 4403
gen 4404
mp 113 539 4405
intro 4406
dne 4407
intro 4408
intro 4409
gen 4410
gen 4411
gen 4412
gen 4413
mp 127 4237 4414
intro 4415
= 110 17
imp 4417 76
all 4418
imp 4419 76
= 4345 17
spec 2317 8 539
+ 297 18
= 4423 1
= 4423 13
+ 297 17
= 1 4426
refl 3448
law 4428
subst 4427 3448 94 539 4429
refl 94
law 4431
subst 1735 94 3448 4430 4432
+ 1 3952
+ 3448 1
+ 4426 5
= 1 4436
= 4436 1
+ 3952 1
+ 17 297
+ 4440 5
= 4441 1
+ 5 1575
spec 32 109 4269
+ 17 3923
= 4445 25
= 1586 2455
spec 15 109 539
spec 4447 1 4448
refl 4346
law 4450
subst 4446 110 1575 4449 4451
+ 4440 1
+ 17 1586
= 4453 4454
spec 4303 109 4304
spec 4455 1 4456
subst 4442 4346 4443 4452 4457
subst 4442 4443 4434 4444 4458
= 4436 13
spec 4447 5 4448
refl 4435
law 4462
subst 4460 3448 3952 4461 4463
subst 4438 4439 4434 4459 4464
subst 4437 4435 4434 4465 4463
+ 109 13
+ 297 1657
= 4468 1
+ 5 4426
= 4470 8
refl 4315
law 4472
subst 4471 3448 3952 4461 4473
all 4286
spec 34 109 539
spec 4475 1 4476
spec 1588 5 4477
subst 4469 4315 4434 4474 4478
= 4423 1586
refl 4345
law 4481
subst 4480 8 13 1689 4482
subst 4424 4467 4434 4479 4483
subst 4424 4434 4435 4466 4484
subst 4425 3448 94 4433 4485
subst 4424 95 17 3939 4486
mp 4421 4422 4487
intro 4488
mp 2319 539 4489
intro 4490
gen 4491
mp 98 539 4492
intro 4493
dne 4494
mp 4420 539 4495
intro 4496
gen 4497
mp 98 539 4498
intro 4499
dne 4500
intro 4501
intro 4502
gen 4503
gen 4504
gen 4505
mp 108 4416 4506
intro 4507
= 3471 1
spec 88 0 539
= 3549 1
subst 4511 5 1 539 3722
mp 4509 4510 4512
intro 4513
intro 4514
gen 4515
gen 4516
mp 93 4508 4517
intro 4518
spec 82 1 539
mp 3 4520 1856
intro 4521
gen 4522
mp 85 4519 4523
intro 4524
= 3469 1
spec 77 0 539
mp 4526 4527 3475
intro 4528
gen 4529
mp 80 4525 4530
intro 4531
* 487 5
= 4533 1
* 1 18
* 5 487
= 4536 1
+ 1861 57
+ 3914 3958
= 4539 1
+ 63 57
+ 130 3958
= 4542 371
spec 59 1 539
spec 58 5 4544
refl 4541
law 4546
subst 4543 57 52 4545 4547
+ 1 3958
= 4539 4549
spec 58 17 4544
refl 4538
law 4552
subst 4550 1861 63 4551 4553
subst 4540 4541 70 4548 4554
* 5 95
+ 3914 52
= 4556 4557
spec 67 1 539
spec 66 17 4559
spec 4558 5 4560
subst 4537 4538 70 4555 4561
* 487 1
* 1 487
= 4563 4564
spec 59 18 539
spec 4565 1 4566
subst 4534 4535 70 4562 4567
gen 4568
gen 4569
gen 4570
mp 74 4532 4571
intro 4572
* 17 3702
* 17 166
+ 62 4575
= 4574 4576
imp 65 4577
all 4578
* 5 3469
* 5 0
+ 52 4581
= 4580 4582
ind 65
* 17 3471
= 4585 1
= 62 1
+ 52 0
+ 62 0
= 4589 225
* 17 0
= 1 4591
mul0 5
law 4593
refl 4581
law 4595
subst 4592 4581 0 4594 4596
refl 4588
law 4598
subst 4590 0 4581 4597 4599
= 1 4589
add0 52
law 4602
subst 4601 4588 52 4603 4599
subst 4587 4588 4582 4600 4604
= 4585 63
refl 4580
law 4607
subst 4606 3469 1 3475 4608
subst 4586 52 4582 4605 4609
mp 4583 4584 4610
* 94 3716
= 4612 1
* 17 9
* 94 566
= 4615 1
+ 61 17
* 94 18
+ 4618 94
= 4619 1
+ 64 17
+ 357 130
+ 4622 94
= 4623 1
+ 63 17
+ 62 4625
+ 130 94
+ 357 4627
= 4628 358
* 94 6
= 1 4630
mulS 17 1
law 4632
refl 4575
law 4634
subst 4631 4575 4625 4633 4635
refl 4626
law 4637
subst 4629 4625 4575 4636 4638
+ 4622 1
+ 357 371
= 4640 4641
+ 1923 1
+ 323 8
= 4643 4644
all 4645
spec 23 62 539
spec 4646 63 4647
spec 4642 17 4648
subst 4624 4626 4576 4639 4649
= 4619 1612
refl 4617
law 4652
subst 4651 61 64 539 4653
subst 4620 4621 4576 4650 4654
mulS 17 8
law 4656
subst 4616 4617 4576 4655 4657
= 4612 246
addS 5 1
law 4660
refl 4574
law 4662
subst 4659 3702 9 4661 4663
subst 4613 4614 4576 4658 4664
intro 4665
gen 4666
mp 4579 4611 4667
gen 4668
gen 4669
mp 68 4573 4670
intro 4671
* 5 166
* 166 5
= 4673 4674
imp 58 4675
all 4676
* 1 0
= 4678 48
ind 58
= 4581 1
= 1 1859
spec 49 1 539
refl 48
law 4684
subst 4682 48 0 4683 4685
mul0 1
law 4687
subst 4681 0 48 4686 4688
mp 4679 4680 4689
* 17 6
= 4691 1
+ 52 5
+ 62 17
= 4694 1
+ 57 5
* 6 17
= 1 4697
spec 55 1 539
spec 54 5 4699
refl 4674
law 4701
subst 4698 4674 4696 4700 4702
= 4694 42
refl 4693
law 4705
subst 4704 52 57 539 4706
subst 4695 4696 4674 4703 4707
mulS 5 1
law 4709
subst 4692 4693 4674 4708 4710
intro 4711
gen 4712
mp 4677 4690 4713
gen 4714
mp 60 4672 4715
intro 4716
* 6 166
+ 4673 166
= 4718 4719
imp 54 4720
all 4721
+ 4678 0
= 3192 4723
ind 54
= 3196 1
+ 4581 0
= 1 4727
add0 4678
law 4729
refl 4723
law 4731
subst 4728 4723 4678 4730 4732
= 1 4581
refl 4678
law 4735
subst 4734 4678 0 4688 4736
subst 1822 4678 4723 4733 4737
subst 4726 0 4723 4738 3200
mp 4724 4725 4739
* 141 6
= 4741 1
+ 2353 141
= 4743 1
+ 53 6
+ 62 5
+ 4746 141
= 4747 1
+ 53 5
s 4749
+ 4746 17
s 4751
= 4752 1
+ 4693 1
s 4754
+ 4694 5
s 4756
= 4757 1
+ 4693 166
+ 4694 6
= 4760 3704
= 1 4691
refl 4673
law 4763
subst 4762 4673 4693 4710 4764
refl 4759
law 4766
subst 4761 4693 4673 4765 4767
= 1 4760
addS 4693 1
law 4770
subst 4769 4759 4755 4771 4767
subst 4758 4759 4719 4768 4772
= 4752 166
+ 4746 1
+ 225 5
= 4775 4776
+ 1847 1
+ 358 5
= 4778 4779
all 4780
spec 29 52 539
spec 4781 1 4782
spec 4777 5 4783
refl 4750
law 4785
subst 4774 4749 4754 4784 4786
subst 4753 4755 4719 4773 4787
addS 53 5
law 4789
subst 4748 4750 4719 4788 4790
= 4743 3708
subst 4792 51 53 539 3331
subst 4744 4745 4719 4791 4793
mulS 6 1
law 4795
subst 4742 3329 4719 4794 4796
intro 4797
gen 4798
mp 4722 4740 4799
gen 4800
mp 56 4717 4801
intro 4802
* 0 166
= 4804 0
imp 49 4805
all 4806
* 0 0
= 4808 0
ind 49
mul0 0
law 4811
mp 4809 4810 4812
* 0 6
= 4814 1
+ 48 0
+ 1859 0
= 4817 1
add0 48
law 4819
subst 4818 48 0 539 4820
mulS 0 1
law 4822
subst 4815 4816 0 4821 4823
intro 4824
gen 4825
mp 4807 4813 4826
mp 50 4803 4827
intro 4828
= 95 25
imp 4830 2169
= 110 8
imp 4832 1937
all 4833
spec 40 17 539
spec 4834 5 4835
spec 4831 1 4836
= 117 1
= 3811 1
spec 14 5 3464
subst 4839 13 8 4840 539
subst 4838 42 8 4841 3854
mp 36 4837 4842
intro 4843
gen 4844
gen 4845
gen 4846
mp 47 4829 4847
intro 4848
+ 17 166
= 4850 3702
imp 4851 37
imp 38 4852
all 4853
= 3471 3469
imp 4855 86
ind 38
subst 4511 3469 1 3475 539
subst 340 3471 1 4858 3725
intro 4859
mp 4856 4857 4860
= 3807 9
inj 25 8
law 4863
+ 94 6
= 4865 1
subst 4866 3702 9 4661 539
= 1 4865
addS 17 1
law 4869
refl 4850
law 4871
subst 4868 4850 3807 4870 4872
subst 3809 4850 9 4867 4873
mp 4862 4864 4874
mp 36 539 4875
intro 4876
intro 4877
gen 4878
mp 4854 4861 4879
gen 4880
gen 4881
mp 41 4849 4882
intro 4883
+ 94 18
= 4885 1
+ 487 5
= 4887 1
+ 1657 1
+ 1537 1
+ 17 95
= 4890 4891
spec 4303 17 4304
spec 4892 1 4893
= 4887 13
spec 3822 5 3823
refl 19
law 4897
subst 4895 18 1657 4896 4898
subst 4888 4889 31 4894 4899
= 1 4887
+ 487 1
+ 94 25
= 4902 4903
= 4435 4345
all 4905
spec 23 17 539
spec 4906 5 4907
spec 4904 1 4908
subst 4901 19 20 4909 4898
subst 4886 19 31 4900 4910
gen 4911
gen 4912
gen 4913
mp 35 4884 4914
intro 4915
+ 17 13
+ 117 17
= 1 4918
spec 4906 1 4907
spec 4302 5 4920
refl 26
law 4922
subst 4919 26 4917 4921 4923
= 4885 95
refl 20
law 4926
subst 4925 8 13 1689 4927
subst 4886 4917 26 4924 4928
subst 4888 20 26 4929 4909
gen 4930
gen 4931
gen 4932
mp 30 4916 4933
intro 4934
+ 18 166
+ 17 3702
= 4936 4937
imp 21 4938
all 4939
+ 8 0
+ 5 3469
= 4941 4942
ind 21
+ 18 0
= 4945 1
= 18 25
= 1 3471
refl 3469
law 4949
subst 4948 3469 1 3475 4950
refl 8
law 4952
subst 4947 1 3469 4951 4953
add0 8
law 4955
subst 4946 8 4942 4954 4956
mp 4943 4944 4957
+ 487 6
= 4959 1
s 19
s 4887
= 4962 1
s 20
s 4885
= 4965 1
+ 17 9
+ 94 566
= 4968 95
= 1 3716
subst 4970 3702 9 4661 3780
refl 4967
law 4972
subst 4969 9 3702 4971 4973
= 1 4968
addS 17 8
law 4976
subst 4975 4967 4964 4977 4973
subst 4966 4967 4937 4974 4978
= 4962 166
refl 4961
law 4981
subst 4980 19 20 539 4982
subst 4963 4964 4937 4979 4983
addS 18 1
law 4985
subst 4960 4961 4937 4984 4986
intro 4987
gen 4988
mp 4940 4958 4989
gen 4990
gen 4991
mp 24 4935 4992
intro 4993
+ 166 5
= 3702 4995
imp 14 4996
all 4997
= 3469 2
ind 14
+ 0 5
= 1 5001
refl 2
law 5003
subst 5002 2 1 1856 5004
subst 4509 1 2 5005 3475
mp 4999 5000 5006
= 566 1
s 13
+ 6 17
= 1 5010
spec 11 1 539
spec 10 5 5012
refl 4995
law 5014
subst 5011 4995 5009 5013 5015
= 566 166
refl 9
law 5018
subst 5017 8 13 539 5019
subst 5008 5009 4995 5016 5020
subst 3717 9 4995 5021 4661
intro 5022
gen 5023
mp 4998 5007 5024
gen 5025
mp 16 4994 5026
intro 5027
+ 6 166
s 3702
= 5029 5030
imp 10 5031
all 5032
+ 166 0
= 5034 3470
ind 10
+ 6 0
= 5037 1
subst 3655 1 3469 4951 3678
add0 166
law 5040
subst 5038 166 3470 5039 5041
mp 5035 5036 5042
+ 141 6
= 5044 1
s 7
s 3718
= 5047 1
s 9
s 566
= 5050 166
refl 5049
law 5052
subst 5051 9 3702 4971 5053
= 5047 166
refl 5046
law 5056
subst 5055 7 9 539 5057
subst 5048 5049 5030 5054 5058
addS 6 1
law 5060
subst 5045 5046 5030 5059 5061
intro 5062
gen 5063
mp 5033 5043 5064
gen 5065
mp 12 5028 5066
intro 5067
+ 0 166
= 5069 166
imp 3 5070
all 5071
+ 0 0
= 5073 0
ind 3
add0 0
law 5076
mp 5074 5075 5077
+ 0 6
= 5079 1
s 2
s 5001
= 5082 166
refl 5081
law 5084
subst 5083 2 1 539 5085
addS 0 1
law 5087
subst 5080 5081 166 5086 5088
intro 5089
gen 5090
mp 5072 5078 5091
mp 4 5068 5092"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 20
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 6
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 20 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 6 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (∀ n4 : Nat, (((((n2 = 0) → (n3 = n0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n2) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n2) → False)) → False) → (((∀ n5 : Nat, ((((n2 * n5) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n2 = 0) → (n4 = n1)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n2) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → (((∀ n5 : Nat, ((((n2 * n5) + n4) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ (n3 + n4)) + n5) = n2) → False)) → False))))) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n2 = 0) → (n3 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → ((((n2 * n3) + n6) = (n0 + n1)) → False)) → False) → False)) → False)) → False)) → False) → (((((n2 = 0) → (n4 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → ((((n2 * n4) + n6) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n2 = 0) → (n5 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → ((((n2 * n5) + n6) = n1) → False)) → False) → False)) → False)) → False)) → False) → (n3 = (n4 + n5)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (∀ n4 : Nat, ((((n2 = 0) → (n3 = n0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n2)) → ((∃ n5 : Nat, (((Nat.succ n3) + n5) = n2)) ∧ (∃ n5 : Nat, (((n2 * n5) + n3) = n0))))) → ((((n2 = 0) → (n4 = n1)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n2)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) ∧ (∃ n5 : Nat, (((n2 * n5) + n4) = n1))))) → (∃ n5 : Nat, (((Nat.succ (n3 + n4)) + n5) = n2)))))) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((n2 = 0) → (n3 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) ∧ (((n2 * n3) + n6) = (n0 + n1)))))) → ((((n2 = 0) → (n4 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) ∧ (((n2 * n4) + n6) = n0))))) → ((((n2 = 0) → (n5 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) ∧ (((n2 * n5) + n6) = n1))))) → (n3 = (n4 + n5)))))))))))) :=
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
