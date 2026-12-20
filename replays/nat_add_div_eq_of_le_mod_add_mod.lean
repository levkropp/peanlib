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
+ 10 8
+ 0 3
= 56 57
imp 58 12
all 59
imp 60 12
imp 55 61
imp 35 62
all 63
all 64
= 9 3
imp 66 12
all 67
imp 68 12
= 10 1
imp 70 2
= 9 4
imp 72 12
all 73
imp 74 12
= 39 24
imp 76 12
all 77
imp 78 12
* 4 10
+ 80 8
v n6
+ 82 24
= 81 83
imp 84 12
imp 79 85
imp 86 12
imp 87 12
all 88
imp 89 12
imp 75 90
imp 91 12
imp 71 92
imp 93 12
= 3 1
imp 70 95
* 4 0
+ 97 8
= 98 82
imp 99 12
imp 79 100
imp 101 12
imp 102 12
all 103
imp 104 12
imp 75 105
imp 106 12
imp 96 107
imp 108 12
= 8 1
imp 70 110
* 4 3
+ 112 8
= 113 24
imp 114 12
imp 79 115
imp 116 12
imp 117 12
all 118
imp 119 12
imp 75 120
imp 121 12
imp 111 122
imp 123 12
+ 3 8
+ 125 7
= 0 126
imp 124 127
imp 109 128
imp 94 129
all 130
all 131
all 132
imp 69 133
imp 65 134
all 135
all 136
all 137"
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
= 8 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 2 5
imp 85 80
all 86
imp 87 80
all 88
= 8 6
imp 90 80
all 91
imp 92 80
all 93
= 5 1
= 25 5
imp 96 80
all 97
imp 98 80
imp 95 99
all 100
all 101
v n3
+ 103 1
= 104 17
imp 105 80
all 106
imp 107 80
= 104 5
imp 109 80
all 110
imp 111 80
imp 99 112
imp 108 113
all 114
all 115
all 116
v n4
+ 118 1
= 119 103
imp 120 80
all 121
imp 122 80
+ 118 17
+ 124 1
+ 103 5
= 125 126
imp 127 80
all 128
imp 129 80
imp 99 130
imp 123 131
all 132
all 133
all 134
all 135
* 118 17
+ 137 1
* 103 5
= 138 139
imp 140 80
all 141
imp 142 80
imp 99 143
imp 123 144
all 145
all 146
all 147
all 148
+ 126 1
= 150 18
imp 151 80
all 152
imp 153 80
imp 154 108
all 155
all 156
all 157
s 17
+ 159 1
= 160 6
imp 161 80
all 162
imp 163 80
imp 99 164
all 165
all 166
= 7 5
imp 168 80
all 169
imp 170 80
imp 171 80
all 172
= 160 5
imp 174 80
all 175
imp 176 80
imp 95 80
imp 177 178
all 179
all 180
= 1 0
imp 182 80
s 1
= 5 184
imp 185 80
all 186
imp 187 80
imp 183 188
all 189
imp 99 80
= 8 17
imp 192 80
all 193
imp 194 80
imp 191 195
all 196
all 197
imp 178 177
imp 99 199
all 200
all 201
imp 195 95
imp 99 203
all 204
all 205
+ 51 1
= 207 5
imp 208 80
all 209
imp 210 80
imp 211 188
all 212
= 207 6
imp 214 80
all 215
imp 216 80
all 217
s 103
= 7 219
imp 220 80
all 221
imp 222 80
* 219 1
+ 224 5
= 225 17
imp 226 80
all 227
imp 228 80
imp 229 80
imp 223 230
imp 231 80
imp 232 80
all 233
imp 234 80
all 235
all 236
= 7 103
imp 238 80
all 239
imp 240 80
+ 66 1
= 242 103
imp 243 80
imp 241 244
imp 245 80
imp 246 80
all 247
imp 248 80
imp 249 80
all 250
imp 251 80
imp 211 252
all 253
all 254
= 17 0
= 1 103
imp 256 257
= 207 103
imp 259 80
all 260
imp 261 80
* 103 1
+ 263 5
= 264 118
imp 265 80
all 266
imp 267 80
imp 268 80
imp 241 269
imp 270 80
imp 262 271
imp 272 80
imp 258 273
imp 274 80
imp 246 275
all 276
all 277
all 278
all 279
= 5 0
= 1 17
imp 281 282
= 207 17
imp 284 80
all 285
imp 286 80
= 7 17
imp 288 80
all 289
imp 290 80
+ 67 5
= 292 103
imp 293 80
all 294
imp 295 80
imp 296 80
imp 291 297
imp 298 80
imp 287 299
imp 300 80
imp 283 301
imp 302 80
imp 303 80
all 304
imp 305 80
all 306
all 307
imp 191 291
all 309
all 310
s 118
+ 312 1
v n5
s 314
= 313 315
imp 316 80
all 317
imp 318 80
* 312 5
+ 320 103
= 321 314
* 312 1
+ 323 17
= 324 314
imp 325 195
imp 322 326
imp 319 327
all 328
all 329
all 330
all 331
all 332
all 333
+ 219 1
= 335 314
imp 336 80
all 337
imp 338 80
* 118 103
+ 340 17
= 341 314
imp 342 80
imp 339 343
imp 344 80
= 7 314
imp 346 80
all 347
imp 348 80
* 118 5
+ 350 1
= 351 314
imp 352 80
imp 349 353
imp 354 80
= 103 5
= 17 1
imp 357 80
imp 356 358
imp 359 80
imp 355 360
imp 345 361
all 362
all 363
all 364
all 365
all 366
all 367
imp 256 281
= 7 118
imp 370 80
all 371
imp 372 80
* 103 17
+ 374 1
= 375 118
imp 376 80
imp 373 377
imp 378 80
imp 379 80
all 380
imp 381 80
imp 262 382
imp 383 80
imp 369 384
imp 385 80
imp 256 182
+ 139 1
= 388 118
imp 389 80
imp 373 390
imp 391 80
imp 392 80
all 393
imp 394 80
imp 262 395
imp 396 80
imp 387 397
imp 398 80
imp 399 95
imp 386 400
all 401
all 402
all 403
all 404
imp 246 386
all 406
all 407
all 408
all 409
s 126
+ 411 1
= 412 18
imp 413 80
all 414
imp 415 80
= 335 17
imp 417 80
all 418
imp 419 80
imp 416 420
all 421
all 422
all 423
= 313 103
imp 425 80
all 426
imp 427 80
s 124
+ 429 1
= 430 126
imp 431 80
all 432
imp 433 80
imp 99 434
imp 428 435
all 436
all 437
all 438
all 439
imp 275 246
imp 386 441
imp 262 442
all 443
all 444
all 445
all 446
imp 275 243
imp 386 448
all 449
all 450
all 451
all 452
= 314 0
v n7
= 118 455
imp 454 456
v n6
= 207 458
imp 459 80
all 460
imp 461 80
+ 315 1
= 463 458
imp 464 80
all 465
imp 466 80
* 458 1
+ 468 314
v n8
= 469 470
imp 471 80
all 472
imp 473 80
imp 474 80
imp 467 475
imp 476 80
imp 462 477
imp 478 80
imp 457 479
imp 480 80
= 103 458
imp 454 482
= 313 458
imp 484 80
all 485
imp 486 80
+ 468 118
= 488 455
imp 489 80
all 490
imp 491 80
imp 492 80
imp 487 493
imp 494 80
imp 462 495
imp 496 80
imp 483 497
imp 498 80
imp 454 256
= 7 455
imp 501 80
all 502
imp 503 80
* 458 103
+ 505 1
= 506 470
imp 507 80
imp 504 508
imp 509 80
imp 510 80
all 511
imp 512 80
imp 462 513
imp 514 80
imp 500 515
imp 516 80
imp 454 281
* 458 17
+ 519 1
= 520 455
imp 521 80
imp 504 522
imp 523 80
imp 524 80
all 525
imp 526 80
imp 462 527
imp 528 80
imp 518 529
imp 530 80
+ 314 1
+ 118 103
= 532 533
= 7 458
imp 535 80
all 536
imp 537 80
+ 18 51
* 314 539
+ 540 1
+ 455 458
= 541 542
imp 543 80
imp 538 544
imp 545 80
imp 534 546
imp 462 547
imp 531 548
imp 517 549
imp 499 550
imp 481 551
all 552
all 553
all 554
all 555
all 556
all 557
all 558
all 559
= 118 0
= 1 458
imp 561 562
= 207 314
imp 564 80
all 565
imp 566 80
* 314 1
+ 568 5
= 569 455
imp 570 80
all 571
imp 572 80
imp 573 80
imp 349 574
imp 575 80
imp 567 576
imp 577 80
imp 563 578
imp 579 80
imp 580 80
all 581
= 1 455
imp 281 583
= 292 470
imp 585 80
all 586
imp 587 80
imp 588 80
imp 291 589
imp 590 80
imp 287 591
imp 592 80
imp 584 593
imp 594 80
imp 595 80
all 596
imp 597 80
hyp
spec 307 314 599
spec 598 103 600
= 103 539
imp 454 562
+ 468 5
= 604 455
imp 605 80
all 606
imp 607 80
imp 608 80
imp 538 609
imp 610 80
imp 462 611
imp 612 80
imp 603 613
imp 614 80
imp 615 80
all 616
spec 598 118 600
+ 103 17
+ 619 51
= 118 620
+ 458 1
= 622 18
imp 623 80
all 624
imp 625 80
+ 533 51
= 314 627
= 458 0
= 627 0
imp 629 630
= 207 455
imp 632 80
all 633
imp 634 80
= 7 470
imp 636 80
all 637
imp 638 80
+ 314 118
+ 640 51
* 455 641
+ 642 1
v n9
+ 644 470
= 643 645
imp 646 80
imp 639 647
imp 648 80
imp 649 80
all 650
imp 651 80
imp 635 652
imp 653 80
imp 631 654
imp 655 80
imp 629 454
* 455 458
+ 658 1
= 659 645
imp 660 80
imp 639 661
imp 662 80
imp 663 80
all 664
imp 665 80
imp 635 666
imp 667 80
imp 657 668
imp 669 80
= 455 0
imp 671 629
= 207 470
imp 673 80
all 674
imp 675 80
= 7 644
imp 677 80
all 678
imp 679 80
* 470 455
+ 681 1
v n10
+ 683 644
= 682 684
imp 685 80
imp 680 686
imp 687 80
imp 688 80
all 689
imp 690 80
imp 676 691
imp 692 80
imp 672 693
imp 694 80
imp 671 182
* 470 5
+ 697 1
= 698 684
imp 699 80
imp 680 700
imp 701 80
imp 702 80
all 703
imp 704 80
imp 676 705
imp 706 80
imp 696 707
imp 708 80
= 458 1
imp 709 710
imp 695 711
= 470 0
imp 713 281
= 207 644
imp 715 80
all 716
imp 717 80
= 7 683
imp 719 80
all 720
imp 721 80
* 644 17
+ 723 1
v n11
+ 725 683
= 724 726
imp 727 80
imp 722 728
imp 729 80
imp 730 80
all 731
imp 732 80
imp 718 733
imp 734 80
imp 714 735
imp 736 80
imp 713 182
* 644 5
+ 739 1
= 740 726
imp 741 80
imp 722 742
imp 743 80
imp 744 80
all 745
imp 746 80
imp 718 747
imp 748 80
imp 738 749
imp 750 80
imp 751 95
imp 737 752
all 753
v n12
+ 755 725
= 375 756
imp 757 80
imp 373 758
imp 759 80
imp 760 80
all 761
imp 762 80
imp 262 763
imp 764 80
imp 369 765
imp 766 80
= 388 756
imp 768 80
imp 373 769
imp 770 80
imp 771 80
all 772
imp 773 80
imp 262 774
imp 775 80
imp 387 776
imp 777 80
imp 778 95
imp 767 779
all 780
all 781
+ 470 455
spec 404 783 599
spec 782 458 784
spec 754 314 785
spec 712 627 786
mp 670 787 599
* 458 627
+ 789 1
= 790 783
imp 791 80
imp 504 792
imp 793 80
= 641 0
imp 671 795
+ 458 314
+ 797 51
* 470 798
+ 799 1
= 800 684
imp 801 80
imp 680 802
imp 803 80
imp 804 80
all 805
imp 806 80
imp 676 807
imp 808 80
imp 796 809
imp 810 80
imp 649 811
imp 702 737
all 813
= 242 726
imp 815 80
imp 241 816
imp 817 80
imp 818 767
all 819
all 820
spec 409 783 599
spec 821 458 822
spec 814 627 823
spec 812 1 824
= 103 0
imp 629 826
* 455 118
+ 828 1
= 829 470
imp 830 80
imp 639 831
imp 832 80
imp 833 80
all 834
imp 835 80
imp 635 836
imp 837 80
imp 827 838
imp 839 80
imp 629 561
* 455 314
+ 842 1
= 843 644
imp 844 80
imp 639 845
imp 846 80
imp 847 80
all 848
imp 849 80
imp 635 850
imp 851 80
imp 841 852
imp 853 80
= 5 455
imp 629 855
= 160 455
imp 857 80
all 858
imp 859 80
* 455 1
+ 861 17
= 862 470
imp 863 80
all 864
imp 865 80
imp 866 80
imp 860 867
imp 868 80
imp 635 869
imp 870 80
imp 856 871
imp 872 80
= 17 470
imp 629 874
= 335 455
imp 876 80
all 877
imp 878 80
+ 861 103
= 880 644
imp 881 80
all 882
imp 883 80
imp 884 80
imp 879 885
imp 886 80
imp 635 887
imp 888 80
imp 875 889
imp 890 80
= 103 644
imp 671 892
= 313 470
imp 894 80
all 895
imp 896 80
* 470 1
+ 898 118
= 899 683
imp 900 80
all 901
imp 902 80
imp 903 80
imp 897 904
imp 905 80
imp 676 906
imp 907 80
imp 893 908
imp 909 80
imp 671 874
= 335 470
imp 912 80
all 913
imp 914 80
+ 898 103
= 916 644
imp 917 80
all 918
imp 919 80
imp 920 80
imp 915 921
imp 922 80
imp 676 923
imp 924 80
imp 911 925
imp 926 80
imp 671 454
* 470 458
+ 929 1
= 930 683
imp 931 80
imp 680 932
imp 933 80
imp 934 80
all 935
imp 936 80
imp 676 937
imp 938 80
imp 928 939
imp 940 80
imp 671 561
* 470 314
+ 943 1
= 944 644
imp 945 80
imp 680 946
imp 947 80
imp 948 80
all 949
imp 950 80
imp 676 951
imp 952 80
imp 942 953
imp 954 80
+ 455 1
= 956 619
imp 957 649
imp 676 958
imp 955 959
imp 941 960
imp 927 961
imp 910 962
= 118 683
imp 713 964
= 463 644
imp 966 80
all 967
imp 968 80
* 644 1
+ 970 314
= 971 725
imp 972 80
all 973
imp 974 80
imp 975 80
imp 969 976
imp 977 80
imp 718 978
imp 979 80
imp 965 980
imp 981 80
imp 713 892
= 313 644
imp 984 80
all 985
imp 986 80
+ 970 118
= 988 683
imp 989 80
all 990
imp 991 80
imp 992 80
imp 987 993
imp 994 80
imp 718 995
imp 996 80
imp 983 997
imp 998 80
imp 713 629
* 644 455
+ 1001 1
= 1002 725
imp 1003 80
imp 722 1004
imp 1005 80
imp 1006 80
all 1007
imp 1008 80
imp 718 1009
imp 1010 80
imp 1000 1011
imp 1012 80
= 724 683
imp 1014 80
imp 722 1015
imp 1016 80
imp 1017 80
all 1018
imp 1019 80
imp 718 1020
imp 1021 80
imp 714 1022
imp 1023 80
+ 470 1
= 1025 533
+ 458 5
+ 1027 51
* 470 1028
+ 1029 1
= 1030 684
imp 1031 80
imp 680 1032
imp 1033 80
imp 1026 1034
imp 718 1035
imp 1024 1036
imp 1013 1037
imp 999 1038
imp 982 1039
all 1040
= 644 0
= 314 725
imp 1042 1043
= 207 683
imp 1045 80
all 1046
imp 1047 80
s 458
+ 1049 1
= 1050 683
imp 1051 80
all 1052
imp 1053 80
* 683 1
+ 1055 458
= 1056 755
imp 1057 80
all 1058
imp 1059 80
imp 1060 80
imp 1054 1061
imp 1062 80
imp 1048 1063
imp 1064 80
imp 1044 1065
imp 1066 80
imp 1042 964
= 463 683
imp 1069 80
all 1070
imp 1071 80
+ 1055 314
= 1073 725
imp 1074 80
all 1075
imp 1076 80
imp 1077 80
imp 1072 1078
imp 1079 80
imp 1048 1080
imp 1081 80
imp 1068 1082
imp 1083 80
imp 1042 256
= 7 725
imp 1086 80
all 1087
imp 1088 80
* 683 103
+ 1090 1
= 1091 755
imp 1092 80
imp 1089 1093
imp 1094 80
imp 1095 80
all 1096
imp 1097 80
imp 1048 1098
imp 1099 80
imp 1085 1100
imp 1101 80
imp 1042 281
* 683 17
+ 1104 1
= 1105 725
imp 1106 80
imp 1089 1107
imp 1108 80
imp 1109 80
all 1110
imp 1111 80
imp 1048 1112
imp 1113 80
imp 1103 1114
imp 1115 80
+ 644 1
= 1117 640
* 644 539
+ 1119 1
= 1120 726
imp 1121 80
imp 722 1122
imp 1123 80
imp 1118 1124
imp 1048 1125
imp 1116 1126
imp 1102 1127
imp 1084 1128
imp 1067 1129
all 1130
all 1131
= 683 0
= 458 755
imp 1133 1134
= 207 725
imp 1136 80
all 1137
imp 1138 80
s 455
+ 1140 1
= 1141 725
imp 1142 80
all 1143
imp 1144 80
* 725 1
+ 1146 455
v n13
= 1147 1148
imp 1149 80
all 1150
imp 1151 80
imp 1152 80
imp 1145 1153
imp 1154 80
imp 1139 1155
imp 1156 80
imp 1135 1157
imp 1158 80
= 103 725
imp 1133 1160
= 313 725
imp 1162 80
all 1163
imp 1164 80
+ 1146 118
= 1166 755
imp 1167 80
all 1168
imp 1169 80
imp 1170 80
imp 1165 1171
imp 1172 80
imp 1139 1173
imp 1174 80
imp 1161 1175
imp 1176 80
imp 1133 256
= 7 755
imp 1179 80
all 1180
imp 1181 80
* 725 103
+ 1183 1
= 1184 1148
imp 1185 80
imp 1182 1186
imp 1187 80
imp 1188 80
all 1189
imp 1190 80
imp 1139 1191
imp 1192 80
imp 1178 1193
imp 1194 80
imp 1133 281
* 725 17
+ 1197 1
= 1198 755
imp 1199 80
imp 1182 1200
imp 1201 80
imp 1202 80
all 1203
imp 1204 80
imp 1139 1205
imp 1206 80
imp 1196 1207
imp 1208 80
+ 683 1
+ 458 103
= 1210 1211
* 683 539
+ 1213 1
= 1214 756
imp 1215 80
imp 1089 1216
imp 1217 80
imp 1212 1218
imp 1139 1219
imp 1209 1220
imp 1195 1221
imp 1177 1222
imp 1159 1223
all 1224
all 1225
all 1226
= 725 0
= 118 1148
imp 1228 1229
= 207 755
imp 1231 80
all 1232
imp 1233 80
= 463 755
imp 1235 80
all 1236
imp 1237 80
* 755 1
+ 1239 314
v n14
= 1240 1241
imp 1242 80
all 1243
imp 1244 80
imp 1245 80
imp 1238 1246
imp 1247 80
imp 1234 1248
imp 1249 80
imp 1230 1250
imp 1251 80
= 103 755
imp 1228 1253
= 313 755
imp 1255 80
all 1256
imp 1257 80
+ 1239 118
= 1259 1148
imp 1260 80
all 1261
imp 1262 80
imp 1263 80
imp 1258 1264
imp 1265 80
imp 1234 1266
imp 1267 80
imp 1254 1268
imp 1269 80
imp 1228 256
= 7 1148
imp 1272 80
all 1273
imp 1274 80
* 755 103
+ 1276 1
= 1277 1241
imp 1278 80
imp 1275 1279
imp 1280 80
imp 1281 80
all 1282
imp 1283 80
imp 1234 1284
imp 1285 80
imp 1271 1286
imp 1287 80
imp 1228 281
* 755 17
+ 1290 1
= 1291 1148
imp 1292 80
imp 1275 1293
imp 1294 80
imp 1295 80
all 1296
imp 1297 80
imp 1234 1298
imp 1299 80
imp 1289 1300
imp 1301 80
+ 725 1
= 1303 533
* 725 539
+ 1305 1
+ 1148 755
= 1306 1307
imp 1308 80
imp 1182 1309
imp 1310 80
imp 1304 1311
imp 1234 1312
imp 1302 1313
imp 1288 1314
imp 1270 1315
imp 1252 1316
all 1317
all 1318
all 1319
all 1320
= 118 1241
imp 454 1322
v n15
= 469 1324
imp 1325 80
all 1326
imp 1327 80
imp 1328 80
imp 467 1329
imp 1330 80
imp 462 1331
imp 1332 80
imp 1323 1333
imp 1334 80
= 103 1148
imp 454 1336
= 488 1241
imp 1338 80
all 1339
imp 1340 80
imp 1341 80
imp 487 1342
imp 1343 80
imp 462 1344
imp 1345 80
imp 1337 1346
imp 1347 80
= 506 1324
imp 1349 80
imp 504 1350
imp 1351 80
imp 1352 80
all 1353
imp 1354 80
imp 462 1355
imp 1356 80
imp 500 1357
imp 1358 80
= 520 1241
imp 1360 80
imp 504 1361
imp 1362 80
imp 1363 80
all 1364
imp 1365 80
imp 462 1366
imp 1367 80
imp 518 1368
imp 1369 80
+ 1241 1148
= 541 1371
imp 1372 80
imp 538 1373
imp 1374 80
imp 534 1375
imp 462 1376
imp 1370 1377
imp 1359 1378
imp 1348 1379
imp 1335 1380
all 1381
all 1382
all 1383
all 1384
all 1385
= 118 1324
imp 454 1387
v n16
= 469 1389
imp 1390 80
all 1391
imp 1392 80
imp 1393 80
imp 467 1394
imp 1395 80
imp 462 1396
imp 1397 80
imp 1388 1398
imp 1399 80
= 506 1389
imp 1401 80
imp 504 1402
imp 1403 80
imp 1404 80
all 1405
imp 1406 80
imp 462 1407
imp 1408 80
imp 500 1409
imp 1410 80
+ 1324 458
= 541 1412
imp 1413 80
imp 538 1414
imp 1415 80
imp 534 1416
imp 462 1417
imp 531 1418
imp 1411 1419
imp 499 1420
imp 1400 1421
all 1422
all 1423
all 1424
all 1425
all 1426
all 1427
spec 559 470 599
spec 1428 455 1429
spec 1386 458 1430
spec 1321 17 1431
spec 1227 5 1432
spec 1132 118 1433
spec 1041 103 1434
spec 963 1 1435
mp 891 1436 599
mp 873 1437 599
mp 854 1438 599
mp 840 1439 599
mp 635 1440 599
mp 623 1441 599
mp 794 825 1442
mp 656 788 1443
mp 628 599 1444
intro 1445
gen 1446
mp 625 599 1447
intro 1448
dne 1449
intro 1450
imp 454 855
= 160 458
imp 1453 80
all 1454
imp 1455 80
+ 468 17
= 1457 470
imp 1458 80
all 1459
imp 1460 80
imp 1461 80
imp 1456 1462
imp 1463 80
imp 462 1464
imp 1465 80
imp 1452 1466
imp 1467 80
imp 629 583
+ 861 5
= 1470 470
imp 1471 80
all 1472
imp 1473 80
imp 1474 80
imp 504 1475
imp 1476 80
imp 635 1477
imp 1478 80
imp 1469 1479
imp 1480 80
= 956 126
imp 1482 80
all 1483
imp 1484 80
imp 1481 1485
imp 891 1486
= 5 644
imp 671 1488
= 160 470
imp 1490 80
all 1491
imp 1492 80
+ 898 17
= 1494 683
imp 1495 80
all 1496
imp 1497 80
imp 1498 80
imp 1493 1499
imp 1500 80
imp 676 1501
imp 1502 80
imp 1489 1503
imp 1504 80
= 1 470
imp 671 1506
+ 898 5
= 1508 644
imp 1509 80
all 1510
imp 1511 80
imp 1512 80
imp 639 1513
imp 1514 80
imp 676 1515
imp 1516 80
imp 1507 1517
imp 1518 80
= 1025 18
imp 1520 80
all 1521
imp 1522 80
imp 1519 1523
imp 1505 1524
all 1525
spec 1526 5 599
spec 1487 1 1527
mp 1468 1528 599
mp 615 1529 599
mp 626 1451 1530
mp 621 599 1531
intro 1532
gen 1533
mp 617 618 1534
intro 1535
dne 1536
mp 602 599 1537
intro 1538
gen 1539
mp 582 601 1540
intro 1541
dne 1542
intro 1543
intro 1544
intro 1545
gen 1546
gen 1547
gen 1548
intro 1549
intro 1550
gen 1551
gen 1552
gen 1553
intro 1554
+ 5 458
s 1556
+ 1557 1
+ 458 458
= 1558 1559
imp 1560 80
all 1561
imp 1562 80
s 18
+ 1564 1
+ 455 5
= 1565 1566
imp 1567 80
all 1568
imp 1569 80
imp 1570 860
spec 423 1 599
spec 422 314 1572
spec 1571 314 1573
+ 455 455
= 7 1575
imp 1576 80
all 1577
imp 1578 80
+ 1 314
= 640 1
+ 1 458
= 622 1582
spec 15 314 599
spec 1583 1 1584
= 1 1027
refl 532
law 1587
subst 1586 532 533 599 1588
subst 1581 532 1580 1585 1589
= 119 458
imp 1591 80
all 1592
imp 1593 80
= 1050 455
imp 1595 80
all 1596
imp 1597 80
= 532 5
imp 1599 80
all 1600
imp 1601 80
s 797
+ 1603 1
= 1604 1566
imp 1605 80
all 1606
imp 1607 80
imp 1602 1608
imp 1598 1609
= 1141 470
imp 1611 80
all 1612
imp 1613 80
+ 455 17
s 1615
+ 1616 1
+ 470 5
= 1617 1618
imp 1619 80
all 1620
imp 1621 80
imp 99 1622
imp 1614 1623
all 1624
s 470
+ 1626 1
= 1627 103
imp 1628 80
all 1629
imp 1630 80
+ 470 17
s 1632
+ 1633 1
= 1634 126
imp 1635 80
all 1636
imp 1637 80
imp 99 1638
imp 1631 1639
all 1640
all 1641
spec 439 118 599
spec 1642 314 1643
spec 1625 103 1644
spec 1610 314 1645
mp 478 599 599
intro 1647
intro 1648
mp 480 599 1649
intro 1650
dne 1651
mp 462 1652 599
mp 467 599 599
intro 1654
intro 1655
mp 476 1653 1656
intro 1657
dne 1658
mp 467 1646 1659
= 119 312
imp 1661 80
all 1662
imp 1663 80
= 532 315
imp 1665 80
all 1666
imp 1667 80
= 463 5
imp 1669 80
all 1670
imp 1671 80
imp 1672 1602
imp 1668 1673
= 622 17
imp 1675 80
all 1676
imp 1677 80
= 622 5
imp 1679 80
all 1680
imp 1681 80
imp 99 1682
imp 1678 1683
all 1684
spec 116 103 599
spec 1685 219 1686
spec 1674 314 1687
spec 93 103 599
mp 1664 1688 1689
mp 496 599 599
intro 1691
intro 1692
mp 498 599 1693
intro 1694
dne 1695
mp 462 1696 599
mp 487 599 599
intro 1698
intro 1699
mp 494 1697 1700
intro 1701
dne 1702
mp 487 1690 1703
mp 1594 1660 1704
subst 1579 533 1580 1590 1705
mp 1563 1574 1706
mp 538 599 1707
* 458 620
+ 1709 5
= 1710 1
* 314 18
+ 1712 532
* 458 619
+ 1714 1027
= 1715 1
+ 1712 533
+ 1714 640
= 1718 1
* 314 17
+ 1720 118
* 314 5
+ 1722 103
+ 1721 1723
+ 505 314
+ 519 118
+ 1725 1726
= 1727 1
+ 455 1723
+ 470 1726
= 1730 1025
imp 629 256
* 455 103
+ 1733 1
= 1734 470
imp 1735 80
imp 639 1736
imp 1737 80
imp 1738 80
all 1739
imp 1740 80
imp 635 1741
imp 1742 80
imp 1732 1743
imp 1744 80
imp 1481 521
imp 1745 1746
imp 671 281
* 470 17
+ 1749 1
= 1750 644
imp 1751 80
imp 680 1752
imp 1753 80
imp 1754 80
all 1755
imp 1756 80
imp 676 1757
imp 1758 80
imp 1748 1759
imp 1760 80
* 455 5
+ 1762 1
= 1763 470
imp 1519 1764
imp 1761 1765
all 1766
= 375 683
imp 1768 80
imp 373 1769
imp 1770 80
imp 1771 80
all 1772
imp 1773 80
imp 262 1774
imp 1775 80
imp 369 1776
imp 1777 80
= 1 644
imp 256 1779
= 264 683
imp 1781 80
all 1782
imp 1783 80
imp 1784 80
imp 241 1785
imp 1786 80
imp 262 1787
imp 1788 80
imp 1780 1789
imp 1790 80
= 242 644
imp 1791 1792
imp 1778 1793
all 1794
all 1795
spec 452 458 599
spec 1796 314 1797
spec 1767 5 1798
spec 1747 103 1799
mp 531 1800 599
mp 499 1801 599
refl 1729
law 1803
subst 1731 1723 458 1802 1804
+ 1 1726
= 1727 1806
= 829 644
imp 1808 80
imp 639 1809
imp 1810 80
imp 1811 80
all 1812
imp 1813 80
imp 635 1814
imp 1815 80
imp 827 1816
imp 1817 80
imp 629 1506
= 1470 644
imp 1820 80
all 1821
imp 1822 80
imp 1823 80
imp 504 1824
imp 1825 80
imp 635 1826
imp 1827 80
imp 1819 1828
imp 1829 80
imp 1830 507
imp 1818 1831
= 1750 683
imp 1833 80
imp 680 1834
imp 1835 80
imp 1836 80
all 1837
imp 1838 80
imp 676 1839
imp 1840 80
imp 1748 1841
imp 1842 80
imp 671 1779
= 1508 683
imp 1845 80
all 1846
imp 1847 80
imp 1848 80
imp 639 1849
imp 1850 80
imp 676 1851
imp 1852 80
imp 1844 1853
imp 1854 80
= 1763 644
imp 1855 1856
imp 1843 1857
all 1858
= 375 725
imp 1860 80
imp 373 1861
imp 1862 80
imp 1863 80
all 1864
imp 1865 80
imp 262 1866
imp 1867 80
imp 369 1868
imp 1869 80
= 1 683
imp 256 1871
= 264 725
imp 1873 80
all 1874
imp 1875 80
imp 1876 80
imp 241 1877
imp 1878 80
imp 262 1879
imp 1880 80
imp 1872 1881
imp 1882 80
= 242 683
imp 1883 1884
imp 1870 1885
all 1886
all 1887
spec 452 455 599
spec 1888 314 1889
spec 1859 17 1890
spec 1832 118 1891
mp 517 1892 599
mp 481 1893 599
refl 1724
law 1895
subst 1807 1721 455 1894 1896
subst 1728 1729 542 1805 1897
* 5 314
* 17 314
+ 103 118
+ 1900 1901
+ 1899 1902
= 1 1727
+ 1900 118
+ 1899 103
+ 1905 1906
* 103 458
+ 1908 314
* 17 458
+ 1910 118
+ 1909 1911
= 1912 1
+ 1899 1901
+ 1900 1914
+ 1910 1
+ 1908 1916
+ 1908 1
+ 1910 1918
= 1917 1919
* 118 455
+ 1921 8
+ 1921 1
+ 5 1923
= 1922 1924
all 1925
spec 34 1900 599
spec 1926 1899 1927
spec 1920 1901 1928
+ 118 1906
+ 1900 1930
+ 314 1911
+ 1908 1932
= 1933 1918
= 1932 1
+ 1899 533
+ 1910 640
= 1937 1916
= 532 1580
spec 15 118 599
spec 1939 103 1940
refl 1936
law 1942
subst 1938 533 1901 1941 1943
+ 314 1916
+ 1910 532
= 1945 1946
+ 458 8
+ 5 622
= 1948 1949
all 1950
spec 34 118 599
spec 1951 1899 1952
spec 1947 103 1953
subst 1935 1936 1914 1944 1954
refl 1931
law 1956
subst 1934 1930 1914 1955 1957
+ 1909 1
+ 1908 532
= 1959 1960
+ 1921 5
+ 1962 1
= 1963 1922
all 1964
spec 23 1900 599
spec 1965 118 1966
spec 1961 1906 1967
subst 1913 1931 1915 1958 1968
subst 1913 1915 1903 1929 1969
+ 1905 1723
+ 1909 1726
= 1972 1959
+ 1 118
= 1726 1974
* 1 458
= 468 1976
spec 63 314 599
spec 1977 5 1978
refl 1723
law 1980
subst 1975 1722 1899 1979 1981
refl 1971
law 1983
subst 1973 1723 1906 1982 1984
= 1725 1580
spec 1977 17 1978
refl 1721
law 1988
subst 1986 1720 1900 1987 1989
subst 1807 1721 1905 1990 1896
subst 1728 1971 1907 1985 1991
subst 1728 1907 1903 1970 1992
subst 1904 1724 1903 1993 1896
+ 1899 1900
+ 1995 1901
+ 1910 1908
+ 1997 1
= 1998 1919
* 103 455
+ 2000 5
+ 2001 1
+ 2000 8
= 2002 2003
all 2004
spec 23 1899 599
spec 2005 1900 2006
spec 1999 1901 2007
+ 1995 533
+ 1997 640
= 2010 1998
refl 2009
law 2012
subst 2011 533 1901 1941 2013
+ 1 640
= 1718 2015
= 1714 1
+ 5 17
* 314 2018
+ 17 103
* 458 2020
= 2021 1
+ 1722 1720
+ 519 505
= 2024 1
+ 1899 1720
+ 1910 505
= 2027 1916
refl 2026
law 2029
subst 2028 1720 1900 1987 2030
+ 1 505
= 2024 2032
refl 2023
law 2034
subst 2033 1722 1899 1979 2035
subst 2025 2026 1995 2031 2036
* 458 25
+ 519 468
= 2038 2039
* 455 8
+ 1762 861
= 2041 2042
all 2043
spec 71 314 599
spec 2044 5 2045
spec 2040 17 2046
subst 2022 2023 1995 2037 2047
= 1714 468
+ 1 103
= 104 2050
spec 15 17 599
spec 2051 5 2052
refl 1712
law 2054
subst 2049 18 2018 2053 2055
subst 2017 2019 1995 2048 2056
refl 1717
law 2058
subst 2016 1712 1995 2057 2059
subst 1719 2009 1996 2014 2060
subst 1719 1996 1903 2008 2061
subst 1719 1903 1724 1994 2062
subst 1719 1724 542 1898 2063
+ 1714 1
= 1715 2065
refl 1713
law 2067
subst 2066 532 533 599 2068
subst 1716 1717 542 2064 2069
+ 1900 314
+ 1899 2071
+ 1 2072
= 1 1715
+ 1995 1580
+ 1997 1556
= 2076 1
+ 1 2071
+ 1899 2078
+ 1910 8
+ 5 1916
= 2080 2081
+ 2000 1
+ 5 2083
= 2003 2084
all 2085
spec 34 1899 599
spec 2086 1 2087
spec 2082 2071 2088
+ 1900 1580
+ 1899 2090
+ 1908 1556
+ 1910 2092
= 2093 1916
+ 1908 8
+ 5 1918
= 2095 2096
spec 1926 1 1927
spec 2097 314 2098
refl 2091
law 2100
subst 2094 2090 2078 2099 2101
spec 1999 1580 2007
subst 2077 2091 2079 2102 2103
subst 2077 2079 2073 2089 2104
+ 1995 532
+ 1997 1027
= 2107 1998
refl 2106
law 2109
subst 2108 532 1580 1585 2110
+ 1 1027
= 1715 2112
subst 2113 1712 1995 2057 2068
subst 1716 2106 2075 2111 2114
subst 1716 2075 2073 2105 2115
subst 2074 1713 2073 2116 2068
+ 2072 1
+ 1908 458
+ 1910 2119
+ 2120 5
= 2121 1
+ 2071 1
+ 1899 2123
+ 2119 5
+ 1910 2125
= 2126 1916
= 2125 1
+ 1900 532
+ 1908 1027
= 2130 1918
refl 2129
law 2132
subst 2131 532 1580 1585 2133
+ 2119 1
+ 1908 622
= 2135 2136
spec 1965 314 1966
spec 2137 1 2138
subst 2128 2129 2090 2134 2139
subst 2128 2090 2078 2099 2140
refl 2124
law 2142
subst 2127 2123 2078 2141 2143
+ 2120 1
+ 1910 2135
= 2145 2146
spec 2005 2071 2006
spec 2147 1 2148
subst 2122 2124 2079 2144 2149
subst 2122 2079 2073 2089 2150
= 1710 13
= 1709 1
+ 51 2018
* 314 2154
+ 51 2020
* 458 2156
= 2157 1
+ 314 1995
+ 458 1997
= 2160 1
+ 314 1900
+ 1899 2162
+ 458 1908
+ 1910 2164
= 2165 1916
spec 1583 1900 1584
refl 2163
law 2168
subst 2166 2162 2071 2167 2169
+ 458 1916
+ 1910 622
= 2171 2172
+ 455 8
+ 5 956
= 2174 2175
all 2176
spec 34 314 599
spec 2177 1899 2178
spec 2173 1900 2179
subst 2161 2163 2072 2170 2180
* 314 51
+ 2182 2019
* 458 51
+ 2184 2021
= 2185 1
+ 314 2019
+ 458 2021
= 2188 622
refl 2187
law 2190
subst 2189 2019 1995 2048 2191
+ 1 2021
= 2185 2193
spec 53 314 599
refl 2183
law 2196
subst 2194 2182 314 2195 2197
subst 2186 2187 2159 2192 2198
* 458 207
+ 2184 468
= 2200 2201
spec 2044 51 2045
spec 2202 2018 2203
subst 2158 2183 2159 2199 2204
subst 2158 2159 2072 2181 2205
= 1709 468
= 620 1
+ 2018 51
+ 2020 51
= 2210 1
+ 51 17
+ 5 2212
+ 17 207
+ 51 25
= 2214 2215
+ 103 8
+ 5 104
= 2217 2218
all 2219
spec 34 5 599
spec 2220 51 2221
spec 2216 17 2222
+ 17 51
+ 5 2224
+ 103 51
+ 17 2226
= 2227 25
spec 2051 51 2052
refl 2225
law 2230
subst 2228 2224 2212 2229 2231
+ 2020 1
+ 17 104
= 2233 2234
= 150 2217
all 2236
spec 23 5 599
spec 2237 17 2238
spec 2235 51 2239
subst 2211 2225 2213 2232 2240
subst 2211 2213 2154 2223 2241
+ 1 51
= 620 2243
refl 539
law 2245
subst 2244 18 2018 2053 2246
subst 2208 2209 2154 2242 2247
refl 540
law 2249
subst 2207 539 2154 2248 2250
subst 2153 2155 2072 2206 2251
refl 541
law 2253
subst 2152 540 2072 2252 2254
subst 1711 2118 2073 2151 2255
subst 1711 2073 1713 2117 2256
subst 1711 1713 542 2070 2257
mp 543 1708 2258
intro 2259
intro 2260
intro 2261
intro 2262
intro 2263
intro 2264
intro 2265
gen 2266
gen 2267
gen 2268
gen 2269
gen 2270
gen 2271
gen 2272
gen 2273
mp 560 1555 2274
intro 2275
imp 256 80
= 207 118
imp 2278 80
all 2279
imp 2280 80
imp 826 256
+ 340 1
= 2283 314
imp 2284 80
imp 349 2285
imp 2286 80
imp 2287 80
all 2288
imp 2289 80
imp 2281 2290
imp 2291 80
imp 2282 2292
imp 2293 80
= 1 118
imp 826 2295
* 118 1
+ 2297 5
= 2298 314
imp 2299 80
all 2300
imp 2301 80
imp 2302 80
imp 373 2303
imp 2304 80
imp 2281 2305
imp 2306 80
imp 2296 2307
imp 2308 80
imp 2309 379
imp 2294 2310
imp 2281 2311
imp 561 281
+ 1720 1
= 2314 458
imp 2315 80
imp 538 2316
imp 2317 80
imp 2318 80
all 2319
imp 2320 80
imp 567 2321
imp 2322 80
imp 2313 2323
imp 2324 80
= 1 314
imp 561 2326
= 569 458
imp 2328 80
all 2329
imp 2330 80
imp 2331 80
imp 349 2332
imp 2333 80
imp 567 2334
imp 2335 80
imp 2327 2336
imp 2337 80
imp 2338 355
imp 2325 2339
imp 567 2340
all 2341
= 375 455
imp 2343 80
imp 373 2344
imp 2345 80
imp 2346 80
all 2347
imp 2348 80
imp 262 2349
imp 2350 80
imp 369 2351
imp 2352 80
imp 256 562
= 264 455
imp 2355 80
all 2356
imp 2357 80
imp 2358 80
imp 241 2359
imp 2360 80
imp 262 2361
imp 2362 80
imp 2354 2363
imp 2364 80
= 242 458
imp 2366 80
imp 241 2367
imp 2368 80
imp 2365 2369
imp 2353 2370
imp 262 2371
all 2372
all 2373
spec 446 103 599
spec 2374 17 2375
spec 2342 5 2376
spec 2312 1 2377
= 0 17
imp 2379 80
= 2 103
imp 2381 80
all 2382
imp 2383 80
= 0 1
imp 2385 80
imp 2386 211
imp 88 2387
spec 201 0 599
spec 2388 17 2389
spec 88 17 599
mp 2384 2390 2391
refl 0
law 2393
subst 182 0 17 599 2394
mp 256 599 2395
intro 2396
mp 2380 2392 2397
mp 262 2378 2398
mp 386 2399 599
mp 275 2400 599
mp 243 599 599
intro 2402
intro 2403
mp 245 2401 2404
intro 2405
dne 2406
mp 243 599 2407
intro 2408
+ 374 5
= 2410 1
mp 258 599 599
intro 2412
intro 2413
mp 274 599 2414
intro 2415
dne 2416
mp 256 2417 599
spec 3 1 599
= 2410 13
= 374 1
* 0 5
spec 49 5 599
* 1 17
= 374 2424
refl 66
law 2426
subst 2425 17 0 599 2427
subst 2421 2422 0 2423 2428
refl 242
law 2430
subst 2420 66 0 2429 2431
subst 2411 2 1 2419 2432
subst 2411 1 103 2418 2433
mp 243 599 2434
intro 2435
mp 2277 2409 2436
intro 2437
dne 2438
intro 2439
intro 2440
gen 2441
gen 2442
gen 2443
gen 2444
mp 453 2276 2445
intro 2446
mp 383 599 599
intro 2448
intro 2449
mp 385 599 2450
intro 2451
dne 2452
mp 262 2453 599
= 160 118
imp 2455 80
all 2456
imp 2457 80
= 2410 118
imp 2459 80
imp 2458 2460
imp 2461 80
+ 2297 17
= 2463 314
imp 2464 80
all 2465
imp 2466 80
imp 2467 80
imp 2458 2468
imp 2469 80
imp 339 2465
imp 2471 80
* 314 118
+ 2473 1
= 2474 458
imp 2475 80
imp 538 2476
imp 2477 80
= 103 1
= 5 17
imp 2480 80
imp 2479 2481
= 160 314
imp 2483 80
all 2484
imp 2485 80
+ 340 5
= 2487 314
imp 2488 80
imp 2486 2489
imp 2490 80
= 335 458
imp 2492 80
all 2493
imp 2494 80
+ 2473 17
= 2496 458
imp 2497 80
imp 2495 2498
imp 2499 80
+ 1722 1
= 2501 458
imp 2502 80
imp 538 2503
imp 2504 80
= 118 5
imp 2506 358
imp 2507 80
imp 2505 2508
imp 2500 2509
= 313 455
imp 2511 80
all 2512
imp 2513 80
* 458 314
+ 2515 103
= 2516 455
imp 2517 80
imp 2514 2518
imp 2519 80
* 458 5
+ 2521 1
= 2522 455
imp 2523 80
imp 504 2524
imp 2525 80
= 314 5
imp 2479 80
imp 2527 2528
imp 2529 80
imp 2526 2530
imp 2520 2531
all 2532
+ 658 17
= 2534 470
imp 2535 80
imp 915 2536
imp 2537 80
imp 1764 80
imp 639 2539
imp 2540 80
= 458 5
imp 2542 358
imp 2543 80
imp 2541 2544
imp 2538 2545
all 2546
all 2547
= 335 644
imp 2549 80
all 2550
imp 2551 80
* 470 103
+ 2553 17
= 2554 644
imp 2555 80
imp 2552 2556
imp 2557 80
= 698 644
imp 2559 80
imp 680 2560
imp 2561 80
imp 2562 360
imp 2558 2563
all 2564
all 2565
all 2566
= 341 683
imp 2568 80
imp 339 2569
imp 2570 80
= 351 683
imp 2572 80
imp 349 2573
imp 2574 80
imp 2575 360
imp 2571 2576
all 2577
all 2578
all 2579
all 2580
spec 367 314 599
spec 2581 118 2582
spec 2567 103 2583
spec 2548 5 2584
spec 2533 1 2585
spec 2510 17 2586
mp 2491 2587 599
mp 2472 2588 599
mp 2480 599 599
intro 2590
intro 2591
mp 2482 2589 2592
intro 2593
dne 2594
subst 2478 5 17 2595 599
intro 2596
mp 339 599 599
mp 2464 2598 599
intro 2599
mp 2472 2597 2600
mp 345 599 2601
intro 2602
gen 2603
mp 2466 599 2604
intro 2605
dne 2606
intro 2607
mp 2467 599 599
intro 2609
intro 2610
mp 2469 599 2611
intro 2612
dne 2613
mp 2467 2608 2614
intro 2615
mp 2458 599 599
intro 2617
intro 2618
mp 2469 599 2619
intro 2620
dne 2621
mp 2458 2616 2622
intro 2623
= 5 118
imp 826 2625
imp 2281 2470
imp 2627 80
imp 2626 2628
mp 2627 599 599
intro 2630
intro 2631
mp 2629 599 2632
intro 2633
dne 2634
mp 2281 2635 599
mp 2470 2624 2636
intro 2637
mp 376 599 599
intro 2639
intro 2640
mp 378 599 2641
intro 2642
dne 2643
mp 376 2638 2644
intro 2645
mp 373 599 599
intro 2647
intro 2648
mp 378 599 2649
intro 2650
dne 2651
mp 373 2646 2652
intro 2653
mp 379 2654 599
mp 2462 599 2655
intro 2656
gen 2657
mp 381 2454 2658
intro 2659
dne 2660
intro 2661
intro 2662
intro 2663
gen 2664
gen 2665
gen 2666
gen 2667
mp 447 2447 2668
intro 2669
+ 312 17
+ 2671 1
= 2672 126
imp 2673 80
all 2674
imp 2675 80
= 430 2671
imp 2677 80
all 2678
imp 2679 80
+ 314 103
s 2681
+ 2682 1
+ 315 103
= 2683 2684
imp 2685 80
all 2686
imp 2687 80
+ 2684 1
= 2689 5
imp 2690 80
all 2691
imp 2692 80
= 2683 5
imp 2694 80
all 2695
imp 2696 80
imp 2693 2697
imp 2688 2698
+ 458 118
s 2700
+ 2701 1
= 2702 17
imp 2703 80
all 2704
imp 2705 80
= 2702 5
imp 2707 80
all 2708
imp 2709 80
imp 99 2710
imp 2706 2711
all 2712
+ 219 5
spec 116 411 599
spec 2713 2714 2715
spec 2699 25 2716
= 411 2714
= 429 1
imp 2719 2697
spec 101 411 599
spec 2720 2714 2721
= 1 2671
s 119
= 313 2724
spec 11 103 599
spec 2725 5 2726
refl 2714
law 2728
subst 2723 2714 411 2727 2729
mp 2718 2722 2730
mp 2680 2717 2731
= 463 118
imp 2733 80
all 2734
imp 2735 80
+ 118 5
= 2689 2737
imp 2738 80
all 2739
imp 2740 80
imp 112 2741
imp 2736 2742
= 1050 314
imp 2744 80
all 2745
imp 2746 80
+ 1049 17
+ 2748 1
+ 314 5
= 2749 2750
imp 2751 80
all 2752
imp 2753 80
imp 99 2754
imp 2747 2755
all 2756
= 1141 103
imp 2758 80
all 2759
imp 2760 80
+ 1140 17
+ 2762 1
= 2763 126
imp 2764 80
all 2765
imp 2766 80
imp 99 2767
imp 2761 2768
all 2769
all 2770
spec 135 219 599
spec 2771 17 2772
spec 2757 5 2773
spec 2743 1 2774
mp 428 2775 599
mp 99 2776 599
mp 2676 2732 2777
intro 2778
intro 2779
gen 2780
gen 2781
gen 2782
gen 2783
mp 440 2670 2784
intro 2785
+ 2714 1
= 2787 18
imp 2788 80
all 2789
imp 2790 80
+ 312 5
+ 2792 1
= 2793 126
imp 2794 80
all 2795
imp 2796 80
imp 2797 428
+ 315 5
+ 2799 1
= 2800 18
imp 2801 80
all 2802
imp 2803 80
= 463 17
imp 2805 80
all 2806
imp 2807 80
imp 2804 2808
all 2809
spec 157 159 599
spec 2810 5 2811
spec 2798 1 2812
= 2787 411
imp 2814 80
all 2815
imp 2816 80
= 2672 429
imp 2818 80
all 2819
imp 2820 80
= 430 5
imp 2822 80
all 2823
imp 2824 80
= 2672 5
imp 2826 80
all 2827
imp 2828 80
imp 2825 2829
imp 2821 2830
= 2689 17
imp 2832 80
all 2833
imp 2834 80
imp 99 2693
imp 2835 2836
all 2837
s 25
spec 116 160 599
spec 2838 2839 2840
spec 2831 8 2841
= 160 2839
= 2714 1
imp 2844 2829
spec 101 160 599
spec 2845 2839 2846
s 104
= 335 2848
spec 11 17 599
spec 2849 1 2850
mp 2843 2847 2851
mp 2817 2842 2852
mp 416 2853 599
mp 2791 2813 2854
intro 2855
gen 2856
gen 2857
gen 2858
mp 424 2786 2859
intro 2860
imp 211 2386
spec 180 0 599
spec 2862 17 2863
= 207 159
imp 2865 80
all 2866
imp 2867 80
imp 177 211
imp 2868 2869
imp 99 211
imp 287 2871
all 2872
spec 116 51 599
spec 2873 184 2874
spec 2870 17 2875
imp 88 217
spec 166 0 599
spec 2877 1 2878
spec 88 1 599
mp 88 2879 2880
mp 217 2876 2881
mp 241 599 599
intro 2883
intro 2884
mp 245 599 2885
intro 2886
dne 2887
mp 241 2882 2888
mp 262 2864 2889
refl 17
law 2891
subst 257 17 0 599 2892
mp 2379 2890 2893
intro 2894
dne 2895
intro 2896
mp 369 599 2897
spec 380 1 599
mp 246 2899 599
intro 2900
intro 2901
mp 383 2898 2902
intro 2903
intro 2904
gen 2905
gen 2906
gen 2907
gen 2908
mp 410 2861 2909
intro 2910
mp 262 2453 2398
= 138 314
imp 2913 80
imp 349 2914
imp 2915 80
imp 2916 80
all 2917
imp 826 281
imp 2918 80
imp 2281 2920
imp 2921 80
imp 2919 2922
mp 2921 599 599
intro 2924
intro 2925
mp 2923 599 2926
intro 2927
dne 2928
= 0 103
imp 2930 80
= 2 118
imp 2932 80
all 2933
imp 2934 80
spec 2388 103 2389
spec 88 103 599
mp 2935 2936 2937
subst 182 0 103 599 2394
mp 826 599 2939
intro 2940
mp 2931 2938 2941
mp 2281 2929 2942
= 103 17
imp 2944 178
* 314 103
+ 2946 1
= 2947 458
imp 2948 80
imp 538 2949
imp 2950 80
= 118 103
imp 2952 358
imp 2953 80
imp 2951 2954
imp 2500 2955
spec 2533 17 2585
spec 2956 1 2957
mp 2491 2958 599
mp 2916 2959 599
mp 2944 599 599
intro 2961
intro 2962
mp 2945 2960 2963
intro 2964
dne 2965
intro 2966
mp 2913 599 599
intro 2968
intro 2969
mp 2915 599 2970
intro 2971
dne 2972
mp 2913 2967 2973
intro 2974
mp 349 599 599
intro 2976
intro 2977
mp 2915 599 2978
intro 2979
dne 2980
mp 349 2975 2981
intro 2982
mp 2916 2983 599
mp 2944 599 2984
intro 2985
gen 2986
mp 2918 2943 2987
intro 2988
dne 2989
intro 2990
mp 376 2991 2644
intro 2992
mp 373 2993 2652
intro 2994
mp 379 2995 599
mp 37 599 2996
intro 2997
gen 2998
mp 381 2912 2999
intro 3000
dne 3001
mp 95 599 3002
intro 3003
= 1 5
mp 387 599 599
intro 3006
intro 3007
mp 398 599 3008
intro 3009
dne 3010
mp 256 3011 599
refl 1
law 3013
subst 3005 1 0 3012 3014
mp 369 599 599
intro 3016
intro 3017
mp 385 599 3018
intro 3019
dne 3020
mp 256 3021 599
subst 357 0 1 3015 3022
mp 95 599 3023
intro 3024
mp 2277 3004 3025
intro 3026
dne 3027
intro 3028
intro 3029
gen 3030
gen 3031
gen 3032
gen 3033
mp 405 2911 3034
intro 3035
= 314 184
imp 3037 80
all 3038
spec 212 118 599
= 207 219
imp 3041 80
all 3042
imp 3043 80
= 207 312
imp 3045 80
all 3046
imp 3047 80
= 313 5
imp 3049 80
all 3050
imp 3051 80
imp 3052 211
imp 3048 3053
spec 2873 159 2874
spec 3054 118 3055
spec 2877 17 2878
mp 2384 3057 2391
mp 3044 3056 3058
intro 2598
intro 3060
mp 344 599 3061
intro 3062
dne 3063
mp 339 3059 3064
mp 567 3040 3065
= 118 17
imp 356 80
imp 3067 3068
imp 3069 80
= 313 6
imp 3071 80
all 3072
imp 3073 80
* 184 118
+ 3075 103
= 3076 458
imp 3077 80
imp 3074 3078
imp 3079 80
* 184 17
+ 3081 5
= 3082 458
imp 3083 80
imp 164 3084
imp 3085 80
= 104 314
imp 3087 80
all 3088
imp 3089 80
= 532 103
imp 3091 80
all 3092
imp 3093 80
= 8 458
imp 3095 80
all 3096
imp 3097 80
= 314 1
imp 3098 3099
imp 1682 3100
spec 205 118 599
spec 3101 17 3102
= 335 159
imp 3104 80
all 3105
imp 3106 80
* 6 103
+ 3108 17
= 3109 455
+ 55 118
= 3111 455
= 8 118
imp 3113 80
all 3114
imp 3115 80
imp 3112 3116
imp 3110 3117
imp 3107 3118
= 313 219
imp 3120 80
all 3121
imp 3122 80
* 159 5
+ 3124 103
= 3125 470
* 159 1
+ 3127 314
= 3128 470
imp 3129 195
imp 3126 3130
imp 3123 3131
all 3132
= 463 312
imp 3134 80
all 3135
imp 3136 80
* 219 5
+ 3138 118
= 3139 644
+ 224 17
= 3141 644
imp 3142 195
imp 3140 3143
imp 3137 3144
all 3145
all 3146
= 321 683
= 324 683
imp 3149 195
imp 3148 3150
imp 319 3151
all 3152
all 3153
all 3154
= 321 725
= 324 725
imp 3157 195
imp 3156 3158
imp 319 3159
all 3160
all 3161
all 3162
all 3163
spec 333 458 599
spec 3164 1 3165
spec 3155 5 3166
spec 3147 103 3167
spec 3133 17 3168
spec 3119 118 3169
mp 164 3170 599
mp 3083 3171 599
mp 3077 3172 599
mp 3094 3103 3173
= 463 159
imp 3175 80
all 3176
imp 3177 80
* 6 314
+ 3179 118
= 3180 455
+ 55 17
= 3182 455
imp 3183 3098
imp 3181 3184
imp 3178 3185
= 1050 219
imp 3187 80
all 3188
imp 3189 80
+ 3124 314
= 3191 470
+ 3127 103
= 3193 470
imp 3194 195
imp 3192 3195
imp 3190 3196
all 3197
= 1141 312
imp 3199 80
all 3200
imp 3201 80
+ 3138 458
= 3203 644
imp 3204 3143
imp 3202 3205
all 3206
all 3207
spec 3155 103 3166
spec 3208 5 3209
spec 3198 118 3210
spec 3186 17 3211
mp 3074 3212 599
mp 3077 3213 599
mp 3083 3214 599
mp 3090 3174 3215
mp 3067 599 3216
+ 3075 5
= 3076 3218
= 1974 42
imp 3220 3067
= 1580 13
imp 3222 2527
all 3223
spec 46 103 599
spec 3224 5 3225
spec 3221 3075 3226
= 3180 1
= 455 1
= 3109 3182
refl 118
law 3231
subst 2326 118 17 3216 3232
refl 3082
law 3234
subst 3230 17 118 3233 3235
= 1 3109
subst 3237 3082 458 599 3235
subst 3229 3082 3218 3236 3238
subst 3228 458 3218 3239 599
mp 3219 3227 3240
mp 356 3217 3241
intro 3242
intro 3243
mp 3083 599 599
intro 3245
intro 3246
mp 3085 599 3247
intro 3248
dne 3249
mp 3083 3244 3250
intro 3251
mp 164 599 599
intro 3253
intro 3254
mp 3085 599 3255
intro 3256
dne 3257
mp 164 3252 3258
intro 3259
= 335 5
imp 3261 80
all 3262
imp 3263 80
* 1 103
+ 3265 17
= 3266 455
imp 3267 80
imp 3264 3268
imp 3269 80
subst 3270 314 184 599 599
mp 3086 3260 3271
intro 3272
mp 3077 599 599
intro 3274
intro 3275
mp 3079 599 3276
intro 3277
dne 3278
mp 3077 3273 3279
intro 3280
mp 3074 599 599
intro 3282
intro 3283
mp 3079 599 3284
intro 3285
dne 3286
mp 3074 3281 3287
intro 3288
* 1 314
+ 3290 118
= 3291 455
imp 3292 80
imp 1672 3293
imp 3294 80
subst 3295 314 184 599 599
mp 3080 3289 3296
mp 3070 599 3297
intro 3298
gen 3299
mp 3039 3066 3300
intro 3301
dne 3302
intro 3303
intro 3304
gen 3305
gen 3306
gen 3307
gen 3308
gen 3309
gen 3310
mp 368 3036 3311
intro 3312
* 315 17
+ 3314 118
s 3315
+ 3316 1
= 3317 3315
imp 3318 80
all 3319
imp 3320 80
spec 172 321 599
* 315 5
+ 3323 103
+ 3324 1
= 3325 3315
imp 3326 80
all 3327
imp 3328 80
= 3317 3324
imp 3330 80
all 3331
imp 3332 80
* 1049 103
+ 3334 314
s 3335
+ 3336 1
* 1049 17
+ 3338 118
= 3337 3339
imp 3340 80
all 3341
imp 3342 80
+ 3339 1
= 3344 5
imp 3345 80
all 3346
imp 3347 80
= 3337 5
imp 3349 80
all 3350
imp 3351 80
imp 3348 3352
imp 3343 3353
* 1140 118
+ 3355 458
s 3356
+ 3357 1
= 3358 17
imp 3359 80
all 3360
imp 3361 80
= 3358 5
imp 3363 80
all 3364
imp 3365 80
imp 99 3366
imp 3362 3367
all 3368
s 321
spec 116 3370 599
spec 3369 324 3371
spec 3354 321 3372
+ 3314 315
+ 3374 1
= 3375 3324
imp 3376 80
all 3377
imp 3378 80
= 3317 3374
imp 3380 80
all 3381
imp 3382 80
+ 3334 1049
= 3337 3384
imp 3385 80
all 3386
imp 3387 80
+ 3384 1
= 3389 5
imp 3390 80
all 3391
imp 3392 80
imp 3393 3352
imp 3388 3394
+ 320 312
spec 3369 3396 3371
spec 3395 324 3397
+ 3314 312
+ 3399 1
= 3400 3374
imp 3401 80
all 3402
imp 3403 80
= 3317 3399
imp 3405 80
all 3406
imp 3407 80
+ 3334 315
= 3337 3409
imp 3410 80
all 3411
imp 3412 80
+ 3409 1
= 3414 5
imp 3415 80
all 3416
imp 3417 80
imp 3418 3352
imp 3413 3419
+ 320 219
spec 3369 3421 3371
spec 3420 3396 3422
= 3370 3421
= 3316 1
imp 3425 3352
spec 101 3370 599
spec 3426 3421 3427
= 1 3399
addS 320 103
law 3430
refl 3421
law 3432
subst 3429 3421 3370 3431 3433
mp 3424 3428 3434
mp 3408 3423 3435
+ 3314 1
= 3437 3314
imp 3438 80
all 3439
imp 3440 80
+ 3334 1
= 3442 3334
imp 3443 80
all 3444
imp 3445 80
+ 3334 5
= 3414 3447
imp 3448 80
all 3449
imp 3450 80
imp 1672 3451
imp 3446 3452
+ 3355 1
= 3454 3355
imp 3455 80
all 3456
imp 3457 80
+ 3355 17
+ 3459 1
+ 3355 5
= 3460 3461
imp 3462 80
all 3463
imp 3464 80
imp 99 3465
imp 3458 3466
all 3467
* 1626 314
+ 3469 1
= 3470 103
imp 3471 80
all 3472
imp 3473 80
+ 3469 17
+ 3475 1
= 3476 126
imp 3477 80
all 3478
imp 3479 80
imp 99 3480
imp 3474 3481
all 3482
all 3483
spec 135 320 599
spec 3484 320 3485
spec 3468 219 3486
spec 3453 312 3487
spec 83 320 599
mp 3441 3488 3489
mp 319 3490 599
mp 3404 3436 3491
mp 3383 3398 3492
+ 3323 1
= 3494 3324
imp 3495 80
all 3496
imp 3497 80
= 3375 3323
imp 3499 80
all 3500
imp 3501 80
= 3389 3338
imp 3503 80
all 3504
imp 3505 80
+ 3338 1
= 3507 5
imp 3508 80
all 3509
imp 3510 80
imp 3511 3393
imp 3506 3512
+ 3355 1140
+ 3514 1
= 3515 17
imp 3516 80
all 3517
imp 3518 80
= 3515 5
imp 3520 80
all 3521
imp 3522 80
imp 99 3523
imp 3519 3524
all 3525
spec 116 3396 599
spec 3526 323 3527
spec 3513 324 3528
* 315 159
+ 3530 1
= 3531 3323
imp 3532 80
all 3533
imp 3534 80
= 3375 3530
imp 3536 80
all 3537
imp 3538 80
* 1049 219
= 3389 3540
imp 3541 80
all 3542
imp 3543 80
+ 3540 1
= 3545 5
imp 3546 80
all 3547
imp 3548 80
imp 3549 3393
imp 3544 3550
* 312 6
spec 3526 3552 3527
spec 3551 323 3553
= 3396 3552
= 3374 1
imp 3556 3393
spec 101 3396 599
spec 3557 3552 3558
= 1 3530
mulS 312 5
law 3561
refl 3552
law 3563
subst 3560 3552 3396 3562 3564
mp 3555 3559 3565
mp 3539 3554 3566
= 463 315
imp 3568 80
all 3569
imp 3570 80
= 1050 1049
imp 3572 80
all 3573
imp 3574 80
* 1049 5
= 3545 3576
imp 3577 80
all 3578
imp 3579 80
imp 3264 3580
imp 3575 3581
= 1141 1140
imp 3583 80
all 3584
imp 3585 80
* 1140 17
+ 3587 1
* 1140 5
= 3588 3589
imp 3590 80
all 3591
imp 3592 80
imp 99 3593
imp 3586 3594
all 3595
* 1626 17
+ 3597 1
= 3598 139
imp 3599 80
all 3600
imp 3601 80
imp 99 3602
imp 1631 3603
all 3604
all 3605
spec 148 312 599
spec 3606 312 3607
spec 3596 6 3608
spec 3582 1 3609
spec 83 312 599
mp 3571 3610 3611
mp 177 3612 599
mp 3535 3567 3613
mp 3502 3529 3614
= 324 324
spec 3496 17 599
refl 324
law 3618
mp 3616 3617 3619
intro 3620
mp 3498 3615 3621
mp 3379 3493 3622
mp 3333 3373 3623
= 324 321
= 3324 1
imp 3626 3348
spec 101 324 599
spec 3627 321 3628
= 1 3315
refl 321
law 3631
subst 3630 321 314 599 3632
subst 3626 314 321 3633 599
mp 3625 3629 3634
mp 3329 3624 3635
mp 3321 3322 3636
intro 3637
imp 195 80
spec 310 1 599
spec 309 5 3640
mp 3639 3641 599
mp 177 3638 3642
intro 3643
dne 3644
intro 3645
intro 3646
intro 3647
gen 3648
gen 3649
gen 3650
gen 3651
gen 3652
gen 3653
mp 334 3313 3654
intro 3655
imp 3005 80
spec 201 1 599
spec 200 5 3658
imp 112 80
= 8 103
imp 3661 80
all 3662
imp 3663 80
imp 3660 3664
spec 197 5 599
spec 3665 1 3666
mp 191 3667 599
mp 195 3659 3668
imp 357 112
spec 101 5 599
spec 3670 1 3671
subst 3005 1 5 599 3014
mp 95 3672 3673
mp 99 599 3674
intro 3675
mp 3657 3669 3676
intro 3677
gen 3678
gen 3679
mp 311 3656 3680
intro 3681
= 242 118
imp 3683 80
imp 241 3684
imp 3685 80
imp 3686 80
all 3687
imp 3688 80
imp 3689 80
all 3690
imp 3691 80
imp 211 3692
spec 254 5 599
spec 3693 1 3694
spec 2388 1 2389
mp 88 3696 2880
subst 182 0 1 599 2394
mp 182 599 3698
intro 3699
mp 2386 3697 3700
mp 211 3695 3701
imp 275 80
all 3703
imp 3704 80
imp 2309 80
all 3706
imp 3707 80
spec 3706 1 599
imp 379 2309
imp 355 2338
all 3711
imp 2369 2365
all 3713
all 3714
spec 279 103 599
spec 3715 17 3716
spec 3712 5 3717
spec 3710 1 3718
mp 246 3719 599
mp 275 3709 3720
intro 3721
mp 3708 599 3722
intro 3723
gen 3724
mp 248 599 3725
intro 3726
dne 3727
mp 3705 599 3728
intro 3729
gen 3730
mp 251 3702 3731
intro 3732
dne 3733
mp 306 599 3734
intro 3735
= 5 5
imp 182 3737
+ 56 17
= 3739 17
imp 3740 80
all 3741
imp 3742 80
imp 3743 80
imp 177 3744
imp 3745 80
imp 211 3746
imp 3747 80
imp 3738 3748
imp 3749 80
spec 304 5 599
refl 5
law 3752
intro 3753
mp 3738 599 3754
spec 2862 1 2863
mp 211 3756 599
subst 3005 1 0 599 3014
mp 2385 3757 3758
intro 3759
dne 3760
intro 3761
mp 3747 3755 3762
intro 3763
mp 3750 3751 3764
intro 3765
mp 306 599 3766
intro 3767
mp 183 3736 3768
intro 3769
dne 3770
gen 3771
gen 3772
mp 308 3682 3773
intro 3774
mp 258 599 2897
mp 241 599 2888
spec 266 5 599
mp 245 599 2404
intro 3779
dne 3780
mp 243 3778 3781
intro 3782
mp 268 3777 3783
intro 3784
intro 3785
mp 272 3776 3786
intro 3787
intro 3788
gen 3789
gen 3790
gen 3791
gen 3792
mp 280 3775 3793
intro 3794
spec 212 1 599
mp 211 3796 599
imp 395 80
all 3798
imp 3799 80
= 242 314
imp 3801 80
imp 241 3802
imp 3803 80
imp 3804 80
all 3805
imp 3806 80
imp 3807 80
all 3808
imp 3809 80
subst 282 5 184 599 3753
= 7 159
imp 3812 80
all 3813
imp 3814 80
+ 3127 5
= 3816 118
imp 3817 80
all 3818
imp 3819 80
imp 3820 80
imp 3815 3821
imp 3822 80
imp 3823 80
all 3824
spec 236 1 599
spec 235 17 3826
= 7 312
imp 3828 80
all 3829
imp 3830 80
+ 3138 1
= 3832 314
imp 3833 80
imp 3831 3834
imp 3835 80
imp 3836 80
all 3837
imp 3838 80
imp 3839 80
all 3840
imp 3841 80
= 7 315
imp 3843 80
all 3844
imp 3845 80
+ 320 1
= 3847 458
imp 3848 80
imp 3846 3849
imp 3850 80
imp 3851 80
all 3852
imp 3853 80
imp 3854 80
all 3855
imp 3856 80
spec 3855 1 599
= 160 219
imp 3859 80
all 3860
imp 3861 80
imp 3862 3818
imp 3863 80
spec 3837 5 599
mp 3862 599 599
mp 3817 3866 599
intro 3867
mp 3864 3865 3868
intro 3869
mp 3839 3858 3870
intro 3871
mp 3857 599 3872
intro 3873
gen 3874
mp 3819 599 3875
intro 3876
dne 3877
intro 3878
mp 3820 599 599
intro 3880
intro 3881
mp 3822 599 3882
intro 3883
dne 3884
mp 3820 3879 3885
intro 3886
mp 3815 599 599
intro 3888
intro 3889
mp 3822 599 3890
intro 3891
dne 3892
mp 3815 3887 3893
intro 3894
mp 3823 3895 599
mp 3842 599 3896
intro 3897
gen 3898
mp 3825 3827 3899
intro 3900
dne 3901
subst 3810 184 5 3811 3902
mp 3800 599 3903
intro 3904
gen 3905
mp 187 3797 3906
intro 3907
dne 3908
intro 3909
gen 3910
gen 3911
mp 255 3795 3912
intro 3913
= 225 159
imp 3915 80
all 3916
imp 3917 80
imp 3918 80
imp 223 3919
imp 3920 80
imp 3921 80
all 3922
imp 3923 80
imp 235 3924
all 3925
= 3816 0
imp 3927 80
all 3928
imp 3929 80
imp 3930 80
imp 3815 3931
imp 3932 80
imp 3933 80
all 3934
imp 3935 80
ind 235
+ 55 0
= 3938 0
imp 3939 80
all 3940
imp 3941 80
imp 3942 80
imp 217 3943
imp 3944 80
spec 3934 0 599
spec 217 1 599
mp 217 599 3947
* 184 0
+ 3949 0
= 3950 0
spec 3940 0 599
* 6 0
+ 3953 0
= 3954 1
mul0 184
law 3956
add0 3949
law 3958
subst 3955 3949 0 3957 3959
mp 3951 3952 3960
intro 3961
mp 3942 3948 3962
intro 3963
mp 3945 3946 3964
intro 3965
mp 3936 3937 3966
+ 323 5
= 3968 219
imp 3969 80
all 3970
imp 3971 80
imp 3972 80
imp 3831 3973
imp 3974 80
imp 3975 80
all 3976
imp 3977 80
mp 229 599 599
intro 3979
intro 3980
mp 231 599 3981
intro 3982
dne 3983
* 315 1
+ 3985 5
= 3986 312
imp 3987 80
all 3988
imp 3989 80
imp 3990 80
imp 3846 3991
imp 3992 80
imp 3993 80
all 3994
imp 3995 80
= 6 219
imp 3997 80
s 159
+ 3999 1
= 4000 312
imp 4001 80
all 4002
imp 4003 80
+ 323 159
= 4005 219
imp 4006 80
all 4007
imp 4008 80
imp 4009 80
imp 4004 4010
imp 4011 80
spec 3994 6 599
= 160 312
imp 4014 80
all 4015
imp 4016 80
= 159 1
imp 4018 80
s 219
+ 4020 1
= 4021 5
imp 4022 80
all 4023
imp 4024 80
imp 4019 4025
imp 3264 4026
spec 201 6 599
spec 4027 219 4028
mp 4017 4029 599
mp 3998 4030 599
mp 4004 599 4031
+ 224 6
= 4033 159
spec 4007 1 599
+ 320 159
= 4036 1
s 225
+ 320 17
s 4039
= 4040 184
refl 4038
law 4042
subst 4041 225 17 599 4043
addS 224 5
law 4045
subst 4037 4038 159 4044 4046
mp 4034 4035 4047
intro 4048
mp 4009 4032 4049
intro 4050
mp 4012 4013 4051
intro 4052
mp 3996 599 4053
intro 4054
+ 323 0
= 4056 219
imp 4057 80
all 4058
imp 4059 80
imp 4060 80
imp 3048 4061
imp 4062 80
spec 3994 0 599
spec 217 103 599
mp 3048 599 4065
* 219 184
+ 4067 0
= 4068 159
spec 4058 184 599
+ 3552 0
= 4071 1
+ 224 219
= 3396 1
+ 61 1
+ 61 159
= 4075 4076
= 1 312
= 1 159
refl 6
law 4080
subst 4079 6 219 599 4081
refl 219
law 4083
subst 4078 219 6 4082 4084
+ 55 6
refl 4086
law 4087
subst 4077 6 219 4085 4088
subst 4074 4033 159 4047 4089
mulS 219 1
law 4091
add0 4067
law 4093
subst 4072 4067 4073 4092 4094
subst 4072 4073 159 4090 4095
mp 4069 4070 4096
intro 4097
mp 4060 4066 4098
intro 4099
mp 4063 4064 4100
intro 4101
mp 3996 599 4102
intro 4103
mp 3998 4055 4104
intro 4105
dne 4106
mp 3996 599 4107
intro 4108
gen 4109
mp 228 3984 4110
intro 4111
dne 4112
intro 4113
mp 223 599 599
intro 4115
intro 4116
mp 231 599 4117
intro 4118
dne 4119
mp 223 4114 4120
mp 3978 599 4121
intro 4122
gen 4123
mp 234 599 4124
intro 4125
dne 4126
intro 4127
gen 4128
mp 3926 3967 4129
gen 4130
mp 237 3914 4131
intro 4132
gen 2881
mp 218 4133 4134
intro 4135
spec 189 1 599
mp 183 4137 3760
intro 4138
gen 4139
mp 213 4136 4140
intro 4141
= 160 17
imp 4143 80
all 4144
imp 4145 80
spec 172 5 599
imp 99 3264
imp 420 4148
= 313 17
imp 4150 80
all 4151
imp 4152 80
imp 99 3052
imp 4153 4154
all 4155
spec 116 6 599
spec 4156 1 4157
spec 4149 5 4158
imp 358 3264
imp 112 4160
spec 201 5 599
spec 4161 1 4162
mp 99 4163 599
mp 178 4164 599
mp 177 4159 4165
mp 195 4166 599
mp 4146 4147 4167
intro 4168
dne 4169
intro 4170
intro 4171
gen 4172
gen 4173
mp 206 4142 4174
intro 4175
mp 183 4137 599
spec 426 1 599
= 2792 1
= 1 124
refl 126
law 4181
subst 4180 126 17 599 4182
subst 257 17 126 4183 2892
= 2792 119
+ 51 2050
+ 103 184
+ 118 6
= 1 4188
= 4188 1
+ 103 207
+ 51 5
+ 118 4192
= 4193 1
+ 51 104
+ 51 2737
= 4196 207
= 119 1974
spec 15 103 599
spec 4198 1 4199
refl 4195
law 4201
subst 4197 104 2050 4200 4202
+ 118 207
+ 51 119
= 4204 4205
+ 314 8
+ 5 532
= 4207 4208
all 4209
spec 34 103 599
spec 4210 51 4211
spec 4206 1 4212
subst 4194 4195 4186 4203 4213
= 4188 119
= 6 1
spec 15 1 599
spec 14 51 4217
+ 5 51
= 1 4219
= 4219 1
+ 1 0
s 4222
+ 5 0
s 4224
= 4225 184
add0 1
law 4227
refl 4223
law 4229
subst 4226 4222 1 4228 4230
addS 1 0
law 4232
subst 4221 4223 184 4231 4233
refl 2243
law 4235
subst 4220 2243 184 4234 4236
subst 4216 2243 207 4218 4237
refl 4187
law 4239
subst 4215 184 207 4238 4240
subst 4190 4191 4186 4214 4241
subst 4189 4187 4186 4242 4240
+ 51 103
+ 4244 1
+ 51 118
+ 4246 5
= 4247 1
+ 4246 1
= 4249 4205
+ 4192 1
+ 51 8
= 4251 4252
all 4253
spec 23 51 599
spec 4254 103 4255
spec 4250 1 4256
subst 4248 4195 4186 4203 4257
= 2792 13
= 312 1
spec 4198 51 4199
+ 118 51
= 1 4262
= 4262 1
+ 103 0
s 4265
+ 118 0
s 4267
= 4268 184
add0 103
law 4270
refl 4266
law 4272
subst 4269 4265 103 4271 4273
addS 103 0
law 4275
subst 4264 4266 219 4274 4276
refl 2226
law 4278
subst 4263 2226 219 4277 4279
subst 4260 2226 4244 4261 4280
refl 335
law 4282
subst 4259 219 4244 4281 4283
subst 4179 4245 4186 4258 4284
subst 4179 4186 4187 4243 4285
subst 4185 184 5 3811 4286
subst 4179 126 17 4184 4287
mp 417 4178 4288
intro 4289
mp 428 599 4290
intro 4291
gen 4292
mp 187 4177 4293
intro 4294
dne 4295
mp 420 599 4296
intro 4297
= 103 104
= 1 4265
+ 17 0
add0 17
law 4302
refl 4301
law 4304
subst 4300 4301 17 4303 4305
subst 4299 0 1 3758 4306
subst 2479 25 5 599 4307
mp 37 599 4308
intro 4309
dne 4310
mp 420 599 4311
intro 4312
mp 183 4298 4313
intro 4314
dne 4315
mp 420 599 4316
intro 4317
gen 4318
mp 98 599 4319
intro 4320
dne 4321
intro 4322
intro 4323
gen 4324
gen 4325
mp 202 4176 4326
intro 4327
imp 177 80
= 8 159
imp 4330 80
all 4331
imp 4332 80
imp 4329 4333
all 4334
imp 197 4335
all 4336
imp 88 80
= 8 0
imp 4339 80
all 4340
imp 4341 80
imp 4338 4342
all 4343
ind 197
mp 88 599 2880
intro 4346
dne 4347
intro 4348
gen 4349
mp 4344 4345 4350
= 25 219
imp 4352 80
all 4353
imp 4354 80
= 8 312
imp 4356 80
all 4357
imp 4358 80
spec 166 1 599
spec 165 17 4360
= 119 5
imp 4362 80
all 4363
imp 4364 80
imp 4365 80
imp 4366 3116
spec 4367 1 599
imp 4365 3074
spec 166 17 599
spec 4369 1 4370
mp 112 4371 599
subst 3052 184 5 3811 4372
mp 420 599 4373
intro 4374
mp 3660 4368 4375
mp 3664 4361 4376
subst 4359 184 5 3811 4377
mp 4355 599 4378
intro 4379
gen 4380
mp 187 4177 4381
intro 4382
dne 4383
mp 4333 599 4384
intro 4385
= 8 219
imp 4387 80
all 4388
imp 4389 80
spec 88 6 599
subst 4390 0 1 3758 4391
mp 4333 599 4392
intro 4393
mp 183 4386 4394
intro 4395
dne 4396
intro 4397
gen 4398
intro 4399
gen 4400
mp 4337 4351 4401
mp 198 4328 4402
intro 4403
= 184 0
imp 4405 80
= 6 184
imp 4407 80
all 4408
imp 4409 80
imp 4406 4410
imp 189 4411
all 4412
= 0 0
imp 4414 80
= 0 184
imp 4416 80
all 4417
imp 4418 80
imp 4415 4419
ind 189
mp 4414 599 2394
intro 4422
dne 4423
intro 4424
mp 4420 4421 4425
= 184 184
spec 4408 1 599
refl 184
law 4429
mp 4427 4428 4430
intro 4431
intro 4432
intro 4433
gen 4434
mp 4413 4426 4435
mp 190 4404 4436
intro 4437
mp 177 4159 599
spec 101 1 599
spec 100 5 4440
subst 282 5 1 599 3753
mp 3005 4441 4442
mp 195 4439 4443
mp 4146 4147 4444
intro 4445
intro 4446
gen 4447
gen 4448
mp 181 4438 4449
intro 4450
nz 1
law 4452
+ 5 184
= 4454 4224
+ 1 6
= 4456 4222
= 6 0
imp 4457 4458
+ 1 159
= 4460 13
= 159 5
imp 4461 4462
all 4463
spec 46 184 599
spec 4464 0 4465
spec 4459 5 4466
+ 17 6
= 4468 1
+ 159 5
= 4470 1
= 1 4301
add0 5
law 4473
refl 4224
law 4475
subst 4472 4224 5 4474 4476
subst 4471 5 4224 4477 599
+ 51 13
= 1 4470
+ 2212 5
= 4481 1
+ 51 18
= 4483 207
= 25 42
spec 15 5 599
spec 4485 1 4486
refl 4252
law 4488
subst 4484 8 13 4487 4489
+ 2212 1
= 4491 2215
spec 4254 5 4255
spec 4492 1 4493
subst 4482 4252 4479 4490 4494
= 4470 13
spec 4485 51 4486
= 1 2224
= 2224 1
s 4301
= 4500 184
refl 4225
law 4502
subst 4501 4224 5 4474 4503
addS 5 0
law 4505
subst 4499 4225 6 4504 4506
refl 4219
law 4508
subst 4498 4219 6 4507 4509
subst 4018 4219 4192 4497 4510
refl 7
law 4512
subst 4496 6 4192 4511 4513
subst 4471 4251 4479 4495 4514
subst 4480 7 4479 4515 4513
+ 5 207
+ 17 4192
= 4518 1
spec 2216 1 2222
subst 4519 4252 4479 4490 4520
= 4468 25
refl 4454
law 4523
subst 4522 184 207 4238 4524
subst 4469 4517 4479 4521 4525
subst 4469 4479 7 4516 4526
subst 4469 7 4224 4478 4527
mp 4455 4467 4528
mp 4405 4453 4529
mp 80 599 4530
intro 4531
gen 4532
mp 170 599 4533
intro 4534
dne 4535
intro 4536
gen 4537
mp 173 4451 4538
intro 4539
spec 3105 1 599
= 2714 184
= 1 126
refl 25
law 4544
subst 4543 25 5 599 4545
subst 282 5 25 4546 3753
+ 51 42
= 1 411
= 411 1
+ 42 51
+ 5 103
+ 4552 51
= 4553 1
+ 1 2212
= 4517 4252
spec 34 1 599
spec 33 51 4557
spec 4556 17 4558
+ 1 2224
+ 5 2226
= 4561 8
refl 4560
law 4563
subst 4562 2224 2212 2229 4564
+ 4552 1
= 4566 2218
spec 23 1 599
spec 22 17 4568
spec 4567 51 4569
subst 4554 4560 4555 4565 4570
subst 4554 4555 4548 4559 4571
s 42
= 1 4553
+ 42 0
s 4575
+ 4552 0
s 4577
= 4578 184
add0 42
law 4580
refl 4576
law 4582
subst 4579 4575 42 4581 4583
addS 42 0
law 4585
subst 4554 4576 4573 4584 4586
refl 4551
law 4588
subst 4574 4551 4573 4587 4589
= 411 184
spec 2051 1 2052
refl 2839
law 4593
subst 4591 25 42 4592 4594
subst 4550 4573 4551 4590 4595
subst 4550 4551 4548 4572 4596
subst 4549 2839 4548 4597 4594
+ 4244 5
= 4599 1
+ 51 126
= 4601 207
refl 2215
law 4603
subst 4602 25 42 4592 4604
= 4245 4195
spec 4254 17 4255
spec 4606 1 4607
subst 4600 2215 4548 4605 4608
= 2714 13
= 219 1
= 1 2226
= 2226 1
= 4266 184
refl 4500
law 4615
subst 4614 4301 17 4303 4616
addS 17 0
law 4618
subst 4613 4500 159 4617 4619
refl 2224
law 4621
subst 4612 2224 159 4620 4622
subst 4611 2224 2212 2229 4623
refl 160
law 4625
subst 4610 159 2212 4624 4626
subst 2844 4491 4548 4609 4627
subst 2844 4548 2839 4598 4628
subst 4542 25 5 4547 4629
mp 161 4541 4630
intro 4631
mp 3107 599 4632
intro 4633
gen 4634
mp 98 599 4635
intro 4636
dne 4637
intro 4638
gen 4639
gen 4640
mp 167 4540 4641
intro 4642
spec 121 1 599
+ 104 5
= 4645 18
+ 2737 1
= 4647 104
= 2737 103
imp 4648 4649
+ 314 17
+ 4651 1
= 4652 8
= 4651 5
imp 4653 4654
all 4655
spec 40 104 599
spec 4656 17 4657
spec 4650 5 4658
+ 2737 17
= 4660 1
+ 1 4552
+ 124 5
= 1 4663
= 4663 1
+ 17 118
+ 4666 5
= 4667 1
+ 5 2050
spec 2220 1 2221
spec 32 103 4670
+ 17 2737
= 4672 25
refl 2218
law 4674
subst 4673 104 2050 4200 4675
+ 4666 1
+ 17 119
= 4677 4678
spec 2237 103 2238
spec 4679 1 4680
subst 4668 2218 4669 4676 4681
subst 4668 4669 4662 4671 4682
= 4663 13
spec 4198 5 4199
refl 150
law 4686
subst 4684 126 4552 4685 4687
subst 4665 4566 4662 4683 4688
subst 4664 150 4662 4689 4687
+ 2050 5
+ 5 118
+ 4692 17
= 4693 1
+ 1 126
+ 5 124
= 4696 8
refl 4695
law 4698
subst 4697 126 4552 4685 4699
+ 4692 1
+ 5 119
= 4701 4702
spec 22 103 4568
spec 4703 5 4704
subst 4694 4695 4662 4700 4705
= 4660 42
refl 4645
law 4708
subst 4707 104 2050 4200 4709
subst 4661 4691 4662 4706 4710
subst 4661 4662 150 4690 4711
subst 4661 150 18 599 4712
mp 4646 4659 4713
mp 105 4644 4714
intro 4715
mp 123 599 4716
intro 4717
gen 4718
mp 153 599 4719
intro 4720
dne 4721
intro 4722
gen 4723
gen 4724
gen 4725
mp 158 4643 4726
intro 4727
= 2947 137
imp 4729 80
all 4730
imp 4731 80
* 458 118
+ 4733 1
= 4734 2946
imp 4735 80
all 4736
imp 4737 80
* 5 103
+ 4739 2297
+ 2946 4740
= 4741 137
spec 4736 4740 599
* 17 118
+ 4744 61
+ 4733 4745
= 4746 3265
+ 458 17
= 1 4748
refl 2750
law 4750
subst 4749 2750 118 599 4751
subst 2326 118 2750 4752 3232
* 4748 5
+ 4744 4754
+ 4733 4755
* 4748 1
= 4756 4757
= 1 2737
refl 104
law 4760
subst 4759 104 17 599 4761
subst 257 17 104 4762 2892
= 4756 1
* 103 314
+ 4739 4765
+ 3290 4766
+ 61 4767
* 2750 104
* 4748 2737
= 1 4770
= 4770 1
+ 5 314
* 4773 2050
+ 17 458
* 4775 4692
= 4776 1
+ 61 4739
+ 3290 4765
+ 4778 4779
* 5 17
+ 4781 4744
* 5 458
* 118 458
+ 4783 4784
+ 4782 4785
= 4786 1
+ 4739 4779
+ 61 4788
+ 4744 4785
+ 4781 4790
+ 4781 1
= 4791 4792
+ 4783 1
+ 4744 4794
+ 4744 1
+ 4783 4796
= 4795 4797
+ 4765 8
+ 4765 1
+ 5 4800
= 4799 4801
all 4802
spec 34 4739 599
spec 4803 3290 4804
spec 4798 4765 4805
refl 4789
law 4807
subst 4793 4788 4767 4806 4808
+ 4782 1
+ 4781 4796
= 4810 4811
* 17 103
+ 4813 5
+ 4814 1
+ 4813 8
= 4815 4816
all 4817
spec 23 61 599
spec 4818 4739 4819
spec 4812 4779 4820
subst 4787 4789 4768 4809 4821
* 5 2050
* 314 2050
+ 4823 4824
* 17 4692
* 458 4692
+ 4826 4827
= 4828 1
+ 4778 4824
+ 4782 4827
= 4831 4810
= 4827 1
+ 568 2946
+ 2521 4733
= 4835 1
+ 3290 2946
+ 4783 4733
= 4838 4794
spec 1977 103 1978
refl 4837
law 4841
subst 4839 2946 4765 4840 4842
+ 1 4733
= 4835 4844
spec 1977 1 1978
refl 4834
law 4847
subst 4845 568 3290 4846 4848
subst 4836 4837 4779 4843 4849
* 458 8
+ 2521 468
= 4851 4852
spec 2044 1 2045
spec 4853 103 4854
subst 4833 4834 4779 4850 4855
refl 4830
law 4857
subst 4832 4824 4779 4856 4858
+ 1 4827
= 4828 4860
= 4826 1
+ 56 4739
+ 66 4744
+ 1 4744
= 4864 4865
= 67 2424
spec 63 5 599
spec 4867 1 4868
refl 4863
law 4870
subst 4866 56 61 4869 4871
* 103 8
+ 139 263
= 4873 4874
all 4875
spec 71 5 599
spec 4876 1 4877
spec 69 103 4878
subst 4862 4863 4778 4872 4879
refl 4825
law 4881
subst 4861 4823 4778 4880 4882
subst 4829 4830 4780 4859 4883
* 4775 1
+ 67 468
= 4885 4886
* 126 1
+ 263 56
= 4888 4889
all 4890
spec 77 5 599
spec 4891 314 4892
spec 4887 2050 4893
subst 4777 4825 4780 4884 4894
subst 4777 4780 4768 4822 4895
* 4773 104
* 4775 2737
= 4898 4885
refl 4897
law 4900
subst 4899 104 2050 4200 4901
* 1 2737
= 4770 4903
spec 1583 5 1584
refl 4769
law 4906
subst 4904 2750 4773 4905 4907
subst 4772 4897 4774 4902 4908
subst 4772 4774 4768 4896 4909
subst 4771 4769 4768 4910 4907
+ 3290 4739
+ 61 4912
+ 4765 4913
+ 4783 4744
+ 4781 4915
+ 4784 4916
= 4917 1
+ 4765 4912
+ 61 4919
+ 4784 4915
+ 4781 4921
= 4922 4792
= 4921 1
+ 4765 4739
+ 3290 4925
+ 4784 4744
+ 4783 4927
= 4928 4794
+ 4784 1
+ 1 4784
= 4930 4931
spec 15 4765 599
spec 4932 4739 4933
refl 4926
law 4935
subst 4929 4925 4766 4934 4936
+ 4784 4794
+ 4783 4930
= 4938 4939
* 314 455
+ 4941 8
+ 4941 1
+ 5 4943
= 4942 4944
all 4945
spec 34 4765 599
spec 4946 3290 4947
spec 4940 4739 4948
subst 4924 4926 4767 4937 4949
refl 4920
law 4951
subst 4923 4919 4767 4950 4952
+ 4784 4792
+ 4781 4930
= 4954 4955
spec 4946 61 4947
spec 4956 4912 4957
subst 4918 4920 4768 4953 4958
* 2750 1
+ 4739 4960
+ 4765 4961
+ 4784 4755
= 4963 4930
= 4755 1
+ 61 3290
+ 4739 4966
+ 4781 4783
+ 4744 4968
= 4969 1
+ 4739 3290
+ 61 4971
+ 4744 4783
+ 4781 4973
= 4974 4792
= 4796 4865
spec 15 4739 599
spec 4976 3290 4977
refl 4972
law 4979
subst 4975 4971 4912 4978 4980
+ 4744 4792
= 4982 4811
spec 4803 61 4804
spec 4983 3290 4984
subst 4970 4972 4913 4981 4985
= 4755 4796
= 4754 1
* 4773 1
* 4775 5
= 4990 1
+ 56 568
+ 66 2521
= 4993 1
+ 61 568
+ 4781 2521
= 4996 4792
refl 4995
law 4998
subst 4997 568 3290 4846 4999
+ 1 2521
= 4993 5001
refl 4992
law 5003
subst 5002 56 61 4869 5004
subst 4994 4995 4966 5000 5005
spec 4887 1 4893
subst 4991 4992 4966 5006 5007
= 4754 61
refl 4960
law 5010
subst 5009 2750 4773 4905 5011
subst 4988 4989 4966 5008 5012
refl 4961
law 5014
subst 4987 4960 4966 5013 5015
subst 4965 4967 4913 4986 5016
refl 4962
law 5018
subst 4964 4961 4913 5017 5019
+ 1 4755
= 4756 5021
+ 2946 4961
refl 5023
law 5024
subst 5022 2946 4765 4840 5025
subst 4764 4962 4914 5020 5026
subst 4764 4914 4768 4959 5027
subst 4764 4768 4769 4911 5028
subst 4758 104 17 4763 5029
subst 4747 2750 118 4753 5030
mp 4742 4743 5031
intro 5032
mp 4738 599 5033
intro 5034
gen 5035
mp 107 599 5036
intro 5037
dne 5038
mp 4732 599 5039
intro 5040
gen 5041
mp 122 599 5042
intro 5043
dne 5044
intro 5045
intro 5046
gen 5047
gen 5048
gen 5049
gen 5050
mp 149 4728 5051
intro 5052
+ 2681 1
= 5054 124
imp 5055 80
all 5056
imp 5057 80
+ 2700 1
= 5059 2681
imp 5060 80
all 5061
imp 5062 80
+ 2681 8
= 5064 124
spec 5061 8 599
+ 2700 18
= 5067 2050
+ 4748 1
= 5067 5069
= 5067 1
+ 103 314
+ 5 5072
+ 1 5073
+ 2750 104
+ 4748 2737
= 1 5076
= 5076 1
+ 4773 2050
+ 4775 4692
= 5080 1
+ 1 5072
+ 5 5082
spec 32 5072 4670
+ 314 2050
+ 5 5085
+ 458 4692
+ 17 5087
= 5088 25
= 5087 1
+ 1 2681
+ 5 2700
= 5092 8
spec 1583 103 1584
refl 5091
law 5095
subst 5093 2681 5072 5094 5096
spec 2177 1 2178
spec 1950 103 5098
subst 5090 5091 5082 5097 5099
refl 5086
law 5101
subst 5089 5085 5082 5100 5102
+ 4775 1
+ 17 622
= 5104 5105
spec 2237 314 2238
spec 5106 2050 5107
subst 5081 5086 5083 5103 5108
subst 5081 5083 5074 5084 5109
+ 4773 104
+ 4775 2737
= 5112 5104
refl 5111
law 5114
subst 5113 104 2050 4200 5115
+ 1 2737
= 5076 5117
refl 5075
law 5119
subst 5118 2750 4773 4905 5120
subst 5078 5111 5079 5116 5121
subst 5078 5079 5074 5110 5122
subst 5077 5075 5074 5123 5120
+ 5072 13
+ 118 458
+ 5126 2018
= 5127 1
+ 1 4773
+ 103 5129
+ 5 4775
+ 118 5131
= 5132 1
+ 103 4773
+ 1 5134
+ 118 4775
+ 5 5136
= 5137 8
+ 118 25
= 5139 4678
spec 4210 5 4211
spec 5140 314 5141
refl 5135
law 5143
subst 5138 5134 5073 5142 5144
+ 118 8
= 5146 4702
spec 4210 1 4211
spec 5147 4773 5148
subst 5133 5135 5074 5145 5149
+ 314 13
+ 103 5151
+ 458 2018
+ 118 5153
= 5154 119
= 5153 1
+ 1 2750
+ 5 4748
= 5158 8
refl 5157
law 5160
subst 5159 2750 4773 4905 5161
spec 1950 5 5098
subst 5156 5157 5129 5162 5163
refl 5152
law 5165
subst 5155 5151 5129 5164 5166
+ 5126 1
+ 118 622
= 5168 5169
+ 2750 1
= 5171 4207
all 5172
spec 23 103 599
spec 5173 314 5174
spec 5170 13 5175
subst 5128 5152 5130 5167 5176
subst 5128 5130 5074 5150 5177
+ 5072 8
+ 5126 18
= 5180 5168
refl 5179
law 5182
subst 5181 8 13 4487 5183
+ 1 18
= 5067 5185
refl 5064
law 5187
subst 5186 2681 5072 5094 5188
subst 5071 5179 5125 5184 5189
subst 5071 5125 5074 5178 5190
subst 5071 5074 5075 5124 5191
subst 5070 104 17 4763 5192
subst 5068 2750 118 4753 5193
mp 5065 5066 5194
intro 5195
mp 5063 599 5196
intro 5197
gen 5198
mp 107 599 5199
intro 5200
dne 5201
mp 5058 599 5202
intro 5203
gen 5204
mp 122 599 5205
intro 5206
dne 5207
intro 5208
intro 5209
gen 5210
gen 5211
gen 5212
gen 5213
mp 136 5053 5214
intro 5215
= 119 17
imp 5217 80
all 5218
imp 5219 80
= 5146 17
spec 3092 8 599
+ 314 18
= 5223 1
= 5223 13
= 1 4651
refl 2737
law 5227
subst 5226 2737 103 599 5228
refl 103
law 5230
subst 2295 103 2737 5229 5231
+ 1 4692
+ 4651 5
= 1 5234
= 5234 1
+ 17 314
+ 5237 5
= 5238 1
+ 5 1974
spec 32 118 4670
+ 17 2750
= 5242 25
spec 1939 1 1940
refl 4702
law 5245
subst 5243 119 1974 5244 5246
+ 5237 1
+ 17 532
= 5248 5249
spec 2237 118 2238
spec 5250 1 5251
subst 5239 4702 5240 5247 5252
subst 5239 5240 5233 5241 5253
= 5234 13
spec 1939 5 1940
refl 4647
law 5257
subst 5255 2737 4692 5256 5258
subst 5236 4701 5233 5254 5259
subst 5235 4647 5233 5260 5258
+ 118 13
+ 314 2018
= 5263 1
+ 5 4651
= 5265 8
refl 5117
law 5267
subst 5266 2737 4692 5256 5268
spec 1951 1 1952
spec 4209 5 5270
subst 5264 5117 5233 5269 5271
= 5223 532
refl 5146
law 5274
subst 5273 8 13 4487 5275
subst 5224 5262 5233 5272 5276
subst 5224 5233 4647 5261 5277
subst 5225 2737 103 5232 5278
subst 5224 104 17 4763 5279
mp 5221 5222 5280
intro 5281
mp 3094 599 5282
intro 5283
gen 5284
mp 107 599 5285
intro 5286
dne 5287
mp 5220 599 5288
intro 5289
gen 5290
mp 107 599 5291
intro 5292
dne 5293
intro 5294
intro 5295
gen 5296
gen 5297
gen 5298
mp 117 5216 5299
intro 5300
= 4224 1
spec 97 0 599
= 4301 1
subst 5304 5 1 599 4474
mp 5302 5303 5305
intro 5306
intro 5307
gen 5308
gen 5309
mp 102 5301 5310
intro 5311
= 2243 184
spec 91 51 599
= 1 6
subst 5315 184 207 4238 4430
subst 4221 207 184 5316 4218
mp 5313 5314 5317
intro 5318
gen 5319
mp 94 5312 5320
intro 5321
spec 86 1 599
mp 3 5323 2419
intro 5324
gen 5325
mp 89 5322 5326
intro 5327
= 4222 1
spec 81 0 599
mp 5329 5330 4228
intro 5331
gen 5332
mp 84 5328 5333
intro 5334
* 619 5
= 5336 1
* 1 18
* 5 619
= 5339 1
+ 2424 61
+ 4739 4781
= 5342 1
+ 67 61
+ 139 4781
= 5345 388
spec 63 1 599
spec 62 5 5347
refl 5344
law 5349
subst 5346 61 56 5348 5350
+ 1 4781
= 5342 5352
spec 62 17 5347
refl 5341
law 5355
subst 5353 2424 67 5354 5356
subst 5343 5344 74 5351 5357
* 5 104
+ 4739 56
= 5359 5360
spec 71 1 599
spec 70 17 5362
spec 5361 5 5363
subst 5340 5341 74 5358 5364
* 619 1
* 1 619
= 5366 5367
spec 63 18 599
spec 5368 1 5369
subst 5337 5338 74 5365 5370
gen 5371
gen 5372
gen 5373
mp 78 5335 5374
intro 5375
* 17 4454
* 17 184
+ 66 5378
= 5377 5379
imp 69 5380
all 5381
* 5 4222
* 5 0
+ 56 5384
= 5383 5385
ind 69
* 17 4224
= 5388 1
= 66 1
+ 56 0
+ 66 0
= 5392 242
* 17 0
= 1 5394
mul0 5
law 5396
refl 5384
law 5398
subst 5395 5384 0 5397 5399
refl 5391
law 5401
subst 5393 0 5384 5400 5402
= 1 5392
add0 56
law 5405
subst 5404 5391 56 5406 5402
subst 5390 5391 5385 5403 5407
= 5388 67
refl 5383
law 5410
subst 5409 4222 1 4228 5411
subst 5389 56 5385 5408 5412
mp 5386 5387 5413
* 103 4468
= 5415 1
* 17 9
* 103 1564
= 5418 1
+ 65 17
* 103 18
+ 5421 103
= 5422 1
+ 68 17
+ 374 139
+ 5425 103
= 5426 1
+ 67 17
+ 66 5428
+ 139 103
+ 374 5430
= 5431 375
* 103 6
= 1 5433
mulS 17 1
law 5435
refl 5378
law 5437
subst 5434 5378 5428 5436 5438
refl 5429
law 5440
subst 5432 5428 5378 5439 5441
+ 5425 1
+ 374 388
= 5443 5444
+ 2487 1
+ 340 8
= 5446 5447
all 5448
spec 23 66 599
spec 5449 67 5450
spec 5445 17 5451
subst 5427 5429 5379 5442 5452
= 5422 2050
refl 5420
law 5455
subst 5454 65 68 599 5456
subst 5423 5424 5379 5453 5457
mulS 17 8
law 5459
subst 5419 5420 5379 5458 5460
= 5415 263
addS 5 1
law 5463
refl 5377
law 5465
subst 5462 4454 9 5464 5466
subst 5416 5417 5379 5461 5467
intro 5468
gen 5469
mp 5382 5414 5470
gen 5471
gen 5472
mp 72 5376 5473
intro 5474
* 5 184
* 184 5
= 5476 5477
imp 62 5478
all 5479
* 1 0
= 5481 48
ind 62
= 5384 1
= 1 2422
spec 49 1 599
refl 48
law 5487
subst 5485 48 0 5486 5488
mul0 1
law 5490
subst 5484 0 48 5489 5491
mp 5482 5483 5492
* 17 6
= 5494 1
+ 56 5
+ 66 17
= 5497 1
+ 61 5
* 6 17
= 1 5500
spec 59 1 599
spec 58 5 5502
refl 5477
law 5504
subst 5501 5477 5499 5503 5505
= 5497 42
refl 5496
law 5508
subst 5507 56 61 599 5509
subst 5498 5499 5477 5506 5510
mulS 5 1
law 5512
subst 5495 5496 5477 5511 5513
intro 5514
gen 5515
mp 5480 5493 5516
gen 5517
mp 64 5475 5518
intro 5519
* 6 184
+ 5476 184
= 5521 5522
imp 58 5523
all 5524
+ 5481 0
= 3949 5526
ind 58
= 3953 1
+ 5384 0
= 1 5530
add0 5481
law 5532
refl 5526
law 5534
subst 5531 5526 5481 5533 5535
= 1 5384
refl 5481
law 5538
subst 5537 5481 0 5491 5539
subst 2385 5481 5526 5536 5540
subst 5529 0 5526 5541 3957
mp 5527 5528 5542
* 159 6
= 5544 1
+ 3124 159
= 5546 1
+ 57 6
+ 66 5
+ 5549 159
= 5550 1
+ 57 5
s 5552
+ 5549 17
s 5554
= 5555 1
+ 5496 1
s 5557
+ 5497 5
s 5559
= 5560 1
+ 5496 184
+ 5497 6
= 5563 4456
= 1 5494
refl 5476
law 5566
subst 5565 5476 5496 5513 5567
refl 5562
law 5569
subst 5564 5496 5476 5568 5570
= 1 5563
addS 5496 1
law 5573
subst 5572 5562 5558 5574 5570
subst 5561 5562 5522 5571 5575
= 5555 184
+ 5549 1
+ 242 5
= 5578 5579
+ 2410 1
+ 375 5
= 5581 5582
all 5583
spec 29 56 599
spec 5584 1 5585
spec 5580 5 5586
refl 5553
law 5588
subst 5577 5552 5557 5587 5589
subst 5556 5558 5522 5576 5590
addS 57 5
law 5592
subst 5551 5553 5522 5591 5593
= 5546 4460
subst 5595 55 57 599 4088
subst 5547 5548 5522 5594 5596
mulS 6 1
law 5598
subst 5545 4086 5522 5597 5599
intro 5600
gen 5601
mp 5525 5543 5602
gen 5603
mp 60 5520 5604
intro 5605
* 5 51
= 5607 1
+ 5481 1
+ 5384 5
= 5610 1
= 5610 13
refl 5609
law 5613
subst 5612 5481 0 5491 5614
subst 5611 2 1 2419 5615
mulS 1 0
law 5617
subst 5608 5609 1 5616 5618
gen 5619
mp 54 5606 5620
intro 5621
* 0 184
= 5623 0
imp 49 5624
all 5625
* 0 0
= 5627 0
ind 49
mul0 0
law 5630
mp 5628 5629 5631
* 0 6
= 5633 1
+ 48 0
+ 2422 0
= 5636 1
add0 48
law 5638
subst 5637 48 0 599 5639
mulS 0 1
law 5641
subst 5634 5635 0 5640 5642
intro 5643
gen 5644
mp 5626 5632 5645
mp 50 5622 5646
intro 5647
= 104 25
imp 5649 2944
= 119 8
imp 5651 2506
all 5652
spec 40 17 599
spec 5653 5 5654
spec 5650 1 5655
= 126 1
= 4552 1
spec 14 5 4217
subst 5658 13 8 5659 599
subst 5657 42 8 5660 4592
mp 36 5656 5661
intro 5662
gen 5663
gen 5664
gen 5665
mp 47 5648 5666
intro 5667
+ 17 184
= 5669 4454
imp 5670 37
imp 38 5671
all 5672
= 4224 4222
imp 5674 95
ind 38
subst 5304 4222 1 4228 599
subst 357 4224 1 5677 4477
intro 5678
mp 5675 5676 5679
= 2839 9
inj 25 8
law 5682
+ 103 6
= 5684 1
subst 5685 4454 9 5464 599
= 1 5684
addS 17 1
law 5688
refl 5669
law 5690
subst 5687 5669 2839 5689 5691
subst 4550 5669 9 5686 5692
mp 5681 5683 5693
mp 36 599 5694
intro 5695
intro 5696
gen 5697
mp 5673 5680 5698
gen 5699
gen 5700
mp 41 5668 5701
intro 5702
+ 103 18
= 5704 1
+ 619 5
= 5706 1
+ 2018 1
spec 2235 1 2239
= 5706 13
refl 19
law 5711
subst 5710 18 2018 2053 5712
subst 5707 5708 31 5709 5713
= 1 5706
+ 619 1
+ 103 25
= 5716 5717
= 4647 5146
all 5719
spec 23 17 599
spec 5720 5 5721
spec 5718 1 5722
subst 5715 19 20 5723 5712
subst 5705 19 31 5714 5724
gen 5725
gen 5726
gen 5727
mp 35 5703 5728
intro 5729
+ 17 13
+ 126 17
= 1 5732
spec 5720 1 5721
spec 2236 5 5734
refl 26
law 5736
subst 5733 26 5731 5735 5737
= 5704 104
refl 20
law 5740
subst 5739 8 13 4487 5741
subst 5705 5731 26 5738 5742
subst 5707 20 26 5743 5723
gen 5744
gen 5745
gen 5746
mp 30 5730 5747
intro 5748
+ 18 184
+ 17 4454
= 5750 5751
imp 21 5752
all 5753
+ 8 0
+ 5 4222
= 5755 5756
ind 21
+ 18 0
= 5759 1
= 18 25
= 1 4224
refl 4222
law 5763
subst 5762 4222 1 4228 5764
refl 8
law 5766
subst 5761 1 4222 5765 5767
add0 8
law 5769
subst 5760 8 5756 5768 5770
mp 5757 5758 5771
+ 619 6
= 5773 1
s 19
s 5706
= 5776 1
s 20
s 5704
= 5779 1
+ 17 9
+ 103 1564
= 5782 104
= 1 4468
subst 5784 4454 9 5464 4524
refl 5781
law 5786
subst 5783 9 4454 5785 5787
= 1 5782
addS 17 8
law 5790
subst 5789 5781 5778 5791 5787
subst 5780 5781 5751 5788 5792
= 5776 184
refl 5775
law 5795
subst 5794 19 20 599 5796
subst 5777 5778 5751 5793 5797
addS 18 1
law 5799
subst 5774 5775 5751 5798 5800
intro 5801
gen 5802
mp 5754 5772 5803
gen 5804
gen 5805
mp 24 5749 5806
intro 5807
+ 184 5
= 4454 5809
imp 14 5810
all 5811
= 4222 2
ind 14
+ 0 5
= 1 5815
refl 2
law 5817
subst 5816 2 1 2419 5818
subst 5302 1 2 5819 4228
mp 5813 5814 5820
= 1564 1
s 13
+ 6 17
= 1 5824
spec 11 1 599
spec 10 5 5826
refl 5809
law 5828
subst 5825 5809 5823 5827 5829
= 1564 184
refl 9
law 5832
subst 5831 8 13 599 5833
subst 5822 5823 5809 5830 5834
subst 4469 9 5809 5835 5464
intro 5836
gen 5837
mp 5812 5821 5838
gen 5839
mp 16 5808 5840
intro 5841
+ 6 184
s 4454
= 5843 5844
imp 10 5845
all 5846
+ 184 0
= 5848 4223
ind 10
+ 6 0
= 5851 1
subst 4407 1 4222 5765 4430
add0 184
law 5854
subst 5852 184 4223 5853 5855
mp 5849 5850 5856
+ 159 6
= 5858 1
s 7
s 4470
= 5861 1
s 9
s 1564
= 5864 184
refl 5863
law 5866
subst 5865 9 4454 5785 5867
= 5861 184
refl 5860
law 5870
subst 5869 7 9 599 5871
subst 5862 5863 5844 5868 5872
addS 6 1
law 5874
subst 5859 5860 5844 5873 5875
intro 5876
gen 5877
mp 5847 5857 5878
gen 5879
mp 12 5842 5880
intro 5881
+ 0 184
= 5883 184
imp 3 5884
all 5885
+ 0 0
= 5887 0
ind 3
add0 0
law 5890
mp 5888 5889 5891
+ 0 6
= 5893 1
s 2
s 5815
= 5896 184
refl 5895
law 5898
subst 5897 2 1 599 5899
addS 0 1
law 5901
subst 5894 5895 184 5900 5902
intro 5903
gen 5904
mp 5886 5892 5905
mp 4 5882 5906"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 8
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 1
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 8 result2
    (link Peanis.Theory.pa target part2.rest 1 result3 bodyOk))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (∀ n4 : Nat, (((((n2 = 0) → (n3 = n0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n2) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n2) → False)) → False) → (((∀ n5 : Nat, ((((n2 * n5) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n2 = 0) → (n4 = n1)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n2) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → (((∀ n5 : Nat, ((((n2 * n5) + n4) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n5 : Nat, (((n2 + n5) = (n3 + n4)) → False)) → False))))) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n2 = 0) → (n3 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → ((((n2 * n3) + n6) = (n0 + n1)) → False)) → False) → False)) → False)) → False)) → False) → (((((n2 = 0) → (n4 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → ((((n2 * n4) + n6) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n2 = 0) → (n5 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → ((((n2 * n5) + n6) = n1) → False)) → False) → False)) → False)) → False)) → False) → (n3 = ((n4 + n5) + (Nat.succ 0)))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (∀ n4 : Nat, ((((n2 = 0) → (n3 = n0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n2)) → ((∃ n5 : Nat, (((Nat.succ n3) + n5) = n2)) ∧ (∃ n5 : Nat, (((n2 * n5) + n3) = n0))))) → ((((n2 = 0) → (n4 = n1)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n2)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) ∧ (∃ n5 : Nat, (((n2 * n5) + n4) = n1))))) → (∃ n5 : Nat, ((n2 + n5) = (n3 + n4))))))) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((n2 = 0) → (n3 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) ∧ (((n2 * n3) + n6) = (n0 + n1)))))) → ((((n2 = 0) → (n4 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) ∧ (((n2 * n4) + n6) = n0))))) → ((((n2 = 0) → (n5 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) ∧ (((n2 * n5) + n6) = n1))))) → (n3 = ((n4 + n5) + (Nat.succ 0)))))))))))))) :=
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
