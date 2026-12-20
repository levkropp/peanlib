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
  peanis_table% "v n3
z
= 0 1
v n2
= 3 1
imp 2 4
s 1
v n0
+ 6 7
v n4
= 8 9
bot
imp 10 11
all 12
imp 13 11
v n1
s 15
+ 16 7
v n5
= 17 18
imp 19 11
all 20
imp 21 11
* 9 0
+ 23 7
v n6
= 24 25
imp 26 11
imp 22 27
imp 28 11
imp 29 11
all 30
imp 31 11
imp 14 32
imp 33 11
imp 5 34
imp 35 11
= 15 1
imp 2 37
* 9 3
+ 39 7
= 40 18
imp 41 11
imp 22 42
imp 43 11
imp 44 11
all 45
imp 46 11
imp 14 47
imp 48 11
imp 38 49
imp 50 11
= 7 1
imp 2 52
* 9 15
+ 54 7
+ 25 18
= 55 56
imp 57 11
imp 22 58
imp 59 11
imp 60 11
all 61
imp 62 11
imp 14 63
imp 64 11
imp 53 65
imp 66 11
+ 0 3
+ 68 7
= 69 15
imp 70 11
all 71
imp 72 11
imp 67 73
imp 51 74
imp 36 75
all 76
all 77
all 78
all 79
all 80
all 81"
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
= 5 1
= 25 5
imp 91 80
all 92
imp 93 80
imp 90 94
all 95
all 96
v n3
+ 98 1
= 99 17
imp 100 80
all 101
imp 102 80
= 99 5
imp 104 80
all 105
imp 106 80
imp 94 107
imp 103 108
all 109
all 110
all 111
v n4
+ 113 1
= 114 98
imp 115 80
all 116
imp 117 80
+ 113 17
+ 119 1
+ 98 5
= 120 121
imp 122 80
all 123
imp 124 80
imp 94 125
imp 118 126
all 127
all 128
all 129
all 130
* 113 17
+ 132 1
* 98 5
= 133 134
imp 135 80
all 136
imp 137 80
imp 94 138
imp 118 139
all 140
all 141
all 142
all 143
s 17
+ 145 1
= 146 6
imp 147 80
all 148
imp 149 80
imp 94 150
all 151
all 152
= 7 5
imp 154 80
all 155
imp 156 80
imp 157 80
all 158
= 146 5
imp 160 80
all 161
imp 162 80
imp 90 80
imp 163 164
all 165
all 166
= 1 0
imp 168 80
s 1
= 5 170
imp 171 80
all 172
imp 173 80
imp 169 174
all 175
imp 94 80
= 8 17
imp 178 80
all 179
imp 180 80
imp 177 181
all 182
all 183
imp 164 163
imp 94 185
all 186
all 187
imp 181 90
imp 94 189
all 190
all 191
+ 51 1
= 193 5
imp 194 80
all 195
imp 196 80
imp 197 174
all 198
= 193 6
imp 200 80
all 201
imp 202 80
all 203
s 98
= 7 205
imp 206 80
all 207
imp 208 80
* 205 1
+ 210 5
= 211 17
imp 212 80
all 213
imp 214 80
imp 215 80
imp 209 216
imp 217 80
imp 218 80
all 219
imp 220 80
all 221
all 222
= 7 98
imp 224 80
all 225
imp 226 80
+ 66 1
= 228 98
imp 229 80
imp 227 230
imp 231 80
imp 232 80
all 233
imp 234 80
imp 235 80
all 236
imp 237 80
imp 197 238
all 239
all 240
= 17 0
= 1 98
imp 242 243
= 193 98
imp 245 80
all 246
imp 247 80
* 98 1
+ 249 5
= 250 113
imp 251 80
all 252
imp 253 80
imp 254 80
imp 227 255
imp 256 80
imp 248 257
imp 258 80
imp 244 259
imp 260 80
imp 232 261
all 262
all 263
all 264
all 265
= 5 0
= 1 17
imp 267 268
= 193 17
imp 270 80
all 271
imp 272 80
= 7 17
imp 274 80
all 275
imp 276 80
+ 67 5
= 278 98
imp 279 80
all 280
imp 281 80
imp 282 80
imp 277 283
imp 284 80
imp 273 285
imp 286 80
imp 269 287
imp 288 80
imp 289 80
all 290
imp 291 80
all 292
all 293
imp 177 277
all 295
all 296
s 113
+ 298 1
v n5
s 300
= 299 301
imp 302 80
all 303
imp 304 80
* 298 5
+ 306 98
= 307 300
* 298 1
+ 309 17
= 310 300
imp 311 181
imp 308 312
imp 305 313
all 314
all 315
all 316
all 317
all 318
all 319
+ 205 1
= 321 300
imp 322 80
all 323
imp 324 80
* 113 98
+ 326 17
= 327 300
imp 328 80
imp 325 329
imp 330 80
= 7 300
imp 332 80
all 333
imp 334 80
* 113 5
+ 336 1
= 337 300
imp 338 80
imp 335 339
imp 340 80
= 98 5
= 17 1
imp 343 80
imp 342 344
imp 345 80
imp 341 346
imp 331 347
all 348
all 349
all 350
all 351
all 352
all 353
imp 242 267
= 7 113
imp 356 80
all 357
imp 358 80
* 98 17
+ 360 1
= 361 113
imp 362 80
imp 359 363
imp 364 80
imp 365 80
all 366
imp 367 80
imp 248 368
imp 369 80
imp 355 370
imp 371 80
imp 261 232
imp 372 373
imp 248 374
all 375
all 376
all 377
all 378
imp 261 229
imp 372 380
all 381
all 382
all 383
all 384
imp 267 168
imp 273 235
imp 387 80
imp 386 388
imp 389 80
all 230
imp 391 80
imp 390 392
all 393
all 394
all 395
= 299 98
imp 397 80
all 398
imp 399 80
s 119
+ 401 1
= 402 121
imp 403 80
all 404
imp 405 80
imp 94 406
imp 400 407
all 408
all 409
all 410
all 411
* 17 6
= 321 413
imp 414 80
all 415
imp 416 80
imp 390 417
imp 273 418
all 419
all 420
all 421
+ 134 1
= 423 113
imp 424 80
all 425
imp 426 80
imp 181 427
imp 427 181
imp 429 80
imp 428 430
imp 431 80
imp 372 432
imp 248 433
all 434
all 435
all 436
all 437
= 98 0
imp 439 80
+ 98 17
+ 441 1
= 442 5
imp 443 80
all 444
imp 445 80
hyp
* 113 441
+ 448 1
v n6
+ 450 300
= 449 451
imp 452 80
all 453
imp 454 80
imp 446 455
imp 455 446
imp 457 80
imp 456 458
imp 439 168
= 193 113
imp 461 80
all 462
imp 463 80
= 337 451
imp 465 80
imp 335 466
imp 467 80
imp 468 80
all 469
imp 470 80
imp 464 471
imp 472 80
imp 460 473
imp 474 80
= 193 300
imp 476 80
all 477
imp 478 80
= 113 0
imp 480 267
= 7 450
imp 482 80
all 483
imp 484 80
* 300 17
+ 486 1
v n7
+ 488 450
= 487 489
imp 490 80
imp 485 491
imp 492 80
imp 493 80
all 494
imp 495 80
imp 479 496
imp 497 80
imp 481 498
imp 499 80
* 300 5
+ 501 1
= 502 489
imp 503 80
all 504
imp 505 80
imp 181 506
imp 506 181
imp 508 80
imp 507 509
imp 510 80
imp 500 511
imp 479 512
= 193 450
imp 514 80
all 515
imp 516 80
= 300 0
imp 518 267
= 7 488
imp 520 80
all 521
imp 522 80
* 450 17
+ 524 1
v n8
+ 526 488
= 525 527
imp 528 80
imp 523 529
imp 530 80
imp 531 80
all 532
imp 533 80
imp 517 534
imp 535 80
imp 519 536
imp 537 80
* 450 5
+ 539 1
= 540 527
imp 541 80
all 542
imp 543 80
imp 181 544
imp 544 181
imp 546 80
imp 545 547
imp 548 80
imp 538 549
imp 517 550
all 551
v n9
+ 553 526
= 361 554
imp 555 80
imp 359 556
imp 557 80
imp 558 80
all 559
imp 560 80
imp 248 561
imp 562 80
imp 355 563
imp 564 80
= 423 554
imp 566 80
all 567
imp 568 80
imp 181 569
imp 569 181
imp 571 80
imp 570 572
imp 573 80
imp 565 574
imp 248 575
all 576
all 577
+ 300 113
spec 437 579 447
spec 578 98 580
spec 552 1 581
spec 513 18 582
= 0 98
imp 584 80
= 2 113
imp 586 80
all 587
imp 588 80
= 0 1
imp 590 80
imp 591 197
imp 88 592
spec 187 0 447
spec 593 98 594
spec 88 98 447
mp 589 595 596
refl 0
law 598
subst 168 0 98 447 599
mp 439 447 600
intro 601
mp 585 597 602
mp 464 583 603
mp 475 604 447
mp 457 447 447
intro 606
intro 607
mp 459 605 608
intro 609
dne 610
+ 326 132
+ 612 1
= 613 451
imp 614 80
all 615
imp 616 80
= 449 612
imp 618 80
all 619
imp 620 80
+ 113 98
* 300 622
+ 623 1
* 300 113
* 300 98
+ 625 626
= 624 627
imp 628 80
all 629
imp 630 80
+ 627 1
= 632 5
imp 633 80
all 634
imp 635 80
= 624 5
imp 637 80
all 638
imp 639 80
imp 636 640
imp 631 641
* 450 579
+ 643 1
= 644 17
imp 645 80
all 646
imp 647 80
= 644 5
imp 649 80
all 650
imp 651 80
imp 94 652
imp 648 653
all 654
+ 360 134
* 98 18
spec 111 657 447
spec 655 656 658
spec 642 579 659
= 657 656
= 448 1
imp 662 640
spec 96 657 447
spec 663 656 664
* 5 98
* 17 98
+ 666 667
= 1 612
= 612 1
+ 667 666
* 98 113
+ 672 1
+ 1 672
= 673 674
spec 15 667 447
spec 675 666 676
+ 667 134
+ 672 132
= 679 673
* 113 1
* 1 113
= 681 682
spec 63 98 447
spec 683 5 684
refl 678
law 686
subst 680 134 666 685 687
+ 1 132
= 612 689
spec 683 17 684
refl 656
law 692
subst 690 360 667 691 693
subst 670 678 671 688 694
subst 670 671 668 677 695
subst 669 656 668 696 693
+ 5 17
* 98 698
+ 17 98
* 113 700
= 701 1
+ 134 360
+ 132 326
= 704 1
+ 666 360
* 17 113
+ 707 326
+ 707 1
= 708 709
refl 706
law 711
subst 710 360 667 691 712
+ 1 326
= 704 714
refl 703
law 716
subst 715 134 666 685 717
subst 705 706 668 713 718
* 113 25
+ 132 681
= 720 721
* 300 8
* 300 1
+ 501 724
= 723 725
all 726
spec 71 98 447
spec 727 5 728
spec 722 17 729
subst 702 703 668 719 730
= 448 681
+ 1 98
= 99 733
spec 15 17 447
spec 734 5 735
refl 657
law 737
subst 732 18 698 736 738
subst 662 699 668 731 739
subst 662 668 656 697 740
mp 661 665 741
mp 621 660 742
+ 451 1
= 744 451
imp 745 80
all 746
imp 747 80
= 632 489
imp 749 80
all 750
imp 751 80
+ 489 1
= 753 5
imp 754 80
all 755
imp 756 80
imp 757 636
imp 752 758
* 450 300
* 450 113
+ 760 761
+ 762 1
= 763 17
imp 764 80
all 765
imp 766 80
= 763 5
imp 768 80
all 769
imp 770 80
imp 94 771
imp 767 772
all 773
spec 111 656 447
spec 774 579 775
spec 759 579 776
= 133 300
imp 778 80
all 779
imp 780 80
+ 326 1
= 782 450
imp 783 80
all 784
imp 785 80
+ 625 1
= 787 488
imp 788 80
all 789
imp 790 80
+ 626 1
= 792 5
imp 793 80
all 794
imp 795 80
+ 488 5
= 632 797
imp 798 80
all 799
imp 800 80
imp 796 801
imp 791 802
+ 760 1
= 804 526
imp 805 80
all 806
imp 807 80
+ 760 17
+ 809 1
+ 526 5
= 810 811
imp 812 80
all 813
imp 814 80
imp 94 815
imp 808 816
all 817
* 488 450
+ 819 1
= 820 98
imp 821 80
all 822
imp 823 80
+ 819 17
+ 825 1
= 826 121
imp 827 80
all 828
imp 829 80
imp 94 830
imp 824 831
all 832
all 833
spec 130 360 447
spec 834 300 835
spec 818 134 836
spec 803 113 837
imp 439 242
imp 335 784
imp 840 80
imp 841 80
all 842
imp 843 80
imp 464 844
imp 845 80
imp 839 846
imp 847 80
imp 480 168
= 502 488
imp 850 80
imp 485 851
imp 852 80
imp 853 80
all 854
imp 855 80
imp 479 856
imp 857 80
imp 849 858
imp 859 80
all 851
imp 861 80
imp 860 862
= 228 526
imp 864 80
imp 227 865
imp 866 80
imp 867 80
all 868
imp 869 80
imp 273 870
imp 871 80
imp 386 872
imp 873 80
all 865
imp 875 80
imp 874 876
all 877
spec 395 300 447
spec 878 98 879
spec 863 17 880
mp 848 881 447
mp 786 838 882
imp 439 267
imp 335 779
imp 885 80
imp 886 80
all 887
imp 888 80
imp 464 889
imp 890 80
imp 884 891
imp 892 80
= 502 450
imp 894 80
imp 485 895
imp 896 80
imp 897 80
all 898
imp 899 80
imp 479 900
imp 901 80
imp 849 902
imp 903 80
all 895
imp 905 80
imp 904 906
= 228 488
imp 908 80
imp 227 909
imp 910 80
imp 911 80
all 912
imp 913 80
imp 273 914
imp 915 80
imp 386 916
imp 917 80
all 909
imp 919 80
imp 918 920
all 921
spec 395 113 447
spec 922 98 923
spec 907 5 924
mp 893 925 447
mp 781 883 926
mp 617 777 927
= 579 579
= 451 1
imp 930 757
spec 96 579 447
spec 931 579 932
refl 579
law 934
mp 929 933 935
mp 748 928 936
mp 617 743 937
mp 455 611 938
mp 446 447 939
intro 940
= 18 1
= 441 1
+ 622 1
= 944 5
imp 945 80
all 946
imp 947 80
imp 943 948
spec 96 18 447
spec 949 1 950
= 1 5
+ 0 0
= 953 1
+ 17 0
+ 98 0
= 956 99
mp 884 447 447
intro 958
intro 959
mp 892 447 960
intro 961
dne 962
mp 439 963 447
refl 5
law 965
subst 268 5 0 964 966
refl 955
law 968
subst 957 0 5 967 969
+ 1 0
= 953 971
mp 839 447 447
intro 973
intro 974
mp 847 447 975
intro 976
dne 977
mp 439 978 447
refl 17
law 980
subst 243 17 0 979 981
refl 953
law 983
subst 972 0 17 982 984
subst 954 955 18 970 985
= 1 953
add0 0
law 988
subst 987 953 0 989 984
subst 590 953 18 986 990
mp 460 447 447
intro 992
intro 993
mp 474 447 994
intro 995
dne 996
mp 439 997 447
subst 90 0 18 991 998
refl 1
law 1000
subst 952 1 18 999 1001
mp 942 951 1002
mp 446 447 1003
intro 1004
mp 440 941 1005
intro 1006
dne 1007
intro 1008
intro 1009
intro 1010
gen 1011
gen 1012
gen 1013
gen 1014
gen 1015
gen 1016
intro 1017
all 363
imp 1019 80
= 423 360
imp 1021 80
all 1022
imp 1023 80
= 133 326
imp 1025 80
all 1026
imp 1027 80
= 782 5
imp 1029 80
all 1030
imp 1031 80
= 133 5
imp 1033 80
all 1034
imp 1035 80
imp 1032 1036
imp 1028 1037
= 792 17
imp 1039 80
all 1040
imp 1041 80
imp 94 796
imp 1042 1043
all 1044
spec 111 67 447
spec 1045 66 1046
spec 1038 98 1047
= 99 98
imp 1049 80
all 1050
imp 1051 80
= 114 113
imp 1053 80
all 1054
imp 1055 80
= 133 336
imp 1057 80
all 1058
imp 1059 80
imp 94 1060
imp 1056 1061
+ 300 1
= 1063 300
imp 1064 80
all 1065
imp 1066 80
= 487 501
imp 1068 80
all 1069
imp 1070 80
imp 94 1071
imp 1067 1072
all 1073
+ 450 1
= 1075 98
imp 1076 80
all 1077
imp 1078 80
= 525 134
imp 1080 80
all 1081
imp 1082 80
imp 94 1083
imp 1079 1084
all 1085
all 1086
spec 143 17 447
spec 1087 17 1088
spec 1074 1 1089
spec 1062 5 1090
spec 83 17 447
mp 1052 1091 1092
mp 181 1093 447
mp 1024 1048 1094
imp 341 80
all 1096
imp 1097 80
imp 464 1098
imp 1099 80
imp 460 1100
imp 1101 80
all 339
imp 1103 80
imp 1102 1104
= 228 450
imp 1106 80
imp 227 1107
imp 1108 80
imp 1109 80
all 1110
imp 1111 80
imp 273 1112
imp 1113 80
imp 386 1114
imp 1115 80
all 1107
imp 1117 80
imp 1116 1118
all 1119
spec 395 98 447
spec 1120 17 1121
spec 1105 5 1122
mp 372 1123 447
mp 1020 1095 1124
intro 1125
mp 428 447 1126
= 299 113
imp 1128 80
all 1129
imp 1130 80
spec 158 98 447
= 299 134
imp 1133 80
all 1134
imp 1135 80
+ 301 1
= 1137 132
imp 1138 80
all 1139
imp 1140 80
= 1137 5
imp 1142 80
all 1143
imp 1144 80
imp 1036 1145
imp 1141 1146
s 450
+ 1148 1
= 1149 17
imp 1150 80
all 1151
imp 1152 80
= 1149 5
imp 1154 80
all 1155
imp 1156 80
imp 94 1157
imp 1153 1158
all 1159
spec 111 205 447
spec 1160 67 1161
spec 1147 98 1162
* 98 145
+ 1164 1
= 1165 134
imp 1166 80
all 1167
imp 1168 80
= 299 1164
imp 1170 80
all 1171
imp 1172 80
* 113 205
= 1137 1174
imp 1175 80
all 1176
imp 1177 80
+ 1174 1
= 1179 5
imp 1180 80
all 1181
imp 1182 80
imp 1183 1145
imp 1178 1184
spec 1160 413 1161
spec 1185 67 1186
* 113 6
= 1137 1188
imp 1189 80
all 1190
imp 1191 80
imp 1102 1192
imp 464 1193
= 1149 413
imp 1195 80
all 1196
imp 1197 80
imp 1116 1198
imp 273 1199
all 1200
spec 421 98 447
spec 1201 17 1202
spec 1194 5 1203
mp 248 1204 447
mp 372 1205 447
mp 1173 1187 1206
= 321 5
imp 1208 80
all 1209
imp 1210 80
= 1179 336
imp 1212 80
all 1213
imp 1214 80
imp 1211 1215
imp 1056 1216
spec 1074 6 1089
spec 1217 1 1218
mp 1052 1219 1092
imp 181 80
spec 296 1 447
spec 295 5 1222
mp 1221 1223 447
mp 163 1220 1224
mp 1169 1207 1225
mp 1136 1163 1226
mp 427 1227 447
mp 1131 1132 1228
intro 1229
dne 1230
intro 1231
mp 429 1127 1232
intro 1233
intro 1234
intro 1235
gen 1236
gen 1237
gen 1238
gen 1239
mp 438 1018 1240
intro 1241
mp 387 447 447
intro 1243
intro 1244
mp 389 447 1245
intro 1246
dne 1247
mp 273 1248 447
+ 5 360
s 1250
+ 1251 1
= 1252 1164
imp 1253 80
all 1254
imp 1255 80
= 299 1251
imp 1257 80
all 1258
imp 1259 80
+ 17 326
s 1261
= 1137 1262
imp 1263 80
all 1264
imp 1265 80
+ 1262 1
= 1267 5
imp 1268 80
all 1269
imp 1270 80
imp 1271 1145
imp 1266 1272
+ 1 66
s 1274
spec 1160 1275 1161
spec 1273 413 1276
= 205 1275
= 298 1
imp 1279 1145
spec 96 205 447
spec 1280 1275 1281
= 298 170
= 113 1
+ 360 5
= 1285 1
* 5 17
+ 1 1287
= 1 1250
= 1250 8
* 1 98
= 249 1291
spec 63 17 447
spec 1292 5 1293
refl 1274
law 1295
subst 1290 66 1287 1294 1296
subst 1289 1274 1288 1297 1296
+ 1287 1
+ 667 1
+ 1 667
= 1300 1301
spec 15 1287 447
spec 1302 1 1303
= 1285 13
refl 228
law 1306
subst 1305 66 1287 1294 1307
subst 1286 1299 1288 1304 1308
subst 1286 1288 1274 1298 1309
= 1 1285
subst 1311 228 98 447 1307
subst 1284 228 1274 1310 1312
refl 205
law 1314
subst 1283 98 1274 1313 1315
mp 1278 1282 1316
mp 1260 1277 1317
+ 98 360
+ 1319 1
= 1320 1164
imp 1321 80
all 1322
imp 1323 80
= 1252 1319
imp 1325 80
all 1326
imp 1327 80
+ 113 326
= 1267 1329
imp 1330 80
all 1331
imp 1332 80
+ 1329 1
= 1334 5
imp 1335 80
all 1336
imp 1337 80
imp 1338 1271
imp 1333 1339
+ 98 625
s 1341
+ 1342 1
= 1343 17
imp 1344 80
all 1345
imp 1346 80
= 1343 5
imp 1348 80
all 1349
imp 1350 80
imp 94 1351
imp 1347 1352
all 1353
+ 17 66
spec 111 1275 447
spec 1354 1355 1356
spec 1340 413 1357
= 361 360
imp 1359 80
all 1360
imp 1361 80
= 146 113
imp 1363 80
all 1364
imp 1365 80
+ 113 5
= 1267 1367
imp 1368 80
all 1369
imp 1370 80
imp 1032 1371
imp 1366 1372
s 441
+ 1374 1
+ 300 5
= 1375 1376
imp 1377 80
all 1378
imp 1379 80
imp 94 1380
imp 325 1381
all 1382
spec 411 1 447
spec 410 17 1384
spec 1383 66 1385
spec 1373 66 1386
mp 227 1387 447
spec 83 66 447
mp 1362 1388 1389
mp 1328 1358 1390
= 1355 413
= 1319 1
imp 1393 1338
spec 96 1355 447
spec 1394 413 1395
+ 1287 17
= 1 1164
= 1164 1
+ 51 5
* 17 1400
+ 51 17
* 98 1402
= 1403 1
+ 17 1287
spec 734 1287 735
* 17 51
+ 1407 66
* 98 51
+ 1409 360
= 1410 1
= 1319 99
refl 1355
law 1413
subst 1412 66 1287 1294 1414
+ 1 360
= 1410 1416
spec 53 17 447
refl 1408
law 1419
subst 1417 1407 17 1418 1420
subst 1411 1355 1405 1415 1421
* 98 193
+ 1409 249
= 1423 1424
* 113 8
+ 336 681
= 1426 1427
all 1428
spec 71 17 447
spec 1429 51 1430
spec 1425 5 1431
subst 1404 1408 1405 1422 1432
subst 1404 1405 1397 1406 1433
= 1164 249
= 145 1
+ 5 51
= 25 42
spec 15 5 447
spec 1438 51 1439
+ 17 51
= 1 1441
= 1441 1
+ 5 0
s 1444
s 955
= 1446 170
add0 5
law 1448
refl 1445
law 1450
subst 1447 1444 5 1449 1451
addS 5 0
law 1453
subst 1443 1445 6 1452 1454
refl 1437
law 1456
subst 1442 1437 6 1455 1457
subst 1436 1437 1400 1440 1458
refl 413
law 1460
subst 1435 6 1400 1459 1461
subst 1399 1401 1397 1434 1462
subst 1398 413 1397 1463 1461
subst 1393 1405 1397 1406 1415
subst 1393 1397 413 1464 1465
mp 1392 1396 1466
mp 1324 1391 1467
mp 1256 1318 1468
intro 1469
mp 229 447 447
intro 1471
intro 1472
mp 231 447 1473
intro 1474
dne 1475
mp 229 1470 1476
intro 1477
mp 227 447 447
intro 1479
intro 1480
mp 231 447 1481
intro 1482
dne 1483
mp 227 1478 1484
intro 1485
mp 232 1486 447
mp 1173 447 1487
intro 1488
gen 1489
mp 234 1249 1490
intro 1491
dne 1492
intro 1493
intro 1494
gen 1495
gen 1496
gen 1497
mp 422 1242 1498
intro 1499
+ 298 17
+ 1501 1
= 1502 121
imp 1503 80
all 1504
imp 1505 80
= 402 1501
imp 1507 80
all 1508
imp 1509 80
+ 300 98
s 1511
+ 1512 1
+ 301 98
= 1513 1514
imp 1515 80
all 1516
imp 1517 80
+ 1514 1
= 1519 5
imp 1520 80
all 1521
imp 1522 80
= 1513 5
imp 1524 80
all 1525
imp 1526 80
imp 1523 1527
imp 1518 1528
+ 450 113
s 1530
+ 1531 1
= 1532 17
imp 1533 80
all 1534
imp 1535 80
= 1532 5
imp 1537 80
all 1538
imp 1539 80
imp 94 1540
imp 1536 1541
all 1542
+ 205 5
s 121
spec 111 1545 447
spec 1543 1544 1546
spec 1529 25 1547
= 1545 1544
= 401 1
imp 1550 1527
spec 96 1545 447
spec 1551 1544 1552
= 1 1501
s 114
= 299 1555
spec 11 98 447
spec 1556 5 1557
refl 1544
law 1559
subst 1554 1544 1545 1558 1560
mp 1549 1553 1561
mp 1510 1548 1562
= 1137 113
imp 1564 80
all 1565
imp 1566 80
= 1519 1367
imp 1568 80
all 1569
imp 1570 80
imp 107 1571
imp 1567 1572
= 1149 300
imp 1574 80
all 1575
imp 1576 80
+ 1148 17
+ 1578 1
= 1579 1376
imp 1580 80
all 1581
imp 1582 80
imp 94 1583
imp 1577 1584
all 1585
s 488
+ 1587 1
= 1588 98
imp 1589 80
all 1590
imp 1591 80
+ 1587 17
+ 1593 1
= 1594 121
imp 1595 80
all 1596
imp 1597 80
imp 94 1598
imp 1592 1599
all 1600
all 1601
spec 130 205 447
spec 1602 17 1603
spec 1586 5 1604
spec 1573 1 1605
mp 400 1606 447
mp 94 1607 447
mp 1506 1563 1608
intro 1609
intro 1610
gen 1611
gen 1612
gen 1613
gen 1614
mp 412 1500 1615
intro 1616
imp 261 80
all 1618
= 1 113
imp 267 1620
= 278 300
imp 1622 80
all 1623
imp 1624 80
imp 1625 80
imp 277 1626
imp 1627 80
imp 273 1628
imp 1629 80
imp 1621 1630
imp 1631 80
imp 1632 80
all 1633
imp 1634 80
spec 293 17 447
spec 1635 5 1636
spec 363 1 447
= 782 300
imp 1639 80
imp 335 1640
imp 1641 80
imp 1642 80
all 1643
imp 1644 80
imp 464 1645
imp 1646 80
imp 839 1647
imp 1648 80
imp 439 1620
+ 681 5
= 1651 300
imp 1652 80
all 1653
imp 1654 80
imp 1655 80
imp 359 1656
imp 1657 80
imp 464 1658
imp 1659 80
imp 1650 1660
imp 1661 80
imp 1662 362
imp 1649 1663
= 487 450
imp 1665 80
imp 485 1666
imp 1667 80
imp 1668 80
all 1669
imp 1670 80
imp 479 1671
imp 1672 80
imp 481 1673
imp 1674 80
= 1 300
imp 480 1676
+ 724 5
= 1678 450
imp 1679 80
all 1680
imp 1681 80
imp 1682 80
imp 335 1683
imp 1684 80
imp 479 1685
imp 1686 80
imp 1677 1687
imp 1688 80
imp 1689 338
imp 1675 1690
all 1691
= 361 488
imp 1693 80
imp 359 1694
imp 1695 80
imp 1696 80
all 1697
imp 1698 80
imp 248 1699
imp 1700 80
imp 355 1701
imp 1702 80
= 1 450
imp 242 1704
= 250 488
imp 1706 80
all 1707
imp 1708 80
imp 1709 80
imp 227 1710
imp 1711 80
imp 248 1712
imp 1713 80
imp 1705 1714
imp 1715 80
imp 1716 1106
imp 1703 1717
all 1718
all 1719
spec 384 98 447
spec 1720 17 1721
spec 1692 5 1722
spec 1664 1 1723
mp 372 1724 447
mp 261 1725 447
mp 229 1638 1726
intro 1727
mp 1020 447 1728
intro 1729
gen 1730
mp 1619 1637 1731
intro 1732
dne 1733
intro 1734
gen 1735
gen 1736
gen 1737
mp 396 1617 1738
intro 1739
imp 242 80
imp 1662 365
imp 1649 1742
imp 464 1743
imp 1689 341
imp 1675 1745
imp 479 1746
all 1747
imp 1716 1109
imp 1703 1749
imp 248 1750
all 1751
all 1752
spec 378 98 447
spec 1753 17 1754
spec 1748 5 1755
spec 1744 1 1756
= 0 17
imp 1758 80
= 2 98
imp 1760 80
all 1761
imp 1762 80
spec 593 17 594
spec 88 17 447
mp 1763 1764 1765
subst 168 0 17 447 599
mp 242 447 1767
intro 1768
mp 1759 1766 1769
mp 248 1757 1770
mp 372 1771 447
mp 261 1772 447
mp 231 1773 1473
intro 1774
dne 1775
mp 229 447 1776
intro 1777
mp 244 447 447
intro 1779
intro 1780
mp 260 447 1781
intro 1782
dne 1783
mp 242 1784 447
spec 3 1 447
= 360 1
* 0 5
spec 49 5 447
* 1 17
= 360 1790
refl 66
law 1792
subst 1791 17 0 447 1793
subst 1787 1788 0 1789 1794
subst 1305 66 0 1795 1307
subst 1286 2 1 1786 1796
subst 1286 1 98 1785 1797
mp 229 447 1798
intro 1799
mp 1741 1778 1800
intro 1801
dne 1802
intro 1803
intro 1804
gen 1805
gen 1806
gen 1807
gen 1808
mp 385 1740 1809
intro 1810
mp 369 447 447
intro 1812
intro 1813
mp 371 447 1814
intro 1815
dne 1816
mp 248 1817 447
= 1285 113
imp 1819 80
imp 1366 1820
imp 1821 80
+ 681 17
= 1823 300
imp 1824 80
all 1825
imp 1826 80
imp 1827 80
imp 1366 1828
imp 1829 80
imp 325 1825
imp 1831 80
= 787 450
imp 1833 80
imp 485 1834
imp 1835 80
= 98 1
= 5 17
imp 1838 80
imp 1837 1839
= 146 300
imp 1841 80
all 1842
imp 1843 80
+ 326 5
= 1845 300
imp 1846 80
imp 1844 1847
imp 1848 80
= 321 450
imp 1850 80
all 1851
imp 1852 80
+ 625 17
= 1854 450
imp 1855 80
imp 1853 1856
imp 1857 80
= 113 5
imp 1859 344
imp 1860 80
imp 897 1861
imp 1858 1862
= 299 488
imp 1864 80
all 1865
imp 1866 80
+ 760 98
= 1868 488
imp 1869 80
imp 1867 1870
imp 1871 80
= 540 488
imp 1873 80
imp 523 1874
imp 1875 80
= 300 5
imp 1837 80
imp 1877 1878
imp 1879 80
imp 1876 1880
imp 1872 1881
all 1882
= 321 526
imp 1884 80
all 1885
imp 1886 80
= 825 526
imp 1888 80
imp 1887 1889
imp 1890 80
= 7 526
imp 1892 80
all 1893
imp 1894 80
* 488 5
+ 1896 1
= 1897 526
imp 1898 80
imp 1895 1899
imp 1900 80
= 450 5
imp 1902 344
imp 1903 80
imp 1901 1904
imp 1891 1905
all 1906
all 1907
= 321 553
imp 1909 80
all 1910
imp 1911 80
* 526 98
+ 1913 17
= 1914 553
imp 1915 80
imp 1912 1916
imp 1917 80
= 7 553
imp 1919 80
all 1920
imp 1921 80
* 526 5
+ 1923 1
= 1924 553
imp 1925 80
imp 1922 1926
imp 1927 80
imp 1928 346
imp 1918 1929
all 1930
all 1931
all 1932
v n10
= 327 1934
imp 1935 80
imp 325 1936
imp 1937 80
= 337 1934
imp 1939 80
imp 335 1940
imp 1941 80
imp 1942 346
imp 1938 1943
all 1944
all 1945
all 1946
all 1947
spec 353 300 447
spec 1948 113 1949
spec 1933 98 1950
spec 1908 5 1951
spec 1883 1 1952
spec 1863 17 1953
mp 1849 1954 447
mp 1832 1955 447
mp 1838 447 447
intro 1957
intro 1958
mp 1840 1956 1959
intro 1960
dne 1961
subst 1836 5 17 1962 447
intro 1963
mp 325 447 447
mp 1824 1965 447
intro 1966
mp 1832 1964 1967
mp 331 447 1968
intro 1969
gen 1970
mp 1826 447 1971
intro 1972
dne 1973
intro 1974
mp 1827 447 447
intro 1976
intro 1977
mp 1829 447 1978
intro 1979
dne 1980
mp 1827 1975 1981
intro 1982
mp 1366 447 447
intro 1984
intro 1985
mp 1829 447 1986
intro 1987
dne 1988
mp 1366 1983 1989
intro 1990
= 5 113
imp 439 1992
imp 464 1830
imp 1994 80
imp 1993 1995
mp 1994 447 447
intro 1997
intro 1998
mp 1996 447 1999
intro 2000
dne 2001
mp 464 2002 447
mp 1830 1991 2003
intro 2004
mp 362 447 447
intro 2006
intro 2007
mp 364 447 2008
intro 2009
dne 2010
mp 362 2005 2011
intro 2012
mp 359 447 447
intro 2014
intro 2015
mp 364 447 2016
intro 2017
dne 2018
mp 359 2013 2019
intro 2020
mp 365 2021 447
mp 1822 447 2022
intro 2023
gen 2024
mp 367 1818 2025
intro 2026
dne 2027
intro 2028
intro 2029
intro 2030
gen 2031
gen 2032
gen 2033
gen 2034
mp 379 1811 2035
intro 2036
= 300 170
imp 2038 80
all 2039
spec 198 113 447
= 193 205
imp 2042 80
all 2043
imp 2044 80
= 193 298
imp 2046 80
all 2047
imp 2048 80
= 299 5
imp 2050 80
all 2051
imp 2052 80
imp 2053 197
imp 2049 2054
imp 94 197
imp 273 2056
all 2057
spec 111 51 447
spec 2058 145 2059
spec 2055 113 2060
imp 88 203
spec 152 0 447
spec 2062 17 2063
mp 1763 2064 1765
mp 2045 2061 2065
intro 1965
intro 2067
mp 330 447 2068
intro 2069
dne 2070
mp 325 2066 2071
mp 479 2041 2072
= 113 17
imp 342 80
imp 2074 2075
imp 2076 80
= 299 6
imp 2078 80
all 2079
imp 2080 80
* 170 113
+ 2082 98
= 2083 450
imp 2084 80
imp 2081 2085
imp 2086 80
* 170 17
+ 2088 5
= 2089 450
imp 2090 80
imp 150 2091
imp 2092 80
= 99 300
imp 2094 80
all 2095
imp 2096 80
= 1063 98
imp 2098 80
all 2099
imp 2100 80
= 1075 5
imp 2102 80
all 2103
imp 2104 80
= 8 450
imp 2106 80
all 2107
imp 2108 80
= 300 1
imp 2109 2110
imp 2105 2111
spec 191 113 447
spec 2112 17 2113
= 321 145
imp 2115 80
all 2116
imp 2117 80
* 6 98
+ 2119 17
= 2120 488
+ 55 113
= 2122 488
= 8 113
imp 2124 80
all 2125
imp 2126 80
imp 2123 2127
imp 2121 2128
imp 2118 2129
= 299 205
imp 2131 80
all 2132
imp 2133 80
* 145 5
+ 2135 98
= 2136 526
* 145 1
+ 2138 300
= 2139 526
imp 2140 181
imp 2137 2141
imp 2134 2142
all 2143
= 1137 298
imp 2145 80
all 2146
imp 2147 80
* 205 5
+ 2149 113
= 2150 553
+ 210 17
= 2152 553
imp 2153 181
imp 2151 2154
imp 2148 2155
all 2156
all 2157
= 307 1934
= 310 1934
imp 2160 181
imp 2159 2161
imp 305 2162
all 2163
all 2164
all 2165
v n11
= 307 2167
= 310 2167
imp 2169 181
imp 2168 2170
imp 305 2171
all 2172
all 2173
all 2174
all 2175
spec 319 450 447
spec 2176 1 2177
spec 2166 5 2178
spec 2158 98 2179
spec 2144 17 2180
spec 2130 113 2181
mp 150 2182 447
mp 2090 2183 447
mp 2084 2184 447
mp 2101 2114 2185
= 1137 145
imp 2187 80
all 2188
imp 2189 80
* 6 300
+ 2191 113
= 2192 488
+ 55 17
= 2194 488
imp 2195 2109
imp 2193 2196
imp 2190 2197
= 1149 205
imp 2199 80
all 2200
imp 2201 80
+ 2135 300
= 2203 526
+ 2138 98
= 2205 526
imp 2206 181
imp 2204 2207
imp 2202 2208
all 2209
= 1588 298
imp 2211 80
all 2212
imp 2213 80
+ 2149 450
= 2215 553
imp 2216 2154
imp 2214 2217
all 2218
all 2219
spec 2166 98 2178
spec 2220 5 2221
spec 2210 113 2222
spec 2198 17 2223
mp 2081 2224 447
mp 2084 2225 447
mp 2090 2226 447
mp 2097 2186 2227
mp 2074 447 2228
+ 2082 5
= 2083 2230
+ 1 113
= 2232 42
imp 2233 2074
+ 1 300
= 2235 13
imp 2236 1877
all 2237
spec 46 98 447
spec 2238 5 2239
spec 2234 2082 2240
= 2192 1
= 488 1
= 2120 2194
refl 113
law 2245
subst 1676 113 17 2228 2246
refl 2089
law 2248
subst 2244 17 113 2247 2249
= 1 2120
subst 2251 2089 450 447 2249
subst 2243 2089 2230 2250 2252
subst 2242 450 2230 2253 447
mp 2231 2241 2254
mp 342 2229 2255
intro 2256
intro 2257
mp 2090 447 447
intro 2259
intro 2260
mp 2092 447 2261
intro 2262
dne 2263
mp 2090 2258 2264
intro 2265
mp 150 447 447
intro 2267
intro 2268
mp 2092 447 2269
intro 2270
dne 2271
mp 150 2266 2272
intro 2273
+ 1291 17
= 2275 488
imp 2276 80
imp 1211 2277
imp 2278 80
subst 2279 300 170 447 447
mp 2093 2274 2280
intro 2281
mp 2084 447 447
intro 2283
intro 2284
mp 2086 447 2285
intro 2286
dne 2287
mp 2084 2282 2288
intro 2289
mp 2081 447 447
intro 2291
intro 2292
mp 2086 447 2293
intro 2294
dne 2295
mp 2081 2290 2296
intro 2297
* 1 300
+ 2299 113
= 2300 488
imp 2301 80
imp 1145 2302
imp 2303 80
subst 2304 300 170 447 447
mp 2087 2298 2305
mp 2077 447 2306
intro 2307
gen 2308
mp 2040 2073 2309
intro 2310
dne 2311
intro 2312
intro 2313
gen 2314
gen 2315
gen 2316
gen 2317
gen 2318
gen 2319
mp 354 2037 2320
intro 2321
* 301 17
+ 2323 113
s 2324
+ 2325 1
= 2326 2324
imp 2327 80
all 2328
imp 2329 80
spec 158 307 447
* 301 5
+ 2332 98
+ 2333 1
= 2334 2324
imp 2335 80
all 2336
imp 2337 80
= 2326 2333
imp 2339 80
all 2340
imp 2341 80
* 1148 98
+ 2343 300
s 2344
+ 2345 1
* 1148 17
+ 2347 113
= 2346 2348
imp 2349 80
all 2350
imp 2351 80
+ 2348 1
= 2353 5
imp 2354 80
all 2355
imp 2356 80
= 2346 5
imp 2358 80
all 2359
imp 2360 80
imp 2357 2361
imp 2352 2362
* 1587 113
+ 2364 450
s 2365
+ 2366 1
= 2367 17
imp 2368 80
all 2369
imp 2370 80
= 2367 5
imp 2372 80
all 2373
imp 2374 80
imp 94 2375
imp 2371 2376
all 2377
s 307
spec 111 2379 447
spec 2378 310 2380
spec 2363 307 2381
+ 2323 301
+ 2383 1
= 2384 2333
imp 2385 80
all 2386
imp 2387 80
= 2326 2383
imp 2389 80
all 2390
imp 2391 80
+ 2343 1148
= 2346 2393
imp 2394 80
all 2395
imp 2396 80
+ 2393 1
= 2398 5
imp 2399 80
all 2400
imp 2401 80
imp 2402 2361
imp 2397 2403
+ 306 298
spec 2378 2405 2380
spec 2404 310 2406
+ 2323 298
+ 2408 1
= 2409 2383
imp 2410 80
all 2411
imp 2412 80
= 2326 2408
imp 2414 80
all 2415
imp 2416 80
+ 2343 301
= 2346 2418
imp 2419 80
all 2420
imp 2421 80
+ 2418 1
= 2423 5
imp 2424 80
all 2425
imp 2426 80
imp 2427 2361
imp 2422 2428
+ 306 205
spec 2378 2430 2380
spec 2429 2405 2431
= 2379 2430
= 2325 1
imp 2434 2361
spec 96 2379 447
spec 2435 2430 2436
= 1 2408
addS 306 98
law 2439
refl 2430
law 2441
subst 2438 2430 2379 2440 2442
mp 2433 2437 2443
mp 2417 2432 2444
+ 2323 1
= 2446 2323
imp 2447 80
all 2448
imp 2449 80
+ 2343 1
= 2451 2343
imp 2452 80
all 2453
imp 2454 80
+ 2343 5
= 2423 2456
imp 2457 80
all 2458
imp 2459 80
imp 1145 2460
imp 2455 2461
+ 2364 1
= 2463 2364
imp 2464 80
all 2465
imp 2466 80
+ 2364 17
+ 2468 1
+ 2364 5
= 2469 2470
imp 2471 80
all 2472
imp 2473 80
imp 94 2474
imp 2467 2475
all 2476
s 526
* 2478 300
+ 2479 1
= 2480 98
imp 2481 80
all 2482
imp 2483 80
+ 2479 17
+ 2485 1
= 2486 121
imp 2487 80
all 2488
imp 2489 80
imp 94 2490
imp 2484 2491
all 2492
all 2493
spec 130 306 447
spec 2494 306 2495
spec 2477 205 2496
spec 2462 298 2497
spec 83 306 447
mp 2450 2498 2499
mp 305 2500 447
mp 2413 2445 2501
mp 2392 2407 2502
+ 2332 1
= 2504 2333
imp 2505 80
all 2506
imp 2507 80
= 2384 2332
imp 2509 80
all 2510
imp 2511 80
= 2398 2347
imp 2513 80
all 2514
imp 2515 80
+ 2347 1
= 2517 5
imp 2518 80
all 2519
imp 2520 80
imp 2521 2402
imp 2516 2522
+ 2364 1587
+ 2524 1
= 2525 17
imp 2526 80
all 2527
imp 2528 80
= 2525 5
imp 2530 80
all 2531
imp 2532 80
imp 94 2533
imp 2529 2534
all 2535
spec 111 2405 447
spec 2536 309 2537
spec 2523 310 2538
* 301 145
+ 2540 1
= 2541 2332
imp 2542 80
all 2543
imp 2544 80
= 2384 2540
imp 2546 80
all 2547
imp 2548 80
* 1148 205
= 2398 2550
imp 2551 80
all 2552
imp 2553 80
+ 2550 1
= 2555 5
imp 2556 80
all 2557
imp 2558 80
imp 2559 2402
imp 2554 2560
* 298 6
spec 2536 2562 2537
spec 2561 309 2563
= 2405 2562
= 2383 1
imp 2566 2402
spec 96 2405 447
spec 2567 2562 2568
= 1 2540
mulS 298 5
law 2571
refl 2562
law 2573
subst 2570 2562 2405 2572 2574
mp 2565 2569 2575
mp 2549 2564 2576
= 1137 301
imp 2578 80
all 2579
imp 2580 80
= 1149 1148
imp 2582 80
all 2583
imp 2584 80
* 1148 5
= 2555 2586
imp 2587 80
all 2588
imp 2589 80
imp 1211 2590
imp 2585 2591
= 1588 1587
imp 2593 80
all 2594
imp 2595 80
* 1587 17
+ 2597 1
* 1587 5
= 2598 2599
imp 2600 80
all 2601
imp 2602 80
imp 94 2603
imp 2596 2604
all 2605
+ 2478 1
= 2607 98
imp 2608 80
all 2609
imp 2610 80
* 2478 17
+ 2612 1
= 2613 134
imp 2614 80
all 2615
imp 2616 80
imp 94 2617
imp 2611 2618
all 2619
all 2620
spec 143 298 447
spec 2621 298 2622
spec 2606 6 2623
spec 2592 1 2624
spec 83 298 447
mp 2581 2625 2626
mp 163 2627 447
mp 2545 2577 2628
mp 2512 2539 2629
= 310 310
spec 2506 17 447
refl 310
law 2633
mp 2631 2632 2634
intro 2635
mp 2508 2630 2636
mp 2388 2503 2637
mp 2342 2382 2638
= 310 307
= 2333 1
imp 2641 2357
spec 96 310 447
spec 2642 307 2643
= 1 2324
refl 307
law 2646
subst 2645 307 300 447 2647
subst 2641 300 307 2648 447
mp 2640 2644 2649
mp 2338 2639 2650
mp 2330 2331 2651
intro 2652
mp 163 2653 1224
intro 2654
dne 2655
intro 2656
intro 2657
intro 2658
gen 2659
gen 2660
gen 2661
gen 2662
gen 2663
gen 2664
mp 320 2322 2665
intro 2666
imp 952 80
spec 187 1 447
spec 186 5 2669
imp 107 80
= 8 98
imp 2672 80
all 2673
imp 2674 80
imp 2671 2675
spec 183 5 447
spec 2676 1 2677
mp 177 2678 447
mp 181 2670 2679
imp 343 107
spec 96 5 447
spec 2681 1 2682
subst 952 1 5 447 1001
mp 90 2683 2684
mp 94 447 2685
intro 2686
mp 2668 2680 2687
intro 2688
gen 2689
gen 2690
mp 297 2667 2691
intro 2692
= 228 113
imp 2694 80
imp 227 2695
imp 2696 80
imp 2697 80
all 2698
imp 2699 80
imp 2700 80
all 2701
imp 2702 80
imp 197 2703
spec 240 5 447
spec 2704 1 2705
spec 593 1 594
spec 88 1 447
mp 88 2707 2708
subst 168 0 1 447 599
mp 168 447 2710
intro 2711
mp 591 2709 2712
mp 197 2706 2713
imp 1619 80
imp 1662 80
all 2716
imp 2717 80
spec 2716 1 447
imp 365 1662
imp 341 1689
all 2721
imp 1109 1716
all 2723
all 2724
spec 265 98 447
spec 2725 17 2726
spec 2722 5 2727
spec 2720 1 2728
mp 232 2729 447
mp 261 2719 2730
intro 2731
mp 2718 447 2732
intro 2733
gen 2734
mp 234 447 2735
intro 2736
dne 2737
mp 2715 447 2738
intro 2739
gen 2740
mp 237 2714 2741
intro 2742
dne 2743
mp 292 447 2744
intro 2745
= 5 5
imp 168 2747
+ 56 17
= 2749 17
imp 2750 80
all 2751
imp 2752 80
imp 2753 80
imp 163 2754
imp 2755 80
imp 197 2756
imp 2757 80
imp 2748 2758
imp 2759 80
spec 290 5 447
intro 966
mp 2748 447 2762
imp 197 591
spec 166 0 447
spec 2764 1 2765
mp 197 2766 447
subst 952 1 0 447 1001
mp 590 2767 2768
intro 2769
dne 2770
intro 2771
mp 2757 2763 2772
intro 2773
mp 2760 2761 2774
intro 2775
mp 292 447 2776
intro 2777
mp 169 2746 2778
intro 2779
dne 2780
gen 2781
gen 2782
mp 294 2693 2783
intro 2784
spec 2764 17 2765
= 193 145
imp 2787 80
all 2788
imp 2789 80
imp 163 197
imp 2790 2791
spec 2058 170 2059
spec 2792 17 2793
spec 2062 1 2063
mp 88 2795 2708
mp 203 2794 2796
mp 227 2797 1484
mp 248 2786 2798
subst 243 17 0 447 981
mp 1758 2799 2800
intro 2801
dne 2802
intro 2803
mp 244 447 2804
mp 227 447 1484
spec 252 5 447
mp 229 2807 1476
intro 2808
mp 254 2806 2809
intro 2810
intro 2811
mp 258 2805 2812
intro 2813
intro 2814
gen 2815
gen 2816
gen 2817
gen 2818
mp 266 2785 2819
intro 2820
spec 198 1 447
mp 197 2822 447
imp 359 425
imp 2824 80
imp 2825 80
all 2826
imp 2827 80
imp 2828 80
all 2829
imp 2830 80
= 228 300
imp 2832 80
imp 227 2833
imp 2834 80
imp 2835 80
all 2836
imp 2837 80
imp 2838 80
all 2839
imp 2840 80
subst 268 5 170 447 966
= 7 145
imp 2843 80
all 2844
imp 2845 80
+ 2138 5
= 2847 113
imp 2848 80
all 2849
imp 2850 80
imp 2851 80
imp 2846 2852
imp 2853 80
imp 2854 80
all 2855
spec 222 1 447
spec 221 17 2857
= 7 298
imp 2859 80
all 2860
imp 2861 80
+ 2149 1
= 2863 300
imp 2864 80
imp 2862 2865
imp 2866 80
imp 2867 80
all 2868
imp 2869 80
imp 2870 80
all 2871
imp 2872 80
= 7 301
imp 2874 80
all 2875
imp 2876 80
+ 306 1
= 2878 450
imp 2879 80
imp 2877 2880
imp 2881 80
imp 2882 80
all 2883
imp 2884 80
imp 2885 80
all 2886
imp 2887 80
spec 2886 1 447
= 146 205
imp 2890 80
all 2891
imp 2892 80
imp 2893 2849
imp 2894 80
spec 2868 5 447
mp 2893 447 447
mp 2848 2897 447
intro 2898
mp 2895 2896 2899
intro 2900
mp 2870 2889 2901
intro 2902
mp 2888 447 2903
intro 2904
gen 2905
mp 2850 447 2906
intro 2907
dne 2908
intro 2909
mp 2851 447 447
intro 2911
intro 2912
mp 2853 447 2913
intro 2914
dne 2915
mp 2851 2910 2916
intro 2917
mp 2846 447 447
intro 2919
intro 2920
mp 2853 447 2921
intro 2922
dne 2923
mp 2846 2918 2924
intro 2925
mp 2854 2926 447
mp 2873 447 2927
intro 2928
gen 2929
mp 2856 2858 2930
intro 2931
dne 2932
subst 2841 170 5 2842 2933
mp 2831 447 2934
intro 2935
gen 2936
mp 173 2823 2937
intro 2938
dne 2939
intro 2940
gen 2941
gen 2942
mp 241 2821 2943
intro 2944
= 211 145
imp 2946 80
all 2947
imp 2948 80
imp 2949 80
imp 209 2950
imp 2951 80
imp 2952 80
all 2953
imp 2954 80
imp 221 2955
all 2956
= 2847 0
imp 2958 80
all 2959
imp 2960 80
imp 2961 80
imp 2846 2962
imp 2963 80
imp 2964 80
all 2965
imp 2966 80
ind 221
+ 55 0
= 2969 0
imp 2970 80
all 2971
imp 2972 80
imp 2973 80
imp 203 2974
imp 2975 80
spec 2965 0 447
spec 203 1 447
mp 203 447 2978
* 170 0
+ 2980 0
= 2981 0
spec 2971 0 447
* 6 0
+ 2984 0
= 2985 1
mul0 170
law 2987
add0 2980
law 2989
subst 2986 2980 0 2988 2990
mp 2982 2983 2991
intro 2992
mp 2973 2979 2993
intro 2994
mp 2976 2977 2995
intro 2996
mp 2967 2968 2997
+ 309 5
= 2999 205
imp 3000 80
all 3001
imp 3002 80
imp 3003 80
imp 2862 3004
imp 3005 80
imp 3006 80
all 3007
imp 3008 80
mp 215 447 447
intro 3010
intro 3011
mp 217 447 3012
intro 3013
dne 3014
* 301 1
+ 3016 5
= 3017 298
imp 3018 80
all 3019
imp 3020 80
imp 3021 80
imp 2877 3022
imp 3023 80
imp 3024 80
all 3025
imp 3026 80
= 6 205
imp 3028 80
s 145
+ 3030 1
= 3031 298
imp 3032 80
all 3033
imp 3034 80
+ 309 145
= 3036 205
imp 3037 80
all 3038
imp 3039 80
imp 3040 80
imp 3035 3041
imp 3042 80
spec 3025 6 447
= 146 298
imp 3045 80
all 3046
imp 3047 80
imp 1436 80
s 205
+ 3050 1
= 3051 5
imp 3052 80
all 3053
imp 3054 80
imp 3049 3055
imp 1211 3056
spec 187 6 447
spec 3057 205 3058
mp 3048 3059 447
mp 3029 3060 447
mp 3035 447 3061
+ 210 6
= 3063 145
spec 3038 1 447
+ 306 145
= 3066 1
s 211
+ 306 17
s 3069
= 3070 170
refl 3068
law 3072
subst 3071 211 17 447 3073
addS 210 5
law 3075
subst 3067 3068 145 3074 3076
mp 3064 3065 3077
intro 3078
mp 3040 3062 3079
intro 3080
mp 3043 3044 3081
intro 3082
mp 3027 447 3083
intro 3084
+ 309 0
= 3086 205
imp 3087 80
all 3088
imp 3089 80
imp 3090 80
imp 2049 3091
imp 3092 80
spec 3025 0 447
spec 203 98 447
mp 2049 447 3095
* 205 170
+ 3097 0
= 3098 145
spec 3088 170 447
+ 2562 0
= 3101 1
+ 210 205
= 2405 1
+ 61 1
+ 61 145
= 3105 3106
= 1 298
= 1 145
refl 6
law 3110
subst 3109 6 205 447 3111
subst 3108 205 6 3112 1315
+ 55 6
refl 3114
law 3115
subst 3107 6 205 3113 3116
subst 3104 3063 145 3077 3117
mulS 205 1
law 3119
add0 3097
law 3121
subst 3102 3097 3103 3120 3122
subst 3102 3103 145 3118 3123
mp 3099 3100 3124
intro 3125
mp 3090 3096 3126
intro 3127
mp 3093 3094 3128
intro 3129
mp 3027 447 3130
intro 3131
mp 3029 3085 3132
intro 3133
dne 3134
mp 3027 447 3135
intro 3136
gen 3137
mp 214 3015 3138
intro 3139
dne 3140
intro 3141
mp 209 447 447
intro 3143
intro 3144
mp 217 447 3145
intro 3146
dne 3147
mp 209 3142 3148
mp 3009 447 3149
intro 3150
gen 3151
mp 220 447 3152
intro 3153
dne 3154
intro 3155
gen 3156
mp 2957 2998 3157
gen 3158
mp 223 2945 3159
intro 3160
gen 2796
mp 204 3161 3162
intro 3163
spec 175 1 447
mp 169 3165 2770
intro 3166
gen 3167
mp 199 3164 3168
intro 3169
= 146 17
imp 3171 80
all 3172
imp 3173 80
spec 158 5 447
= 321 17
imp 3176 80
all 3177
imp 3178 80
imp 94 1211
imp 3179 3180
= 299 17
imp 3182 80
all 3183
imp 3184 80
imp 94 2053
imp 3185 3186
all 3187
spec 111 6 447
spec 3188 1 3189
spec 3181 5 3190
imp 344 1211
imp 107 3192
spec 187 5 447
spec 3193 1 3194
mp 94 3195 447
mp 164 3196 447
mp 163 3191 3197
mp 181 3198 447
mp 3174 3175 3199
intro 3200
dne 3201
intro 3202
intro 3203
gen 3204
gen 3205
mp 192 3170 3206
intro 3207
mp 169 3165 447
spec 398 1 447
+ 298 5
= 3211 1
= 1 119
refl 121
law 3214
subst 3213 121 17 447 3215
subst 243 17 121 3216 981
= 3211 114
+ 51 733
+ 98 170
+ 113 6
= 1 3221
= 3221 1
+ 98 193
+ 113 1400
= 3225 1
+ 51 99
+ 51 1367
= 3228 193
= 114 2232
spec 15 98 447
spec 3230 1 3231
refl 3227
law 3233
subst 3229 99 733 3232 3234
+ 113 193
+ 51 114
= 3236 3237
+ 300 8
+ 5 1063
= 3239 3240
all 3241
spec 34 98 447
spec 3242 51 3243
spec 3238 1 3244
subst 3226 3227 3219 3235 3245
= 3221 114
= 6 1
+ 1 51
spec 15 1 447
spec 14 51 3250
= 1 1437
= 1437 1
s 971
= 1445 170
add0 1
law 3256
refl 3254
law 3258
subst 3255 971 1 3257 3259
addS 1 0
law 3261
subst 3253 3254 170 3260 3262
refl 3249
law 3264
subst 3252 3249 170 3263 3265
subst 3248 3249 193 3251 3266
refl 3220
law 3268
subst 3247 170 193 3267 3269
subst 3223 3224 3219 3246 3270
subst 3222 3220 3219 3271 3269
+ 51 98
+ 3273 1
+ 51 113
+ 3275 5
= 3276 1
+ 3275 1
= 3278 3237
+ 1400 1
+ 51 8
= 3280 3281
all 3282
spec 23 51 447
spec 3283 98 3284
spec 3279 1 3285
subst 3277 3227 3219 3235 3286
= 3211 13
+ 98 51
spec 3230 51 3231
+ 113 51
= 1 3291
= 3291 1
s 956
+ 113 0
s 3295
= 3296 170
add0 98
law 3298
refl 3294
law 3300
subst 3297 956 98 3299 3301
addS 98 0
law 3303
subst 3293 3294 205 3302 3304
refl 3289
law 3306
subst 3292 3289 205 3305 3307
subst 1279 3289 3273 3290 3308
refl 321
law 3310
subst 3288 205 3273 3309 3311
subst 3212 3274 3219 3287 3312
subst 3212 3219 3220 3272 3313
subst 3218 170 5 2842 3314
subst 3212 121 17 3217 3315
mp 3176 3210 3316
intro 3317
mp 400 447 3318
intro 3319
gen 3320
mp 173 3209 3321
intro 3322
dne 3323
mp 3179 447 3324
intro 3325
= 98 99
= 1 956
add0 17
law 3329
subst 3328 955 17 3330 969
subst 3327 0 1 2768 3331
subst 1837 25 5 447 3332
mp 37 447 3333
intro 3334
dne 3335
mp 3179 447 3336
intro 3337
mp 169 3326 3338
intro 3339
dne 3340
mp 3179 447 3341
intro 3342
gen 3343
mp 93 447 3344
intro 3345
dne 3346
intro 3347
intro 3348
gen 3349
gen 3350
mp 188 3208 3351
intro 3352
imp 163 80
= 8 145
imp 3355 80
all 3356
imp 3357 80
imp 3354 3358
all 3359
imp 183 3360
all 3361
imp 88 80
= 8 0
imp 3364 80
all 3365
imp 3366 80
imp 3363 3367
all 3368
ind 183
mp 88 447 2708
intro 3371
dne 3372
intro 3373
gen 3374
mp 3369 3370 3375
= 25 205
imp 3377 80
all 3378
imp 3379 80
= 8 298
imp 3381 80
all 3382
imp 3383 80
spec 152 1 447
spec 151 17 3385
= 114 5
imp 3387 80
all 3388
imp 3389 80
imp 3390 80
imp 3391 2127
spec 3392 1 447
imp 3390 2081
spec 152 17 447
spec 3394 1 3395
mp 107 3396 447
subst 2053 170 5 2842 3397
mp 3179 447 3398
intro 3399
mp 2671 3393 3400
mp 2675 3386 3401
subst 3384 170 5 2842 3402
mp 3380 447 3403
intro 3404
gen 3405
mp 173 3209 3406
intro 3407
dne 3408
mp 3358 447 3409
intro 3410
= 8 205
imp 3412 80
all 3413
imp 3414 80
spec 88 6 447
subst 3415 0 1 2768 3416
mp 3358 447 3417
intro 3418
mp 169 3411 3419
intro 3420
dne 3421
intro 3422
gen 3423
intro 3424
gen 3425
mp 3362 3376 3426
mp 184 3353 3427
intro 3428
= 170 0
imp 3430 80
= 6 170
imp 3432 80
all 3433
imp 3434 80
imp 3431 3435
imp 175 3436
all 3437
= 0 0
imp 3439 80
= 0 170
imp 3441 80
all 3442
imp 3443 80
imp 3440 3444
ind 175
mp 3439 447 599
intro 3447
dne 3448
intro 3449
mp 3445 3446 3450
= 170 170
spec 3433 1 447
refl 170
law 3454
mp 3452 3453 3455
intro 3456
intro 3457
intro 3458
gen 3459
mp 3438 3451 3460
mp 176 3429 3461
intro 3462
mp 163 3191 447
spec 96 1 447
spec 95 5 3465
subst 268 5 1 447 966
mp 952 3466 3467
mp 181 3464 3468
mp 3174 3175 3469
intro 3470
intro 3471
gen 3472
gen 3473
mp 167 3463 3474
intro 3475
nz 1
law 3477
+ 5 170
= 3479 1444
+ 1 6
= 3481 971
= 6 0
imp 3482 3483
+ 1 145
= 3485 13
= 145 5
imp 3486 3487
all 3488
spec 46 170 447
spec 3489 0 3490
spec 3484 5 3491
+ 17 6
= 3493 1
+ 145 5
= 3495 1
= 1 955
refl 1444
law 3498
subst 3497 1444 5 1449 3499
subst 3496 5 1444 3500 447
+ 51 13
= 1 3495
+ 1402 5
= 3504 1
+ 51 18
= 3506 193
spec 1438 1 1439
refl 3281
law 3509
subst 3507 8 13 3508 3510
+ 1402 1
+ 51 25
= 3512 3513
spec 3283 5 3284
spec 3514 1 3515
subst 3505 3281 3502 3511 3516
= 3495 13
refl 7
law 3519
subst 3518 6 1400 1459 3520
subst 3496 3280 3502 3517 3521
subst 3503 7 3502 3522 3520
+ 5 193
+ 17 1400
= 3525 1
+ 17 193
= 3527 3513
+ 98 8
+ 5 99
= 3529 3530
all 3531
spec 34 5 447
spec 3532 51 3533
spec 3528 1 3534
subst 3526 3281 3502 3511 3535
= 3493 25
refl 3479
law 3538
subst 3537 170 193 3267 3539
subst 3494 3524 3502 3536 3540
subst 3494 3502 7 3523 3541
subst 3494 7 1444 3501 3542
mp 3480 3492 3543
mp 3430 3478 3544
mp 80 447 3545
intro 3546
gen 3547
mp 156 447 3548
intro 3549
dne 3550
intro 3551
gen 3552
mp 159 3476 3553
intro 3554
spec 2116 1 447
= 1544 170
= 1 121
refl 25
law 3559
subst 3558 25 5 447 3560
subst 268 5 25 3561 966
= 1544 1
+ 51 42
s 25
= 1 1545
= 1545 1
+ 42 51
+ 5 98
+ 3569 51
= 3570 1
+ 1 1402
= 3524 3281
spec 34 1 447
spec 33 51 3574
spec 3573 17 3575
+ 1 1441
+ 5 3289
= 3578 8
spec 734 51 735
refl 3577
law 3581
subst 3579 1441 1402 3580 3582
+ 3569 1
= 3584 3530
spec 23 1 447
spec 22 17 3586
spec 3585 51 3587
subst 3571 3577 3572 3583 3588
subst 3571 3572 3564 3576 3589
s 42
= 1 3570
+ 42 0
s 3593
+ 3569 0
s 3595
= 3596 170
add0 42
law 3598
refl 3594
law 3600
subst 3597 3593 42 3599 3601
addS 42 0
law 3603
subst 3571 3594 3591 3602 3604
refl 3568
law 3606
subst 3592 3568 3591 3605 3607
= 1545 170
spec 734 1 735
refl 3565
law 3611
subst 3609 25 42 3610 3612
subst 3567 3591 3568 3608 3613
subst 3567 3568 3564 3590 3614
subst 3566 3565 3564 3615 3612
+ 3273 5
= 3617 1
+ 51 121
= 3619 193
refl 3513
law 3621
subst 3620 25 42 3610 3622
= 3274 3227
spec 3283 17 3284
spec 3624 1 3625
subst 3618 3513 3564 3623 3626
= 1544 13
= 205 1
= 1 3289
= 3289 1
= 3294 170
refl 1446
law 3633
subst 3632 955 17 3330 3634
addS 17 0
law 3636
subst 3631 1446 145 3635 3637
refl 1441
law 3639
subst 3630 1441 145 3638 3640
subst 3629 1441 1402 3580 3641
refl 146
law 3643
subst 3628 145 1402 3642 3644
subst 3563 3512 3564 3627 3645
subst 3563 3564 3565 3616 3646
subst 3557 25 5 3562 3647
mp 147 3556 3648
intro 3649
mp 2118 447 3650
intro 3651
gen 3652
mp 93 447 3653
intro 3654
dne 3655
intro 3656
gen 3657
gen 3658
mp 153 3555 3659
intro 3660
= 792 132
imp 3662 80
all 3663
imp 3664 80
+ 761 1
= 3666 626
imp 3667 80
all 3668
imp 3669 80
+ 666 681
+ 626 3671
= 3672 132
spec 3668 3671 447
+ 707 61
+ 761 3675
= 3676 1291
+ 450 17
= 1 3678
refl 1376
law 3680
subst 3679 1376 113 447 3681
subst 1676 113 1376 3682 2246
* 3678 5
+ 707 3684
+ 761 3685
* 3678 1
= 3686 3687
= 1 1367
refl 99
law 3690
subst 3689 99 17 447 3691
subst 243 17 99 3692 981
= 3686 1
* 98 300
+ 666 3695
+ 2299 3696
+ 61 3697
* 1376 99
* 3678 1367
= 1 3700
= 3700 1
+ 5 300
* 3703 733
+ 17 450
+ 5 113
* 3705 3706
= 3707 1
+ 61 666
+ 2299 3695
+ 3709 3710
+ 1287 707
* 5 450
* 113 450
+ 3713 3714
+ 3712 3715
= 3716 1
+ 666 3710
+ 61 3718
+ 707 3715
+ 1287 3720
= 3721 1299
+ 3713 1
+ 707 3723
+ 3713 709
= 3724 3725
+ 3695 8
+ 3695 1
+ 5 3728
= 3727 3729
all 3730
spec 34 666 447
spec 3731 2299 3732
spec 3726 3695 3733
refl 3719
law 3735
subst 3722 3718 3697 3734 3736
+ 3712 1
+ 1287 709
= 3738 3739
+ 667 5
+ 3741 1
+ 667 8
= 3742 3743
all 3744
spec 23 61 447
spec 3745 666 3746
spec 3740 3710 3747
subst 3717 3719 3698 3737 3748
* 5 733
* 300 733
+ 3750 3751
* 17 3706
* 450 3706
+ 3753 3754
= 3755 1
+ 3709 3751
+ 3712 3754
= 3758 3738
= 3754 1
+ 724 626
+ 539 761
= 3762 1
+ 2299 626
+ 3713 761
= 3765 3723
* 450 1
* 1 450
= 3767 3768
spec 63 300 447
spec 3769 98 3770
refl 3764
law 3772
subst 3766 626 3695 3771 3773
+ 1 761
= 3762 3775
spec 3769 1 3770
refl 3761
law 3778
subst 3776 724 2299 3777 3779
subst 3763 3764 3710 3774 3780
* 450 8
+ 539 3767
= 3782 3783
* 488 8
* 488 1
+ 1896 3786
= 3785 3787
all 3788
spec 71 300 447
spec 3789 1 3790
spec 3784 98 3791
subst 3760 3761 3710 3781 3792
refl 3757
law 3794
subst 3759 3751 3710 3793 3795
+ 1 3754
= 3755 3797
= 3753 1
+ 56 666
+ 66 707
+ 1 707
= 3801 3802
= 67 1790
spec 63 5 447
spec 3804 1 3805
refl 3800
law 3807
subst 3803 56 61 3806 3808
* 98 8
+ 134 249
= 3810 3811
all 3812
spec 71 5 447
spec 3813 1 3814
spec 69 98 3815
subst 3799 3800 3709 3809 3816
refl 3752
law 3818
subst 3798 3750 3709 3817 3819
subst 3756 3757 3711 3796 3820
* 3705 1
+ 67 3767
= 3822 3823
* 121 1
+ 249 56
= 3825 3826
all 3827
spec 77 5 447
spec 3828 300 3829
spec 3824 733 3830
subst 3708 3752 3711 3821 3831
subst 3708 3711 3698 3749 3832
* 3703 99
* 3705 1367
= 3835 3822
refl 3834
law 3837
subst 3836 99 733 3232 3838
* 1 1367
= 3700 3840
+ 1 450
= 1075 3842
spec 15 300 447
spec 3843 5 3844
refl 3699
law 3846
subst 3841 1376 3703 3845 3847
subst 3702 3834 3704 3839 3848
subst 3702 3704 3698 3833 3849
subst 3701 3699 3698 3850 3847
+ 2299 666
+ 61 3852
+ 3695 3853
+ 3713 707
+ 1287 3855
+ 3714 3856
= 3857 1
+ 3695 3852
+ 61 3859
+ 3714 3855
+ 1287 3861
= 3862 1299
= 3861 1
+ 3695 666
+ 2299 3865
+ 3714 707
+ 3713 3867
= 3868 3723
+ 3714 1
+ 1 3714
= 3870 3871
spec 15 3695 447
spec 3872 666 3873
refl 3866
law 3875
subst 3869 3865 3696 3874 3876
+ 3714 3723
+ 3713 3870
= 3878 3879
* 300 488
+ 3881 8
+ 3881 1
+ 5 3883
= 3882 3884
all 3885
spec 34 3695 447
spec 3886 2299 3887
spec 3880 666 3888
subst 3864 3866 3697 3877 3889
refl 3860
law 3891
subst 3863 3859 3697 3890 3892
+ 3714 1299
+ 1287 3870
= 3894 3895
spec 3886 61 3887
spec 3896 3852 3897
subst 3858 3860 3698 3893 3898
* 1376 1
+ 666 3900
+ 3695 3901
+ 3714 3685
= 3903 3870
= 3685 1
+ 61 2299
+ 666 3906
+ 1287 3713
+ 707 3908
= 3909 1
+ 666 2299
+ 61 3911
+ 707 3713
+ 1287 3913
= 3914 1299
= 709 3802
spec 15 666 447
spec 3916 2299 3917
refl 3912
law 3919
subst 3915 3911 3852 3918 3920
+ 707 1299
= 3922 3739
spec 3731 61 3732
spec 3923 2299 3924
subst 3910 3912 3853 3921 3925
= 3685 709
= 3684 1
* 3703 1
* 3705 5
= 3930 1
+ 56 724
+ 66 539
= 3933 1
+ 61 724
+ 1287 539
= 3936 1299
refl 3935
law 3938
subst 3937 724 2299 3777 3939
+ 1 539
= 3933 3941
refl 3932
law 3943
subst 3942 56 61 3806 3944
subst 3934 3935 3906 3940 3945
spec 3824 1 3830
subst 3931 3932 3906 3946 3947
= 3684 61
refl 3900
law 3950
subst 3949 1376 3703 3845 3951
subst 3928 3929 3906 3948 3952
refl 3901
law 3954
subst 3927 3900 3906 3953 3955
subst 3905 3907 3853 3926 3956
refl 3902
law 3958
subst 3904 3901 3853 3957 3959
+ 1 3685
= 3686 3961
+ 626 3901
refl 3963
law 3964
subst 3962 626 3695 3771 3965
subst 3694 3902 3854 3960 3966
subst 3694 3854 3698 3899 3967
subst 3694 3698 3699 3851 3968
subst 3688 99 17 3693 3969
subst 3677 1376 113 3683 3970
mp 3673 3674 3971
intro 3972
mp 3670 447 3973
intro 3974
gen 3975
mp 102 447 3976
intro 3977
dne 3978
mp 3665 447 3979
intro 3980
gen 3981
mp 117 447 3982
intro 3983
dne 3984
intro 3985
intro 3986
gen 3987
gen 3988
gen 3989
gen 3990
mp 144 3661 3991
intro 3992
+ 1511 1
= 3994 119
imp 3995 80
all 3996
imp 3997 80
+ 1530 1
= 3999 1511
imp 4000 80
all 4001
imp 4002 80
+ 1511 8
= 4004 119
spec 4001 8 447
+ 1530 18
= 4007 733
+ 3678 1
= 4007 4009
= 4007 1
+ 98 300
+ 5 4012
+ 1 4013
+ 1376 99
+ 3678 1367
= 1 4016
= 4016 1
+ 3703 733
+ 3705 3706
= 4020 1
+ 1 4012
+ 5 4022
spec 3532 1 3533
spec 32 4012 4024
+ 300 733
+ 5 4026
+ 450 3706
+ 17 4028
= 4029 25
= 4028 1
+ 1 1511
+ 5 1530
= 4033 8
spec 3843 98 3844
refl 4032
law 4036
subst 4034 1511 4012 4035 4037
+ 450 8
+ 5 1075
= 4039 4040
+ 488 8
+ 488 1
+ 5 4043
= 4042 4044
all 4045
spec 34 300 447
spec 4046 1 4047
spec 4041 98 4048
subst 4031 4032 4022 4038 4049
refl 4027
law 4051
subst 4030 4026 4022 4050 4052
+ 3705 1
+ 17 1075
= 4054 4055
+ 121 1
= 4057 3529
all 4058
spec 23 5 447
spec 4059 300 4060
spec 4056 733 4061
subst 4021 4027 4023 4053 4062
subst 4021 4023 4014 4025 4063
+ 3703 99
+ 3705 1367
= 4066 4054
refl 4065
law 4068
subst 4067 99 733 3232 4069
+ 1 1367
= 4016 4071
refl 4015
law 4073
subst 4072 1376 3703 3845 4074
subst 4018 4065 4019 4070 4075
subst 4018 4019 4014 4064 4076
subst 4017 4015 4014 4077 4074
+ 4012 13
+ 113 450
+ 4080 698
= 4081 1
+ 1 3703
+ 98 4083
+ 5 3705
+ 113 4085
= 4086 1
+ 98 3703
+ 1 4088
+ 113 3705
+ 5 4090
= 4091 8
+ 113 25
+ 17 114
= 4093 4094
spec 3242 5 3243
spec 4095 300 4096
refl 4089
law 4098
subst 4092 4088 4013 4097 4099
+ 113 8
+ 5 114
= 4101 4102
spec 3242 1 3243
spec 4103 3703 4104
subst 4087 4089 4014 4100 4105
+ 300 13
+ 98 4107
+ 450 698
+ 113 4109
= 4110 114
= 4109 1
+ 1 1376
+ 5 3678
= 4114 8
refl 4113
law 4116
subst 4115 1376 3703 3845 4117
spec 4041 5 4048
subst 4112 4113 4083 4118 4119
refl 4108
law 4121
subst 4111 4107 4083 4120 4122
+ 4080 1
+ 113 1075
= 4124 4125
+ 1376 1
= 4127 3239
all 4128
spec 23 98 447
spec 4129 300 4130
spec 4126 13 4131
subst 4082 4108 4084 4123 4132
subst 4082 4084 4014 4106 4133
+ 4012 8
+ 4080 18
= 4136 4124
refl 4135
law 4138
subst 4137 8 13 3508 4139
+ 1 18
= 4007 4141
refl 4004
law 4143
subst 4142 1511 4012 4035 4144
subst 4011 4135 4079 4140 4145
subst 4011 4079 4014 4134 4146
subst 4011 4014 4015 4078 4147
subst 4010 99 17 3693 4148
subst 4008 1376 113 3683 4149
mp 4005 4006 4150
intro 4151
mp 4003 447 4152
intro 4153
gen 4154
mp 102 447 4155
intro 4156
dne 4157
mp 3998 447 4158
intro 4159
gen 4160
mp 117 447 4161
intro 4162
dne 4163
intro 4164
intro 4165
gen 4166
gen 4167
gen 4168
gen 4169
mp 131 3993 4170
intro 4171
= 114 17
imp 4173 80
all 4174
imp 4175 80
= 4101 17
spec 2099 8 447
+ 300 18
= 4179 1
= 4179 13
+ 300 17
= 1 4182
refl 1367
law 4184
subst 4183 1367 98 447 4185
refl 98
law 4187
subst 1620 98 1367 4186 4188
+ 1 3706
+ 1367 1
+ 4182 5
= 1 4192
= 4192 1
+ 3706 1
+ 17 300
+ 4196 5
= 4197 1
+ 5 2232
spec 32 113 4024
+ 17 1376
= 4201 25
= 1063 2235
spec 15 113 447
spec 4203 1 4204
refl 4102
law 4206
subst 4202 114 2232 4205 4207
+ 4196 1
+ 17 1063
= 4209 4210
spec 4059 113 4060
spec 4211 1 4212
subst 4198 4102 4199 4208 4213
subst 4198 4199 4190 4200 4214
= 4192 13
spec 4203 5 4204
refl 4191
law 4218
subst 4216 1367 3706 4217 4219
subst 4194 4195 4190 4215 4220
subst 4193 4191 4190 4221 4219
+ 113 13
+ 300 698
= 4224 1
+ 5 4182
= 4226 8
refl 4071
law 4228
subst 4227 1367 3706 4217 4229
all 4041
spec 34 113 447
spec 4231 1 4232
spec 3241 5 4233
subst 4225 4071 4190 4230 4234
= 4179 1063
refl 4101
law 4237
subst 4236 8 13 3508 4238
subst 4180 4223 4190 4235 4239
subst 4180 4190 4191 4222 4240
subst 4181 1367 98 4189 4241
subst 4180 99 17 3693 4242
mp 4177 4178 4243
intro 4244
mp 2101 447 4245
intro 4246
gen 4247
mp 102 447 4248
intro 4249
dne 4250
mp 4176 447 4251
intro 4252
gen 4253
mp 102 447 4254
intro 4255
dne 4256
intro 4257
intro 4258
gen 4259
gen 4260
gen 4261
mp 112 4172 4262
intro 4263
= 1444 1
spec 92 0 447
= 955 1
subst 4267 5 1 447 1449
mp 4265 4266 4268
intro 4269
intro 4270
gen 4271
gen 4272
mp 97 4264 4273
intro 4274
spec 86 1 447
mp 3 4276 1786
intro 4277
gen 4278
mp 89 4275 4279
intro 4280
= 971 1
spec 81 0 447
mp 4282 4283 3257
intro 4284
gen 4285
mp 84 4281 4286
intro 4287
* 441 5
= 4289 1
* 1 18
* 5 441
= 4292 1
+ 1790 61
+ 666 1287
= 4295 1
+ 67 61
+ 134 1287
= 4298 423
spec 63 1 447
spec 62 5 4300
refl 4297
law 4302
subst 4299 61 56 4301 4303
= 4295 1288
spec 62 17 4300
refl 4294
law 4307
subst 4305 1790 67 4306 4308
subst 4296 4297 74 4304 4309
* 5 99
+ 666 56
= 4311 4312
spec 71 1 447
spec 70 17 4314
spec 4313 5 4315
subst 4293 4294 74 4310 4316
* 441 1
* 1 441
= 4318 4319
spec 63 18 447
spec 4320 1 4321
subst 4290 4291 74 4317 4322
gen 4323
gen 4324
gen 4325
mp 78 4288 4326
intro 4327
* 17 3479
* 17 170
+ 66 4330
= 4329 4331
imp 69 4332
all 4333
* 5 971
* 5 0
+ 56 4336
= 4335 4337
ind 69
* 17 1444
= 4340 1
= 66 1
+ 56 0
+ 66 0
= 4344 228
* 17 0
= 1 4346
mul0 5
law 4348
refl 4336
law 4350
subst 4347 4336 0 4349 4351
refl 4343
law 4353
subst 4345 0 4336 4352 4354
= 1 4344
add0 56
law 4357
subst 4356 4343 56 4358 4354
subst 4342 4343 4337 4355 4359
= 4340 67
refl 4335
law 4362
subst 4361 971 1 3257 4363
subst 4341 56 4337 4360 4364
mp 4338 4339 4365
* 98 3493
= 4367 1
* 17 9
s 18
* 98 4370
= 4371 1
+ 65 17
+ 657 98
= 4374 1
+ 68 17
+ 656 98
= 4377 1
+ 67 17
+ 66 4379
+ 134 98
+ 360 4381
= 4382 361
* 98 6
= 1 4384
mulS 17 1
law 4386
refl 4330
law 4388
subst 4385 4330 4379 4387 4389
refl 4380
law 4391
subst 4383 4379 4330 4390 4392
+ 656 1
+ 360 423
= 4394 4395
+ 1845 1
+ 326 8
= 4397 4398
all 4399
spec 23 66 447
spec 4400 67 4401
spec 4396 17 4402
subst 4378 4380 4331 4393 4403
= 4374 733
refl 4373
law 4406
subst 4405 65 68 447 4407
subst 4375 4376 4331 4404 4408
mulS 17 8
law 4410
subst 4372 4373 4331 4409 4411
= 4367 249
addS 5 1
law 4414
refl 4329
law 4416
subst 4413 3479 9 4415 4417
subst 4368 4369 4331 4412 4418
intro 4419
gen 4420
mp 4334 4366 4421
gen 4422
gen 4423
mp 72 4328 4424
intro 4425
* 5 170
* 170 5
= 4427 4428
imp 62 4429
all 4430
* 1 0
= 4432 48
ind 62
= 4336 1
= 1 1788
spec 49 1 447
refl 48
law 4438
subst 4436 48 0 4437 4439
mul0 1
law 4441
subst 4435 0 48 4440 4442
mp 4433 4434 4443
= 413 1
+ 56 5
+ 66 17
= 4447 1
+ 61 5
* 6 17
= 1 4450
spec 59 1 447
spec 58 5 4452
refl 4428
law 4454
subst 4451 4428 4449 4453 4455
= 4447 42
refl 4446
law 4458
subst 4457 56 61 447 4459
subst 4448 4449 4428 4456 4460
mulS 5 1
law 4462
subst 4445 4446 4428 4461 4463
intro 4464
gen 4465
mp 4431 4444 4466
gen 4467
mp 64 4426 4468
intro 4469
* 6 170
+ 4427 170
= 4471 4472
imp 58 4473
all 4474
+ 4432 0
= 2980 4476
ind 58
= 2984 1
+ 4336 0
= 1 4480
add0 4432
law 4482
refl 4476
law 4484
subst 4481 4476 4432 4483 4485
= 1 4336
refl 4432
law 4488
subst 4487 4432 0 4442 4489
subst 590 4432 4476 4486 4490
subst 4479 0 4476 4491 2988
mp 4477 4478 4492
* 145 6
= 4494 1
+ 2135 145
= 4496 1
+ 57 6
+ 66 5
+ 4499 145
= 4500 1
+ 57 5
s 4502
+ 4499 17
s 4504
= 4505 1
+ 4446 1
s 4507
+ 4447 5
s 4509
= 4510 1
+ 4446 170
+ 4447 6
= 4513 3481
= 1 413
refl 4427
law 4516
subst 4515 4427 4446 4463 4517
refl 4512
law 4519
subst 4514 4446 4427 4518 4520
= 1 4513
addS 4446 1
law 4523
subst 4522 4512 4508 4524 4520
subst 4511 4512 4472 4521 4525
= 4505 170
+ 4499 1
+ 228 5
= 4528 4529
+ 1285 1
+ 361 5
= 4531 4532
all 4533
spec 29 56 447
spec 4534 1 4535
spec 4530 5 4536
refl 4503
law 4538
subst 4527 4502 4507 4537 4539
subst 4506 4508 4472 4526 4540
addS 57 5
law 4542
subst 4501 4503 4472 4541 4543
= 4496 3485
subst 4545 55 57 447 3116
subst 4497 4498 4472 4544 4546
mulS 6 1
law 4548
subst 4495 3114 4472 4547 4549
intro 4550
gen 4551
mp 4475 4493 4552
gen 4553
mp 60 4470 4554
intro 4555
* 5 51
= 4557 1
+ 4432 1
+ 4336 5
= 4560 1
= 4560 13
refl 4559
law 4563
subst 4562 4432 0 4442 4564
subst 4561 2 1 1786 4565
mulS 1 0
law 4567
subst 4558 4559 1 4566 4568
gen 4569
mp 54 4556 4570
intro 4571
* 0 170
= 4573 0
imp 49 4574
all 4575
* 0 0
= 4577 0
ind 49
mul0 0
law 4580
mp 4578 4579 4581
* 0 6
= 4583 1
+ 48 0
+ 1788 0
= 4586 1
add0 48
law 4588
subst 4587 48 0 447 4589
mulS 0 1
law 4591
subst 4584 4585 0 4590 4592
intro 4593
gen 4594
mp 4576 4582 4595
mp 50 4572 4596
intro 4597
= 99 25
= 98 17
imp 4599 4600
= 114 8
imp 4602 1859
all 4603
spec 40 17 447
spec 4604 5 4605
spec 4601 1 4606
= 121 1
= 3569 1
spec 14 5 3250
subst 4609 13 8 4610 447
subst 4608 42 8 4611 3610
mp 36 4607 4612
intro 4613
gen 4614
gen 4615
gen 4616
mp 47 4598 4617
intro 4618
+ 17 170
= 4620 3479
imp 4621 37
imp 38 4622
all 4623
= 1444 971
imp 4625 90
ind 38
subst 4267 971 1 3257 447
subst 343 1444 1 4628 3500
intro 4629
mp 4626 4627 4630
= 3565 9
inj 25 8
law 4633
+ 98 6
= 4635 1
subst 4636 3479 9 4415 447
= 1 4635
addS 17 1
law 4639
refl 4620
law 4641
subst 4638 4620 3565 4640 4642
subst 3567 4620 9 4637 4643
mp 4632 4634 4644
mp 36 447 4645
intro 4646
intro 4647
gen 4648
mp 4624 4631 4649
gen 4650
gen 4651
mp 41 4619 4652
intro 4653
+ 98 18
= 4655 1
+ 441 5
= 4657 1
+ 698 1
+ 700 1
+ 17 99
= 4660 4661
spec 4059 17 4060
spec 4662 1 4663
= 4657 13
refl 19
law 4666
subst 4665 18 698 736 4667
subst 4658 4659 31 4664 4668
= 1 4657
+ 98 25
= 442 4671
= 4191 4101
all 4673
spec 23 17 447
spec 4674 5 4675
spec 4672 1 4676
subst 4670 19 20 4677 4667
subst 4656 19 31 4669 4678
gen 4679
gen 4680
gen 4681
mp 35 4654 4682
intro 4683
+ 17 13
+ 121 17
= 1 4686
spec 4674 1 4675
spec 4058 5 4688
refl 26
law 4690
subst 4687 26 4685 4689 4691
= 4655 99
refl 20
law 4694
subst 4693 8 13 3508 4695
subst 4656 4685 26 4692 4696
subst 4658 20 26 4697 4677
gen 4698
gen 4699
gen 4700
mp 30 4684 4701
intro 4702
+ 18 170
+ 17 3479
= 4704 4705
imp 21 4706
all 4707
+ 8 0
+ 5 971
= 4709 4710
ind 21
+ 18 0
= 4713 1
= 18 25
= 1 1444
refl 971
law 4717
subst 4716 971 1 3257 4718
refl 8
law 4720
subst 4715 1 971 4719 4721
add0 8
law 4723
subst 4714 8 4710 4722 4724
mp 4711 4712 4725
+ 441 6
= 4727 1
s 19
s 4657
= 4730 1
s 20
s 4655
= 4733 1
+ 17 9
+ 98 4370
= 4736 99
= 1 3493
subst 4738 3479 9 4415 3539
refl 4735
law 4740
subst 4737 9 3479 4739 4741
= 1 4736
addS 17 8
law 4744
subst 4743 4735 4732 4745 4741
subst 4734 4735 4705 4742 4746
= 4730 170
refl 4729
law 4749
subst 4748 19 20 447 4750
subst 4731 4732 4705 4747 4751
addS 18 1
law 4753
subst 4728 4729 4705 4752 4754
intro 4755
gen 4756
mp 4708 4726 4757
gen 4758
gen 4759
mp 24 4703 4760
intro 4761
+ 170 5
= 3479 4763
imp 14 4764
all 4765
= 971 2
ind 14
+ 0 5
= 1 4769
refl 2
law 4771
subst 4770 2 1 1786 4772
subst 4265 1 2 4773 3257
mp 4767 4768 4774
= 4370 1
s 13
+ 6 17
= 1 4778
spec 11 1 447
spec 10 5 4780
refl 4763
law 4782
subst 4779 4763 4777 4781 4783
= 4370 170
refl 9
law 4786
subst 4785 8 13 447 4787
subst 4776 4777 4763 4784 4788
subst 3494 9 4763 4789 4415
intro 4790
gen 4791
mp 4766 4775 4792
gen 4793
mp 16 4762 4794
intro 4795
+ 6 170
s 3479
= 4797 4798
imp 10 4799
all 4800
+ 170 0
= 4802 3254
ind 10
+ 6 0
= 4805 1
subst 3432 1 971 4719 3455
add0 170
law 4808
subst 4806 170 3254 4807 4809
mp 4803 4804 4810
+ 145 6
= 4812 1
s 7
s 3495
= 4815 1
s 9
s 4370
= 4818 170
refl 4817
law 4820
subst 4819 9 3479 4739 4821
= 4815 170
refl 4814
law 4824
subst 4823 7 9 447 4825
subst 4816 4817 4798 4822 4826
addS 6 1
law 4828
subst 4813 4814 4798 4827 4829
intro 4830
gen 4831
mp 4801 4811 4832
gen 4833
mp 12 4796 4834
intro 4835
+ 0 170
= 4837 170
imp 3 4838
all 4839
= 953 0
ind 3
mp 4841 4842 989
+ 0 6
= 4844 1
s 2
s 4769
= 4847 170
refl 4846
law 4849
subst 4848 2 1 447 4850
addS 0 1
law 4852
subst 4845 4846 170 4851 4853
intro 4854
gen 4855
mp 4840 4843 4856
mp 4 4836 4857"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 7
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 7 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n2 = 0) → (n3 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → ((((n2 * n3) + n6) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n2 = 0) → (n4 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → ((((n2 * n4) + n6) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n2 = 0) → (n5 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → ((((n2 * n5) + n6) = (n0 + n1)) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n6 : Nat, ((((n3 + n4) + n6) = n5) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((n2 = 0) → (n3 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) ∧ (((n2 * n3) + n6) = n0))))) → ((((n2 = 0) → (n4 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) ∧ (((n2 * n4) + n6) = n1))))) → ((((n2 = 0) → (n5 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) ∧ (((n2 * n5) + n6) = (n0 + n1)))))) → (∃ n6 : Nat, (((n3 + n4) + n6) = n5))))))))))) :=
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
