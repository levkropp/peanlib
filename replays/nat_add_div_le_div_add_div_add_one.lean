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
+ 25 18
= 24 26
imp 27 11
imp 22 28
imp 29 11
imp 30 11
all 31
imp 32 11
imp 14 33
imp 34 11
imp 5 35
imp 36 11
= 15 1
imp 2 38
* 9 3
+ 40 7
= 41 25
imp 42 11
imp 22 43
imp 44 11
imp 45 11
all 46
imp 47 11
imp 14 48
imp 49 11
imp 39 50
imp 51 11
= 7 1
imp 2 53
* 9 15
+ 55 7
= 56 18
imp 57 11
imp 22 58
imp 59 11
imp 60 11
all 61
imp 62 11
imp 14 63
imp 64 11
imp 54 65
imp 66 11
+ 0 7
+ 3 15
+ 69 6
= 68 70
imp 71 11
all 72
imp 73 11
imp 67 74
imp 52 75
imp 37 76
all 77
all 78
all 79
all 80
all 81
all 82"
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
s 17
+ 150 1
= 151 6
imp 152 80
all 153
imp 154 80
imp 99 155
all 156
all 157
= 7 5
imp 159 80
all 160
imp 161 80
imp 162 80
all 163
= 151 5
imp 165 80
all 166
imp 167 80
imp 95 80
imp 168 169
all 170
all 171
= 1 0
imp 173 80
s 1
= 5 175
imp 176 80
all 177
imp 178 80
imp 174 179
all 180
imp 99 80
= 8 17
imp 183 80
all 184
imp 185 80
imp 182 186
all 187
all 188
imp 169 168
imp 99 190
all 191
all 192
imp 186 95
imp 99 194
all 195
all 196
= 7 17
imp 198 80
all 199
imp 200 80
imp 182 201
all 202
all 203
imp 168 80
imp 205 186
all 206
all 207
s 118
+ 209 1
= 210 103
imp 211 80
all 212
imp 213 80
s 124
+ 215 1
= 216 126
imp 217 80
all 218
imp 219 80
imp 99 220
imp 214 221
all 222
all 223
all 224
all 225
+ 51 1
= 227 17
imp 228 80
all 229
imp 230 80
= 5 0
imp 232 173
= 7 103
imp 234 80
all 235
imp 236 80
+ 66 1
= 238 103
imp 239 80
imp 237 240
imp 241 80
imp 242 80
all 243
imp 244 80
imp 231 245
imp 246 80
imp 233 247
imp 248 80
s 103
+ 250 1
* 17 6
= 251 252
imp 253 80
all 254
imp 255 80
imp 249 256
imp 231 257
all 258
all 259
all 260
= 227 5
imp 262 80
all 263
imp 264 80
imp 265 179
all 266
= 227 6
imp 268 80
all 269
imp 270 80
all 271
= 7 250
imp 273 80
all 274
imp 275 80
* 250 1
+ 277 5
= 278 17
imp 279 80
all 280
imp 281 80
imp 282 80
imp 276 283
imp 284 80
imp 285 80
all 286
imp 287 80
all 288
all 289
imp 245 80
all 291
imp 292 80
imp 265 293
all 294
all 295
= 17 0
= 1 103
imp 297 298
= 227 103
imp 300 80
all 301
imp 302 80
* 103 1
+ 304 5
= 305 118
imp 306 80
all 307
imp 308 80
imp 309 80
imp 237 310
imp 311 80
imp 303 312
imp 313 80
imp 299 314
imp 315 80
imp 242 316
all 317
all 318
all 319
all 320
= 1 17
imp 232 322
+ 67 5
= 324 103
imp 325 80
all 326
imp 327 80
imp 328 80
imp 201 329
imp 330 80
imp 231 331
imp 332 80
imp 323 333
imp 334 80
imp 335 80
all 336
imp 337 80
all 338
all 339
v n5
s 341
= 210 342
imp 343 80
all 344
imp 345 80
* 209 5
+ 347 103
= 348 341
* 209 1
+ 350 17
= 351 341
imp 352 186
imp 349 353
imp 346 354
all 355
all 356
all 357
all 358
all 359
all 360
= 251 341
imp 362 80
all 363
imp 364 80
* 118 103
+ 366 17
= 367 341
imp 368 80
imp 365 369
imp 370 80
= 7 341
imp 372 80
all 373
imp 374 80
* 118 5
+ 376 1
= 377 341
imp 378 80
imp 375 379
imp 380 80
= 103 5
= 17 1
imp 383 80
imp 382 384
imp 385 80
imp 381 386
imp 371 387
all 388
all 389
all 390
all 391
all 392
all 393
imp 297 232
= 7 118
imp 396 80
all 397
imp 398 80
* 103 17
+ 400 1
= 401 118
imp 402 80
imp 399 403
imp 404 80
imp 405 80
all 406
imp 407 80
imp 303 408
imp 409 80
imp 395 410
imp 411 80
imp 316 242
imp 412 413
imp 303 414
all 415
all 416
all 417
all 418
imp 316 239
imp 412 420
all 421
all 422
all 423
all 424
all 240
imp 426 80
imp 249 427
all 428
all 429
all 430
= 103 0
imp 432 80
+ 18 51
= 104 434
imp 435 80
all 436
imp 437 80
hyp
s 434
+ 440 1
= 441 103
imp 442 80
all 443
imp 444 80
imp 445 80
+ 103 17
+ 447 51
s 448
+ 449 1
= 450 5
imp 451 80
all 452
imp 453 80
imp 454 80
= 8 448
imp 456 80
all 457
imp 458 80
imp 455 459
+ 8 51
spec 207 461 439
spec 460 17 462
v n6
+ 464 341
s 465
+ 466 1
= 467 465
imp 468 80
all 469
imp 470 80
+ 341 118
spec 163 472 439
* 118 440
+ 474 1
= 475 465
imp 476 80
all 477
imp 478 80
= 467 474
imp 480 80
all 481
imp 482 80
v n7
+ 484 464
s 485
+ 486 1
* 341 449
= 487 488
imp 489 80
all 490
imp 491 80
+ 488 1
= 493 5
imp 494 80
all 495
imp 496 80
= 487 5
imp 498 80
all 499
imp 500 80
imp 497 501
imp 492 502
v n8
+ 504 484
s 505
+ 506 1
= 507 17
imp 508 80
all 509
imp 510 80
= 507 5
imp 512 80
all 513
imp 514 80
imp 99 515
imp 511 516
all 517
s 461
* 103 519
s 472
spec 116 521 439
spec 518 520 522
spec 503 472 523
* 103 6
* 103 175
+ 525 526
* 118 150
* 118 6
+ 528 529
= 530 1
* 1 103
* 5 103
+ 103 103
+ 533 534
+ 532 535
= 1 474
= 474 1
+ 51 13
+ 51 539
* 103 540
+ 5 17
+ 51 542
+ 51 543
* 118 544
= 545 1
+ 533 103
+ 532 547
+ 103 548
* 5 118
* 17 118
+ 551 118
+ 550 552
+ 118 553
= 554 1
+ 103 547
+ 532 556
+ 118 552
+ 550 558
+ 550 1
= 559 560
+ 551 1
+ 118 562
+ 551 119
= 563 564
+ 341 8
+ 341 1
+ 5 567
= 566 568
all 569
spec 34 103 439
spec 570 533 571
spec 565 103 572
refl 557
law 574
subst 561 556 535 573 575
+ 118 560
+ 550 119
= 577 578
spec 570 532 571
spec 579 547 580
subst 555 557 536 576 581
* 103 51
* 103 539
+ 583 584
* 118 51
* 118 543
+ 586 587
= 588 1
+ 103 584
+ 118 587
= 591 119
= 587 1
+ 532 533
+ 103 594
+ 550 551
+ 118 596
= 597 1
+ 103 533
+ 532 599
+ 118 551
+ 550 601
= 602 560
+ 1 118
= 119 604
spec 15 103 439
spec 605 533 606
refl 600
law 608
subst 603 599 547 607 609
spec 579 533 580
subst 598 600 548 610 611
* 103 13
+ 583 613
* 118 542
+ 586 615
= 616 1
+ 103 613
+ 118 615
= 619 119
= 615 1
+ 304 139
+ 376 137
= 623 1
+ 532 139
+ 550 137
= 626 560
* 118 1
* 1 118
= 628 629
spec 63 103 439
spec 630 5 631
refl 625
law 633
subst 627 139 533 632 634
+ 1 137
= 623 636
spec 630 1 631
refl 622
law 639
subst 637 304 532 638 640
subst 624 625 594 635 641
* 118 8
+ 376 628
= 643 644
* 341 8
* 341 5
* 341 1
+ 647 648
= 646 649
all 650
spec 71 103 439
spec 651 1 652
spec 645 5 653
subst 621 622 594 642 654
refl 618
law 656
subst 620 613 594 655 657
+ 1 615
= 616 659
spec 53 103 439
refl 614
law 662
subst 660 583 103 661 663
subst 617 618 595 658 664
* 118 227
+ 586 628
= 666 667
spec 651 51 652
spec 668 13 669
subst 593 614 595 665 670
subst 593 595 548 612 671
refl 590
law 673
subst 592 584 548 672 674
+ 1 587
= 588 676
refl 585
law 678
subst 677 583 103 661 679
subst 589 590 549 675 680
spec 668 539 669
subst 546 585 549 681 682
subst 546 549 536 582 683
= 474 628
= 440 1
+ 539 51
+ 543 51
= 688 1
+ 13 51
+ 51 690
+ 542 51
+ 51 692
= 693 227
= 692 1
+ 51 5
+ 1 696
+ 5 227
+ 51 8
= 698 699
spec 34 1 439
spec 33 51 701
spec 700 5 702
+ 5 51
+ 1 704
+ 17 51
+ 5 706
= 707 8
= 25 42
spec 15 5 439
spec 709 51 710
refl 705
law 712
subst 708 704 696 711 713
+ 542 1
= 715 31
spec 23 1 439
spec 22 5 717
spec 716 51 718
subst 695 705 697 714 719
subst 695 697 539 703 720
refl 691
law 722
subst 694 690 539 721 723
+ 543 1
+ 51 715
= 725 726
+ 696 1
= 728 699
all 729
spec 23 51 439
spec 730 13 731
spec 727 51 732
subst 689 691 540 724 733
s 539
= 1 688
+ 539 0
s 737
+ 543 0
s 739
= 740 175
add0 539
law 742
refl 738
law 744
subst 741 737 539 743 745
addS 539 0
law 747
subst 689 738 735 746 748
refl 687
law 750
subst 736 687 735 749 751
= 440 175
= 434 1
+ 1 51
= 434 755
spec 709 1 710
refl 461
law 758
subst 756 8 13 757 759
subst 754 690 539 721 760
refl 519
law 762
subst 753 461 539 761 763
subst 686 735 687 752 764
subst 686 687 540 734 765
refl 520
law 767
subst 685 519 540 766 768
subst 538 541 536 684 769
subst 537 520 536 770 768
+ 532 103
+ 547 772
+ 550 118
+ 552 774
= 775 1
+ 532 534
+ 533 777
+ 551 560
+ 550 562
= 779 780
* 103 341
+ 782 8
+ 782 1
+ 5 784
= 783 785
all 786
spec 34 533 439
spec 787 532 788
spec 781 534 789
+ 103 772
+ 533 791
+ 118 774
+ 551 793
= 794 562
spec 579 103 580
refl 792
law 797
subst 795 791 777 796 798
+ 552 1
= 800 564
+ 782 5
+ 802 1
= 803 783
all 804
spec 23 533 439
spec 805 103 806
spec 801 772 807
subst 776 792 778 799 808
subst 776 778 536 790 809
+ 547 526
+ 552 529
= 812 800
= 529 1
* 103 227
* 118 696
= 816 1
+ 103 532
spec 605 532 606
+ 583 304
+ 586 376
= 821 1
+ 103 304
+ 118 376
= 824 119
refl 823
law 826
subst 825 304 532 638 827
+ 1 376
= 821 829
refl 820
law 831
subst 830 583 103 661 832
subst 822 823 818 828 833
spec 668 1 669
subst 817 820 818 834 835
subst 817 818 772 819 836
= 529 628
= 6 1
spec 15 1 439
spec 14 51 840
= 1 704
= 704 1
+ 1 0
s 844
+ 5 0
s 846
= 847 175
add0 1
law 849
refl 845
law 851
subst 848 844 1 850 852
addS 1 0
law 854
subst 843 845 175 853 855
refl 755
law 857
subst 842 755 175 856 858
subst 839 755 227 841 859
refl 526
law 861
subst 838 175 227 860 862
subst 814 815 772 837 863
refl 811
law 865
subst 813 526 772 864 866
+ 1 529
= 530 868
= 528 1
* 103 696
+ 51 17
* 118 872
= 873 1
+ 583 139
+ 586 137
= 876 1
+ 103 139
+ 118 137
= 879 119
refl 878
law 881
subst 880 139 533 632 882
= 876 636
refl 875
law 885
subst 884 583 103 661 886
subst 877 878 599 883 887
spec 668 5 669
subst 874 875 599 888 889
subst 874 599 547 607 890
= 528 628
= 150 1
= 1 706
= 706 1
+ 17 0
s 896
= 897 175
add0 5
law 899
refl 847
law 901
subst 898 846 5 900 902
addS 5 0
law 904
subst 895 847 6 903 905
refl 704
law 907
subst 894 704 6 906 908
subst 893 704 696 711 909
refl 525
law 911
subst 892 6 696 910 912
subst 870 871 547 891 913
refl 527
law 915
subst 869 525 547 914 916
subst 531 811 773 867 917
subst 531 773 536 810 918
subst 531 536 520 771 919
= 567 529
imp 921 80
all 922
imp 923 80
s 464
+ 925 1
= 926 528
imp 927 80
all 928
imp 929 80
s 484
+ 931 1
* 341 250
= 932 933
imp 934 80
all 935
imp 936 80
+ 464 1
= 938 5
imp 939 80
all 940
imp 941 80
+ 933 5
= 487 943
imp 944 80
all 945
imp 946 80
imp 942 947
imp 937 948
s 504
+ 950 1
* 464 209
= 951 952
imp 953 80
all 954
imp 955 80
+ 504 17
s 957
+ 958 1
+ 952 5
= 959 960
imp 961 80
all 962
imp 963 80
imp 99 964
imp 956 965
all 966
v n9
s 968
+ 969 1
= 970 103
imp 971 80
all 972
imp 973 80
+ 968 17
s 975
+ 976 1
= 977 126
imp 978 80
all 979
imp 980 80
imp 99 981
imp 974 982
all 983
all 984
spec 225 341 439
spec 985 525 986
spec 967 118 987
spec 949 526 988
imp 432 232
= 227 118
imp 991 80
all 992
imp 993 80
= 138 464
imp 995 80
imp 375 996
imp 997 80
imp 998 80
all 999
imp 1000 80
imp 994 1001
imp 1002 80
imp 990 1003
imp 1004 80
= 227 341
imp 1006 80
all 1007
imp 1008 80
= 118 0
imp 1010 173
= 7 464
imp 1012 80
all 1013
imp 1014 80
+ 647 1
= 1016 484
imp 1017 80
imp 1015 1018
imp 1019 80
imp 1020 80
all 1021
imp 1022 80
imp 1009 1023
imp 1024 80
imp 1011 1025
imp 1026 80
* 341 6
= 932 1028
imp 1029 80
all 1030
imp 1031 80
imp 1027 1032
imp 1009 1033
= 238 504
imp 1035 80
imp 237 1036
imp 1037 80
imp 1038 80
all 1039
imp 1040 80
imp 231 1041
imp 1042 80
imp 233 1043
imp 1044 80
= 951 252
imp 1046 80
all 1047
imp 1048 80
imp 1045 1049
imp 231 1050
all 1051
spec 260 341 439
spec 1052 103 1053
spec 1034 5 1054
= 0 103
imp 1056 80
= 2 118
imp 1058 80
all 1059
imp 1060 80
= 0 1
imp 1062 80
imp 1063 265
imp 88 1064
spec 192 0 439
spec 1065 103 1066
spec 88 103 439
mp 1061 1067 1068
refl 0
law 1070
subst 173 0 103 439 1071
mp 432 439 1072
intro 1073
mp 1057 1069 1074
mp 994 1055 1075
mp 1005 1076 439
mp 930 989 1077
+ 342 1
= 1079 529
imp 1080 80
all 1081
imp 1082 80
= 567 342
imp 1084 80
all 1085
imp 1086 80
= 938 925
imp 1088 80
all 1089
imp 1090 80
= 926 5
imp 1092 80
all 1093
imp 1094 80
imp 1095 942
imp 1091 1096
+ 484 1
= 1098 17
imp 1099 80
all 1100
imp 1101 80
= 1098 5
imp 1103 80
all 1104
imp 1105 80
imp 99 1106
imp 1102 1107
all 1108
spec 116 118 439
spec 1109 209 1110
spec 1097 526 1111
spec 93 118 439
mp 1087 1112 1113
imp 432 173
imp 381 80
all 1116
imp 1117 80
imp 994 1118
imp 1119 80
imp 1115 1120
imp 1121 80
= 1016 464
imp 1123 80
imp 1015 1124
imp 1125 80
imp 1126 80
all 1127
imp 1128 80
imp 1009 1129
imp 1130 80
imp 1011 1131
imp 1132 80
= 926 1028
imp 1134 80
all 1135
imp 1136 80
imp 1133 1137
imp 1009 1138
= 238 484
imp 1140 80
imp 237 1141
imp 1142 80
imp 1143 80
all 1144
imp 1145 80
imp 231 1146
imp 1147 80
imp 233 1148
imp 1149 80
= 932 252
imp 1151 80
all 1152
imp 1153 80
imp 1150 1154
imp 231 1155
all 1156
spec 260 118 439
spec 1157 103 1158
spec 1139 1 1159
mp 994 1160 1075
mp 1122 1161 439
mp 1083 1114 1162
mp 924 1078 1163
subst 501 527 520 920 1164
mp 483 524 1165
+ 366 1
= 1167 465
imp 1168 80
all 1169
imp 1170 80
= 475 366
imp 1172 80
all 1173
imp 1174 80
* 341 118
= 493 1176
imp 1177 80
all 1178
imp 1179 80
+ 1176 1
= 1181 5
imp 1182 80
all 1183
imp 1184 80
imp 1185 497
imp 1180 1186
+ 118 103
+ 1188 51
s 1189
* 464 1190
+ 1191 1
= 1192 17
imp 1193 80
all 1194
imp 1195 80
= 1192 5
imp 1197 80
all 1198
imp 1199 80
imp 99 1200
imp 1196 1201
all 1202
spec 116 520 439
spec 1203 400 1204
spec 1187 472 1205
= 119 118
imp 1207 80
all 1208
imp 1209 80
= 567 341
imp 1211 80
all 1212
imp 1213 80
= 493 647
imp 1215 80
all 1216
imp 1217 80
imp 454 1218
imp 1214 1219
= 938 464
imp 1221 80
all 1222
imp 1223 80
* 464 17
+ 1225 1
* 464 5
= 1226 1227
imp 1228 80
all 1229
imp 1230 80
imp 99 1231
imp 1224 1232
all 1233
= 1098 103
imp 1235 80
all 1236
imp 1237 80
* 484 17
+ 1239 1
= 1240 139
imp 1241 80
all 1242
imp 1243 80
imp 99 1244
imp 1238 1245
all 1246
all 1247
spec 148 103 439
spec 1248 103 1249
spec 1234 519 1250
spec 1220 17 1251
spec 83 103 439
mp 1210 1252 1253
mp 445 1254 439
mp 1175 1206 1255
imp 432 297
imp 375 1169
imp 1258 80
imp 1259 80
all 1260
imp 1261 80
imp 994 1262
imp 1263 80
imp 1257 1264
imp 1265 80
= 1016 485
imp 1267 80
imp 1015 1268
imp 1269 80
imp 1270 80
all 1271
imp 1272 80
imp 1009 1273
imp 1274 80
imp 1011 1275
imp 1276 80
all 1268
imp 1278 80
imp 1277 1279
= 238 505
imp 1281 80
imp 237 1282
imp 1283 80
imp 1284 80
all 1285
imp 1286 80
imp 231 1287
imp 1288 80
imp 233 1289
imp 1290 80
all 1282
imp 1292 80
imp 1291 1293
all 1294
spec 430 472 439
spec 1295 103 1296
spec 1280 17 1297
mp 1266 1298 439
mp 1171 1256 1299
mp 479 1166 1300
mp 471 473 1301
intro 1302
mp 446 463 1303
mp 438 439 1304
intro 1305
= 706 461
spec 436 51 439
+ 103 51
= 1309 755
= 103 1
+ 0 0
= 1312 1
= 896 25
= 1 5
mp 1115 439 439
intro 1316
intro 1317
mp 1121 439 1318
intro 1319
dne 1320
mp 432 1321 439
refl 1
law 1323
subst 1315 1 0 1322 1324
refl 846
law 1326
subst 1314 0 1 1325 1327
= 1312 844
mp 990 439 439
intro 1330
intro 1331
mp 1004 439 1332
intro 1333
dne 1334
mp 432 1335 439
refl 5
law 1337
subst 322 5 0 1336 1338
refl 1312
law 1340
subst 1329 0 5 1339 1341
subst 1313 846 8 1328 1342
= 1 1312
add0 0
law 1345
subst 1344 1312 0 1346 1341
subst 1062 1312 8 1343 1347
mp 1257 439 439
intro 1349
intro 1350
mp 1265 439 1351
intro 1352
dne 1353
mp 432 1354 439
subst 1311 0 8 1348 1355
refl 706
law 1357
subst 1310 17 8 1356 1358
mp 1307 1308 1359
intro 1360
mp 438 439 1361
intro 1362
mp 433 1306 1363
intro 1364
dne 1365
intro 1366
intro 1367
intro 1368
gen 1369
gen 1370
gen 1371
gen 1372
gen 1373
gen 1374
intro 1375
imp 316 80
all 1377
= 1 118
imp 232 1379
= 324 341
imp 1381 80
all 1382
imp 1383 80
imp 1384 80
imp 201 1385
imp 1386 80
imp 231 1387
imp 1388 80
imp 1380 1389
imp 1390 80
imp 1391 80
all 1392
imp 1393 80
spec 339 17 439
spec 1394 5 1395
all 403
imp 1397 80
spec 403 1 439
= 1167 341
imp 1400 80
imp 375 1401
imp 1402 80
imp 1403 80
all 1404
imp 1405 80
imp 994 1406
imp 1407 80
imp 1257 1408
imp 1409 80
imp 432 1379
+ 628 5
= 1412 341
imp 1413 80
all 1414
imp 1415 80
imp 1416 80
imp 399 1417
imp 1418 80
imp 994 1419
imp 1420 80
imp 1411 1421
imp 1422 80
imp 1423 402
imp 1410 1424
imp 1010 232
* 341 17
+ 1427 1
= 1428 464
imp 1429 80
imp 1015 1430
imp 1431 80
imp 1432 80
all 1433
imp 1434 80
imp 1009 1435
imp 1436 80
imp 1426 1437
imp 1438 80
= 1 341
imp 1010 1440
+ 648 5
= 1442 464
imp 1443 80
all 1444
imp 1445 80
imp 1446 80
imp 375 1447
imp 1448 80
imp 1009 1449
imp 1450 80
imp 1441 1451
imp 1452 80
imp 1453 378
imp 1439 1454
all 1455
= 401 484
imp 1457 80
imp 399 1458
imp 1459 80
imp 1460 80
all 1461
imp 1462 80
imp 303 1463
imp 1464 80
imp 395 1465
imp 1466 80
= 1 464
imp 297 1468
= 305 484
imp 1470 80
all 1471
imp 1472 80
imp 1473 80
imp 237 1474
imp 1475 80
imp 303 1476
imp 1477 80
imp 1469 1478
imp 1479 80
= 238 464
imp 1480 1481
imp 1467 1482
all 1483
all 1484
spec 424 103 439
spec 1485 17 1486
spec 1456 5 1487
spec 1425 1 1488
mp 412 1489 439
mp 316 1490 439
mp 239 1399 1491
intro 1492
mp 1398 439 1493
intro 1494
gen 1495
mp 1378 1396 1496
intro 1497
dne 1498
intro 1499
gen 1500
gen 1501
gen 1502
mp 431 1376 1503
intro 1504
imp 297 80
imp 1423 405
imp 1410 1507
imp 994 1508
imp 1453 381
imp 1439 1510
imp 1009 1511
all 1512
imp 1481 80
imp 237 1514
imp 1515 80
imp 1480 1516
imp 1467 1517
imp 303 1518
all 1519
all 1520
spec 418 103 439
spec 1521 17 1522
spec 1513 5 1523
spec 1509 1 1524
= 0 17
imp 1526 80
= 2 103
imp 1528 80
all 1529
imp 1530 80
spec 1065 17 1066
spec 88 17 439
mp 1531 1532 1533
subst 173 0 17 439 1071
mp 297 439 1535
intro 1536
mp 1527 1534 1537
mp 303 1525 1538
mp 412 1539 439
mp 316 1540 439
mp 239 439 439
intro 1542
intro 1543
mp 241 1541 1544
intro 1545
dne 1546
mp 239 439 1547
intro 1548
+ 400 5
= 1550 1
mp 299 439 439
intro 1552
intro 1553
mp 315 439 1554
intro 1555
dne 1556
mp 297 1557 439
spec 3 1 439
= 1550 13
= 400 1
* 0 5
spec 49 5 439
* 1 17
= 400 1564
refl 66
law 1566
subst 1565 17 0 439 1567
subst 1561 1562 0 1563 1568
refl 238
law 1570
subst 1560 66 0 1569 1571
subst 1551 2 1 1559 1572
subst 1551 1 103 1558 1573
mp 239 439 1574
intro 1575
mp 1506 1549 1576
intro 1577
dne 1578
intro 1579
intro 1580
gen 1581
gen 1582
gen 1583
gen 1584
mp 425 1505 1585
intro 1586
mp 409 439 439
intro 1588
intro 1589
mp 411 439 1590
intro 1591
dne 1592
mp 303 1593 439
= 151 118
imp 1595 80
all 1596
imp 1597 80
= 1550 118
imp 1599 80
imp 1598 1600
imp 1601 80
+ 628 17
= 1603 341
imp 1604 80
all 1605
imp 1606 80
imp 1607 80
imp 1598 1608
imp 1609 80
imp 365 1605
imp 1611 80
= 1181 464
imp 1613 80
imp 1015 1614
imp 1615 80
= 5 17
imp 1617 80
imp 1311 1618
= 151 341
imp 1620 80
all 1621
imp 1622 80
+ 366 5
= 1624 341
imp 1625 80
imp 1623 1626
imp 1627 80
= 251 464
imp 1629 80
all 1630
imp 1631 80
+ 1176 17
= 1633 464
imp 1634 80
imp 1632 1635
imp 1636 80
= 118 5
imp 1638 384
imp 1639 80
imp 1126 1640
imp 1637 1641
= 210 484
imp 1643 80
all 1644
imp 1645 80
* 464 341
+ 1647 103
= 1648 484
imp 1649 80
imp 1646 1650
imp 1651 80
= 7 484
imp 1653 80
all 1654
imp 1655 80
+ 1227 1
= 1657 484
imp 1658 80
imp 1656 1659
imp 1660 80
= 341 5
imp 1311 80
imp 1662 1663
imp 1664 80
imp 1661 1665
imp 1652 1666
all 1667
= 251 504
imp 1669 80
all 1670
imp 1671 80
* 484 464
+ 1673 17
= 1674 504
imp 1675 80
imp 1672 1676
imp 1677 80
= 7 504
imp 1679 80
all 1680
imp 1681 80
* 484 5
+ 1683 1
= 1684 504
imp 1685 80
imp 1682 1686
imp 1687 80
= 464 5
imp 1689 384
imp 1690 80
imp 1688 1691
imp 1678 1692
all 1693
all 1694
= 251 968
imp 1696 80
all 1697
imp 1698 80
* 504 103
+ 1700 17
= 1701 968
imp 1702 80
imp 1699 1703
imp 1704 80
= 7 968
imp 1706 80
all 1707
imp 1708 80
* 504 5
+ 1710 1
= 1711 968
imp 1712 80
imp 1709 1713
imp 1714 80
imp 1715 386
imp 1705 1716
all 1717
all 1718
all 1719
v n10
= 367 1721
imp 1722 80
imp 365 1723
imp 1724 80
= 377 1721
imp 1726 80
imp 375 1727
imp 1728 80
imp 1729 386
imp 1725 1730
all 1731
all 1732
all 1733
all 1734
spec 393 341 439
spec 1735 118 1736
spec 1720 103 1737
spec 1695 5 1738
spec 1668 1 1739
spec 1642 17 1740
mp 1628 1741 439
mp 1612 1742 439
mp 1617 439 439
intro 1744
intro 1745
mp 1619 1743 1746
intro 1747
dne 1748
subst 1616 5 17 1749 439
intro 1750
mp 365 439 439
mp 1604 1752 439
intro 1753
mp 1612 1751 1754
mp 371 439 1755
intro 1756
gen 1757
mp 1606 439 1758
intro 1759
dne 1760
intro 1761
mp 1607 439 439
intro 1763
intro 1764
mp 1609 439 1765
intro 1766
dne 1767
mp 1607 1762 1768
intro 1769
mp 1598 439 439
intro 1771
intro 1772
mp 1609 439 1773
intro 1774
dne 1775
mp 1598 1770 1776
intro 1777
= 5 118
imp 432 1779
imp 994 1610
imp 1781 80
imp 1780 1782
mp 1781 439 439
intro 1784
intro 1785
mp 1783 439 1786
intro 1787
dne 1788
mp 994 1789 439
mp 1610 1778 1790
intro 1791
mp 402 439 439
intro 1793
intro 1794
mp 404 439 1795
intro 1796
dne 1797
mp 402 1792 1798
intro 1799
mp 399 439 439
intro 1801
intro 1802
mp 404 439 1803
intro 1804
dne 1805
mp 399 1800 1806
intro 1807
mp 405 1808 439
mp 1602 439 1809
intro 1810
gen 1811
mp 407 1594 1812
intro 1813
dne 1814
intro 1815
intro 1816
intro 1817
gen 1818
gen 1819
gen 1820
gen 1821
mp 419 1587 1822
intro 1823
= 341 175
imp 1825 80
all 1826
spec 266 118 439
= 227 250
imp 1829 80
all 1830
imp 1831 80
= 227 209
imp 1833 80
all 1834
imp 1835 80
= 210 5
imp 1837 80
all 1838
imp 1839 80
imp 1840 265
imp 1836 1841
imp 99 265
imp 231 1843
all 1844
spec 116 51 439
spec 1845 150 1846
spec 1842 118 1847
imp 88 271
spec 157 0 439
spec 1849 17 1850
mp 1531 1851 1533
mp 1832 1848 1852
intro 1752
intro 1854
mp 370 439 1855
intro 1856
dne 1857
mp 365 1853 1858
mp 1009 1828 1859
= 118 17
imp 382 80
imp 1861 1862
imp 1863 80
= 210 6
imp 1865 80
all 1866
imp 1867 80
* 175 118
+ 1869 103
= 1870 464
imp 1871 80
imp 1868 1872
imp 1873 80
* 175 17
+ 1875 5
= 1876 464
imp 1877 80
imp 155 1878
imp 1879 80
= 104 341
imp 1881 80
all 1882
imp 1883 80
= 567 103
imp 1885 80
all 1886
imp 1887 80
= 8 464
imp 1889 80
all 1890
imp 1891 80
= 341 1
imp 1892 1893
imp 942 1894
spec 196 118 439
spec 1895 17 1896
= 251 150
imp 1898 80
all 1899
imp 1900 80
* 6 103
+ 1902 17
= 1903 484
+ 55 118
= 1905 484
= 8 118
imp 1907 80
all 1908
imp 1909 80
imp 1906 1910
imp 1904 1911
imp 1901 1912
= 210 250
imp 1914 80
all 1915
imp 1916 80
* 150 5
+ 1918 103
= 1919 504
* 150 1
+ 1921 341
= 1922 504
imp 1923 186
imp 1920 1924
imp 1917 1925
all 1926
= 1079 209
imp 1928 80
all 1929
imp 1930 80
* 250 5
+ 1932 118
= 1933 968
+ 277 17
= 1935 968
imp 1936 186
imp 1934 1937
imp 1931 1938
all 1939
all 1940
= 348 1721
= 351 1721
imp 1943 186
imp 1942 1944
imp 346 1945
all 1946
all 1947
all 1948
v n11
= 348 1950
= 351 1950
imp 1952 186
imp 1951 1953
imp 346 1954
all 1955
all 1956
all 1957
all 1958
spec 360 464 439
spec 1959 1 1960
spec 1949 5 1961
spec 1941 103 1962
spec 1927 17 1963
spec 1913 118 1964
mp 155 1965 439
mp 1877 1966 439
mp 1871 1967 439
mp 1888 1897 1968
= 1079 150
imp 1970 80
all 1971
imp 1972 80
* 6 341
+ 1974 118
= 1975 484
+ 55 17
= 1977 484
imp 1978 1892
imp 1976 1979
imp 1973 1980
= 926 250
imp 1982 80
all 1983
imp 1984 80
+ 1918 341
= 1986 504
+ 1921 103
= 1988 504
imp 1989 186
imp 1987 1990
imp 1985 1991
all 1992
= 932 209
imp 1994 80
all 1995
imp 1996 80
+ 1932 464
= 1998 968
imp 1999 1937
imp 1997 2000
all 2001
all 2002
spec 1949 103 1961
spec 2003 5 2004
spec 1993 118 2005
spec 1981 17 2006
mp 1868 2007 439
mp 1871 2008 439
mp 1877 2009 439
mp 1884 1969 2010
mp 1861 439 2011
+ 1869 5
= 1870 2013
= 604 42
imp 2015 1861
+ 1 341
= 2017 13
imp 2018 1662
all 2019
spec 46 103 439
spec 2020 5 2021
spec 2016 1869 2022
= 1975 1
= 484 1
= 1903 1977
refl 118
law 2027
subst 1440 118 17 2011 2028
refl 1876
law 2030
subst 2026 17 118 2029 2031
= 1 1903
subst 2033 1876 464 439 2031
subst 2025 1876 2013 2032 2034
subst 2024 464 2013 2035 439
mp 2014 2023 2036
mp 382 2012 2037
intro 2038
intro 2039
mp 1877 439 439
intro 2041
intro 2042
mp 1879 439 2043
intro 2044
dne 2045
mp 1877 2040 2046
intro 2047
mp 155 439 439
intro 2049
intro 2050
mp 1879 439 2051
intro 2052
dne 2053
mp 155 2048 2054
intro 2055
= 251 5
imp 2057 80
all 2058
imp 2059 80
+ 532 17
= 2061 484
imp 2062 80
imp 2060 2063
imp 2064 80
subst 2065 341 175 439 439
mp 1880 2056 2066
intro 2067
mp 1871 439 439
intro 2069
intro 2070
mp 1873 439 2071
intro 2072
dne 2073
mp 1871 2068 2074
intro 2075
mp 1868 439 439
intro 2077
intro 2078
mp 1873 439 2079
intro 2080
dne 2081
mp 1868 2076 2082
intro 2083
= 1079 5
imp 2085 80
all 2086
imp 2087 80
* 1 341
+ 2089 118
= 2090 484
imp 2091 80
imp 2088 2092
imp 2093 80
subst 2094 341 175 439 439
mp 1874 2084 2095
mp 1864 439 2096
intro 2097
gen 2098
mp 1827 1860 2099
intro 2100
dne 2101
intro 2102
intro 2103
gen 2104
gen 2105
gen 2106
gen 2107
gen 2108
gen 2109
mp 394 1824 2110
intro 2111
* 342 17
+ 2113 118
s 2114
+ 2115 1
= 2116 2114
imp 2117 80
all 2118
imp 2119 80
spec 163 348 439
* 342 5
+ 2122 103
+ 2123 1
= 2124 2114
imp 2125 80
all 2126
imp 2127 80
= 2116 2123
imp 2129 80
all 2130
imp 2131 80
* 925 103
+ 2133 341
s 2134
+ 2135 1
* 925 17
+ 2137 118
= 2136 2138
imp 2139 80
all 2140
imp 2141 80
+ 2138 1
= 2143 5
imp 2144 80
all 2145
imp 2146 80
= 2136 5
imp 2148 80
all 2149
imp 2150 80
imp 2147 2151
imp 2142 2152
* 931 118
+ 2154 464
s 2155
+ 2156 1
= 2157 17
imp 2158 80
all 2159
imp 2160 80
= 2157 5
imp 2162 80
all 2163
imp 2164 80
imp 99 2165
imp 2161 2166
all 2167
s 348
spec 116 2169 439
spec 2168 351 2170
spec 2153 348 2171
+ 2113 342
+ 2173 1
= 2174 2123
imp 2175 80
all 2176
imp 2177 80
= 2116 2173
imp 2179 80
all 2180
imp 2181 80
+ 2133 925
= 2136 2183
imp 2184 80
all 2185
imp 2186 80
+ 2183 1
= 2188 5
imp 2189 80
all 2190
imp 2191 80
imp 2192 2151
imp 2187 2193
+ 347 209
spec 2168 2195 2170
spec 2194 351 2196
+ 2113 209
+ 2198 1
= 2199 2173
imp 2200 80
all 2201
imp 2202 80
= 2116 2198
imp 2204 80
all 2205
imp 2206 80
+ 2133 342
= 2136 2208
imp 2209 80
all 2210
imp 2211 80
+ 2208 1
= 2213 5
imp 2214 80
all 2215
imp 2216 80
imp 2217 2151
imp 2212 2218
+ 347 250
spec 2168 2220 2170
spec 2219 2195 2221
= 2169 2220
= 2115 1
imp 2224 2151
spec 101 2169 439
spec 2225 2220 2226
= 1 2198
addS 347 103
law 2229
refl 2220
law 2231
subst 2228 2220 2169 2230 2232
mp 2223 2227 2233
mp 2207 2222 2234
+ 2113 1
= 2236 2113
imp 2237 80
all 2238
imp 2239 80
+ 2133 1
= 2241 2133
imp 2242 80
all 2243
imp 2244 80
+ 2133 5
= 2213 2246
imp 2247 80
all 2248
imp 2249 80
imp 2088 2250
imp 2245 2251
+ 2154 1
= 2253 2154
imp 2254 80
all 2255
imp 2256 80
+ 2154 17
+ 2258 1
+ 2154 5
= 2259 2260
imp 2261 80
all 2262
imp 2263 80
imp 99 2264
imp 2257 2265
all 2266
* 950 341
+ 2268 1
= 2269 103
imp 2270 80
all 2271
imp 2272 80
+ 2268 17
+ 2274 1
= 2275 126
imp 2276 80
all 2277
imp 2278 80
imp 99 2279
imp 2273 2280
all 2281
all 2282
spec 135 347 439
spec 2283 347 2284
spec 2267 250 2285
spec 2252 209 2286
spec 83 347 439
mp 2240 2287 2288
mp 346 2289 439
mp 2203 2235 2290
mp 2182 2197 2291
+ 2122 1
= 2293 2123
imp 2294 80
all 2295
imp 2296 80
= 2174 2122
imp 2298 80
all 2299
imp 2300 80
= 2188 2137
imp 2302 80
all 2303
imp 2304 80
+ 2137 1
= 2306 5
imp 2307 80
all 2308
imp 2309 80
imp 2310 2192
imp 2305 2311
+ 2154 931
+ 2313 1
= 2314 17
imp 2315 80
all 2316
imp 2317 80
= 2314 5
imp 2319 80
all 2320
imp 2321 80
imp 99 2322
imp 2318 2323
all 2324
spec 116 2195 439
spec 2325 350 2326
spec 2312 351 2327
* 342 150
+ 2329 1
= 2330 2122
imp 2331 80
all 2332
imp 2333 80
= 2174 2329
imp 2335 80
all 2336
imp 2337 80
* 925 250
= 2188 2339
imp 2340 80
all 2341
imp 2342 80
+ 2339 1
= 2344 5
imp 2345 80
all 2346
imp 2347 80
imp 2348 2192
imp 2343 2349
* 209 6
spec 2325 2351 2326
spec 2350 350 2352
= 2195 2351
= 2173 1
imp 2355 2192
spec 101 2195 439
spec 2356 2351 2357
= 1 2329
mulS 209 5
law 2360
refl 2351
law 2362
subst 2359 2351 2195 2361 2363
mp 2354 2358 2364
mp 2338 2353 2365
= 1079 342
imp 2367 80
all 2368
imp 2369 80
= 926 925
imp 2371 80
all 2372
imp 2373 80
* 925 5
= 2344 2375
imp 2376 80
all 2377
imp 2378 80
imp 2060 2379
imp 2374 2380
= 932 931
imp 2382 80
all 2383
imp 2384 80
* 931 17
+ 2386 1
* 931 5
= 2387 2388
imp 2389 80
all 2390
imp 2391 80
imp 99 2392
imp 2385 2393
all 2394
= 951 103
imp 2396 80
all 2397
imp 2398 80
* 950 17
+ 2400 1
= 2401 139
imp 2402 80
all 2403
imp 2404 80
imp 99 2405
imp 2399 2406
all 2407
all 2408
spec 148 209 439
spec 2409 209 2410
spec 2395 6 2411
spec 2381 1 2412
spec 83 209 439
mp 2370 2413 2414
mp 168 2415 439
mp 2334 2366 2416
mp 2301 2328 2417
= 351 351
spec 2295 17 439
refl 351
law 2421
mp 2419 2420 2422
intro 2423
mp 2297 2418 2424
mp 2178 2292 2425
mp 2132 2172 2426
= 351 348
= 2123 1
imp 2429 2147
spec 101 351 439
spec 2430 348 2431
= 1 2114
refl 348
law 2434
subst 2433 348 341 439 2435
subst 2429 341 348 2436 439
mp 2428 2432 2437
mp 2128 2427 2438
mp 2120 2121 2439
intro 2440
imp 186 80
spec 203 1 439
spec 202 5 2443
mp 2442 2444 439
mp 168 2441 2445
intro 2446
dne 2447
intro 2448
intro 2449
intro 2450
gen 2451
gen 2452
gen 2453
gen 2454
gen 2455
gen 2456
mp 361 2112 2457
intro 2458
= 238 118
imp 2460 80
imp 237 2461
imp 2462 80
imp 2463 80
all 2464
imp 2465 80
imp 2466 80
all 2467
imp 2468 80
imp 265 2469
spec 295 5 439
spec 2470 1 2471
spec 1065 1 1066
spec 88 1 439
mp 88 2473 2474
subst 173 0 1 439 1071
mp 173 439 2476
intro 2477
mp 1063 2475 2478
mp 265 2472 2479
imp 1378 80
imp 1423 80
all 2482
imp 2483 80
spec 2482 1 439
imp 405 1423
imp 381 1453
all 2487
imp 1516 1480
all 2489
all 2490
spec 320 103 439
spec 2491 17 2492
spec 2488 5 2493
spec 2486 1 2494
mp 242 2495 439
mp 316 2485 2496
intro 2497
mp 2484 439 2498
intro 2499
gen 2500
mp 244 439 2501
intro 2502
dne 2503
mp 2481 439 2504
intro 2505
gen 2506
mp 292 2480 2507
intro 2508
dne 2509
mp 338 439 2510
intro 2511
= 5 5
imp 173 2513
+ 56 17
= 2515 17
imp 2516 80
all 2517
imp 2518 80
imp 2519 80
imp 168 2520
imp 2521 80
imp 265 2522
imp 2523 80
imp 2514 2524
imp 2525 80
spec 336 5 439
intro 1338
mp 2514 439 2528
imp 265 1063
spec 171 0 439
spec 2530 1 2531
mp 265 2532 439
subst 1315 1 0 439 1324
mp 1062 2533 2534
intro 2535
dne 2536
intro 2537
mp 2523 2529 2538
intro 2539
mp 2526 2527 2540
intro 2541
mp 338 439 2542
intro 2543
mp 174 2512 2544
intro 2545
dne 2546
gen 2547
gen 2548
mp 340 2459 2549
intro 2550
spec 2530 17 2531
= 227 150
imp 2553 80
all 2554
imp 2555 80
imp 168 265
imp 2556 2557
spec 1845 175 1846
spec 2558 17 2559
spec 1849 1 1850
mp 88 2561 2474
mp 271 2560 2562
mp 237 439 439
intro 2564
intro 2565
mp 241 439 2566
intro 2567
dne 2568
mp 237 2563 2569
mp 303 2552 2570
refl 17
law 2572
subst 298 17 0 439 2573
mp 1526 2571 2574
intro 2575
dne 2576
intro 2577
mp 299 439 2578
mp 237 439 2569
spec 307 5 439
mp 241 439 1544
intro 2582
dne 2583
mp 239 2581 2584
intro 2585
mp 309 2580 2586
intro 2587
intro 2588
mp 313 2579 2589
intro 2590
intro 2591
gen 2592
gen 2593
gen 2594
gen 2595
mp 321 2551 2596
intro 2597
spec 266 1 439
mp 265 2599 439
+ 139 1
= 2601 118
imp 2602 80
imp 399 2603
imp 2604 80
imp 2605 80
all 2606
imp 2607 80
imp 2608 80
all 2609
imp 2610 80
= 238 341
imp 2612 80
imp 237 2613
imp 2614 80
imp 2615 80
all 2616
imp 2617 80
imp 2618 80
all 2619
imp 2620 80
subst 322 5 175 439 1338
= 7 150
imp 2623 80
all 2624
imp 2625 80
+ 1921 5
= 2627 118
imp 2628 80
all 2629
imp 2630 80
imp 2631 80
imp 2626 2632
imp 2633 80
imp 2634 80
all 2635
spec 289 1 439
spec 288 17 2637
= 7 209
imp 2639 80
all 2640
imp 2641 80
+ 1932 1
= 2643 341
imp 2644 80
imp 2642 2645
imp 2646 80
imp 2647 80
all 2648
imp 2649 80
imp 2650 80
all 2651
imp 2652 80
= 7 342
imp 2654 80
all 2655
imp 2656 80
+ 347 1
= 2658 464
imp 2659 80
imp 2657 2660
imp 2661 80
imp 2662 80
all 2663
imp 2664 80
imp 2665 80
all 2666
imp 2667 80
spec 2666 1 439
= 151 250
imp 2670 80
all 2671
imp 2672 80
imp 2673 2629
imp 2674 80
spec 2648 5 439
mp 2673 439 439
mp 2628 2677 439
intro 2678
mp 2675 2676 2679
intro 2680
mp 2650 2669 2681
intro 2682
mp 2668 439 2683
intro 2684
gen 2685
mp 2630 439 2686
intro 2687
dne 2688
intro 2689
mp 2631 439 439
intro 2691
intro 2692
mp 2633 439 2693
intro 2694
dne 2695
mp 2631 2690 2696
intro 2697
mp 2626 439 439
intro 2699
intro 2700
mp 2633 439 2701
intro 2702
dne 2703
mp 2626 2698 2704
intro 2705
mp 2634 2706 439
mp 2653 439 2707
intro 2708
gen 2709
mp 2636 2638 2710
intro 2711
dne 2712
subst 2621 175 5 2622 2713
mp 2611 439 2714
intro 2715
gen 2716
mp 178 2600 2717
intro 2718
dne 2719
intro 2720
gen 2721
gen 2722
mp 296 2598 2723
intro 2724
= 278 150
imp 2726 80
all 2727
imp 2728 80
imp 2729 80
imp 276 2730
imp 2731 80
imp 2732 80
all 2733
imp 2734 80
imp 288 2735
all 2736
= 2627 0
imp 2738 80
all 2739
imp 2740 80
imp 2741 80
imp 2626 2742
imp 2743 80
imp 2744 80
all 2745
imp 2746 80
ind 288
+ 55 0
= 2749 0
imp 2750 80
all 2751
imp 2752 80
imp 2753 80
imp 271 2754
imp 2755 80
spec 2745 0 439
spec 271 1 439
mp 271 439 2758
* 175 0
+ 2760 0
= 2761 0
spec 2751 0 439
* 6 0
+ 2764 0
= 2765 1
mul0 175
law 2767
add0 2760
law 2769
subst 2766 2760 0 2768 2770
mp 2762 2763 2771
intro 2772
mp 2753 2759 2773
intro 2774
mp 2756 2757 2775
intro 2776
mp 2747 2748 2777
+ 350 5
= 2779 250
imp 2780 80
all 2781
imp 2782 80
imp 2783 80
imp 2642 2784
imp 2785 80
imp 2786 80
all 2787
imp 2788 80
mp 282 439 439
intro 2790
intro 2791
mp 284 439 2792
intro 2793
dne 2794
* 342 1
+ 2796 5
= 2797 209
imp 2798 80
all 2799
imp 2800 80
imp 2801 80
imp 2657 2802
imp 2803 80
imp 2804 80
all 2805
imp 2806 80
= 6 250
imp 2808 80
s 150
+ 2810 1
= 2811 209
imp 2812 80
all 2813
imp 2814 80
+ 350 150
= 2816 250
imp 2817 80
all 2818
imp 2819 80
imp 2820 80
imp 2815 2821
imp 2822 80
spec 2805 6 439
= 151 209
imp 2825 80
all 2826
imp 2827 80
imp 893 80
s 250
+ 2830 1
= 2831 5
imp 2832 80
all 2833
imp 2834 80
imp 2829 2835
imp 2060 2836
spec 192 6 439
spec 2837 250 2838
mp 2828 2839 439
mp 2809 2840 439
mp 2815 439 2841
+ 277 6
= 2843 150
spec 2818 1 439
+ 347 150
= 2846 1
s 278
+ 347 17
s 2849
= 2850 175
refl 2848
law 2852
subst 2851 278 17 439 2853
addS 277 5
law 2855
subst 2847 2848 150 2854 2856
mp 2844 2845 2857
intro 2858
mp 2820 2842 2859
intro 2860
mp 2823 2824 2861
intro 2862
mp 2807 439 2863
intro 2864
+ 350 0
= 2866 250
imp 2867 80
all 2868
imp 2869 80
imp 2870 80
imp 1836 2871
imp 2872 80
spec 2805 0 439
spec 271 103 439
mp 1836 439 2875
* 250 175
+ 2877 0
= 2878 150
spec 2868 175 439
+ 2351 0
= 2881 1
+ 277 250
= 2195 1
+ 61 1
+ 61 150
= 2885 2886
= 1 209
= 1 150
refl 6
law 2890
subst 2889 6 250 439 2891
refl 250
law 2893
subst 2888 250 6 2892 2894
+ 55 6
refl 2896
law 2897
subst 2887 6 250 2895 2898
subst 2884 2843 150 2857 2899
mulS 250 1
law 2901
add0 2877
law 2903
subst 2882 2877 2883 2902 2904
subst 2882 2883 150 2900 2905
mp 2879 2880 2906
intro 2907
mp 2870 2876 2908
intro 2909
mp 2873 2874 2910
intro 2911
mp 2807 439 2912
intro 2913
mp 2809 2865 2914
intro 2915
dne 2916
mp 2807 439 2917
intro 2918
gen 2919
mp 281 2795 2920
intro 2921
dne 2922
intro 2923
mp 276 439 439
intro 2925
intro 2926
mp 284 439 2927
intro 2928
dne 2929
mp 276 2924 2930
mp 2789 439 2931
intro 2932
gen 2933
mp 287 439 2934
intro 2935
dne 2936
intro 2937
gen 2938
mp 2737 2778 2939
gen 2940
mp 290 2725 2941
intro 2942
gen 2562
mp 272 2943 2944
intro 2945
spec 180 1 439
mp 174 2947 2536
intro 2948
gen 2949
mp 267 2946 2950
intro 2951
mp 246 439 439
intro 2953
intro 2954
mp 248 439 2955
intro 2956
dne 2957
mp 231 2958 439
* 103 150
= 210 2960
imp 2961 80
all 2962
imp 2963 80
+ 5 400
s 2965
+ 2966 1
= 2967 2960
imp 2968 80
all 2969
imp 2970 80
= 210 2966
imp 2972 80
all 2973
imp 2974 80
+ 17 366
s 2976
= 1079 2977
imp 2978 80
all 2979
imp 2980 80
+ 2977 1
= 2982 5
imp 2983 80
all 2984
imp 2985 80
imp 2986 2088
imp 2981 2987
= 926 17
imp 2989 80
all 2990
imp 2991 80
imp 99 1095
imp 2992 2993
all 2994
+ 1 66
s 2996
spec 116 250 439
spec 2995 2997 2998
spec 2988 252 2999
= 250 2997
= 209 1
imp 3002 2088
spec 101 250 439
spec 3003 2997 3004
= 209 175
= 118 1
* 5 17
+ 1 3008
= 1 2965
= 2965 8
= 304 532
spec 63 17 439
spec 3012 5 3013
refl 2996
law 3015
subst 3011 66 3008 3014 3016
subst 3010 2996 3009 3017 3016
+ 3008 1
* 17 103
+ 3020 1
+ 1 3020
= 3021 3022
spec 15 3008 439
spec 3023 1 3024
subst 1560 66 3008 3014 1571
subst 1551 3019 3009 3025 3026
subst 1551 3009 2996 3018 3027
= 1 1550
subst 3029 238 103 439 1571
subst 3007 238 2996 3028 3030
subst 3006 103 2996 3031 2894
mp 3001 3005 3032
mp 2975 3000 3033
+ 103 400
+ 3035 1
= 3036 2960
imp 3037 80
all 3038
imp 3039 80
= 2967 3035
imp 3041 80
all 3042
imp 3043 80
+ 118 366
= 2982 3045
imp 3046 80
all 3047
imp 3048 80
+ 3045 1
= 3050 5
imp 3051 80
all 3052
imp 3053 80
imp 3054 2986
imp 3049 3055
+ 103 1176
s 3057
+ 3058 1
= 3059 17
imp 3060 80
all 3061
imp 3062 80
= 3059 5
imp 3064 80
all 3065
imp 3066 80
imp 99 3067
imp 3063 3068
all 3069
+ 17 66
spec 116 2997 439
spec 3070 3071 3072
spec 3056 252 3073
= 401 400
imp 3075 80
all 3076
imp 3077 80
= 1167 5
imp 3079 80
all 3080
imp 3081 80
+ 118 5
= 2982 3083
imp 3084 80
all 3085
imp 3086 80
imp 3082 3087
imp 1598 3088
s 447
+ 3090 1
+ 341 5
= 3091 3092
imp 3093 80
all 3094
imp 3095 80
imp 99 3096
imp 365 3097
all 3098
spec 225 1 439
spec 224 17 3100
spec 3099 66 3101
spec 3089 66 3102
mp 237 3103 439
spec 83 66 439
mp 3078 3104 3105
mp 3044 3074 3106
= 3071 252
= 3035 1
imp 3109 3054
spec 101 3071 439
spec 3110 252 3111
+ 3008 17
= 1 2960
= 2960 1
* 17 696
* 103 872
= 3117 1
+ 17 3008
+ 1 103
= 104 3120
spec 15 17 439
spec 3121 3008 3122
* 17 51
+ 3124 66
+ 583 400
= 3126 1
= 3035 104
refl 3071
law 3129
subst 3128 66 3008 3014 3130
+ 1 400
= 3126 3132
spec 53 17 439
refl 3125
law 3135
subst 3133 3124 17 3134 3136
subst 3127 3071 3119 3131 3137
= 815 820
all 645
spec 71 17 439
spec 3140 51 3141
spec 3139 5 3142
subst 3118 3125 3119 3138 3143
subst 3118 3119 3113 3123 3144
= 2960 304
refl 252
law 3147
subst 3146 6 696 910 3148
subst 3115 3116 3113 3145 3149
subst 3114 252 3113 3150 3148
subst 3109 3119 3113 3123 3131
subst 3109 3113 252 3151 3152
mp 3108 3112 3153
mp 3040 3107 3154
mp 2971 3034 3155
intro 3156
mp 239 3157 2584
intro 3158
mp 237 3159 2569
intro 3160
mp 242 3161 439
mp 2964 439 3162
intro 3163
gen 3164
mp 244 2959 3165
intro 3166
dne 3167
intro 3168
intro 3169
gen 3170
gen 3171
gen 3172
mp 261 2952 3173
intro 3174
+ 209 17
+ 3176 1
= 3177 126
imp 3178 80
all 3179
imp 3180 80
= 216 3176
imp 3182 80
all 3183
imp 3184 80
+ 341 103
s 3186
+ 3187 1
+ 342 103
= 3188 3189
imp 3190 80
all 3191
imp 3192 80
+ 3189 1
= 3194 5
imp 3195 80
all 3196
imp 3197 80
= 3188 5
imp 3199 80
all 3200
imp 3201 80
imp 3198 3202
imp 3193 3203
+ 464 118
s 3205
+ 3206 1
= 3207 17
imp 3208 80
all 3209
imp 3210 80
= 3207 5
imp 3212 80
all 3213
imp 3214 80
imp 99 3215
imp 3211 3216
all 3217
+ 250 5
s 126
spec 116 3220 439
spec 3218 3219 3221
spec 3204 25 3222
= 3220 3219
= 215 1
imp 3225 3202
spec 101 3220 439
spec 3226 3219 3227
= 1 3176
s 119
= 210 3230
spec 11 103 439
spec 3231 5 3232
refl 3219
law 3234
subst 3229 3219 3220 3233 3235
mp 3224 3228 3236
mp 3185 3223 3237
= 1079 118
imp 3239 80
all 3240
imp 3241 80
= 3194 3083
imp 3243 80
all 3244
imp 3245 80
imp 112 3246
imp 3242 3247
= 926 341
imp 3249 80
all 3250
imp 3251 80
+ 925 17
+ 3253 1
= 3254 3092
imp 3255 80
all 3256
imp 3257 80
imp 99 3258
imp 3252 3259
all 3260
= 932 103
imp 3262 80
all 3263
imp 3264 80
+ 931 17
+ 3266 1
= 3267 126
imp 3268 80
all 3269
imp 3270 80
imp 99 3271
imp 3265 3272
all 3273
all 3274
spec 135 250 439
spec 3275 17 3276
spec 3261 5 3277
spec 3248 1 3278
mp 214 3279 439
mp 99 3280 439
mp 3181 3238 3281
intro 3282
intro 3283
gen 3284
gen 3285
gen 3286
gen 3287
mp 226 3175 3288
intro 3289
mp 168 439 2445
intro 3291
dne 3292
intro 3293
gen 3294
gen 3295
mp 208 3290 3296
intro 3297
imp 1315 80
spec 192 1 439
spec 191 5 3300
imp 112 80
= 8 103
imp 3303 80
all 3304
imp 3305 80
imp 3302 3306
spec 188 5 439
spec 3307 1 3308
mp 182 3309 439
mp 186 3301 3310
imp 383 112
spec 101 5 439
spec 3312 1 3313
subst 1315 1 5 439 1324
mp 95 3314 3315
mp 99 439 3316
intro 3317
mp 3299 3311 3318
intro 3319
gen 3320
gen 3321
mp 204 3298 3322
intro 3323
= 151 17
imp 3325 80
all 3326
imp 3327 80
spec 163 5 439
= 251 17
imp 3330 80
all 3331
imp 3332 80
imp 99 2060
imp 3333 3334
= 210 17
imp 3336 80
all 3337
imp 3338 80
imp 99 1840
imp 3339 3340
all 3341
spec 116 6 439
spec 3342 1 3343
spec 3335 5 3344
imp 384 2060
imp 112 3346
spec 192 5 439
spec 3347 1 3348
mp 99 3349 439
mp 169 3350 439
mp 168 3345 3351
mp 186 3352 439
mp 3328 3329 3353
intro 3354
dne 3355
intro 3356
intro 3357
gen 3358
gen 3359
mp 197 3324 3360
intro 3361
mp 174 2947 439
spec 212 1 439
+ 209 5
= 3365 1
= 1 124
refl 126
law 3368
subst 3367 126 17 439 3369
subst 298 17 126 3370 2573
= 3365 119
+ 51 3120
+ 103 175
+ 118 6
= 1 3375
= 3375 1
+ 103 227
+ 118 696
= 3379 1
+ 51 104
+ 51 3083
= 3382 227
spec 605 1 606
refl 3381
law 3385
subst 3383 104 3120 3384 3386
+ 118 227
+ 51 119
= 3388 3389
spec 570 51 571
spec 3390 1 3391
subst 3380 3381 3373 3387 3392
= 3375 119
refl 3374
law 3395
subst 3394 175 227 860 3396
subst 3377 3378 3373 3393 3397
subst 3376 3374 3373 3398 3396
+ 51 103
+ 3400 1
+ 51 118
+ 3402 5
= 3403 1
+ 3402 1
= 3405 3389
spec 730 103 731
spec 3406 1 3407
subst 3404 3381 3373 3387 3408
= 3365 13
spec 605 51 606
+ 118 51
= 1 3412
= 3412 1
+ 103 0
s 3415
+ 118 0
s 3417
= 3418 175
add0 103
law 3420
refl 3416
law 3422
subst 3419 3415 103 3421 3423
addS 103 0
law 3425
subst 3414 3416 250 3424 3426
refl 1309
law 3428
subst 3413 1309 250 3427 3429
subst 3002 1309 3400 3411 3430
refl 251
law 3432
subst 3410 250 3400 3431 3433
subst 3366 3401 3373 3409 3434
subst 3366 3373 3374 3399 3435
subst 3372 175 5 2622 3436
subst 3366 126 17 3371 3437
mp 3330 3364 3438
intro 3439
mp 214 439 3440
intro 3441
gen 3442
mp 178 3363 3443
intro 3444
dne 3445
mp 3333 439 3446
intro 3447
= 103 104
= 1 3415
add0 17
law 3451
refl 896
law 3453
subst 3450 896 17 3452 3454
subst 3449 0 1 2534 3455
subst 1311 25 5 439 3456
mp 37 439 3457
intro 3458
dne 3459
mp 3333 439 3460
intro 3461
mp 174 3448 3462
intro 3463
dne 3464
mp 3333 439 3465
intro 3466
gen 3467
mp 98 439 3468
intro 3469
dne 3470
intro 3471
intro 3472
gen 3473
gen 3474
mp 193 3362 3475
intro 3476
= 8 150
imp 3478 80
all 3479
imp 3480 80
imp 205 3481
all 3482
imp 188 3483
all 3484
imp 88 80
= 8 0
imp 3487 80
all 3488
imp 3489 80
imp 3486 3490
all 3491
ind 188
mp 88 439 2474
intro 3494
dne 3495
intro 3496
gen 3497
mp 3492 3493 3498
= 25 250
imp 3500 80
all 3501
imp 3502 80
= 8 209
imp 3504 80
all 3505
imp 3506 80
spec 157 1 439
spec 156 17 3508
= 119 5
imp 3510 80
all 3511
imp 3512 80
imp 3513 80
imp 3514 1910
spec 3515 1 439
imp 3513 1868
spec 157 17 439
spec 3517 1 3518
mp 112 3519 439
subst 1840 175 5 2622 3520
mp 3333 439 3521
intro 3522
mp 3302 3516 3523
mp 3306 3509 3524
subst 3507 175 5 2622 3525
mp 3503 439 3526
intro 3527
gen 3528
mp 178 3363 3529
intro 3530
dne 3531
mp 3481 439 3532
intro 3533
= 8 250
imp 3535 80
all 3536
imp 3537 80
spec 88 6 439
subst 3538 0 1 2534 3539
mp 3481 439 3540
intro 3541
mp 174 3534 3542
intro 3543
dne 3544
intro 3545
gen 3546
intro 3547
gen 3548
mp 3485 3499 3549
mp 189 3477 3550
intro 3551
= 175 0
imp 3553 80
= 6 175
imp 3555 80
all 3556
imp 3557 80
imp 3554 3558
imp 180 3559
all 3560
= 0 0
imp 3562 80
= 0 175
imp 3564 80
all 3565
imp 3566 80
imp 3563 3567
ind 180
mp 3562 439 1071
intro 3570
dne 3571
intro 3572
mp 3568 3569 3573
= 175 175
spec 3556 1 439
refl 175
law 3577
mp 3575 3576 3578
intro 3579
intro 3580
intro 3581
gen 3582
mp 3561 3574 3583
mp 181 3552 3584
intro 3585
mp 168 3345 439
spec 101 1 439
spec 100 5 3588
subst 322 5 1 439 1338
mp 1315 3589 3590
mp 186 3587 3591
mp 3328 3329 3592
intro 3593
intro 3594
gen 3595
gen 3596
mp 172 3586 3597
intro 3598
nz 1
law 3600
+ 5 175
= 3602 846
+ 1 6
= 3604 844
= 6 0
imp 3605 3606
+ 1 150
= 3608 13
= 150 5
imp 3609 3610
all 3611
spec 46 175 439
spec 3612 0 3613
spec 3607 5 3614
+ 17 6
= 3616 1
+ 150 5
= 3618 1
= 1 896
subst 3620 846 5 900 1327
subst 3619 5 846 3621 439
= 1 3618
+ 872 5
= 3624 1
+ 51 18
= 3626 227
refl 699
law 3628
subst 3627 8 13 757 3629
+ 872 1
+ 51 25
= 3631 3632
spec 730 5 731
spec 3633 1 3634
subst 3625 699 539 3630 3635
= 3618 13
refl 7
law 3638
subst 3637 6 696 910 3639
subst 3619 728 539 3636 3640
subst 3623 7 539 3641 3639
+ 17 696
= 3643 1
+ 17 227
= 3645 3632
+ 103 8
+ 5 104
= 3647 3648
all 3649
spec 34 5 439
spec 3650 51 3651
spec 3646 1 3652
subst 3644 699 539 3630 3653
= 3616 25
refl 3602
law 3656
subst 3655 175 227 860 3657
subst 3617 698 539 3654 3658
subst 3617 539 7 3642 3659
subst 3617 7 846 3622 3660
mp 3603 3615 3661
mp 3553 3601 3662
mp 80 439 3663
intro 3664
gen 3665
mp 161 439 3666
intro 3667
dne 3668
intro 3669
gen 3670
mp 164 3599 3671
intro 3672
spec 1899 1 439
= 3219 175
= 1 126
refl 25
law 3677
subst 3676 25 5 439 3678
subst 322 5 25 3679 1338
= 3219 1
+ 51 42
s 25
= 1 3220
= 3220 1
+ 42 51
+ 5 103
+ 3687 51
= 3688 1
+ 1 872
spec 700 17 702
+ 1 706
+ 5 1309
= 3693 8
spec 3121 51 3122
refl 3692
law 3696
subst 3694 706 872 3695 3697
+ 3687 1
= 3699 3648
spec 22 17 717
spec 3700 51 3701
subst 3689 3692 3690 3698 3702
subst 3689 3690 3682 3691 3703
s 42
= 1 3688
+ 42 0
s 3707
+ 3687 0
s 3709
= 3710 175
add0 42
law 3712
refl 3708
law 3714
subst 3711 3707 42 3713 3715
addS 42 0
law 3717
subst 3689 3708 3705 3716 3718
refl 3686
law 3720
subst 3706 3686 3705 3719 3721
= 3220 175
spec 3121 1 3122
refl 3683
law 3725
subst 3723 25 42 3724 3726
subst 3685 3705 3686 3722 3727
subst 3685 3686 3682 3704 3728
subst 3684 3683 3682 3729 3726
+ 3400 5
= 3731 1
+ 51 126
= 3733 227
refl 3632
law 3735
subst 3734 25 42 3724 3736
= 3401 3381
spec 730 17 731
spec 3738 1 3739
subst 3732 3632 3682 3737 3740
= 3219 13
= 250 1
= 1 1309
= 1309 1
= 3416 175
refl 897
law 3747
subst 3746 896 17 3452 3748
addS 17 0
law 3750
subst 3745 897 150 3749 3751
subst 3744 706 150 3752 1358
subst 3743 706 872 3695 3753
refl 151
law 3755
subst 3742 150 872 3754 3756
subst 3681 3631 3682 3741 3757
subst 3681 3682 3683 3730 3758
subst 3675 25 5 3680 3759
mp 152 3674 3760
intro 3761
mp 1901 439 3762
intro 3763
gen 3764
mp 98 439 3765
intro 3766
dne 3767
intro 3768
gen 3769
gen 3770
mp 158 3673 3771
intro 3772
* 341 103
+ 3774 1
= 3775 137
imp 3776 80
all 3777
imp 3778 80
* 464 118
+ 3780 1
= 3781 3774
imp 3782 80
all 3783
imp 3784 80
+ 533 628
+ 3774 3786
= 3787 137
spec 3783 3786 439
+ 551 61
+ 3780 3790
= 3791 532
+ 464 17
= 1 3793
refl 3092
law 3795
subst 3794 3092 118 439 3796
subst 1440 118 3092 3797 2028
* 3793 5
+ 551 3799
+ 3780 3800
* 3793 1
= 3801 3802
= 1 3083
refl 104
law 3805
subst 3804 104 17 439 3806
subst 298 17 104 3807 2573
= 3801 1
+ 533 782
+ 2089 3810
+ 61 3811
* 3092 104
* 3793 3083
= 1 3814
= 3814 1
+ 5 341
* 3817 3120
+ 17 464
+ 5 118
* 3819 3820
= 3821 1
+ 61 533
+ 2089 782
+ 3823 3824
+ 3008 551
* 5 464
* 118 464
+ 3827 3828
+ 3826 3829
= 3830 1
+ 533 3824
+ 61 3832
+ 551 3829
+ 3008 3834
= 3835 3019
+ 3827 1
+ 551 3837
+ 3827 562
= 3838 3839
spec 787 2089 788
spec 3840 782 3841
refl 3833
law 3843
subst 3836 3832 3811 3842 3844
+ 3826 1
+ 3008 562
= 3846 3847
+ 3020 5
+ 3849 1
+ 3020 8
= 3850 3851
all 3852
spec 23 61 439
spec 3853 533 3854
spec 3848 3824 3855
subst 3831 3833 3812 3845 3856
* 5 3120
* 341 3120
+ 3858 3859
* 17 3820
* 464 3820
+ 3861 3862
= 3863 1
+ 3823 3859
+ 3826 3862
= 3866 3846
= 3862 1
+ 648 3774
+ 1227 3780
= 3870 1
+ 2089 3774
+ 3827 3780
= 3873 3837
* 464 1
* 1 464
= 3875 3876
spec 63 341 439
spec 3877 103 3878
refl 3872
law 3880
subst 3874 3774 782 3879 3881
+ 1 3780
= 3870 3883
spec 3877 1 3878
refl 3869
law 3886
subst 3884 648 2089 3885 3887
subst 3871 3872 3824 3882 3888
* 464 8
+ 1227 3875
= 3890 3891
* 484 8
* 484 1
+ 1683 3894
= 3893 3895
all 3896
spec 71 341 439
spec 3897 1 3898
spec 3892 103 3899
subst 3868 3869 3824 3889 3900
refl 3865
law 3902
subst 3867 3859 3824 3901 3903
+ 1 3862
= 3863 3905
= 3861 1
+ 56 533
+ 66 551
+ 1 551
= 3909 3910
= 67 1564
spec 63 5 439
spec 3912 1 3913
refl 3908
law 3915
subst 3911 56 61 3914 3916
* 103 8
+ 139 304
= 3918 3919
all 3920
spec 71 5 439
spec 3921 1 3922
spec 69 103 3923
subst 3907 3908 3823 3917 3924
refl 3860
law 3926
subst 3906 3858 3823 3925 3927
subst 3864 3865 3825 3904 3928
* 3819 1
+ 67 3875
= 3930 3931
* 126 1
+ 304 56
= 3933 3934
all 3935
spec 77 5 439
spec 3936 341 3937
spec 3932 3120 3938
subst 3822 3860 3825 3929 3939
subst 3822 3825 3812 3857 3940
* 3817 104
* 3819 3083
= 3943 3930
refl 3942
law 3945
subst 3944 104 3120 3384 3946
* 1 3083
= 3814 3948
+ 1 464
= 938 3950
spec 15 341 439
spec 3951 5 3952
refl 3813
law 3954
subst 3949 3092 3817 3953 3955
subst 3816 3942 3818 3947 3956
subst 3816 3818 3812 3941 3957
subst 3815 3813 3812 3958 3955
+ 2089 533
+ 61 3960
+ 782 3961
+ 3827 551
+ 3008 3963
+ 3828 3964
= 3965 1
+ 782 3960
+ 61 3967
+ 3828 3963
+ 3008 3969
= 3970 3019
= 3969 1
+ 782 533
+ 2089 3973
+ 3828 551
+ 3827 3975
= 3976 3837
+ 3828 1
+ 1 3828
= 3978 3979
spec 15 782 439
spec 3980 533 3981
refl 3974
law 3983
subst 3977 3973 3810 3982 3984
+ 3828 3837
+ 3827 3978
= 3986 3987
* 341 484
+ 3989 8
+ 3989 1
+ 5 3991
= 3990 3992
all 3993
spec 34 782 439
spec 3994 2089 3995
spec 3988 533 3996
subst 3972 3974 3811 3985 3997
refl 3968
law 3999
subst 3971 3967 3811 3998 4000
+ 3828 3019
+ 3008 3978
= 4002 4003
spec 3994 61 3995
spec 4004 3960 4005
subst 3966 3968 3812 4001 4006
* 3092 1
+ 533 4008
+ 782 4009
+ 3828 3800
= 4011 3978
= 3800 1
+ 61 2089
+ 533 4014
+ 3008 3827
+ 551 4016
= 4017 1
+ 533 2089
+ 61 4019
+ 551 3827
+ 3008 4021
= 4022 3019
= 562 3910
spec 15 533 439
spec 4024 2089 4025
refl 4020
law 4027
subst 4023 4019 3960 4026 4028
+ 551 3019
= 4030 3847
spec 787 61 788
spec 4031 2089 4032
subst 4018 4020 3961 4029 4033
= 3800 562
= 3799 1
* 3817 1
* 3819 5
= 4038 1
+ 56 648
+ 66 1227
= 4041 1
+ 61 648
+ 3008 1227
= 4044 3019
refl 4043
law 4046
subst 4045 648 2089 3885 4047
+ 1 1227
= 4041 4049
refl 4040
law 4051
subst 4050 56 61 3914 4052
subst 4042 4043 4014 4048 4053
spec 3932 1 3938
subst 4039 4040 4014 4054 4055
= 3799 61
refl 4008
law 4058
subst 4057 3092 3817 3953 4059
subst 4036 4037 4014 4056 4060
refl 4009
law 4062
subst 4035 4008 4014 4061 4063
subst 4013 4015 3961 4034 4064
refl 4010
law 4066
subst 4012 4009 3961 4065 4067
+ 1 3800
= 3801 4069
+ 3774 4009
refl 4071
law 4072
subst 4070 3774 782 3879 4073
subst 3809 4010 3962 4068 4074
subst 3809 3962 3812 4007 4075
subst 3809 3812 3813 3959 4076
subst 3803 104 17 3808 4077
subst 3792 3092 118 3798 4078
mp 3788 3789 4079
intro 4080
mp 3785 439 4081
intro 4082
gen 4083
mp 107 439 4084
intro 4085
dne 4086
mp 3779 439 4087
intro 4088
gen 4089
mp 122 439 4090
intro 4091
dne 4092
intro 4093
intro 4094
gen 4095
gen 4096
gen 4097
gen 4098
mp 149 3773 4099
intro 4100
+ 3186 1
= 4102 124
imp 4103 80
all 4104
imp 4105 80
+ 3205 1
= 4107 3186
imp 4108 80
all 4109
imp 4110 80
+ 3186 8
= 4112 124
spec 4109 8 439
+ 3205 18
= 4115 3120
+ 3793 1
= 4115 4117
= 4115 1
+ 103 341
+ 5 4120
+ 1 4121
+ 3092 104
+ 3793 3083
= 1 4124
= 4124 1
+ 3817 3120
+ 3819 3820
= 4128 1
+ 1 4120
+ 5 4130
spec 3650 1 3651
spec 32 4120 4132
+ 341 3120
+ 5 4134
+ 464 3820
+ 17 4136
= 4137 25
= 4136 1
+ 1 3186
+ 5 3205
= 4141 8
spec 3951 103 3952
refl 4140
law 4144
subst 4142 3186 4120 4143 4145
+ 464 8
+ 5 938
= 4147 4148
+ 484 8
+ 5 1098
= 4150 4151
all 4152
spec 34 341 439
spec 4153 1 4154
spec 4149 103 4155
subst 4139 4140 4130 4146 4156
refl 4135
law 4158
subst 4138 4134 4130 4157 4159
+ 3819 1
+ 17 938
= 4161 4162
+ 126 1
= 4164 3647
all 4165
spec 23 5 439
spec 4166 341 4167
spec 4163 3120 4168
subst 4129 4135 4131 4160 4169
subst 4129 4131 4122 4133 4170
+ 3817 104
+ 3819 3083
= 4173 4161
refl 4172
law 4175
subst 4174 104 3120 3384 4176
+ 1 3083
= 4124 4178
refl 4123
law 4180
subst 4179 3092 3817 3953 4181
subst 4126 4172 4127 4177 4182
subst 4126 4127 4122 4171 4183
subst 4125 4123 4122 4184 4181
+ 4120 13
+ 118 464
+ 4187 542
= 4188 1
+ 1 3817
+ 103 4190
+ 5 3819
+ 118 4192
= 4193 1
+ 103 3817
+ 1 4195
+ 118 3819
+ 5 4197
= 4198 8
+ 118 25
+ 17 119
= 4200 4201
spec 570 5 571
spec 4202 341 4203
refl 4196
law 4205
subst 4199 4195 4121 4204 4206
+ 118 8
+ 5 119
= 4208 4209
spec 570 1 571
spec 4210 3817 4211
subst 4194 4196 4122 4207 4212
+ 341 13
+ 103 4214
+ 464 542
+ 118 4216
= 4217 119
= 4216 1
+ 1 3092
+ 5 3793
= 4221 8
refl 4220
law 4223
subst 4222 3092 3817 3953 4224
spec 4149 5 4155
subst 4219 4220 4190 4225 4226
refl 4215
law 4228
subst 4218 4214 4190 4227 4229
+ 4187 1
+ 118 938
= 4231 4232
+ 3092 1
= 4234 566
all 4235
spec 23 103 439
spec 4236 341 4237
spec 4233 13 4238
subst 4189 4215 4191 4230 4239
subst 4189 4191 4122 4213 4240
+ 4120 8
+ 4187 18
= 4243 4231
refl 4242
law 4245
subst 4244 8 13 757 4246
+ 1 18
= 4115 4248
refl 4112
law 4250
subst 4249 3186 4120 4143 4251
subst 4119 4242 4186 4247 4252
subst 4119 4186 4122 4241 4253
subst 4119 4122 4123 4185 4254
subst 4118 104 17 3808 4255
subst 4116 3092 118 3798 4256
mp 4113 4114 4257
intro 4258
mp 4111 439 4259
intro 4260
gen 4261
mp 107 439 4262
intro 4263
dne 4264
mp 4106 439 4265
intro 4266
gen 4267
mp 122 439 4268
intro 4269
dne 4270
intro 4271
intro 4272
gen 4273
gen 4274
gen 4275
gen 4276
mp 136 4101 4277
intro 4278
= 119 17
imp 4280 80
all 4281
imp 4282 80
= 4208 17
spec 1886 8 439
+ 341 18
= 4286 1
= 4286 13
+ 341 17
= 1 4289
refl 3083
law 4291
subst 4290 3083 103 439 4292
refl 103
law 4294
subst 1379 103 3083 4293 4295
+ 1 3820
+ 3083 1
+ 4289 5
= 1 4299
= 4299 1
+ 3820 1
+ 17 341
+ 4303 5
= 4304 1
+ 5 604
spec 32 118 4132
+ 17 3092
= 4308 25
= 567 2017
spec 15 118 439
spec 4310 1 4311
refl 4209
law 4313
subst 4309 119 604 4312 4314
+ 4303 1
+ 17 567
= 4316 4317
spec 4166 118 4167
spec 4318 1 4319
subst 4305 4209 4306 4315 4320
subst 4305 4306 4297 4307 4321
= 4299 13
spec 4310 5 4311
refl 4298
law 4325
subst 4323 3083 3820 4324 4326
subst 4301 4302 4297 4322 4327
subst 4300 4298 4297 4328 4326
+ 118 13
+ 341 542
= 4331 1
+ 5 4289
= 4333 8
refl 4178
law 4335
subst 4334 3083 3820 4324 4336
all 4149
spec 34 118 439
spec 4338 1 4339
spec 569 5 4340
subst 4332 4178 4297 4337 4341
= 4286 567
refl 4208
law 4344
subst 4343 8 13 757 4345
subst 4287 4330 4297 4342 4346
subst 4287 4297 4298 4329 4347
subst 4288 3083 103 4296 4348
subst 4287 104 17 3808 4349
mp 4284 4285 4350
intro 4351
mp 1888 439 4352
intro 4353
gen 4354
mp 107 439 4355
intro 4356
dne 4357
mp 4283 439 4358
intro 4359
gen 4360
mp 107 439 4361
intro 4362
dne 4363
intro 4364
intro 4365
gen 4366
gen 4367
gen 4368
mp 117 4279 4369
intro 4370
= 846 1
spec 97 0 439
= 896 1
subst 4374 5 1 439 900
mp 4372 4373 4375
intro 4376
intro 4377
gen 4378
gen 4379
mp 102 4371 4380
intro 4381
= 755 175
spec 91 51 439
= 1 6
subst 4385 175 227 860 3578
subst 843 227 175 4386 841
mp 4383 4384 4387
intro 4388
gen 4389
mp 94 4382 4390
intro 4391
spec 86 1 439
mp 3 4393 1559
intro 4394
gen 4395
mp 89 4392 4396
intro 4397
= 844 1
spec 81 0 439
mp 4399 4400 850
intro 4401
gen 4402
mp 84 4398 4403
intro 4404
* 447 5
= 4406 1
* 1 18
* 5 447
= 4409 1
+ 1564 61
+ 533 3008
= 4412 1
+ 67 61
+ 139 3008
= 4415 2601
spec 63 1 439
spec 62 5 4417
refl 4414
law 4419
subst 4416 61 56 4418 4420
= 4412 3009
spec 62 17 4417
refl 4411
law 4424
subst 4422 1564 67 4423 4425
subst 4413 4414 74 4421 4426
* 5 104
+ 533 56
= 4428 4429
spec 71 1 439
spec 70 17 4431
spec 4430 5 4432
subst 4410 4411 74 4427 4433
* 447 1
* 1 447
= 4435 4436
spec 63 18 439
spec 4437 1 4438
subst 4407 4408 74 4434 4439
gen 4440
gen 4441
gen 4442
mp 78 4405 4443
intro 4444
* 17 3602
* 17 175
+ 66 4447
= 4446 4448
imp 69 4449
all 4450
* 5 844
* 5 0
+ 56 4453
= 4452 4454
ind 69
* 17 846
= 4457 1
= 66 1
+ 56 0
+ 66 0
= 4461 238
* 17 0
= 1 4463
mul0 5
law 4465
refl 4453
law 4467
subst 4464 4453 0 4466 4468
refl 4460
law 4470
subst 4462 0 4453 4469 4471
= 1 4461
add0 56
law 4474
subst 4473 4460 56 4475 4471
subst 4459 4460 4454 4472 4476
= 4457 67
refl 4452
law 4479
subst 4478 844 1 850 4480
subst 4458 56 4454 4477 4481
mp 4455 4456 4482
* 103 3616
= 4484 1
* 17 9
s 18
* 103 4487
= 4488 1
+ 65 17
* 103 18
+ 4491 103
= 4492 1
+ 68 17
+ 400 139
+ 4495 103
= 4496 1
+ 67 17
+ 66 4498
+ 139 103
+ 400 4500
= 4501 401
= 1 525
mulS 17 1
law 4504
refl 4447
law 4506
subst 4503 4447 4498 4505 4507
refl 4499
law 4509
subst 4502 4498 4447 4508 4510
+ 4495 1
+ 400 2601
= 4512 4513
+ 1624 1
+ 366 8
= 4515 4516
all 4517
spec 23 66 439
spec 4518 67 4519
spec 4514 17 4520
subst 4497 4499 4448 4511 4521
= 4492 3120
refl 4490
law 4524
subst 4523 65 68 439 4525
subst 4493 4494 4448 4522 4526
mulS 17 8
law 4528
subst 4489 4490 4448 4527 4529
= 4484 304
addS 5 1
law 4532
refl 4446
law 4534
subst 4531 3602 9 4533 4535
subst 4485 4486 4448 4530 4536
intro 4537
gen 4538
mp 4451 4483 4539
gen 4540
gen 4541
mp 72 4445 4542
intro 4543
* 5 175
* 175 5
= 4545 4546
imp 62 4547
all 4548
* 1 0
= 4550 48
ind 62
= 4453 1
= 1 1562
spec 49 1 439
refl 48
law 4556
subst 4554 48 0 4555 4557
mul0 1
law 4559
subst 4553 0 48 4558 4560
mp 4551 4552 4561
= 252 1
+ 56 5
+ 66 17
= 4565 1
+ 61 5
* 6 17
= 1 4568
spec 59 1 439
spec 58 5 4570
refl 4546
law 4572
subst 4569 4546 4567 4571 4573
= 4565 42
refl 4564
law 4576
subst 4575 56 61 439 4577
subst 4566 4567 4546 4574 4578
mulS 5 1
law 4580
subst 4563 4564 4546 4579 4581
intro 4582
gen 4583
mp 4549 4562 4584
gen 4585
mp 64 4544 4586
intro 4587
* 6 175
+ 4545 175
= 4589 4590
imp 58 4591
all 4592
+ 4550 0
= 2760 4594
ind 58
= 2764 1
+ 4453 0
= 1 4598
add0 4550
law 4600
refl 4594
law 4602
subst 4599 4594 4550 4601 4603
= 1 4453
refl 4550
law 4606
subst 4605 4550 0 4560 4607
subst 1062 4550 4594 4604 4608
subst 4597 0 4594 4609 2768
mp 4595 4596 4610
* 150 6
= 4612 1
+ 1918 150
= 4614 1
+ 57 6
+ 66 5
+ 4617 150
= 4618 1
+ 57 5
s 4620
+ 4617 17
s 4622
= 4623 1
+ 4564 1
s 4625
+ 4565 5
s 4627
= 4628 1
+ 4564 175
+ 4565 6
= 4631 3604
= 1 252
refl 4545
law 4634
subst 4633 4545 4564 4581 4635
refl 4630
law 4637
subst 4632 4564 4545 4636 4638
= 1 4631
addS 4564 1
law 4641
subst 4640 4630 4626 4642 4638
subst 4629 4630 4590 4639 4643
= 4623 175
+ 4617 1
+ 238 5
= 4646 4647
+ 1550 1
+ 401 5
= 4649 4650
all 4651
spec 29 56 439
spec 4652 1 4653
spec 4648 5 4654
refl 4621
law 4656
subst 4645 4620 4625 4655 4657
subst 4624 4626 4590 4644 4658
addS 57 5
law 4660
subst 4619 4621 4590 4659 4661
= 4614 3608
subst 4663 55 57 439 2898
subst 4615 4616 4590 4662 4664
mulS 6 1
law 4666
subst 4613 2896 4590 4665 4667
intro 4668
gen 4669
mp 4593 4611 4670
gen 4671
mp 60 4588 4672
intro 4673
* 5 51
= 4675 1
+ 4550 1
+ 4453 5
= 4678 1
= 4678 13
refl 4677
law 4681
subst 4680 4550 0 4560 4682
subst 4679 2 1 1559 4683
mulS 1 0
law 4685
subst 4676 4677 1 4684 4686
gen 4687
mp 54 4674 4688
intro 4689
* 0 175
= 4691 0
imp 49 4692
all 4693
* 0 0
= 4695 0
ind 49
mul0 0
law 4698
mp 4696 4697 4699
* 0 6
= 4701 1
+ 48 0
+ 1562 0
= 4704 1
add0 48
law 4706
subst 4705 48 0 439 4707
mulS 0 1
law 4709
subst 4702 4703 0 4708 4710
intro 4711
gen 4712
mp 4694 4700 4713
mp 50 4690 4714
intro 4715
= 104 25
= 103 17
imp 4717 4718
= 119 8
imp 4720 1638
all 4721
spec 40 17 439
spec 4722 5 4723
spec 4719 1 4724
= 126 1
= 3687 1
spec 14 5 840
subst 4727 13 8 4728 439
subst 4726 42 8 4729 3724
mp 36 4725 4730
intro 4731
gen 4732
gen 4733
gen 4734
mp 47 4716 4735
intro 4736
+ 17 175
= 4738 3602
imp 4739 37
imp 38 4740
all 4741
= 846 844
imp 4743 95
ind 38
subst 4374 844 1 850 439
subst 383 846 1 4746 3621
intro 4747
mp 4744 4745 4748
= 3683 9
inj 25 8
law 4751
+ 103 6
= 4753 1
subst 4754 3602 9 4533 439
= 1 4753
addS 17 1
law 4757
refl 4738
law 4759
subst 4756 4738 3683 4758 4760
subst 3685 4738 9 4755 4761
mp 4750 4752 4762
mp 36 439 4763
intro 4764
intro 4765
gen 4766
mp 4742 4749 4767
gen 4768
gen 4769
mp 41 4737 4770
intro 4771
+ 103 18
= 4773 1
+ 447 5
= 4775 1
+ 17 103
+ 4777 1
+ 17 104
= 4778 4779
spec 4166 17 4167
spec 4780 1 4781
= 4775 13
spec 3121 5 3122
refl 19
law 4785
subst 4783 18 542 4784 4786
subst 4776 715 31 4782 4787
= 1 4775
+ 447 1
+ 103 25
= 4790 4791
= 4298 4208
all 4793
spec 23 17 439
spec 4794 5 4795
spec 4792 1 4796
subst 4789 19 20 4797 4786
subst 4774 19 31 4788 4798
gen 4799
gen 4800
gen 4801
mp 35 4772 4802
intro 4803
+ 17 13
+ 126 17
= 1 4806
spec 4794 1 4795
spec 4165 5 4808
refl 26
law 4810
subst 4807 26 4805 4809 4811
= 4773 104
refl 20
law 4814
subst 4813 8 13 757 4815
subst 4774 4805 26 4812 4816
subst 4776 20 26 4817 4797
gen 4818
gen 4819
gen 4820
mp 30 4804 4821
intro 4822
+ 18 175
+ 17 3602
= 4824 4825
imp 21 4826
all 4827
+ 8 0
+ 5 844
= 4829 4830
ind 21
+ 18 0
= 4833 1
= 18 25
= 1 846
refl 844
law 4837
subst 4836 844 1 850 4838
refl 8
law 4840
subst 4835 1 844 4839 4841
add0 8
law 4843
subst 4834 8 4830 4842 4844
mp 4831 4832 4845
+ 447 6
= 4847 1
s 19
s 4775
= 4850 1
s 20
s 4773
= 4853 1
+ 17 9
+ 103 4487
= 4856 104
= 1 3616
subst 4858 3602 9 4533 3657
refl 4855
law 4860
subst 4857 9 3602 4859 4861
= 1 4856
addS 17 8
law 4864
subst 4863 4855 4852 4865 4861
subst 4854 4855 4825 4862 4866
= 4850 175
refl 4849
law 4869
subst 4868 19 20 439 4870
subst 4851 4852 4825 4867 4871
addS 18 1
law 4873
subst 4848 4849 4825 4872 4874
intro 4875
gen 4876
mp 4828 4846 4877
gen 4878
gen 4879
mp 24 4823 4880
intro 4881
+ 175 5
= 3602 4883
imp 14 4884
all 4885
= 844 2
ind 14
+ 0 5
= 1 4889
refl 2
law 4891
subst 4890 2 1 1559 4892
subst 4372 1 2 4893 850
mp 4887 4888 4894
= 4487 1
s 13
+ 6 17
= 1 4898
spec 11 1 439
spec 10 5 4900
refl 4883
law 4902
subst 4899 4883 4897 4901 4903
= 4487 175
refl 9
law 4906
subst 4905 8 13 439 4907
subst 4896 4897 4883 4904 4908
subst 3617 9 4883 4909 4533
intro 4910
gen 4911
mp 4886 4895 4912
gen 4913
mp 16 4882 4914
intro 4915
+ 6 175
s 3602
= 4917 4918
imp 10 4919
all 4920
+ 175 0
= 4922 845
ind 10
+ 6 0
= 4925 1
subst 3555 1 844 4839 3578
add0 175
law 4928
subst 4926 175 845 4927 4929
mp 4923 4924 4930
+ 150 6
= 4932 1
s 7
s 3618
= 4935 1
s 9
s 4487
= 4938 175
refl 4937
law 4940
subst 4939 9 3602 4859 4941
= 4935 175
refl 4934
law 4944
subst 4943 7 9 439 4945
subst 4936 4937 4918 4942 4946
addS 6 1
law 4948
subst 4933 4934 4918 4947 4949
intro 4950
gen 4951
mp 4921 4931 4952
gen 4953
mp 12 4916 4954
intro 4955
+ 0 175
= 4957 175
imp 3 4958
all 4959
= 1312 0
ind 3
mp 4961 4962 1346
+ 0 6
= 4964 1
s 2
s 4889
= 4967 175
refl 4966
law 4969
subst 4968 2 1 439 4970
addS 0 1
law 4972
subst 4965 4966 175 4971 4973
intro 4974
gen 4975
mp 4960 4963 4976
mp 4 4956 4977"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 7
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 7 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n2 = 0) → (n3 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → ((((n2 * n3) + n6) = (n0 + n1)) → False)) → False) → False)) → False)) → False)) → False) → (((((n2 = 0) → (n4 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → ((((n2 * n4) + n6) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n2 = 0) → (n5 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → ((((n2 * n5) + n6) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n6 : Nat, (((n3 + n6) = ((n4 + n5) + (Nat.succ 0))) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((n2 = 0) → (n3 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) ∧ (((n2 * n3) + n6) = (n0 + n1)))))) → ((((n2 = 0) → (n4 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) ∧ (((n2 * n4) + n6) = n0))))) → ((((n2 = 0) → (n5 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) ∧ (((n2 * n5) + n6) = n1))))) → (∃ n6 : Nat, ((n3 + n6) = ((n4 + n5) + (Nat.succ 0))))))))))))) :=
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
