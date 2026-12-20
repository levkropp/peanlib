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
v n3
z
= 9 10
= 3 10
imp 11 12
s 10
+ 14 1
v n4
= 15 16
imp 17 5
all 18
imp 19 5
s 0
+ 21 1
v n5
= 22 23
imp 24 5
all 25
imp 26 5
* 16 9
+ 28 1
v n6
+ 30 23
= 29 31
imp 32 5
imp 27 33
imp 34 5
imp 35 5
all 36
imp 37 5
imp 20 38
imp 39 5
imp 13 40
imp 41 5
= 0 10
imp 11 43
* 16 3
+ 45 1
= 46 30
imp 47 5
imp 27 48
imp 49 5
imp 50 5
all 51
imp 52 5
imp 20 53
imp 54 5
imp 44 55
imp 56 5
= 1 10
imp 11 58
* 16 0
+ 60 1
= 61 23
imp 62 5
imp 27 63
imp 64 5
imp 65 5
all 66
imp 67 5
imp 20 68
imp 69 5
imp 59 70
imp 71 5
+ 0 1
= 3 73
imp 72 74
imp 57 75
imp 42 76
all 77
all 78
all 79
imp 8 80
all 81
all 82
all 83"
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
= 56 0
bot
imp 79 80
all 81
imp 82 80
all 83
= 8 5
imp 85 80
all 86
imp 87 80
all 88
= 2 5
imp 90 80
all 91
imp 92 80
all 93
= 8 6
imp 95 80
all 96
imp 97 80
all 98
= 5 1
= 25 5
imp 101 80
all 102
imp 103 80
imp 100 104
all 105
all 106
v n3
+ 108 1
= 109 17
imp 110 80
all 111
imp 112 80
= 109 5
imp 114 80
all 115
imp 116 80
imp 104 117
imp 113 118
all 119
all 120
all 121
v n4
+ 123 1
= 124 108
imp 125 80
all 126
imp 127 80
+ 123 17
+ 129 1
+ 108 5
= 130 131
imp 132 80
all 133
imp 134 80
imp 104 135
imp 128 136
all 137
all 138
all 139
all 140
* 123 17
+ 142 1
* 108 5
= 143 144
imp 145 80
all 146
imp 147 80
imp 104 148
imp 128 149
all 150
all 151
all 152
all 153
+ 131 1
= 155 18
imp 156 80
all 157
imp 158 80
imp 159 113
all 160
all 161
all 162
s 17
+ 164 1
= 165 6
imp 166 80
all 167
imp 168 80
imp 104 169
all 170
all 171
= 7 5
imp 173 80
all 174
imp 175 80
imp 176 80
all 177
= 165 5
imp 179 80
all 180
imp 181 80
imp 100 80
imp 182 183
all 184
all 185
= 1 0
imp 187 80
s 1
= 5 189
imp 190 80
all 191
imp 192 80
imp 188 193
all 194
imp 104 80
= 8 17
imp 197 80
all 198
imp 199 80
imp 196 200
all 201
all 202
imp 183 182
imp 104 204
all 205
all 206
imp 200 100
imp 104 208
all 209
all 210
+ 51 1
= 212 5
imp 213 80
all 214
imp 215 80
imp 216 193
all 217
= 212 6
imp 219 80
all 220
imp 221 80
all 222
s 108
= 7 224
imp 225 80
all 226
imp 227 80
* 224 1
+ 229 5
= 230 17
imp 231 80
all 232
imp 233 80
imp 234 80
imp 228 235
imp 236 80
imp 237 80
all 238
imp 239 80
all 240
all 241
= 7 108
imp 243 80
all 244
imp 245 80
+ 66 1
= 247 108
imp 248 80
imp 246 249
imp 250 80
imp 251 80
all 252
imp 253 80
imp 254 80
all 255
imp 256 80
imp 216 257
all 258
all 259
= 17 0
= 1 108
imp 261 262
= 212 108
imp 264 80
all 265
imp 266 80
* 108 1
+ 268 5
= 269 123
imp 270 80
all 271
imp 272 80
imp 273 80
imp 246 274
imp 275 80
imp 267 276
imp 277 80
imp 263 278
imp 279 80
imp 251 280
all 281
all 282
all 283
all 284
= 5 0
= 1 17
imp 286 287
= 212 17
imp 289 80
all 290
imp 291 80
= 7 17
imp 293 80
all 294
imp 295 80
+ 67 5
= 297 108
imp 298 80
all 299
imp 300 80
imp 301 80
imp 296 302
imp 303 80
imp 292 304
imp 305 80
imp 288 306
imp 307 80
imp 308 80
all 309
imp 310 80
all 311
all 312
= 8 0
imp 314 80
all 315
imp 316 80
imp 317 187
all 318
= 268 17
imp 320 80
all 321
imp 322 80
= 268 18
imp 324 80
all 325
imp 326 80
= 268 5
imp 328 80
all 329
imp 330 80
imp 327 331
imp 323 332
all 333
all 334
all 335
imp 327 323
imp 331 337
all 338
all 339
all 340
+ 17 144
+ 0 268
= 342 343
imp 344 80
all 345
imp 346 80
imp 347 80
all 348
imp 349 80
= 67 5
imp 351 80
all 352
imp 353 80
imp 350 354
all 355
all 356
* 123 5
+ 108 358
* 123 1
+ 17 360
= 359 361
imp 362 80
all 363
imp 364 80
imp 365 80
all 366
imp 367 80
+ 17 358
+ 108 360
= 369 370
imp 371 80
all 372
imp 373 80
imp 374 80
all 375
imp 376 80
imp 368 377
all 378
all 379
all 380
imp 261 286
= 7 123
imp 383 80
all 384
imp 385 80
* 108 17
+ 387 1
= 388 123
imp 389 80
imp 386 390
imp 391 80
imp 392 80
all 393
imp 394 80
imp 267 395
imp 396 80
imp 382 397
imp 398 80
imp 251 399
all 400
all 401
all 402
all 403
imp 286 187
imp 292 254
imp 406 80
imp 405 407
imp 408 80
imp 409 80
all 410
imp 411 80
all 412
all 413
imp 196 296
all 415
all 416
s 123
+ 418 1
v n5
s 420
= 419 421
imp 422 80
all 423
imp 424 80
* 418 5
+ 426 108
= 427 420
* 418 1
+ 429 17
= 430 420
imp 431 200
imp 428 432
imp 425 433
all 434
all 435
all 436
all 437
all 438
all 439
+ 224 1
= 441 420
imp 442 80
all 443
imp 444 80
* 123 108
+ 446 17
= 447 420
imp 448 80
imp 445 449
imp 450 80
= 7 420
imp 452 80
all 453
imp 454 80
+ 358 1
= 456 420
imp 457 80
imp 455 458
imp 459 80
= 108 5
= 17 1
imp 462 80
imp 461 463
imp 464 80
imp 460 465
imp 451 466
all 467
all 468
all 469
all 470
all 471
all 472
imp 280 251
imp 399 474
imp 267 475
all 476
all 477
all 478
all 479
imp 280 248
imp 399 481
all 482
all 483
all 484
all 485
+ 123 268
= 342 487
imp 488 80
all 489
imp 490 80
imp 491 80
all 492
imp 493 80
imp 308 494
all 495
all 496
all 497
= 25 66
imp 499 80
all 500
imp 501 80
imp 216 502
all 503
all 504
imp 188 104
imp 354 506
all 507
all 508
+ 17 123
* 420 5
+ 510 511
+ 17 108
* 420 1
+ 513 514
= 512 515
imp 516 80
all 517
imp 518 80
imp 519 80
all 520
imp 521 80
+ 123 511
+ 108 514
= 523 524
imp 525 80
all 526
imp 527 80
imp 528 80
all 529
imp 530 80
imp 522 531
all 532
all 533
all 534
all 535
imp 531 522
all 537
all 538
all 539
all 540
imp 354 350
all 542
all 543
+ 108 17
+ 545 360
= 359 546
imp 547 80
all 548
imp 549 80
imp 550 80
all 551
imp 552 80
imp 553 331
imp 331 553
imp 555 80
imp 554 556
imp 557 80
all 558
all 559
all 560
+ 513 1
= 562 5
imp 563 80
all 564
imp 565 80
imp 182 566
imp 368 567
all 568
all 569
all 570
+ 5 108
= 165 572
imp 573 80
all 574
imp 575 80
imp 576 104
imp 368 577
all 578
all 579
all 580
= 165 108
imp 582 80
all 583
imp 584 80
imp 246 100
imp 585 586
imp 368 587
all 588
all 589
all 590
+ 108 511
+ 17 514
= 592 593
imp 594 80
all 595
imp 596 80
imp 597 80
all 598
imp 599 80
= 523 593
imp 601 80
all 602
imp 603 80
imp 604 80
all 605
imp 606 80
imp 600 607
imp 531 608
all 609
all 610
all 611
all 612
+ 17 268
= 342 614
imp 615 80
all 616
imp 617 80
imp 618 80
all 619
imp 620 80
all 621
all 622
* 0 5
+ 108 624
+ 17 48
= 625 626
imp 627 80
all 628
imp 629 80
imp 630 80
all 631
imp 632 80
imp 633 100
imp 100 633
imp 635 80
imp 634 636
imp 637 80
all 638
all 639
= 123 0
= 5 108
imp 641 642
= 212 420
imp 644 80
all 645
imp 646 80
= 165 420
imp 648 80
all 649
imp 650 80
+ 514 17
= 652 123
imp 653 80
all 654
imp 655 80
imp 656 80
imp 651 657
imp 658 80
imp 647 659
imp 660 80
imp 643 661
imp 662 80
imp 641 287
+ 514 5
= 665 108
imp 666 80
all 667
imp 668 80
imp 669 80
imp 455 670
imp 671 80
imp 647 672
imp 673 80
imp 664 674
imp 675 80
v n6
* 677 5
+ 420 678
* 677 1
+ 123 680
= 679 681
imp 682 80
all 683
imp 684 80
imp 685 80
all 686
imp 687 80
imp 688 100
imp 100 688
imp 690 80
imp 689 691
imp 692 80
imp 676 693
imp 663 694
all 695
all 696
all 697
all 698
all 699
imp 261 642
+ 268 17
= 702 123
imp 703 80
all 704
imp 705 80
imp 706 80
imp 585 707
imp 708 80
imp 267 709
imp 710 80
imp 701 711
imp 712 80
imp 280 100
imp 713 714
all 715
all 716
all 717
all 718
= 297 0
imp 720 80
all 721
imp 722 80
imp 723 80
imp 296 724
imp 725 80
imp 292 726
imp 727 80
imp 405 728
imp 729 80
imp 730 187
all 731
all 732
= 67 108
imp 734 80
all 735
imp 736 80
imp 187 737
imp 737 187
imp 739 80
imp 738 740
imp 741 80
imp 308 742
all 743
all 744
all 745
imp 261 187
+ 144 1
= 748 123
imp 749 80
imp 386 750
imp 751 80
imp 752 80
all 753
imp 754 80
imp 267 755
imp 756 80
imp 747 757
imp 758 80
imp 759 100
imp 399 760
all 761
all 762
all 763
all 764
= 108 677
imp 641 766
= 419 420
imp 768 80
all 769
imp 770 80
+ 514 123
v n7
= 772 773
imp 774 80
all 775
imp 776 80
imp 777 80
imp 771 778
imp 779 80
imp 647 780
imp 781 80
imp 767 782
imp 783 80
= 17 420
imp 641 785
+ 514 108
= 787 677
imp 788 80
all 789
imp 790 80
imp 791 80
imp 445 792
imp 793 80
imp 647 794
imp 795 80
imp 786 796
imp 797 80
imp 641 286
= 7 677
imp 800 80
all 801
imp 802 80
* 420 17
+ 804 1
= 805 773
imp 806 80
imp 803 807
imp 808 80
imp 809 80
all 810
imp 811 80
imp 647 812
imp 813 80
imp 799 814
imp 815 80
imp 641 187
+ 511 1
= 818 677
imp 819 80
imp 803 820
imp 821 80
imp 822 80
all 823
imp 824 80
imp 647 825
imp 826 80
imp 817 827
imp 828 80
+ 123 108
s 830
+ 831 1
= 832 420
imp 833 80
all 834
imp 835 80
* 123 8
+ 837 545
+ 677 420
= 838 839
imp 840 80
imp 836 841
imp 842 80
imp 836 843
imp 829 844
imp 816 845
imp 798 846
imp 784 847
all 848
all 849
all 850
all 851
all 852
all 853
all 854
= 108 0
imp 856 80
= 17 8
hyp
= 1 677
imp 641 860
= 665 773
imp 862 80
all 863
imp 864 80
imp 865 80
imp 455 866
imp 867 80
imp 647 868
imp 869 80
imp 861 870
imp 871 80
imp 872 80
all 873
= 1 773
imp 286 875
v n8
= 297 877
imp 878 80
all 879
imp 880 80
imp 881 80
imp 296 882
imp 883 80
imp 292 884
imp 885 80
imp 876 886
imp 887 80
imp 888 80
all 889
imp 890 80
spec 312 420 859
spec 891 108 892
= 108 18
= 420 0
imp 895 860
= 212 677
imp 897 80
all 898
imp 899 80
+ 680 5
= 901 773
imp 902 80
all 903
imp 904 80
imp 905 80
imp 803 906
imp 907 80
imp 900 908
imp 909 80
imp 896 910
imp 911 80
imp 912 80
all 913
spec 891 123 892
= 123 545
s 18
+ 917 1
= 918 677
imp 919 80
all 920
imp 921 80
= 545 0
imp 895 923
= 7 773
imp 925 80
all 926
imp 927 80
* 677 830
+ 929 1
+ 877 773
= 930 931
imp 932 80
imp 928 933
imp 934 80
imp 935 80
all 936
imp 937 80
imp 900 938
imp 939 80
imp 924 940
imp 941 80
imp 895 641
* 677 420
+ 944 1
= 945 931
imp 946 80
imp 928 947
imp 948 80
imp 949 80
all 950
imp 951 80
imp 900 952
imp 953 80
imp 943 954
imp 955 80
= 677 0
imp 957 895
= 212 773
imp 959 80
all 960
imp 961 80
= 7 877
imp 963 80
all 964
imp 965 80
* 773 677
+ 967 1
v n9
+ 969 877
= 968 970
imp 971 80
imp 966 972
imp 973 80
imp 974 80
all 975
imp 976 80
imp 962 977
imp 978 80
imp 958 979
imp 980 80
imp 957 187
* 773 5
+ 983 1
= 984 970
imp 985 80
imp 966 986
imp 987 80
imp 988 80
all 989
imp 990 80
imp 962 991
imp 992 80
imp 982 993
imp 994 80
= 420 1
imp 995 996
imp 981 997
= 773 0
imp 999 286
= 212 877
imp 1001 80
all 1002
imp 1003 80
= 7 969
imp 1005 80
all 1006
imp 1007 80
* 877 17
+ 1009 1
v n10
+ 1011 969
= 1010 1012
imp 1013 80
imp 1008 1014
imp 1015 80
imp 1016 80
all 1017
imp 1018 80
imp 1004 1019
imp 1020 80
imp 1000 1021
imp 1022 80
imp 999 187
* 877 5
+ 1025 1
= 1026 1012
imp 1027 80
imp 1008 1028
imp 1029 80
imp 1030 80
all 1031
imp 1032 80
imp 1004 1033
imp 1034 80
imp 1024 1035
imp 1036 80
imp 1037 100
imp 1023 1038
all 1039
v n11
+ 1041 1011
= 388 1042
imp 1043 80
imp 386 1044
imp 1045 80
imp 1046 80
all 1047
imp 1048 80
imp 267 1049
imp 1050 80
imp 382 1051
imp 1052 80
= 748 1042
imp 1054 80
imp 386 1055
imp 1056 80
imp 1057 80
all 1058
imp 1059 80
imp 267 1060
imp 1061 80
imp 747 1062
imp 1063 80
imp 1064 100
imp 1053 1065
all 1066
all 1067
+ 773 677
spec 764 1069 859
spec 1068 420 1070
spec 1040 123 1071
spec 998 545 1072
mp 956 1073 859
* 420 545
+ 1075 8
= 1076 1069
imp 1077 80
imp 922 1078
imp 1079 80
= 830 0
imp 957 1081
+ 420 123
* 773 1083
+ 1084 1
= 1085 970
imp 1086 80
imp 966 1087
imp 1088 80
imp 1089 80
all 1090
imp 1091 80
imp 962 1092
imp 1093 80
imp 1082 1094
imp 1095 80
imp 935 1096
imp 988 1023
all 1098
= 247 1012
imp 1100 80
imp 246 1101
imp 1102 80
imp 1103 1053
all 1104
all 1105
spec 403 1069 859
spec 1106 420 1107
spec 1099 545 1108
spec 1097 8 1109
imp 895 261
* 677 108
+ 1112 1
= 1113 773
imp 1114 80
imp 928 1115
imp 1116 80
imp 1117 80
all 1118
imp 1119 80
imp 900 1120
imp 1121 80
imp 1111 1122
imp 1123 80
imp 895 856
* 677 123
+ 1126 1
= 1127 877
imp 1128 80
imp 928 1129
imp 1130 80
imp 1131 80
all 1132
imp 1133 80
imp 900 1134
imp 1135 80
imp 1125 1136
imp 1137 80
= 5 773
imp 895 1139
= 165 677
imp 1141 80
all 1142
imp 1143 80
+ 680 17
= 1145 877
imp 1146 80
all 1147
imp 1148 80
imp 1149 80
imp 1144 1150
imp 1151 80
imp 900 1152
imp 1153 80
imp 1140 1154
imp 1155 80
= 17 877
imp 957 1157
= 441 773
imp 1159 80
all 1160
imp 1161 80
* 773 1
+ 1163 108
= 1164 969
imp 1165 80
all 1166
imp 1167 80
imp 1168 80
imp 1162 1169
imp 1170 80
imp 962 1171
imp 1172 80
imp 1158 1173
imp 1174 80
imp 957 1139
= 165 773
imp 1177 80
all 1178
imp 1179 80
+ 1163 17
= 1181 877
imp 1182 80
all 1183
imp 1184 80
imp 1185 80
imp 1180 1186
imp 1187 80
imp 962 1188
imp 1189 80
imp 1176 1190
imp 1191 80
imp 957 641
* 773 420
+ 1194 1
= 1195 969
imp 1196 80
imp 966 1197
imp 1198 80
imp 1199 80
all 1200
imp 1201 80
imp 962 1202
imp 1203 80
imp 1193 1204
imp 1205 80
= 984 877
imp 1207 80
imp 966 1208
imp 1209 80
imp 1210 80
all 1211
imp 1212 80
imp 962 1213
imp 1214 80
imp 982 1215
imp 1216 80
s 545
+ 1218 1
= 1219 773
imp 1220 80
all 1221
imp 1222 80
* 677 124
+ 1224 18
= 1225 931
imp 1226 80
imp 1223 1227
imp 1228 80
imp 1223 1229
imp 1217 1230
imp 1206 1231
imp 1192 1232
imp 1175 1233
= 108 969
imp 999 1235
= 419 877
imp 1237 80
all 1238
imp 1239 80
* 877 1
+ 1241 123
= 1242 1011
imp 1243 80
all 1244
imp 1245 80
imp 1246 80
imp 1240 1247
imp 1248 80
imp 1004 1249
imp 1250 80
imp 1236 1251
imp 1252 80
imp 999 1157
= 441 877
imp 1255 80
all 1256
imp 1257 80
+ 1241 108
= 1259 969
imp 1260 80
all 1261
imp 1262 80
imp 1263 80
imp 1258 1264
imp 1265 80
imp 1004 1266
imp 1267 80
imp 1254 1268
imp 1269 80
= 1010 1011
imp 1271 80
imp 1008 1272
imp 1273 80
imp 1274 80
all 1275
imp 1276 80
imp 1004 1277
imp 1278 80
imp 1000 1279
imp 1280 80
= 1026 969
imp 1282 80
imp 1008 1283
imp 1284 80
imp 1285 80
all 1286
imp 1287 80
imp 1004 1288
imp 1289 80
imp 1024 1290
imp 1291 80
= 832 877
imp 1293 80
all 1294
imp 1295 80
* 773 8
+ 1297 545
= 1298 970
imp 1299 80
imp 1296 1300
imp 1301 80
imp 1296 1302
imp 1292 1303
imp 1281 1304
imp 1270 1305
imp 1253 1306
all 1307
= 877 0
= 123 1011
imp 1309 1310
= 212 969
imp 1312 80
all 1313
imp 1314 80
+ 421 1
= 1316 969
imp 1317 80
all 1318
imp 1319 80
* 969 1
+ 1321 420
= 1322 1041
imp 1323 80
all 1324
imp 1325 80
imp 1326 80
imp 1320 1327
imp 1328 80
imp 1315 1329
imp 1330 80
imp 1311 1331
imp 1332 80
= 17 969
imp 1309 1334
= 441 969
imp 1336 80
all 1337
imp 1338 80
+ 1321 108
= 1340 1011
imp 1341 80
all 1342
imp 1343 80
imp 1344 80
imp 1339 1345
imp 1346 80
imp 1315 1347
imp 1348 80
imp 1335 1349
imp 1350 80
imp 1309 286
= 7 1011
imp 1353 80
all 1354
imp 1355 80
* 969 17
+ 1357 1
= 1358 1041
imp 1359 80
imp 1356 1360
imp 1361 80
imp 1362 80
all 1363
imp 1364 80
imp 1315 1365
imp 1366 80
imp 1352 1367
imp 1368 80
imp 1309 187
* 969 5
+ 1371 1
= 1372 1011
imp 1373 80
imp 1356 1374
imp 1375 80
imp 1376 80
all 1377
imp 1378 80
imp 1315 1379
imp 1380 80
imp 1370 1381
imp 1382 80
+ 420 108
s 1384
+ 1385 1
= 1386 969
imp 1387 80
all 1388
imp 1389 80
* 877 8
+ 1391 129
= 1392 1012
imp 1393 80
imp 1390 1394
imp 1395 80
imp 1390 1396
imp 1383 1397
imp 1369 1398
imp 1351 1399
imp 1333 1400
all 1401
all 1402
= 969 0
= 108 1041
imp 1404 1405
= 212 1011
imp 1407 80
all 1408
imp 1409 80
= 419 1011
imp 1411 80
all 1412
imp 1413 80
* 1011 1
+ 1415 123
v n12
= 1416 1417
imp 1418 80
all 1419
imp 1420 80
imp 1421 80
imp 1414 1422
imp 1423 80
imp 1410 1424
imp 1425 80
imp 1406 1426
imp 1427 80
= 17 1011
imp 1404 1429
= 441 1011
imp 1431 80
all 1432
imp 1433 80
+ 1415 108
= 1435 1041
imp 1436 80
all 1437
imp 1438 80
imp 1439 80
imp 1434 1440
imp 1441 80
imp 1410 1442
imp 1443 80
imp 1430 1444
imp 1445 80
imp 1404 286
= 7 1041
imp 1448 80
all 1449
imp 1450 80
* 1011 17
+ 1452 1
= 1453 1417
imp 1454 80
imp 1451 1455
imp 1456 80
imp 1457 80
all 1458
imp 1459 80
imp 1410 1460
imp 1461 80
imp 1447 1462
imp 1463 80
imp 1404 187
* 1011 5
+ 1466 1
= 1467 1041
imp 1468 80
imp 1451 1469
imp 1470 80
imp 1471 80
all 1472
imp 1473 80
imp 1410 1474
imp 1475 80
imp 1465 1476
imp 1477 80
= 832 1011
imp 1479 80
all 1480
imp 1481 80
* 969 8
+ 1483 545
= 1484 1042
imp 1485 80
imp 1482 1486
imp 1487 80
imp 1482 1488
imp 1478 1489
imp 1464 1490
imp 1446 1491
imp 1428 1492
all 1493
all 1494
all 1495
= 108 1417
imp 641 1497
v n13
= 772 1499
imp 1500 80
all 1501
imp 1502 80
imp 1503 80
imp 771 1504
imp 1505 80
imp 647 1506
imp 1507 80
imp 1498 1508
imp 1509 80
= 17 1041
imp 641 1511
= 787 1417
imp 1513 80
all 1514
imp 1515 80
imp 1516 80
imp 445 1517
imp 1518 80
imp 647 1519
imp 1520 80
imp 1512 1521
imp 1522 80
= 805 1499
imp 1524 80
imp 803 1525
imp 1526 80
imp 1527 80
all 1528
imp 1529 80
imp 647 1530
imp 1531 80
imp 799 1532
imp 1533 80
= 818 1417
imp 1535 80
imp 803 1536
imp 1537 80
imp 1538 80
all 1539
imp 1540 80
imp 647 1541
imp 1542 80
imp 817 1543
imp 1544 80
+ 1417 1041
= 838 1546
imp 1547 80
imp 836 1548
imp 1549 80
imp 836 1550
imp 1545 1551
imp 1534 1552
imp 1523 1553
imp 1510 1554
all 1555
all 1556
all 1557
all 1558
= 108 1499
imp 641 1560
v n14
= 772 1562
imp 1563 80
all 1564
imp 1565 80
imp 1566 80
imp 771 1567
imp 1568 80
imp 647 1569
imp 1570 80
imp 1561 1571
imp 1572 80
= 805 1562
imp 1574 80
imp 803 1575
imp 1576 80
imp 1577 80
all 1578
imp 1579 80
imp 647 1580
imp 1581 80
imp 799 1582
imp 1583 80
+ 1499 420
= 838 1585
imp 1586 80
imp 836 1587
imp 1588 80
imp 836 1589
imp 829 1590
imp 1584 1591
imp 798 1592
imp 1573 1593
all 1594
all 1595
all 1596
all 1597
all 1598
spec 854 773 859
spec 1599 677 1600
spec 1559 420 1601
spec 1496 5 1602
spec 1403 1 1603
spec 1308 108 1604
spec 1234 17 1605
mp 1156 1606 859
mp 912 1607 859
mp 1138 1608 859
mp 1124 1609 859
mp 922 1610 859
mp 1080 1110 1611
mp 942 1074 1612
intro 1613
+ 5 0
+ 17 0
= 1616 25
= 1 5
= 680 773
imp 1619 80
all 1620
imp 1621 80
imp 187 1622
imp 1622 187
imp 1624 80
imp 1623 1625
imp 957 875
+ 1163 5
= 1628 877
imp 1629 80
all 1630
imp 1631 80
imp 1632 80
imp 928 1633
imp 1634 80
imp 962 1635
imp 1636 80
imp 1627 1637
imp 1638 80
= 1163 877
imp 1640 80
all 1641
imp 1642 80
imp 187 1643
imp 1643 187
imp 1645 80
imp 1644 1646
imp 1647 80
imp 1639 1648
= 1 877
imp 286 1650
= 297 969
imp 1652 80
all 1653
imp 1654 80
imp 1655 80
imp 296 1656
imp 1657 80
imp 292 1658
imp 1659 80
imp 1651 1660
imp 1661 80
= 67 969
imp 1663 80
all 1664
imp 1665 80
imp 187 1666
imp 1666 187
imp 1668 80
imp 1667 1669
imp 1670 80
imp 1662 1671
all 1672
spec 745 677 859
spec 1673 420 1674
spec 1649 1 1675
mp 912 1676 859
mp 1624 859 859
intro 1678
intro 1679
mp 1626 1677 1680
intro 1681
dne 1682
mp 1622 1683 859
refl 1
law 1685
subst 1618 1 0 1684 1686
refl 1615
law 1688
subst 1617 0 1 1687 1689
= 1 1616
add0 5
law 1692
subst 1691 1615 5 1693 1689
subst 462 1615 8 1690 1694
mp 1153 859 859
intro 1696
intro 1697
mp 1155 859 1698
intro 1699
dne 1700
= 0 420
imp 1702 80
= 2 677
imp 1704 80
all 1705
imp 1706 80
= 0 1
imp 1708 80
imp 1709 216
imp 93 1710
spec 206 0 859
spec 1711 420 1712
spec 93 420 859
mp 1707 1713 1714
refl 0
law 1716
subst 187 0 420 859 1717
mp 895 859 1718
intro 1719
mp 1703 1715 1720
mp 900 1701 1721
mp 1144 859 859
intro 1723
intro 1724
mp 1151 1722 1725
intro 1726
dne 1727
subst 928 5 8 1695 1728
mp 922 1614 1729
mp 916 859 1730
intro 1731
gen 1732
mp 914 915 1733
intro 1734
dne 1735
mp 894 859 1736
intro 1737
gen 1738
mp 874 893 1739
intro 1740
dne 1741
mp 858 859 1742
intro 1743
= 108 1
+ 0 0
= 1746 1
imp 856 187
= 212 123
imp 1749 80
all 1750
imp 1751 80
imp 460 80
all 1753
imp 1754 80
imp 1752 1755
imp 1756 80
imp 1748 1757
mp 1748 859 859
intro 1759
intro 1760
mp 1758 859 1761
intro 1762
dne 1763
mp 856 1764 859
subst 1618 1 0 1765 1686
subst 1617 0 1 1766 1689
+ 1 0
= 1746 1768
imp 856 286
= 143 677
imp 1771 80
imp 455 1772
imp 1773 80
imp 1774 80
all 1775
imp 1776 80
imp 1752 1777
imp 1778 80
imp 1770 1779
mp 1770 859 859
intro 1781
intro 1782
mp 1780 859 1783
intro 1784
dne 1785
mp 856 1786 859
refl 5
law 1788
subst 287 5 0 1787 1789
refl 1746
law 1791
subst 1769 0 5 1790 1792
subst 1747 1615 8 1767 1793
= 1 1746
add0 0
law 1796
subst 1795 1746 0 1797 1792
subst 1708 1746 8 1794 1798
imp 856 261
+ 446 1
= 1801 839
imp 1802 80
imp 455 1803
imp 1804 80
imp 1805 80
all 1806
imp 1807 80
imp 1752 1808
imp 1809 80
imp 1800 1810
mp 1800 859 859
intro 1812
intro 1813
mp 1811 859 1814
intro 1815
dne 1816
mp 856 1817 859
subst 1745 0 8 1799 1818
mp 858 859 1819
intro 1820
mp 857 1744 1821
intro 1822
dne 1823
intro 1824
intro 1825
intro 1826
gen 1827
gen 1828
gen 1829
intro 1830
gen 1831
gen 1832
gen 1833
intro 1834
mp 836 859 859
* 420 18
+ 1837 830
= 1838 1
+ 358 108
+ 360 17
+ 1840 1841
+ 804 123
+ 511 108
+ 1843 1844
= 1845 1
+ 677 1841
+ 773 1844
+ 773 1
= 1848 1849
imp 895 286
* 677 17
+ 1852 1
= 1853 773
imp 1854 80
imp 928 1855
imp 1856 80
imp 1857 80
all 1858
imp 1859 80
imp 900 1860
imp 1861 80
imp 1851 1862
imp 1863 80
imp 912 819
imp 1864 1865
imp 957 286
* 773 17
+ 1868 1
= 1869 877
imp 1870 80
imp 966 1871
imp 1872 80
imp 1873 80
all 1874
imp 1875 80
imp 962 1876
imp 1877 80
imp 1867 1878
imp 1879 80
+ 678 1
= 1881 773
imp 1639 1882
imp 1880 1883
all 1884
= 388 969
imp 1886 80
imp 386 1887
imp 1888 80
imp 1889 80
all 1890
imp 1891 80
imp 267 1892
imp 1893 80
imp 382 1894
imp 1895 80
imp 261 1650
= 269 969
imp 1898 80
all 1899
imp 1900 80
imp 1901 80
imp 246 1902
imp 1903 80
imp 267 1904
imp 1905 80
imp 1897 1906
imp 1907 80
= 247 877
imp 1908 1909
imp 1896 1910
all 1911
all 1912
spec 485 420 859
spec 1913 123 1914
spec 1885 1 1915
spec 1866 17 1916
mp 829 1917 859
mp 798 1918 859
refl 1847
law 1920
subst 1850 1841 420 1919 1921
+ 1 1844
= 1845 1923
= 1113 877
imp 1925 80
imp 928 1926
imp 1927 80
imp 1928 80
all 1929
imp 1930 80
imp 900 1931
imp 1932 80
imp 1111 1933
imp 1934 80
imp 895 875
= 901 877
imp 1937 80
all 1938
imp 1939 80
imp 1940 80
imp 803 1941
imp 1942 80
imp 900 1943
imp 1944 80
imp 1936 1945
imp 1946 80
imp 1947 806
imp 1935 1948
= 1869 969
imp 1950 80
imp 966 1951
imp 1952 80
imp 1953 80
all 1954
imp 1955 80
imp 962 1956
imp 1957 80
imp 1867 1958
imp 1959 80
imp 957 1650
= 1628 969
imp 1962 80
all 1963
imp 1964 80
imp 1965 80
imp 928 1966
imp 1967 80
imp 962 1968
imp 1969 80
imp 1961 1970
imp 1971 80
= 1881 877
imp 1972 1973
imp 1960 1974
all 1975
= 388 1011
imp 1977 80
imp 386 1978
imp 1979 80
imp 1980 80
all 1981
imp 1982 80
imp 267 1983
imp 1984 80
imp 382 1985
imp 1986 80
= 1 969
imp 261 1988
= 269 1011
imp 1990 80
all 1991
imp 1992 80
imp 1993 80
imp 246 1994
imp 1995 80
imp 267 1996
imp 1997 80
imp 1989 1998
imp 1999 80
= 247 969
imp 2000 2001
imp 1987 2002
all 2003
all 2004
spec 485 677 859
spec 2005 123 2006
spec 1976 5 2007
spec 1949 108 2008
mp 816 2009 859
mp 784 2010 859
refl 1842
law 2012
subst 1924 1840 677 2011 2013
subst 1846 1847 839 1922 2014
* 1 123
* 5 123
+ 2017 513
+ 2016 2018
= 1 1845
+ 2017 108
+ 2016 17
+ 2021 2022
* 17 420
+ 2024 123
* 5 420
+ 2026 108
+ 2025 2027
= 2028 1
+ 2016 513
+ 2017 2030
+ 2026 1
+ 2024 2032
+ 2024 1
+ 2026 2034
= 2033 2035
* 108 677
+ 2037 8
+ 2037 1
+ 5 2039
= 2038 2040
all 2041
spec 34 2017 859
spec 2042 2016 2043
spec 2036 513 2044
+ 108 2022
+ 2017 2046
+ 123 2027
+ 2024 2048
= 2049 2034
= 2048 1
+ 2016 545
+ 2026 830
= 2053 2032
+ 1 123
= 124 2055
spec 15 108 859
spec 2056 17 2057
refl 2052
law 2059
subst 2054 545 513 2058 2060
+ 123 2032
+ 2026 124
= 2062 2063
+ 420 8
+ 420 1
+ 5 2066
= 2065 2067
all 2068
spec 34 108 859
spec 2069 2016 2070
spec 2064 17 2071
subst 2051 2052 2030 2061 2072
refl 2047
law 2074
subst 2050 2046 2030 2073 2075
+ 2025 1
+ 2024 124
= 2077 2078
+ 2037 5
+ 2080 1
= 2081 2038
all 2082
spec 23 2017 859
spec 2083 108 2084
spec 2079 2022 2085
subst 2029 2047 2031 2076 2086
subst 2029 2031 2019 2045 2087
+ 2021 1841
+ 2025 1844
= 2090 2077
+ 1 108
= 1844 2092
* 1 420
= 514 2094
spec 63 123 859
spec 2095 1 2096
refl 1841
law 2098
subst 2093 360 2016 2097 2099
refl 2089
law 2101
subst 2091 1841 2022 2100 2102
= 1843 2055
spec 2095 5 2096
refl 1840
law 2106
subst 2104 358 2017 2105 2107
subst 1924 1840 2021 2108 2013
subst 1846 2089 2023 2103 2109
subst 1846 2023 2019 2088 2110
subst 2020 1842 2019 2111 2013
+ 2016 2017
+ 2113 513
+ 2026 2024
+ 2115 1
= 2116 2035
* 17 677
+ 2118 5
+ 2119 1
+ 2118 8
= 2120 2121
all 2122
spec 23 2016 859
spec 2123 2017 2124
spec 2117 513 2125
+ 2113 545
+ 2115 830
= 2128 2116
refl 2127
law 2130
subst 2129 545 513 2058 2131
+ 1 830
= 1838 2133
= 1837 1
* 123 13
+ 5 17
* 420 2137
= 2138 1
+ 360 358
+ 511 804
= 2141 1
+ 2016 358
+ 2026 804
= 2144 2032
refl 2143
law 2146
subst 2145 358 2017 2105 2147
+ 1 804
= 2141 2149
refl 2140
law 2151
subst 2150 360 2016 2097 2152
subst 2142 2143 2113 2148 2153
* 420 8
+ 511 514
= 2155 2156
* 677 8
+ 678 680
= 2158 2159
all 2160
spec 71 123 859
spec 2161 1 2162
spec 2157 5 2163
subst 2139 2140 2113 2154 2164
= 1837 514
= 25 42
spec 15 5 859
spec 2167 1 2168
refl 837
law 2170
subst 2166 8 13 2169 2171
subst 2135 2136 2113 2165 2172
refl 838
law 2174
subst 2134 837 2113 2173 2175
subst 1839 2127 2114 2132 2176
subst 1839 2114 2019 2126 2177
subst 1839 2019 1842 2112 2178
subst 1839 1842 839 2015 2179
mp 840 1836 2180
intro 2181
intro 2182
intro 2183
intro 2184
intro 2185
intro 2186
gen 2187
gen 2188
gen 2189
gen 2190
gen 2191
gen 2192
gen 2193
mp 855 1835 2194
intro 2195
imp 261 80
mp 396 859 859
intro 2198
intro 2199
mp 398 859 2200
intro 2201
dne 2202
= 0 17
imp 2204 80
= 2 108
imp 2206 80
all 2207
imp 2208 80
spec 1711 17 1712
spec 93 17 859
mp 2209 2210 2211
subst 187 0 17 859 1717
mp 261 859 2213
intro 2214
mp 2205 2212 2215
mp 267 2203 2216
= 143 420
imp 2218 80
imp 455 2219
imp 2220 80
imp 2221 80
all 2222
imp 2223 80
imp 1752 2224
imp 2225 80
imp 1770 2226
mp 2225 859 859
intro 2228
intro 2229
mp 2227 859 2230
intro 2231
dne 2232
= 0 108
imp 2234 80
= 2 123
imp 2236 80
all 2237
imp 2238 80
spec 1711 108 1712
spec 93 108 859
mp 2239 2240 2241
subst 187 0 108 859 1717
mp 856 859 2243
intro 2244
mp 2235 2242 2245
mp 1752 2233 2246
= 108 17
imp 2248 183
+ 446 5
= 2250 420
imp 2251 80
imp 651 2252
imp 2253 80
= 441 677
imp 2255 80
all 2256
imp 2257 80
* 420 123
+ 2259 17
= 2260 677
imp 2261 80
imp 2258 2262
imp 2263 80
* 420 108
+ 2265 1
= 2266 677
imp 2267 80
imp 803 2268
imp 2269 80
= 123 108
imp 2271 463
imp 2272 80
imp 2270 2273
imp 2264 2274
= 419 773
imp 2276 80
all 2277
imp 2278 80
+ 944 108
= 2280 773
imp 2281 80
imp 2279 2282
imp 2283 80
imp 1882 80
imp 928 2285
imp 2286 80
= 420 5
imp 1745 80
imp 2288 2289
imp 2290 80
imp 2287 2291
imp 2284 2292
all 2293
+ 967 17
= 2295 877
imp 2296 80
imp 1258 2297
imp 2298 80
= 677 5
imp 2300 463
imp 2301 80
imp 1210 2302
imp 2299 2303
all 2304
all 2305
* 877 108
+ 2307 17
= 2308 969
imp 2309 80
imp 1339 2310
imp 2311 80
imp 1285 465
imp 2312 2313
all 2314
all 2315
all 2316
= 447 1011
imp 2318 80
imp 445 2319
imp 2320 80
= 456 1011
imp 2322 80
imp 455 2323
imp 2324 80
imp 2325 465
imp 2321 2326
all 2327
all 2328
all 2329
all 2330
spec 472 420 859
spec 2331 123 2332
spec 2317 108 2333
spec 2306 5 2334
spec 2294 17 2335
spec 2275 1 2336
mp 2254 2337 859
mp 2221 2338 859
mp 2248 859 859
intro 2340
intro 2341
mp 2249 2339 2342
intro 2343
dne 2344
intro 2345
mp 2218 859 859
intro 2347
intro 2348
mp 2220 859 2349
intro 2350
dne 2351
mp 2218 2346 2352
intro 2353
mp 455 859 859
intro 2355
intro 2356
mp 2220 859 2357
intro 2358
dne 2359
mp 455 2354 2360
intro 2361
mp 2221 2362 859
mp 2248 859 2363
intro 2364
gen 2365
mp 2223 2247 2366
intro 2367
dne 2368
intro 2369
mp 389 859 859
intro 2371
intro 2372
mp 391 859 2373
intro 2374
dne 2375
mp 389 2370 2376
intro 2377
mp 386 859 859
intro 2379
intro 2380
mp 391 859 2381
intro 2382
dne 2383
mp 386 2378 2384
intro 2385
mp 392 2386 859
mp 37 859 2387
intro 2388
gen 2389
mp 394 2217 2390
intro 2391
dne 2392
mp 100 859 2393
intro 2394
mp 747 859 859
intro 2396
intro 2397
mp 758 859 2398
intro 2399
dne 2400
mp 261 2401 859
subst 1618 1 0 2402 1686
mp 382 859 859
intro 2404
intro 2405
mp 398 859 2406
intro 2407
dne 2408
mp 261 2409 859
subst 462 0 1 2403 2410
mp 100 859 2411
intro 2412
mp 2197 2395 2413
intro 2414
dne 2415
intro 2416
intro 2417
gen 2418
gen 2419
gen 2420
gen 2421
mp 765 2196 2422
intro 2423
+ 123 144
= 2425 343
imp 2426 80
all 2427
imp 2428 80
imp 2429 80
all 2430
imp 2431 80
+ 0 360
= 369 2433
imp 2434 80
all 2435
imp 2436 80
imp 2437 80
all 2438
imp 2439 80
imp 2440 331
spec 356 5 859
spec 2441 17 2442
+ 420 358
= 2444 361
imp 2445 80
all 2446
imp 2447 80
imp 2448 80
all 2449
imp 2450 80
+ 17 511
= 2452 524
imp 2453 80
all 2454
imp 2455 80
imp 2456 80
all 2457
imp 2458 80
imp 600 2459
all 2460
spec 380 5 859
spec 2461 1 2462
spec 378 17 2463
+ 420 360
= 369 2465
imp 2466 80
all 2467
imp 2468 80
imp 2469 80
all 2470
imp 2471 80
imp 280 2472
= 1 123
imp 286 2474
= 297 420
imp 2476 80
all 2477
imp 2478 80
imp 2479 80
imp 296 2480
imp 2481 80
imp 292 2482
imp 2483 80
imp 2475 2484
imp 2485 80
+ 677 268
= 342 2487
imp 2488 80
all 2489
imp 2490 80
imp 2491 80
all 2492
imp 2493 80
imp 2486 2494
all 2495
spec 497 17 859
spec 2496 5 2497
spec 2473 1 2498
mp 308 2499 859
mp 494 2464 2500
subst 2451 1 0 859 2501
mp 2432 2443 2502
intro 2503
mp 738 859 2504
= 269 0
imp 2506 80
all 2507
imp 2508 80
imp 2509 80
imp 246 2510
imp 2511 80
imp 267 2512
imp 2513 80
imp 747 2514
imp 2515 80
imp 2516 80
all 2517
imp 730 80
all 2519
imp 2520 80
spec 312 0 859
spec 2521 5 2522
+ 360 5
= 2524 0
imp 2525 80
all 2526
imp 2527 80
imp 2528 80
imp 386 2529
imp 2530 80
imp 1752 2531
imp 2532 80
imp 1748 2533
imp 2534 80
imp 2535 187
spec 732 17 859
spec 2536 1 2537
mp 2516 2538 859
= 2444 2433
imp 2540 80
all 2541
imp 2542 80
imp 2543 80
all 2544
imp 2545 80
imp 2546 100
imp 100 2546
imp 2548 80
imp 2547 2549
= 17 123
imp 856 2551
= 441 123
imp 2553 80
all 2554
imp 2555 80
+ 360 108
= 2557 420
imp 2558 80
all 2559
imp 2560 80
imp 2561 80
imp 2556 2562
imp 2563 80
imp 1752 2564
imp 2565 80
imp 2552 2566
imp 2567 80
+ 677 511
+ 0 514
= 2569 2570
imp 2571 80
all 2572
imp 2573 80
imp 2574 80
all 2575
imp 2576 80
imp 2577 462
imp 462 2577
imp 2579 80
imp 2578 2580
imp 2581 80
imp 2535 2582
imp 2568 2583
= 5 420
imp 641 2585
= 652 677
imp 2587 80
all 2588
imp 2589 80
imp 2590 80
imp 651 2591
imp 2592 80
imp 647 2593
imp 2594 80
imp 2586 2595
imp 2596 80
= 665 0
imp 2598 80
all 2599
imp 2600 80
imp 2601 80
imp 455 2602
imp 2603 80
imp 647 2604
imp 2605 80
imp 817 2606
imp 2607 80
+ 773 678
+ 0 680
= 2609 2610
imp 2611 80
all 2612
imp 2613 80
imp 2614 80
all 2615
imp 2616 80
imp 2617 100
imp 100 2617
imp 2619 80
imp 2618 2620
imp 2621 80
imp 2608 2622
imp 2597 2623
all 2624
= 5 677
imp 895 2626
= 1145 773
imp 2628 80
all 2629
imp 2630 80
imp 2631 80
imp 1144 2632
imp 2633 80
imp 900 2634
imp 2635 80
imp 2627 2636
imp 2637 80
imp 895 287
= 901 108
imp 2640 80
all 2641
imp 2642 80
imp 2643 80
imp 803 2644
imp 2645 80
imp 900 2646
imp 2647 80
imp 2639 2648
imp 2649 80
+ 877 983
+ 123 1163
= 2651 2652
imp 2653 80
all 2654
imp 2655 80
imp 2656 80
all 2657
imp 2658 80
imp 2659 100
imp 100 2659
imp 2661 80
imp 2660 2662
imp 2663 80
imp 2650 2664
imp 2638 2665
all 2666
all 2667
imp 957 642
= 1181 123
imp 2670 80
all 2671
imp 2672 80
imp 2673 80
imp 1180 2674
imp 2675 80
imp 962 2676
imp 2677 80
imp 2669 2678
imp 2679 80
imp 957 287
= 1628 108
imp 2682 80
all 2683
imp 2684 80
imp 2685 80
imp 928 2686
imp 2687 80
imp 962 2688
imp 2689 80
imp 2681 2690
imp 2691 80
+ 420 1025
+ 123 1241
= 2693 2694
imp 2695 80
all 2696
imp 2697 80
imp 2698 80
all 2699
imp 2700 80
imp 2701 100
imp 100 2701
imp 2703 80
imp 2702 2704
imp 2705 80
imp 2692 2706
imp 2680 2707
all 2708
all 2709
all 2710
spec 699 17 859
spec 2711 108 2712
spec 2668 0 2713
spec 2625 5 2714
spec 2584 1 2715
mp 713 2716 859
mp 2516 2717 859
mp 2547 859 859
intro 2719
intro 2720
mp 2550 2718 2721
intro 2722
dne 2723
= 268 123
imp 2725 80
all 2726
imp 2727 80
= 360 5
imp 2729 80
all 2730
imp 2731 80
= 2452 2570
imp 2733 80
all 2734
imp 2735 80
imp 2736 80
all 2737
imp 2738 80
imp 2732 2739
spec 543 17 859
spec 2740 108 2741
mp 2728 2742 859
mp 2546 2724 2743
subst 462 1 0 2539 2744
mp 286 859 2745
intro 2746
gen 2747
mp 2518 2523 2748
intro 2749
dne 2750
intro 2751
mp 739 2505 2752
intro 2753
intro 2754
gen 2755
gen 2756
gen 2757
mp 746 2424 2758
intro 2759
= 0 0
imp 286 2761
+ 67 0
= 2763 0
imp 2764 80
all 2765
imp 2766 80
imp 2767 80
imp 292 2768
imp 2769 80
imp 292 2770
imp 2771 80
imp 2762 2772
imp 2773 80
= 702 0
imp 2775 80
all 2776
imp 2777 80
imp 2778 80
imp 585 2779
imp 2780 80
imp 267 2781
imp 2782 80
imp 382 2783
imp 2784 80
imp 2516 100
imp 2785 2786
= 165 123
imp 2788 80
all 2789
imp 2790 80
= 1841 0
imp 2792 80
all 2793
imp 2794 80
imp 2795 80
imp 2791 2796
imp 2797 80
imp 1752 2798
imp 2799 80
imp 1770 2800
imp 2801 80
imp 2535 100
imp 2802 2803
all 2804
all 2787
all 2806
spec 718 0 859
spec 2807 5 2808
spec 2805 1 2809
spec 2787 0 2810
mp 730 2811 859
intro 1717
mp 2762 859 2813
mp 292 859 859
* 5 0
+ 2816 0
= 2817 0
spec 2765 0 859
* 17 0
+ 2820 0
= 2821 1
= 2821 1768
mul0 5
law 2824
refl 2817
law 2826
subst 2823 2816 0 2825 2827
subst 2822 1746 0 1797 2828
mp 2818 2819 2829
intro 2830
mp 2767 2815 2831
intro 2832
intro 2833
mp 2771 2814 2834
intro 2835
mp 2774 2812 2836
intro 2837
gen 2838
gen 2839
mp 733 2760 2840
intro 2841
imp 2556 704
imp 2843 80
= 1841 420
imp 2845 80
all 2846
imp 2847 80
imp 2848 80
imp 2791 2849
imp 2850 80
imp 445 2846
imp 2852 80
imp 2248 80
imp 100 2854
= 1840 420
imp 2856 80
imp 771 2857
imp 2858 80
= 1316 677
imp 2860 80
all 2861
imp 2862 80
= 1843 677
imp 2864 80
imp 2863 2865
imp 2866 80
= 123 1
imp 2868 80
imp 37 2869
imp 2870 80
imp 822 2871
imp 2867 2872
s 677
+ 2874 1
= 2875 773
imp 2876 80
all 2877
imp 2878 80
+ 1112 420
= 2880 773
imp 2881 80
imp 2879 2882
imp 2883 80
imp 996 80
imp 461 2885
imp 2886 80
imp 2287 2887
imp 2884 2888
all 2889
* 773 123
+ 2891 17
= 2892 877
imp 2893 80
imp 1258 2894
imp 2895 80
= 123 5
imp 2897 463
imp 2898 80
imp 1210 2899
imp 2896 2900
all 2901
all 2902
spec 2317 5 2333
spec 2903 108 2904
spec 2890 1 2905
spec 2873 17 2906
mp 2859 2907 859
mp 2853 2908 859
mp 2855 2909 2342
intro 2910
dne 2911
intro 2912
mp 445 859 859
mp 2845 2914 859
intro 2915
mp 2853 2913 2916
mp 2248 859 2917
intro 2918
gen 2919
mp 2847 859 2920
intro 2921
dne 2922
intro 2923
mp 2848 859 859
intro 2925
intro 2926
mp 2850 859 2927
intro 2928
dne 2929
mp 2848 2924 2930
intro 2931
mp 2791 859 859
intro 2933
intro 2934
mp 2850 859 2935
intro 2936
dne 2937
mp 2791 2932 2938
intro 2939
= 5 123
imp 856 2941
imp 1752 2851
imp 2943 80
imp 2942 2944
mp 2943 859 859
intro 2946
intro 2947
mp 2945 859 2948
intro 2949
dne 2950
mp 1752 2951 2246
mp 2851 2940 2952
intro 2953
mp 2556 859 859
mp 703 2955 859
intro 2956
mp 2844 2954 2957
mp 37 859 2958
intro 2959
gen 2960
mp 705 859 2961
intro 2962
dne 2963
intro 2964
mp 706 859 859
intro 2966
intro 2967
mp 708 859 2968
intro 2969
dne 2970
mp 706 2965 2971
intro 2972
mp 585 859 859
intro 2974
intro 2975
mp 708 859 2976
intro 2977
dne 2978
mp 585 2973 2979
intro 2980
mp 710 859 859
intro 2982
intro 2983
mp 712 859 2984
intro 2985
dne 2986
mp 267 2987 2216
mp 709 2981 2988
mp 100 859 2989
intro 2990
mp 263 859 859
intro 2992
intro 2993
mp 279 859 2994
intro 2995
dne 2996
mp 261 2997 859
subst 1618 1 108 2998 1686
mp 701 859 859
intro 3000
intro 3001
mp 712 859 3002
intro 3003
dne 3004
mp 261 3005 859
subst 462 108 1 2999 3006
mp 100 859 3007
intro 3008
mp 2197 2991 3009
intro 3010
dne 3011
intro 3012
intro 3013
gen 3014
gen 3015
gen 3016
gen 3017
mp 719 2842 3018
intro 3019
imp 641 80
+ 108 678
+ 17 680
= 3022 3023
imp 3024 80
all 3025
imp 3026 80
imp 3027 80
all 3028
imp 3029 80
+ 123 983
+ 17 1163
= 3031 3032
imp 3033 80
all 3034
imp 3035 80
imp 3036 80
all 3037
imp 3038 80
imp 803 462
imp 2258 3040
imp 3039 3041
+ 108 1025
+ 17 1241
= 3043 3044
imp 3045 80
all 3046
imp 3047 80
imp 3048 80
all 3049
imp 3050 80
imp 928 100
imp 1180 3052
imp 3051 3053
all 3054
spec 590 123 859
spec 3055 5 3056
spec 3042 1 3057
= 679 3023
imp 3059 80
all 3060
imp 3061 80
imp 3062 80
all 3063
imp 3064 80
+ 420 680
= 3022 3066
imp 3067 80
all 3068
imp 3069 80
imp 3070 80
all 3071
imp 3072 80
+ 677 1163
= 3031 3074
imp 3075 80
all 3076
imp 3077 80
imp 3078 80
all 3079
imp 3080 80
+ 677 983
= 3082 3032
imp 3083 80
all 3084
imp 3085 80
imp 3086 80
all 3087
imp 3088 80
imp 3089 3039
imp 3081 3090
+ 108 1241
= 2693 3092
imp 3093 80
all 3094
imp 3095 80
imp 3096 80
all 3097
imp 3098 80
= 2693 3044
imp 3100 80
all 3101
imp 3102 80
imp 3103 80
all 3104
imp 3105 80
imp 3051 3106
imp 3099 3107
all 3108
+ 123 1371
+ 108 1321
= 3110 3111
imp 3112 80
all 3113
imp 3114 80
imp 3115 80
all 3116
imp 3117 80
+ 108 1371
+ 17 1321
= 3119 3120
imp 3121 80
all 3122
imp 3123 80
imp 3124 80
all 3125
imp 3126 80
= 3110 3120
imp 3128 80
all 3129
imp 3130 80
imp 3131 80
all 3132
imp 3133 80
imp 3127 3134
imp 3118 3135
all 3136
all 3137
spec 612 123 859
spec 3138 5 3139
spec 3109 108 3140
spec 3091 1 3141
imp 895 2474
= 901 420
imp 3144 80
all 3145
imp 3146 80
imp 3147 80
imp 803 3148
imp 3149 80
imp 900 3150
imp 3151 80
imp 3143 3152
imp 3153 80
+ 17 983
= 3155 3074
imp 3156 80
all 3157
imp 3158 80
imp 3159 80
all 3160
imp 3161 80
imp 3154 3162
= 1 420
imp 286 3164
= 297 677
imp 3166 80
all 3167
imp 3168 80
imp 3169 80
imp 296 3170
imp 3171 80
imp 292 3172
imp 3173 80
imp 3165 3174
imp 3175 80
+ 773 268
= 342 3177
imp 3178 80
all 3179
imp 3180 80
imp 3181 80
all 3182
imp 3183 80
imp 3176 3184
all 3185
spec 497 108 859
spec 3186 123 3187
spec 3163 5 3188
mp 663 3189 859
mp 3073 3142 3190
+ 123 678
= 3192 3023
imp 3193 80
all 3194
imp 3195 80
imp 3196 80
all 3197
imp 3198 80
+ 420 1163
= 3082 3200
imp 3201 80
all 3202
imp 3203 80
imp 3204 80
all 3205
imp 3206 80
+ 420 983
= 3208 3032
imp 3209 80
all 3210
imp 3211 80
imp 3212 80
all 3213
imp 3214 80
imp 3215 3089
imp 3207 3216
+ 773 1025
= 3218 3092
imp 3219 80
all 3220
imp 3221 80
imp 3222 80
all 3223
imp 3224 80
= 3218 3044
imp 3226 80
all 3227
imp 3228 80
imp 3229 80
all 3230
imp 3231 80
imp 3051 3232
imp 3225 3233
all 3234
spec 3138 108 3139
spec 3235 17 3236
spec 3217 1 3237
mp 688 3238 859
+ 17 678
= 3240 681
imp 3241 80
all 3242
imp 3243 80
imp 3244 80
all 3245
imp 3246 80
+ 108 983
= 3248 3032
imp 3249 80
all 3250
imp 3251 80
imp 3252 80
all 3253
imp 3254 80
+ 108 1163
= 3155 3256
imp 3257 80
all 3258
imp 3259 80
imp 3260 80
all 3261
imp 3262 80
imp 3255 3263
+ 17 1025
= 3265 3092
imp 3266 80
all 3267
imp 3268 80
imp 3269 80
all 3270
imp 3271 80
imp 3051 3272
all 3273
spec 380 123 859
spec 3274 1 3275
spec 3264 17 3276
imp 895 262
= 901 123
imp 3279 80
all 3280
imp 3281 80
imp 3282 80
imp 803 3283
imp 3284 80
imp 900 3285
imp 3286 80
imp 3278 3287
imp 3288 80
= 3155 3200
imp 3290 80
all 3291
imp 3292 80
imp 3293 80
all 3294
imp 3295 80
imp 3289 3296
spec 2496 123 2497
spec 3297 1 3298
mp 676 3299 859
mp 3247 3277 3300
mp 3199 3239 3301
mp 3065 3191 3302
mp 3030 3058 3303
mp 660 859 859
intro 3305
intro 3306
mp 662 859 3307
intro 3308
dne 3309
= 0 123
imp 3311 80
= 2 420
imp 3313 80
all 3314
imp 3315 80
spec 1711 123 1712
spec 93 123 859
mp 3316 3317 3318
subst 187 0 123 859 1717
mp 641 859 3320
intro 3321
mp 3312 3319 3322
mp 647 3310 3323
mp 651 859 859
intro 3325
intro 3326
mp 658 3324 3327
intro 3328
dne 3329
mp 651 3304 3330
mp 673 859 859
intro 3332
intro 3333
mp 675 859 3334
intro 3335
dne 3336
mp 647 3337 3323
mp 671 3338 2357
intro 3339
dne 3340
mp 455 3331 3341
mp 100 859 3342
intro 3343
mp 664 859 859
intro 3345
intro 3346
mp 675 859 3347
intro 3348
dne 3349
mp 641 3350 859
subst 1618 1 17 3351 1686
+ 420 624
+ 123 48
= 3353 3354
imp 3355 80
all 3356
imp 3357 80
imp 3358 80
all 3359
imp 3360 80
imp 3361 2248
imp 2248 3361
imp 3363 80
imp 3362 3364
+ 677 624
= 3366 626
imp 3367 80
all 3368
imp 3369 80
imp 3370 80
all 3371
imp 3372 80
imp 3373 2868
imp 2868 3373
imp 3375 80
imp 3374 3376
imp 3377 80
spec 639 108 859
spec 3378 17 3379
mp 3362 859 859
intro 3381
intro 3382
mp 3365 3380 3383
intro 3384
dne 3385
+ 677 66
+ 420 67
= 3387 3388
imp 3389 80
all 3390
imp 3391 80
imp 3392 80
all 3393
imp 3394 80
subst 3395 123 0 859 859
mp 3361 3386 3396
subst 2868 17 1 3352 3397
mp 643 859 859
intro 3399
intro 3400
mp 662 859 3401
intro 3402
dne 3403
mp 641 3404 859
subst 462 108 1 3398 3405
mp 100 859 3406
intro 3407
mp 3021 3344 3408
intro 3409
dne 3410
intro 3411
mp 689 859 3412
= 3022 681
imp 3414 80
all 3415
imp 3416 80
imp 3417 80
all 3418
imp 3419 80
+ 108 680
= 679 3421
imp 3422 80
all 3423
imp 3424 80
imp 3425 80
all 3426
imp 3427 80
= 3082 2652
imp 3429 80
all 3430
imp 3431 80
imp 3432 80
all 3433
imp 3434 80
imp 3039 3089
imp 3435 3436
spec 3235 5 3236
spec 3437 17 3438
= 3155 2652
imp 3440 80
all 3441
imp 3442 80
imp 3443 80
all 3444
imp 3445 80
imp 3039 3446
spec 3274 5 3275
spec 3447 108 3448
mp 3073 3449 3190
mp 3428 3439 3450
subst 287 5 1 859 1789
subst 3296 1 5 3452 3300
mp 3420 3451 3453
intro 3454
mp 690 3413 3455
intro 3456
intro 3457
intro 3458
gen 3459
gen 3460
gen 3461
gen 3462
gen 3463
mp 700 3020 3464
intro 3465
* 0 17
+ 123 3467
= 3468 1
= 625 1
add0 17
law 3471
= 625 109
spec 49 1 859
refl 626
law 3475
subst 3473 48 0 3474 3476
subst 3470 1616 17 3472 3477
subst 3469 626 17 3478 859
= 1 3468
+ 108 0
add0 108
law 3482
= 3468 124
spec 49 5 859
refl 625
law 3486
subst 3484 624 0 3485 3487
subst 3469 3481 108 3483 3488
subst 3480 625 108 3489 3487
subst 2868 625 17 3479 3490
mp 2248 859 3491
intro 3492
gen 3493
mp 629 859 3494
intro 3495
dne 3496
mp 37 859 3497
intro 3498
gen 3499
mp 632 859 3500
intro 3501
dne 3502
intro 3503
mp 634 859 3504
+ 123 624
= 3506 626
imp 3507 80
all 3508
imp 3509 80
imp 3510 80
all 3511
imp 3512 80
+ 17 624
= 3514 626
imp 3515 80
all 3516
imp 3517 80
imp 3518 80
all 3519
imp 3520 80
spec 622 0 859
spec 3521 5 3522
subst 3513 5 1 859 3523
intro 3524
mp 635 3505 3525
intro 3526
gen 3527
gen 3528
mp 640 3466 3529
intro 3530
+ 5 2820
+ 5 67
= 3532 3533
imp 3534 80
all 3535
imp 3536 80
spec 619 0 859
+ 1 2816
= 3539 3539
spec 3535 0 859
refl 3539
law 3542
mp 3540 3541 3543
intro 3544
mp 3537 3538 3545
intro 3546
gen 3547
gen 3548
mp 623 3531 3549
intro 3550
= 3208 2652
imp 3552 80
all 3553
imp 3554 80
imp 3555 80
all 3556
+ 420 1241
= 3218 3558
imp 3559 80
all 3560
imp 3561 80
imp 3562 80
all 3563
imp 3564 80
+ 877 1371
+ 677 1321
= 3566 3567
imp 3568 80
all 3569
imp 3570 80
imp 3571 80
all 3572
imp 3573 80
* 877 129
+ 773 3575
= 3576 3558
imp 3577 80
all 3578
imp 3579 80
spec 3572 131 859
* 773 131
+ 677 3582
* 773 25
+ 123 3584
= 3583 3585
spec 3578 25 859
= 3576 1
* 773 108
+ 677 3589
+ 3590 983
* 877 123
+ 773 3592
+ 3593 1009
= 3594 1
+ 420 1868
+ 3596 983
+ 677 2307
+ 3598 1009
= 3599 1
+ 3208 1868
+ 677 1009
+ 3602 2307
= 3603 1
+ 2652 1868
+ 2693 2307
= 3606 1
* 1 773
* 17 773
+ 3609 123
+ 3608 3610
* 877 131
+ 420 3612
= 1 3613
= 3613 1
+ 3608 3609
+ 123 3616
* 5 877
* 108 877
+ 3618 3619
+ 420 3620
= 3621 1
+ 123 3609
+ 3608 3623
+ 420 3619
+ 3618 3625
+ 3618 1
= 3626 3627
+ 1 420
= 2066 3629
spec 15 123 859
spec 3630 3609 3631
refl 3624
law 3633
subst 3628 3623 3610 3632 3634
+ 420 3627
+ 3618 2066
= 3636 3637
+ 677 8
+ 677 1
+ 5 3640
= 3639 3641
all 3642
spec 34 123 859
spec 3643 3608 3644
spec 3638 3609 3645
subst 3622 3624 3611 3635 3646
= 3613 2066
= 3612 1
* 773 42
* 877 572
= 3651 1
+ 1163 1868
+ 1025 2307
= 3654 1
+ 3608 1868
+ 3618 2307
= 3657 3627
* 1 877
= 1241 3659
spec 63 773 859
spec 3660 17 3661
refl 3656
law 3663
subst 3658 1868 3609 3662 3664
+ 1 2307
= 3654 3666
spec 3660 1 3661
refl 3653
law 3669
subst 3667 1163 3608 3668 3670
subst 3655 3656 3616 3665 3671
+ 1025 1241
= 1391 3673
+ 1371 1321
= 1483 3675
all 3676
spec 71 773 859
spec 3677 1 3678
spec 3674 17 3679
subst 3652 3653 3616 3672 3680
= 3612 1241
= 109 2092
spec 15 17 859
spec 3683 1 3684
refl 3584
law 3686
subst 3682 25 42 3685 3687
subst 3649 3650 3616 3681 3688
refl 3585
law 3690
subst 3648 3584 3616 3689 3691
subst 3615 3617 3611 3647 3692
subst 3614 3585 3611 3693 3691
+ 3608 123
+ 3695 3609
+ 3618 420
+ 3697 3619
= 3698 1
+ 3697 1
= 3700 3637
* 17 969
+ 3702 5
+ 3703 1
+ 3702 8
= 3704 3705
all 3706
spec 23 3608 859
spec 3707 123 3708
spec 3701 3609 3709
subst 3699 3624 3611 3635 3710
+ 3695 1868
+ 3697 2307
= 3713 3700
refl 3712
law 3715
subst 3714 1868 3609 3662 3716
= 3606 3666
= 2693 1
+ 123 3608
spec 3630 3608 3631
= 2693 2066
refl 2652
law 3723
subst 3722 1163 3608 3668 3724
subst 3719 3720 3695 3721 3725
refl 3605
law 3727
subst 3718 2652 3695 3726 3728
subst 3607 3712 3696 3717 3729
subst 3607 3696 3611 3711 3730
subst 3607 3611 3585 3694 3731
= 3603 3666
refl 3601
law 3734
subst 3733 3208 2652 859 3735
subst 3604 3605 3585 3732 3736
* 5 773
+ 3609 420
+ 3738 3739
= 1 3603
+ 3738 420
+ 3742 3609
* 17 877
+ 3744 677
+ 3745 3619
= 3746 1
+ 420 3609
+ 3738 3748
+ 677 3619
+ 3744 3750
+ 3744 1
= 3751 3752
+ 1 677
= 3640 3754
spec 15 420 859
spec 3755 3609 3756
refl 3749
law 3758
subst 3753 3748 3739 3757 3759
+ 3745 1
+ 3744 3640
= 3761 3762
* 108 969
+ 3764 5
+ 3765 1
+ 3764 8
= 3766 3767
all 3768
spec 23 3738 859
spec 3769 420 3770
spec 3763 3609 3771
subst 3747 3749 3740 3760 3772
+ 3742 1868
+ 3745 2307
= 3775 3761
refl 3774
law 3777
subst 3776 1868 3609 3662 3778
= 3602 1
+ 420 3738
spec 3755 3738 3756
= 3602 3640
spec 3660 5 3661
refl 3208
law 3785
subst 3783 983 3738 3784 3786
subst 3780 3781 3742 3782 3787
subst 3733 3208 3742 3788 3735
subst 3604 3774 3743 3779 3789
subst 3604 3743 3740 3773 3790
subst 3741 3601 3740 3791 3735
+ 3739 3738
+ 3619 677
+ 3794 3744
= 3795 1
+ 3609 3742
+ 3619 3752
+ 3619 1
+ 3744 3799
= 3798 3800
* 123 969
+ 3802 8
+ 3802 1
+ 5 3804
= 3803 3805
all 3806
spec 34 3609 859
spec 3807 3738 3808
spec 3801 420 3809
+ 3609 3781
+ 677 3744
+ 3619 3812
= 3813 3799
refl 3811
law 3815
subst 3814 3781 3742 3782 3816
+ 3794 1
+ 3619 3640
= 3818 3819
+ 3802 5
+ 3821 1
= 3822 3803
all 3823
spec 23 3609 859
spec 3824 420 3825
spec 3820 3738 3826
subst 3796 3811 3797 3817 3827
subst 3796 3797 3740 3810 3828
+ 3739 983
+ 3794 1009
= 3831 3818
refl 3830
law 3833
subst 3832 983 3738 3784 3834
+ 1 1009
= 3599 3836
= 3598 1
= 3598 3640
refl 3596
law 3840
subst 3839 1868 3609 3662 3841
subst 3838 3748 3739 3757 3842
refl 3597
law 3844
subst 3837 3596 3739 3843 3845
subst 3600 3830 3793 3835 3846
subst 3600 3793 3740 3829 3847
subst 3600 3740 3601 3792 3848
subst 3600 3601 3585 3737 3849
= 3594 3836
refl 3591
law 3852
subst 3851 3590 3596 859 3853
subst 3595 3597 3585 3850 3854
* 108 773
+ 3856 677
+ 3738 3857
= 1 3594
+ 3857 3738
* 123 877
+ 3861 773
+ 3862 3744
= 3863 1
+ 3738 677
+ 3856 3865
+ 3861 3752
+ 3861 1
+ 3744 3868
= 3867 3869
* 420 969
+ 3871 8
+ 3871 1
+ 5 3873
= 3872 3874
all 3875
spec 34 3856 859
spec 3876 3738 3877
spec 3870 677 3878
+ 677 3738
+ 3856 3880
+ 773 3744
+ 3861 3882
= 3883 3868
+ 1 773
= 1849 3885
spec 15 677 859
spec 3886 3738 3887
refl 3881
law 3889
subst 3884 3880 3865 3888 3890
+ 3862 1
+ 3861 1849
= 3892 3893
+ 3871 5
+ 3895 1
= 3896 3872
all 3897
spec 23 3856 859
spec 3898 677 3899
spec 3894 3738 3900
subst 3864 3881 3866 3891 3901
subst 3864 3866 3858 3879 3902
+ 3857 983
+ 3862 1009
= 3905 3892
refl 3904
law 3907
subst 3906 983 3738 3784 3908
= 3593 1
+ 677 3856
spec 3886 3856 3887
= 3593 1849
spec 3660 108 3661
refl 3590
law 3915
subst 3913 3589 3856 3914 3916
subst 3910 3911 3857 3912 3917
subst 3851 3590 3857 3918 3853
subst 3595 3904 3860 3909 3919
subst 3595 3860 3858 3903 3920
subst 3859 3591 3858 3921 3853
+ 3738 3856
+ 677 3923
+ 3744 3861
+ 773 3925
= 3926 1
+ 3738 3911
+ 773 3861
+ 3744 3929
= 3930 3752
refl 3928
law 3932
subst 3931 3911 3857 3912 3933
+ 773 3752
+ 3744 1849
= 3935 3936
+ 877 8
+ 877 1
+ 5 3939
= 3938 3940
all 3941
spec 34 677 859
spec 3942 3738 3943
spec 3937 3856 3944
subst 3927 3928 3858 3934 3945
= 3576 1849
= 3575 1
* 773 572
* 877 510
= 3950 1
+ 983 3589
+ 1009 3592
= 3953 1
+ 3738 3589
+ 3744 3592
= 3956 3752
refl 3955
law 3958
subst 3957 3589 3856 3914 3959
+ 1 3592
= 3953 3961
refl 3952
law 3963
subst 3962 983 3738 3784 3964
subst 3954 3955 3923 3960 3965
* 877 25
+ 1009 1241
= 3967 3968
spec 3677 5 3678
spec 3969 108 3970
subst 3951 3952 3923 3966 3971
= 3575 1241
spec 2056 5 2057
refl 3582
law 3975
subst 3973 131 572 3974 3976
subst 3948 3949 3923 3972 3977
refl 3583
law 3979
subst 3947 3582 3923 3978 3980
subst 3588 3924 3858 3946 3981
subst 3588 3858 3591 3922 3982
subst 3588 3591 3585 3855 3983
mp 3586 3587 3984
intro 3985
mp 3580 3581 3986
intro 3987
mp 3574 859 3988
intro 3989
gen 3990
mp 3554 859 3991
intro 3992
dne 3993
mp 3565 859 3994
intro 3995
gen 3996
mp 3557 859 3997
intro 3998
dne 3999
mp 3435 859 4000
intro 4001
gen 4002
mp 527 859 4003
intro 4004
dne 4005
mp 3428 859 4006
intro 4007
gen 4008
mp 530 859 4009
intro 4010
dne 4011
intro 4012
intro 4013
gen 4014
gen 4015
gen 4016
gen 4017
mp 613 3551 4018
intro 4019
= 8 108
imp 4021 80
all 4022
imp 4023 80
imp 4024 462
imp 117 4025
spec 210 5 859
spec 4026 1 4027
+ 5 123
= 441 4029
imp 4030 80
all 4031
imp 4032 80
imp 4033 117
imp 607 4034
+ 5 420
= 165 4036
imp 4037 80
all 4038
imp 4039 80
imp 4040 104
imp 3030 4041
all 4042
spec 580 17 859
spec 4043 5 4044
spec 4035 1 4045
mp 368 4046 859
= 109 572
imp 4048 80
all 4049
imp 4050 80
= 124 5
imp 4052 80
all 4053
imp 4054 80
= 441 5
imp 4056 80
all 4057
imp 4058 80
imp 4055 4059
imp 2556 4060
= 419 17
imp 4062 80
all 4063
imp 4064 80
= 419 5
imp 4066 80
all 4067
imp 4068 80
imp 104 4069
imp 4065 4070
all 4071
spec 121 6 859
spec 4072 17 4073
spec 4061 42 4074
mp 585 4075 859
spec 4049 1 859
mp 2167 4077 3685
intro 4078
mp 4051 4076 4079
mp 576 4047 4080
mp 104 4028 4081
= 7 513
imp 4083 80
all 4084
imp 4085 80
= 165 4029
imp 4087 80
all 4088
imp 4089 80
imp 4090 104
imp 600 4091
spec 4043 1 4044
spec 4092 5 4093
+ 123 514
= 2452 4095
imp 4096 80
all 4097
imp 4098 80
imp 4099 80
all 4100
imp 4101 80
imp 607 4102
= 3240 3421
imp 4104 80
all 4105
imp 4106 80
imp 4107 80
all 4108
imp 4109 80
imp 3030 4110
all 4111
spec 380 17 859
spec 4112 5 4113
spec 4103 1 4114
mp 368 4115 859
mp 377 4094 4116
= 109 513
imp 4118 80
all 4119
imp 4120 80
imp 4055 182
imp 2791 4122
= 441 17
imp 4124 80
all 4125
imp 4126 80
imp 104 4059
imp 4127 4128
all 4129
spec 121 189 859
spec 4130 17 4131
spec 4123 2137 4132
mp 246 4133 859
= 18 2137
spec 4119 5 859
spec 3683 5 3684
mp 4135 4136 4137
intro 4138
mp 4121 4134 4139
mp 4086 4117 4140
mp 200 4082 4141
intro 4142
intro 4143
intro 4144
gen 4145
gen 4146
gen 4147
mp 591 4020 4148
intro 4149
= 165 17
imp 4151 80
all 4152
imp 4153 80
spec 177 5 859
+ 572 1
= 4156 17
imp 4157 80
all 4158
imp 4159 80
= 441 510
imp 4161 80
all 4162
imp 4163 80
+ 510 1
= 4165 5
imp 4166 80
all 4167
imp 4168 80
imp 4169 4059
imp 4164 4170
spec 4072 42 4073
spec 4171 5 4172
mp 576 4173 859
imp 182 4169
imp 600 4175
+ 17 420
+ 4177 1
= 4178 5
imp 4179 80
all 4180
imp 4181 80
imp 182 4182
imp 3030 4183
all 4184
spec 570 17 859
spec 4185 1 4186
spec 4176 5 4187
mp 377 4188 4116
imp 117 80
imp 4190 246
spec 416 5 859
spec 4191 1 4192
mp 196 4193 859
mp 296 4189 4194
mp 4160 4174 4195
mp 4154 4155 4196
intro 4197
dne 4198
intro 4199
intro 4200
gen 4201
gen 4202
gen 4203
mp 581 4150 4204
intro 4205
= 25 164
imp 4207 80
all 4208
imp 4209 80
= 109 224
imp 4211 80
all 4212
imp 4213 80
imp 4059 117
imp 4214 4215
= 124 17
imp 4217 80
all 4218
imp 4219 80
imp 104 4055
imp 4220 4221
all 4222
spec 121 5 859
spec 4223 6 4224
spec 4216 1 4225
spec 98 5 859
mp 4210 4226 4227
mp 182 4228 859
+ 108 123
+ 4230 1
= 4231 17
imp 4232 80
all 4233
imp 4234 80
= 155 17
imp 4236 80
all 4237
imp 4238 80
= 4231 131
imp 4240 80
all 4241
imp 4242 80
+ 123 420
+ 4244 1
= 4245 129
imp 4246 80
all 4247
imp 4248 80
= 130 5
imp 4250 80
all 4251
imp 4252 80
= 4245 5
imp 4254 80
all 4255
imp 4256 80
imp 4253 4257
imp 4249 4258
+ 420 677
+ 4260 1
= 4261 17
imp 4262 80
all 4263
imp 4264 80
= 4261 5
imp 4266 80
all 4267
imp 4268 80
imp 104 4269
imp 4265 4270
all 4271
spec 121 513 859
spec 4272 25 4273
spec 4259 5 4274
= 109 108
imp 4276 80
all 4277
imp 4278 80
= 124 123
imp 4280 80
all 4281
imp 4282 80
= 2066 5
imp 4284 80
all 4285
imp 4286 80
+ 123 5
= 4245 4288
imp 4289 80
all 4290
imp 4291 80
imp 4287 4292
imp 4283 4293
= 2066 420
imp 4295 80
all 4296
imp 4297 80
+ 420 17
+ 4299 1
+ 420 5
= 4300 4301
imp 4302 80
all 4303
imp 4304 80
imp 104 4305
imp 4298 4306
all 4307
= 3640 108
imp 4309 80
all 4310
imp 4311 80
+ 677 17
+ 4313 1
= 4314 131
imp 4315 80
all 4316
imp 4317 80
imp 104 4318
imp 4312 4319
all 4320
all 4321
spec 140 17 859
spec 4322 17 4323
spec 4308 108 4324
spec 4294 1 4325
spec 88 17 859
mp 4279 4326 4327
= 514 5
imp 4329 80
all 4330
imp 4331 80
imp 188 4287
imp 4332 4333
spec 508 108 859
spec 4334 1 4335
+ 129 514
= 523 4337
imp 4338 80
all 4339
imp 4340 80
imp 4341 80
all 4342
imp 4343 80
imp 4344 2732
imp 2732 4344
imp 4346 80
imp 4345 4347
+ 4299 680
= 679 4349
imp 4350 80
all 4351
imp 4352 80
imp 4353 80
all 4354
imp 4355 80
imp 4356 4332
imp 4332 4356
imp 4358 80
imp 4357 4359
imp 4360 80
+ 545 1163
= 3248 4362
imp 4363 80
all 4364
imp 4365 80
imp 4366 80
all 4367
imp 4368 80
= 680 5
imp 4370 80
all 4371
imp 4372 80
imp 4369 4373
imp 4373 4369
imp 4375 80
imp 4374 4376
imp 4377 80
all 4378
spec 560 108 859
spec 4379 17 4380
spec 4361 1 4381
mp 4345 859 859
intro 4383
intro 4384
mp 4348 4382 4385
intro 4386
dne 4387
= 1 131
refl 25
law 4390
subst 4389 25 5 859 4391
subst 3065 5 25 4392 859
mp 4344 4388 4393
mp 2732 4336 4394
mp 188 4395 859
mp 4055 4328 4396
mp 4243 4275 4397
= 131 1
imp 4399 4253
spec 106 25 859
spec 4400 5 4401
mp 101 4402 859
mp 4239 4398 4403
intro 4404
imp 4069 2289
spec 185 17 859
spec 4406 5 4407
mp 4127 4408 859
= 3481 1
= 3481 109
subst 1618 1 0 859 1686
refl 1616
law 4413
subst 4411 0 1 4412 4414
subst 4410 25 5 859 4415
= 1 3481
subst 4417 1616 17 3472 4414
subst 1745 1616 5 4416 4418
mp 37 4409 4419
intro 4420
mp 188 4405 4421
mp 4235 859 4422
intro 4423
gen 4424
mp 103 4229 4425
intro 4426
dne 4427
intro 4428
intro 4429
gen 4430
gen 4431
gen 4432
mp 571 4206 4433
intro 4434
imp 2739 2732
spec 356 17 859
spec 4436 1 4437
+ 545 358
+ 3481 360
= 4439 4440
imp 4441 80
all 4442
imp 4443 80
imp 4444 80
all 4445
imp 4446 80
+ 513 511
+ 1616 514
= 4448 4449
imp 4450 80
all 4451
imp 4452 80
imp 4453 80
all 4454
imp 4455 80
= 592 2570
imp 4457 80
all 4458
imp 4459 80
imp 4460 80
all 4461
imp 4462 80
imp 4456 4463
+ 510 678
+ 513 680
= 4465 4466
imp 4467 80
all 4468
imp 4469 80
imp 4470 80
all 4471
imp 4472 80
= 3192 3421
imp 4474 80
all 4475
imp 4476 80
imp 4477 80
all 4478
imp 4479 80
imp 4473 4480
all 4481
+ 510 983
+ 513 1163
= 4483 4484
imp 4485 80
all 4486
imp 4487 80
imp 4488 80
all 4489
imp 4490 80
= 3031 3256
imp 4492 80
all 4493
imp 4494 80
imp 4495 80
all 4496
imp 4497 80
imp 4491 4498
all 4499
all 4500
spec 535 17 859
spec 4501 1 4502
spec 4482 0 4503
spec 4464 5 4504
+ 830 511
= 4506 593
imp 4507 80
all 4508
imp 4509 80
imp 4510 80
all 4511
imp 4512 80
refl 8
law 4514
spec 4103 8 4114
mp 553 4516 859
subst 4102 8 8 4515 4517
subst 4513 5 1615 1694 4518
mp 4447 4505 4519
mp 2440 4438 4520
intro 4521
mp 554 859 4522
= 4439 370
imp 4524 80
all 4525
imp 4526 80
imp 4527 80
all 4528
imp 4529 80
+ 830 514
= 2452 4531
imp 4532 80
all 4533
imp 4534 80
imp 4535 80
all 4536
imp 4537 80
imp 4513 4538
spec 4112 8 4113
spec 4539 5 4540
+ 123 0
+ 4542 514
= 2452 4543
imp 4544 80
all 4545
imp 4546 80
imp 4547 80
all 4548
imp 4549 80
imp 4463 4456
imp 4480 4473
all 4552
imp 4498 4491
all 4554
all 4555
spec 540 17 859
spec 4556 1 4557
spec 4553 0 4558
spec 4551 5 4559
spec 2740 1 2741
mp 331 4561 859
mp 2440 4560 4562
subst 4550 8 8 4515 4563
subst 4513 1615 5 1693 4564
mp 4530 4541 4565
intro 4566
mp 555 4523 4567
intro 4568
gen 4569
gen 4570
gen 4571
mp 561 4435 4572
intro 4573
= 359 2433
imp 4575 80
all 4576
imp 4577 80
imp 4578 80
all 4579
imp 4580 80
* 108 0
+ 17 4582
= 4583 343
imp 4584 80
all 4585
imp 4586 80
spec 4579 0 859
+ 0 67
= 3532 4589
spec 4585 1 859
= 4583 1
= 144 1
* 1 17
+ 0 144
= 1 4595
= 4595 1
+ 0 4594
spec 3 4594 859
= 4595 2
* 1 108
= 268 4601
spec 63 17 859
spec 4602 1 4603
refl 4589
law 4605
subst 4600 67 4594 4604 4606
subst 4597 4598 4594 4599 4607
subst 4596 4589 4594 4608 4606
subst 4593 4594 4589 4609 4604
= 1 144
refl 67
law 4612
subst 4611 67 5 859 4613
subst 462 67 4589 4610 4614
= 4583 25
mul0 17
law 4617
refl 3532
law 4619
subst 4616 2820 0 4618 4620
subst 4592 1615 5 1693 4621
subst 4592 5 4589 4615 4622
mp 4590 4591 4623
intro 4624
mp 4587 4588 4625
intro 4626
mp 4581 859 4627
intro 4628
gen 4629
mp 353 859 4630
intro 4631
dne 4632
intro 4633
gen 4634
gen 4635
mp 544 4574 4636
intro 4637
+ 108 420
+ 4639 678
+ 4230 680
= 4640 4641
imp 4642 80
all 4643
imp 4644 80
imp 4645 80
all 4646
imp 4647 80
+ 123 677
+ 4649 983
+ 4244 1163
= 4650 4651
imp 4652 80
all 4653
imp 4654 80
imp 4655 80
all 4656
imp 4657 80
+ 4639 1852
= 4659 4641
imp 4660 80
all 4661
imp 4662 80
spec 4656 5 859
spec 4661 1 859
= 4659 1
+ 17 523
+ 420 1852
+ 108 4668
= 4669 1
+ 17 524
+ 108 3192
= 4672 1
+ 2094 513
+ 4230 678
= 1 4675
= 4675 1
+ 513 2094
* 5 677
+ 4230 4679
= 4680 1
+ 2094 108
+ 17 4682
+ 4679 1
+ 108 4684
+ 4679 109
= 4685 4686
+ 123 8
+ 5 124
= 4688 4689
all 4690
spec 34 17 859
spec 4691 2094 4692
spec 4687 108 4693
+ 108 2094
+ 17 4695
+ 123 4679
+ 108 4697
= 4698 109
spec 2056 2094 2057
refl 4696
law 4701
subst 4699 4695 4682 4700 4702
+ 108 124
= 4231 4704
+ 4288 1
= 4706 4688
all 4707
spec 23 17 859
spec 4708 108 4709
spec 4705 2094 4710
subst 4681 4696 4683 4703 4711
subst 4681 4683 4674 4694 4712
= 4675 4231
* 1 677
= 680 4715
spec 63 420 859
spec 4716 1 4717
refl 515
law 4719
subst 4714 514 2094 4718 4720
subst 4677 4678 4674 4713 4721
subst 4676 515 4674 4722 4720
= 4672 109
= 3192 1
= 3192 124
refl 524
law 4727
subst 4726 514 2094 4718 4728
subst 4725 4695 4682 4700 4729
refl 4671
law 4731
subst 4724 524 4682 4730 4732
subst 4673 4683 4674 4694 4733
subst 4673 4674 515 4723 4734
= 4669 109
refl 4667
law 4737
subst 4736 523 524 859 4738
subst 4670 4671 515 4735 4739
+ 2026 510
= 1 4669
+ 2026 123
+ 17 4743
+ 2118 1
+ 108 4745
+ 2118 109
= 4746 4747
spec 4691 2026 4692
spec 4748 123 4749
= 4668 1
+ 123 2026
spec 3630 2026 3631
= 4668 2066
spec 4716 5 4717
refl 523
law 4756
subst 4754 511 2026 4755 4757
subst 4751 4752 4743 4753 4758
subst 4736 523 4743 4759 4738
subst 4670 4744 4741 4750 4760
subst 4742 4667 4741 4761 4738
+ 510 2026
+ 4639 2118
= 4764 1
+ 17 4752
+ 420 2118
+ 108 4767
= 4768 109
refl 4766
law 4770
subst 4769 4752 4743 4753 4771
+ 4639 1
+ 108 2066
= 4773 4774
spec 4708 123 4709
spec 4775 2026 4776
subst 4765 4766 4744 4772 4777
subst 4765 4744 4741 4750 4778
= 4659 4773
refl 512
law 4781
subst 4780 511 2026 4755 4782
subst 4666 4763 4741 4779 4783
subst 4666 4741 4667 4762 4784
subst 4666 4667 515 4740 4785
mp 516 4665 4786
intro 4787
mp 4663 4664 4788
intro 4789
mp 4658 859 4790
intro 4791
gen 4792
mp 527 859 4793
intro 4794
dne 4795
mp 4648 859 4796
intro 4797
gen 4798
mp 530 859 4799
intro 4800
dne 4801
intro 4802
gen 4803
gen 4804
gen 4805
gen 4806
mp 541 4638 4807
intro 4808
= 4668 681
imp 4810 80
all 4811
imp 4812 80
spec 3205 5 859
spec 4811 1 859
= 4667 4671
+ 1 4668
+ 1 3192
= 4817 4818
= 4668 3192
imp 4819 4820
+ 1 3590
= 4822 13
= 3590 5
imp 4823 4824
all 4825
spec 46 523 859
spec 4826 524 4827
spec 4821 17 4828
= 1 4672
subst 4830 4671 4674 4734 4732
subst 4677 4674 4671 4831 4722
subst 4666 515 4671 4832 859
= 1 4659
subst 4834 512 4741 4784 4782
subst 4670 4741 512 4835 4761
subst 4670 512 4671 4833 4836
mp 4816 4829 4837
mp 525 4815 4838
intro 4839
mp 4813 4814 4840
intro 4841
mp 3207 859 4842
intro 4843
gen 4844
mp 518 859 4845
intro 4846
dne 4847
mp 688 859 4848
intro 4849
gen 4850
mp 521 859 4851
intro 4852
dne 4853
intro 4854
gen 4855
gen 4856
gen 4857
gen 4858
mp 536 4809 4859
intro 4860
= 748 17
imp 4862 80
all 4863
imp 4864 80
= 109 144
imp 4866 80
all 4867
imp 4868 80
= 124 142
imp 4870 80
all 4871
imp 4872 80
= 143 5
imp 4874 80
all 4875
imp 4876 80
imp 4877 4055
imp 4873 4878
= 2066 17
imp 4880 80
all 4881
imp 4882 80
imp 104 4287
imp 4883 4884
all 4885
spec 121 17 859
spec 4886 67 4887
spec 4879 5 4888
= 124 358
imp 4890 80
all 4891
imp 4892 80
imp 216 4893
spec 504 17 859
spec 4894 1 4895
spec 1711 1 1712
spec 93 1 859
mp 93 4897 4898
subst 187 0 1 859 1717
mp 187 859 4900
intro 4901
mp 1709 4899 4902
mp 216 4896 4903
mp 4869 4889 4904
imp 4593 4877
spec 106 67 859
spec 4906 5 4907
mp 351 4908 859
mp 4865 4905 4909
intro 4910
= 144 268
subst 4912 1 0 859 4613
subst 4593 2820 0 4618 4913
subst 462 67 0 4914 4614
mp 286 859 4915
intro 4916
mp 188 4911 4917
mp 113 859 4918
intro 4919
gen 4920
mp 353 859 4921
intro 4922
dne 4923
intro 4924
intro 4925
gen 4926
gen 4927
mp 509 4861 4928
intro 4929
* 17 51
+ 4931 1
= 4932 66
imp 4933 80
all 4934
imp 4935 80
= 25 4931
imp 4937 80
all 4938
imp 4939 80
* 108 51
= 109 4941
imp 4942 80
all 4943
imp 4944 80
+ 4941 1
= 4946 5
imp 4947 80
all 4948
imp 4949 80
imp 4950 117
imp 4945 4951
* 5 51
spec 4223 4953 4224
spec 4952 56 4954
= 5 4953
imp 462 117
spec 106 5 859
spec 4957 4953 4958
= 1 4931
spec 53 5 859
refl 4953
law 4962
subst 4960 4953 5 4961 4963
mp 4956 4959 4964
mp 4940 4955 4965
= 25 17
imp 4967 80
all 4968
imp 4969 80
= 4946 144
imp 4971 80
all 4972
imp 4973 80
imp 216 4974
imp 4279 4975
= 143 358
imp 4977 80
all 4978
imp 4979 80
imp 104 4980
imp 4283 4981
all 4982
= 2066 108
imp 4984 80
all 4985
imp 4986 80
= 805 144
imp 4988 80
all 4989
imp 4990 80
imp 104 4991
imp 4987 4992
all 4993
all 4994
spec 153 5 859
spec 4995 5 4996
spec 4983 51 4997
spec 4976 1 4998
spec 88 5 859
mp 4970 4999 5000
mp 216 5001 859
mp 4936 4966 5002
intro 5003
gen 5004
gen 5005
mp 505 4930 5006
intro 5007
imp 759 80
all 5009
= 247 420
imp 5011 80
imp 246 5012
imp 5013 80
imp 5014 80
all 5015
imp 5016 80
imp 292 5017
imp 5018 80
imp 405 5019
imp 5020 80
imp 5021 80
all 5022
imp 5023 80
spec 413 17 859
spec 5024 5 5025
= 359 2465
imp 5027 80
all 5028
imp 5029 80
imp 5030 80
all 5031
imp 5032 80
spec 5031 1 859
+ 108 2820
= 3533 5035
spec 489 0 859
= 342 1
+ 144 17
= 5039 1
+ 123 4582
= 1 5041
= 5041 1
= 5041 124
refl 5035
law 5045
subst 5044 2820 0 4618 5046
subst 5043 3481 108 3483 5047
subst 5042 5035 108 5048 5046
imp 2227 80
imp 856 2474
= 2524 420
imp 5052 80
all 5053
imp 5054 80
imp 5055 80
imp 386 5056
imp 5057 80
imp 1752 5058
imp 5059 80
imp 5051 5060
imp 5061 80
imp 5062 749
imp 5050 5063
= 805 677
imp 5065 80
imp 803 5066
imp 5067 80
imp 5068 80
all 5069
imp 5070 80
imp 647 5071
imp 5072 80
imp 799 5073
imp 5074 80
imp 641 3164
= 665 677
imp 5077 80
all 5078
imp 5079 80
imp 5080 80
imp 455 5081
imp 5082 80
imp 647 5083
imp 5084 80
imp 5076 5085
imp 5086 80
imp 5087 457
imp 5075 5088
all 5089
= 388 773
imp 5091 80
imp 386 5092
imp 5093 80
imp 5094 80
all 5095
imp 5096 80
imp 267 5097
imp 5098 80
imp 382 5099
imp 5100 80
imp 261 860
= 269 773
imp 5103 80
all 5104
imp 5105 80
imp 5106 80
imp 246 5107
imp 5108 80
imp 267 5109
imp 5110 80
imp 5102 5111
imp 5112 80
= 247 677
imp 5113 5114
imp 5101 5115
all 5116
all 5117
spec 485 108 859
spec 5118 17 5119
spec 5090 1 5120
spec 5064 5 5121
mp 759 5122 859
mp 713 5123 859
subst 5040 108 5035 5049 5124
+ 4594 5
= 1 5039
= 5039 42
refl 297
law 5129
subst 5128 67 4594 4604 5130
subst 5127 297 5126 5131 5130
+ 5 4594
spec 2167 4594 2168
= 342 25
refl 3533
law 5136
subst 5135 67 4594 4604 5137
subst 5038 5133 5126 5134 5138
subst 5038 5126 297 5132 5139
subst 5038 297 5035 5125 5140
mp 5036 5037 5141
intro 5142
mp 491 5034 5143
intro 5144
mp 5033 859 5145
intro 5146
gen 5147
mp 5010 5026 5148
intro 5149
dne 5150
intro 5151
gen 5152
gen 5153
gen 5154
mp 498 5008 5155
intro 5156
= 1801 420
imp 5158 80
imp 455 5159
imp 5160 80
imp 5161 80
all 5162
imp 5163 80
imp 1752 5164
imp 5165 80
imp 1800 5166
imp 5167 80
imp 5062 392
imp 5168 5169
imp 1752 5170
imp 5087 460
imp 5075 5172
imp 647 5173
all 5174
imp 5114 80
imp 246 5176
imp 5177 80
imp 5113 5178
imp 5101 5179
imp 267 5180
all 5181
all 5182
spec 479 108 859
spec 5183 17 5184
spec 5175 5 5185
spec 5171 1 5186
mp 267 5187 2216
mp 399 5188 859
mp 280 5189 859
mp 248 859 859
intro 5191
intro 5192
mp 250 5190 5193
intro 5194
dne 5195
mp 248 859 5196
intro 5197
+ 387 5
= 5199 1
spec 3 1 859
= 5199 13
= 387 1
= 387 4594
refl 66
law 5205
subst 5204 17 0 859 5206
subst 5203 624 0 3485 5207
refl 247
law 5209
subst 5202 66 0 5208 5210
subst 5200 2 1 5201 5211
subst 5200 1 108 2998 5212
mp 248 859 5213
intro 5214
mp 2197 5198 5215
intro 5216
dne 5217
intro 5218
intro 5219
gen 5220
gen 5221
gen 5222
gen 5223
mp 486 5157 5224
intro 5225
mp 267 2203 859
= 5199 123
imp 5228 80
imp 2791 5229
imp 5230 80
+ 2259 1
= 5232 677
imp 5233 80
imp 803 5234
imp 5235 80
= 5 17
imp 5237 80
imp 1745 5238
imp 822 2899
imp 2264 5240
spec 2294 1 2335
spec 5241 17 5242
mp 2254 5243 859
mp 2853 5244 859
mp 5237 859 859
intro 5246
intro 5247
mp 5239 5245 5248
intro 5249
dne 5250
subst 5236 5 17 5251 859
intro 5252
mp 2853 5253 2916
mp 451 859 5254
intro 5255
gen 5256
mp 2847 859 5257
intro 5258
dne 5259
intro 5260
mp 2848 5261 2930
intro 5262
mp 2791 5263 2938
intro 5264
mp 1752 2951 859
mp 2851 5265 5266
intro 5267
mp 389 5268 2376
intro 5269
mp 386 5270 2384
intro 5271
mp 392 5272 859
mp 5231 859 5273
intro 5274
gen 5275
mp 394 5227 5276
intro 5277
dne 5278
intro 5279
intro 5280
intro 5281
gen 5282
gen 5283
gen 5284
gen 5285
mp 480 5226 5286
intro 5287
= 420 189
imp 5289 80
all 5290
spec 217 123 859
= 212 224
imp 5293 80
all 5294
imp 5295 80
= 212 418
imp 5297 80
all 5298
imp 5299 80
imp 4069 216
imp 5300 5301
imp 104 216
imp 292 5303
all 5304
spec 121 51 859
spec 5305 164 5306
spec 5302 123 5307
imp 93 222
spec 171 0 859
spec 5309 17 5310
mp 2209 5311 2211
mp 5296 5308 5312
intro 2914
intro 5314
mp 450 859 5315
intro 5316
dne 5317
mp 445 5313 5318
mp 647 5292 5319
= 123 17
imp 461 80
imp 5321 5322
imp 5323 80
= 419 6
imp 5325 80
all 5326
imp 5327 80
* 189 123
+ 5329 108
= 5330 677
imp 5331 80
imp 5328 5332
imp 5333 80
* 189 17
+ 5335 5
= 5336 677
imp 5337 80
imp 169 5338
imp 5339 80
= 109 420
imp 5341 80
all 5342
imp 5343 80
= 3640 5
imp 5345 80
all 5346
imp 5347 80
= 8 677
imp 5349 80
all 5350
imp 5351 80
imp 5352 996
imp 5348 5353
spec 210 123 859
spec 5354 17 5355
= 441 164
imp 5357 80
all 5358
imp 5359 80
* 6 108
+ 5361 17
= 5362 773
+ 55 123
= 5364 773
= 8 123
imp 5366 80
all 5367
imp 5368 80
imp 5365 5369
imp 5363 5370
imp 5360 5371
= 419 224
imp 5373 80
all 5374
imp 5375 80
* 164 5
+ 5377 108
= 5378 877
* 164 1
+ 5380 420
= 5381 877
imp 5382 200
imp 5379 5383
imp 5376 5384
all 5385
= 1316 418
imp 5387 80
all 5388
imp 5389 80
* 224 5
+ 5391 123
= 5392 969
+ 229 17
= 5394 969
imp 5395 200
imp 5393 5396
imp 5390 5397
all 5398
all 5399
= 427 1011
= 430 1011
imp 5402 200
imp 5401 5403
imp 425 5404
all 5405
all 5406
all 5407
= 427 1041
= 430 1041
imp 5410 200
imp 5409 5411
imp 425 5412
all 5413
all 5414
all 5415
all 5416
spec 439 677 859
spec 5417 1 5418
spec 5408 5 5419
spec 5400 108 5420
spec 5386 17 5421
spec 5372 123 5422
mp 169 5423 859
mp 5337 5424 859
mp 5331 5425 859
mp 4987 5356 5426
= 1316 164
imp 5428 80
all 5429
imp 5430 80
* 6 420
+ 5432 123
= 5433 773
+ 55 17
= 5435 773
imp 5436 5352
imp 5434 5437
imp 5431 5438
= 2875 224
imp 5440 80
all 5441
imp 5442 80
+ 5377 420
= 5444 877
+ 5380 108
= 5446 877
imp 5447 200
imp 5445 5448
imp 5443 5449
all 5450
s 773
+ 5452 1
= 5453 418
imp 5454 80
all 5455
imp 5456 80
+ 5391 677
= 5458 969
imp 5459 5396
imp 5457 5460
all 5461
all 5462
spec 5408 108 5419
spec 5463 5 5464
spec 5451 123 5465
spec 5439 17 5466
mp 5328 5467 859
mp 5331 5468 859
mp 5337 5469 859
mp 5344 5427 5470
mp 5321 859 5471
+ 5329 5
= 5330 5473
= 2055 42
imp 5475 5321
= 3629 13
imp 5477 2288
all 5478
spec 46 108 859
spec 5479 5 5480
spec 5476 5329 5481
= 5433 1
= 773 1
= 5362 5435
refl 123
law 5486
subst 3164 123 17 5471 5487
refl 5336
law 5489
subst 5485 17 123 5488 5490
= 1 5362
subst 5492 5336 677 859 5490
subst 5484 5336 5473 5491 5493
subst 5483 677 5473 5494 859
mp 5474 5482 5495
mp 461 5472 5496
intro 5497
intro 5498
mp 5337 859 859
intro 5500
intro 5501
mp 5339 859 5502
intro 5503
dne 5504
mp 5337 5499 5505
intro 5506
mp 169 859 859
intro 5508
intro 5509
mp 5339 859 5510
intro 5511
dne 5512
mp 169 5507 5513
intro 5514
+ 4601 17
= 5516 773
imp 5517 80
imp 4059 5518
imp 5519 80
subst 5520 420 189 859 859
mp 5340 5515 5521
intro 5522
mp 5331 859 859
intro 5524
intro 5525
mp 5333 859 5526
intro 5527
dne 5528
mp 5331 5523 5529
intro 5530
mp 5328 859 859
intro 5532
intro 5533
mp 5333 859 5534
intro 5535
dne 5536
mp 5328 5531 5537
intro 5538
= 1316 5
imp 5540 80
all 5541
imp 5542 80
+ 2094 123
= 5544 773
imp 5545 80
imp 5543 5546
imp 5547 80
subst 5548 420 189 859 859
mp 5334 5539 5549
mp 5324 859 5550
intro 5551
gen 5552
mp 5291 5320 5553
intro 5554
dne 5555
intro 5556
intro 5557
gen 5558
gen 5559
gen 5560
gen 5561
gen 5562
gen 5563
mp 473 5288 5564
intro 5565
* 421 17
+ 5567 123
s 5568
+ 5569 1
= 5570 5568
imp 5571 80
all 5572
imp 5573 80
spec 177 427 859
* 421 5
+ 5576 108
+ 5577 1
= 5578 5568
imp 5579 80
all 5580
imp 5581 80
= 5570 5577
imp 5583 80
all 5584
imp 5585 80
* 2874 108
+ 5587 420
s 5588
+ 5589 1
* 2874 17
+ 5591 123
= 5590 5592
imp 5593 80
all 5594
imp 5595 80
+ 5592 1
= 5597 5
imp 5598 80
all 5599
imp 5600 80
= 5590 5
imp 5602 80
all 5603
imp 5604 80
imp 5601 5605
imp 5596 5606
* 5452 123
+ 5608 677
s 5609
+ 5610 1
= 5611 17
imp 5612 80
all 5613
imp 5614 80
= 5611 5
imp 5616 80
all 5617
imp 5618 80
imp 104 5619
imp 5615 5620
all 5621
s 427
spec 121 5623 859
spec 5622 430 5624
spec 5607 427 5625
+ 5567 421
+ 5627 1
= 5628 5577
imp 5629 80
all 5630
imp 5631 80
= 5570 5627
imp 5633 80
all 5634
imp 5635 80
+ 5587 2874
= 5590 5637
imp 5638 80
all 5639
imp 5640 80
+ 5637 1
= 5642 5
imp 5643 80
all 5644
imp 5645 80
imp 5646 5605
imp 5641 5647
+ 426 418
spec 5622 5649 5624
spec 5648 430 5650
+ 5567 418
+ 5652 1
= 5653 5627
imp 5654 80
all 5655
imp 5656 80
= 5570 5652
imp 5658 80
all 5659
imp 5660 80
+ 5587 421
= 5590 5662
imp 5663 80
all 5664
imp 5665 80
+ 5662 1
= 5667 5
imp 5668 80
all 5669
imp 5670 80
imp 5671 5605
imp 5666 5672
+ 426 224
spec 5622 5674 5624
spec 5673 5649 5675
= 5623 5674
= 5569 1
imp 5678 5605
spec 106 5623 859
spec 5679 5674 5680
= 1 5652
addS 426 108
law 5683
refl 5674
law 5685
subst 5682 5674 5623 5684 5686
mp 5677 5681 5687
mp 5661 5676 5688
+ 5567 1
= 5690 5567
imp 5691 80
all 5692
imp 5693 80
+ 5587 1
= 5695 5587
imp 5696 80
all 5697
imp 5698 80
+ 5587 5
= 5667 5700
imp 5701 80
all 5702
imp 5703 80
imp 5543 5704
imp 5699 5705
+ 5608 1
= 5707 5608
imp 5708 80
all 5709
imp 5710 80
+ 5608 17
+ 5712 1
+ 5608 5
= 5713 5714
imp 5715 80
all 5716
imp 5717 80
imp 104 5718
imp 5711 5719
all 5720
s 877
* 5722 420
+ 5723 1
= 5724 108
imp 5725 80
all 5726
imp 5727 80
+ 5723 17
+ 5729 1
= 5730 131
imp 5731 80
all 5732
imp 5733 80
imp 104 5734
imp 5728 5735
all 5736
all 5737
spec 140 426 859
spec 5738 426 5739
spec 5721 224 5740
spec 5706 418 5741
spec 88 426 859
mp 5694 5742 5743
mp 425 5744 859
mp 5657 5689 5745
mp 5636 5651 5746
+ 5576 1
= 5748 5577
imp 5749 80
all 5750
imp 5751 80
= 5628 5576
imp 5753 80
all 5754
imp 5755 80
= 5642 5591
imp 5757 80
all 5758
imp 5759 80
+ 5591 1
= 5761 5
imp 5762 80
all 5763
imp 5764 80
imp 5765 5646
imp 5760 5766
+ 5608 5452
+ 5768 1
= 5769 17
imp 5770 80
all 5771
imp 5772 80
= 5769 5
imp 5774 80
all 5775
imp 5776 80
imp 104 5777
imp 5773 5778
all 5779
spec 121 5649 859
spec 5780 429 5781
spec 5767 430 5782
* 421 164
+ 5784 1
= 5785 5576
imp 5786 80
all 5787
imp 5788 80
= 5628 5784
imp 5790 80
all 5791
imp 5792 80
* 2874 224
= 5642 5794
imp 5795 80
all 5796
imp 5797 80
+ 5794 1
= 5799 5
imp 5800 80
all 5801
imp 5802 80
imp 5803 5646
imp 5798 5804
* 418 6
spec 5780 5806 5781
spec 5805 429 5807
= 5649 5806
= 5627 1
imp 5810 5646
spec 106 5649 859
spec 5811 5806 5812
= 1 5784
mulS 418 5
law 5815
refl 5806
law 5817
subst 5814 5806 5649 5816 5818
mp 5809 5813 5819
mp 5793 5808 5820
= 1316 421
imp 5822 80
all 5823
imp 5824 80
= 2875 2874
imp 5826 80
all 5827
imp 5828 80
* 2874 5
= 5799 5830
imp 5831 80
all 5832
imp 5833 80
imp 4059 5834
imp 5829 5835
= 5453 5452
imp 5837 80
all 5838
imp 5839 80
* 5452 17
+ 5841 1
* 5452 5
= 5842 5843
imp 5844 80
all 5845
imp 5846 80
imp 104 5847
imp 5840 5848
all 5849
+ 5722 1
= 5851 108
imp 5852 80
all 5853
imp 5854 80
* 5722 17
+ 5856 1
= 5857 144
imp 5858 80
all 5859
imp 5860 80
imp 104 5861
imp 5855 5862
all 5863
all 5864
spec 153 418 859
spec 5865 418 5866
spec 5850 6 5867
spec 5836 1 5868
spec 88 418 859
mp 5825 5869 5870
mp 182 5871 859
mp 5789 5821 5872
mp 5756 5783 5873
= 430 430
spec 5750 17 859
refl 430
law 5877
mp 5875 5876 5878
intro 5879
mp 5752 5874 5880
mp 5632 5747 5881
mp 5586 5626 5882
= 430 427
= 5577 1
imp 5885 5601
spec 106 430 859
spec 5886 427 5887
= 1 5568
refl 427
law 5890
subst 5889 427 420 859 5891
subst 5885 420 427 5892 859
mp 5884 5888 5893
mp 5582 5883 5894
mp 5574 5575 5895
intro 5896
imp 200 80
spec 416 1 859
spec 415 5 5899
mp 5898 5900 859
mp 182 5897 5901
intro 5902
dne 5903
intro 5904
intro 5905
intro 5906
gen 5907
gen 5908
gen 5909
gen 5910
gen 5911
gen 5912
mp 440 5566 5913
intro 5914
imp 1618 80
spec 206 1 859
spec 205 5 5917
imp 4190 4024
spec 202 5 859
spec 5919 1 5920
mp 196 5921 859
mp 200 5918 5922
spec 4957 1 4958
subst 1618 1 5 859 1686
mp 100 5924 5925
mp 104 859 5926
intro 5927
mp 5916 5923 5928
intro 5929
gen 5930
gen 5931
mp 417 5915 5932
intro 5933
= 247 123
imp 5935 80
imp 246 5936
imp 5937 80
imp 5938 80
all 5939
imp 5940 80
imp 5941 80
all 5942
imp 5943 80
imp 216 5944
spec 259 5 859
spec 5945 1 5946
mp 216 5947 4903
imp 5010 80
imp 1758 80
imp 5950 80
all 5951
imp 5952 80
spec 5951 5 859
imp 392 5168
imp 460 5075
all 5956
imp 5178 5101
all 5958
all 5959
spec 403 108 859
spec 5960 17 5961
spec 5957 5 5962
spec 5955 1 5963
mp 251 5964 859
mp 399 5954 5965
intro 5966
mp 5953 859 5967
intro 5968
gen 5969
mp 253 859 5970
intro 5971
dne 5972
mp 5949 859 5973
intro 5974
gen 5975
mp 256 5948 5976
intro 5977
dne 5978
mp 412 859 5979
intro 5980
imp 187 2761
+ 2816 1
= 5983 17
imp 5984 80
imp 296 5985
imp 5986 80
imp 5987 80
all 5988
imp 5989 80
imp 216 5990
imp 5991 80
imp 5982 5992
imp 5993 80
spec 410 0 859
mp 5982 859 2813
imp 216 1709
spec 185 0 859
spec 5997 1 5998
mp 216 5999 859
mp 1708 6000 4412
intro 6001
dne 6002
intro 6003
mp 5991 5996 6004
intro 6005
mp 5994 5995 6006
intro 6007
mp 412 859 6008
intro 6009
mp 188 5981 6010
intro 6011
dne 6012
gen 6013
gen 6014
mp 414 5934 6015
intro 6016
spec 5997 17 5998
= 212 164
imp 6019 80
all 6020
imp 6021 80
imp 182 216
imp 6022 6023
spec 5305 189 5306
spec 6024 17 6025
spec 5309 1 5310
mp 93 6027 4898
mp 222 6026 6028
mp 246 859 859
intro 6030
intro 6031
mp 250 859 6032
intro 6033
dne 6034
mp 246 6029 6035
mp 267 6018 6036
refl 17
law 6038
subst 262 17 0 859 6039
mp 2204 6037 6040
intro 6041
dne 6042
intro 6043
mp 382 859 6044
spec 393 1 859
mp 251 6046 859
intro 6047
intro 6048
mp 396 6045 6049
intro 6050
intro 6051
gen 6052
gen 6053
gen 6054
gen 6055
mp 404 6017 6056
intro 6057
= 592 4095
imp 6059 80
all 6060
imp 6061 80
imp 6062 80
all 6063
imp 6064 80
= 3192 3066
imp 6066 80
all 6067
imp 6068 80
imp 6069 80
all 6070
imp 6071 80
spec 6070 1 859
= 361 359
spec 6060 5 859
+ 123 804
= 1 6076
refl 359
law 6078
subst 6077 359 361 859 6079
mp 6074 6075 6080
intro 6081
mp 6062 6073 6082
intro 6083
mp 6072 859 6084
intro 6085
gen 6086
mp 364 859 6087
intro 6088
dne 6089
mp 6065 859 6090
intro 6091
gen 6092
mp 367 859 6093
intro 6094
dne 6095
intro 6096
gen 6097
gen 6098
gen 6099
mp 381 6058 6100
intro 6101
= 360 108
imp 6103 80
all 6104
imp 6105 80
+ 108 142
= 360 6107
imp 6108 80
all 6109
imp 6110 80
= 360 142
imp 6112 80
all 6113
imp 6114 80
= 514 4288
imp 6116 80
all 6117
imp 6118 80
= 514 123
imp 6120 80
all 6121
imp 6122 80
imp 6119 6123
imp 4332 6124
= 680 18
imp 6126 80
all 6127
imp 6128 80
= 680 17
imp 6130 80
all 6131
imp 6132 80
imp 6129 6133
imp 4373 6134
all 6135
spec 340 108 859
spec 6136 17 6137
spec 6125 144 6138
= 144 144
spec 6113 5 859
refl 144
law 6142
mp 6140 6141 6143
intro 6144
mp 6115 6139 6145
= 268 342
spec 6109 1 859
= 358 1
= 1 6107
refl 342
law 6151
subst 6150 342 343 859 6152
+ 0 358
= 1 6154
= 6154 1
+ 0 4601
spec 3 4601 859
= 6154 2
= 360 2016
spec 63 108 859
spec 6160 1 6161
refl 343
law 6163
subst 6159 268 4601 6162 6164
subst 6156 6157 4601 6158 6165
subst 6155 343 4601 6166 6164
subst 6149 4601 343 6167 6162
subst 6149 343 342 6153 6168
mp 6147 6148 6169
intro 6170
mp 6111 6146 6171
mp 6106 859 6172
intro 6173
gen 6174
mp 346 859 6175
intro 6176
dne 6177
mp 323 859 6178
intro 6179
gen 6180
mp 349 859 6181
intro 6182
dne 6183
intro 6184
gen 6185
gen 6186
mp 357 6102 6187
intro 6188
= 268 2137
imp 6190 80
all 6191
imp 6192 80
= 360 17
imp 6194 80
all 6195
imp 6196 80
= 360 18
imp 6198 80
all 6199
imp 6200 80
imp 6201 2732
imp 6197 6202
= 514 17
imp 6204 80
all 6205
imp 6206 80
= 514 18
imp 6208 80
all 6209
imp 6210 80
imp 6211 4332
imp 6207 6212
all 6213
spec 335 17 859
spec 6214 1 6215
spec 6203 5 6216
mp 331 6217 859
subst 2732 8 13 2169 859
mp 6193 6218 6219
intro 6220
intro 6221
gen 6222
gen 6223
gen 6224
mp 341 6189 6225
intro 6226
= 360 545
imp 6228 80
all 6229
= 514 108
imp 6231 80
all 6232
imp 6233 80
+ 830 1
= 6235 123
imp 6236 80
all 6237
imp 6238 80
spec 83 123 859
subst 4373 0 17 6040 6240
intro 6241
= 109 0
imp 6243 80
all 6244
imp 6245 80
spec 318 17 859
+ 0 123
= 4231 6248
imp 6249 80
all 6250
imp 6251 80
+ 0 5
= 4706 6253
imp 6254 80
all 6255
imp 6256 80
= 124 0
imp 6258 80
all 6259
imp 6260 80
imp 6257 6261
+ 4301 1
= 6263 18
imp 6264 80
all 6265
imp 6266 80
imp 6267 4883
all 6268
spec 162 17 859
spec 6269 0 6270
spec 6262 108 6271
= 6235 6248
imp 6273 80
all 6274
imp 6275 80
= 4231 830
imp 6277 80
all 6278
imp 6279 80
= 4245 1083
imp 6281 80
all 6282
imp 6283 80
+ 1083 1
= 6285 5
imp 6286 80
all 6287
imp 6288 80
imp 6289 4257
imp 6284 6290
+ 0 108
spec 4272 545 4273
spec 6291 6292 6293
= 513 545
= 4230 1
imp 6296 4257
spec 106 513 859
spec 6297 545 6298
= 1 830
refl 545
law 6301
subst 6300 545 513 2058 6302
mp 6295 6299 6303
mp 6280 6294 6304
= 124 6248
imp 6306 80
all 6307
imp 6308 80
= 6285 420
imp 6310 80
all 6311
imp 6312 80
imp 4287 6289
imp 6313 6314
+ 839 1
= 6316 17
imp 6317 80
all 6318
imp 6319 80
= 6316 5
imp 6321 80
all 6322
imp 6323 80
imp 104 6324
imp 6320 6325
all 6326
spec 121 545 859
spec 6327 108 6328
spec 6315 6292 6329
mp 6239 6330 859
= 108 6292
imp 2868 4287
spec 106 108 859
spec 6333 6292 6334
= 1 6248
spec 3 108 859
refl 6292
law 6338
subst 6336 6292 108 6337 6339
mp 6332 6335 6340
mp 6309 6331 6341
mp 6276 6305 6342
mp 6252 6272 6343
mp 6246 6247 6344
mp 261 6242 6345
intro 6346
= 818 123
imp 6348 80
all 6349
imp 6350 80
= 6235 511
imp 6352 80
all 6353
imp 6354 80
= 6285 1852
imp 6356 80
all 6357
imp 6358 80
= 1853 5
imp 6360 80
all 6361
imp 6362 80
imp 6363 6289
imp 6359 6364
spec 6327 360 6328
spec 6365 108 6366
= 545 360
= 830 1
imp 6369 6289
spec 106 545 859
spec 6370 360 6371
= 1 511
refl 360
law 6374
subst 6373 360 545 859 6375
mp 6368 6372 6376
mp 6355 6367 6377
= 805 123
imp 6379 80
all 6380
imp 6381 80
= 818 804
imp 6383 80
all 6384
imp 6385 80
= 1853 1112
imp 6387 80
all 6388
imp 6389 80
= 1113 5
imp 6391 80
all 6392
imp 6393 80
imp 6394 6363
imp 6390 6395
+ 3589 1
= 6397 17
imp 6398 80
all 6399
imp 6400 80
= 6397 5
imp 6402 80
all 6403
imp 6404 80
imp 104 6405
imp 6401 6406
all 6407
spec 121 360 859
spec 6408 358 6409
spec 6396 108 6410
= 3640 677
imp 6412 80
all 6413
imp 6414 80
= 1853 678
imp 6416 80
all 6417
imp 6418 80
imp 104 6419
imp 6415 6420
= 1849 773
imp 6422 80
all 6423
imp 6424 80
= 1869 983
imp 6426 80
all 6427
imp 6428 80
imp 104 6429
imp 6425 6430
all 6431
= 3939 108
imp 6433 80
all 6434
imp 6435 80
= 1010 144
imp 6437 80
all 6438
imp 6439 80
imp 104 6440
imp 6436 6441
all 6442
all 6443
spec 153 123 859
spec 6444 123 6445
spec 6432 1 6446
spec 6421 5 6447
spec 88 123 859
mp 4298 6448 6449
mp 200 6450 5922
mp 6386 6411 6451
= 358 108
= 804 1
imp 6454 6394
spec 106 358 859
spec 6455 108 6456
mp 6453 6457 859
mp 6382 6452 6458
mp 6351 6378 6459
mp 6239 6347 6460
mp 6234 859 6461
intro 6462
= 680 123
imp 6464 80
all 6465
imp 6466 80
spec 6465 1 859
= 4095 830
+ 1 678
= 6470 2055
= 678 123
imp 6471 6472
+ 1 1868
= 6474 13
= 1868 5
imp 6475 6476
all 6477
spec 46 514 859
spec 6478 108 6479
spec 6473 123 6480
= 679 1
+ 804 514
+ 1112 678
= 6484 1
* 420 25
* 677 131
= 6487 1
= 6487 680
refl 6486
law 6490
subst 6489 25 5 859 6491
subst 6488 511 830 859 6492
= 1 6487
* 677 109
+ 1112 680
= 6495 6496
+ 983 1163
= 1297 6498
all 6499
spec 71 420 859
spec 6500 17 6501
spec 6497 1 6502
subst 6494 6486 6483 6503 6491
subst 6485 6486 830 6493 6504
= 679 6470
= 1 1112
refl 804
law 6508
subst 6507 804 123 859 6509
refl 4095
law 6511
subst 6506 123 804 6510 6512
subst 6482 6483 830 6505 6513
mp 6469 6481 6514
mp 6231 6468 6515
intro 6516
mp 6467 859 6517
intro 6518
gen 6519
mp 103 859 6520
intro 6521
dne 6522
mp 6234 859 6523
intro 6524
mp 196 6463 6525
intro 6526
dne 6527
mp 6234 859 6528
intro 6529
gen 6530
mp 6230 859 6531
intro 6532
dne 6533
mp 6197 859 6534
intro 6535
gen 6536
mp 322 859 6537
intro 6538
dne 6539
intro 6540
intro 6541
gen 6542
gen 6543
gen 6544
mp 336 6227 6545
intro 6546
spec 210 1 859
spec 209 0 6548
mp 317 6549 859
mp 93 6550 4898
intro 6551
gen 6552
mp 319 6547 6553
intro 6554
imp 280 80
all 6556
imp 6557 80
imp 5062 80
all 6559
imp 6560 80
spec 6559 1 859
imp 392 5062
imp 460 5087
all 6564
imp 5178 5113
all 6566
all 6567
spec 284 108 859
spec 6568 17 6569
spec 6565 5 6570
spec 6563 1 6571
mp 251 6572 859
mp 280 6562 6573
intro 6574
mp 6561 859 6575
intro 6576
gen 6577
mp 253 859 6578
intro 6579
dne 6580
mp 6558 859 6581
intro 6582
gen 6583
mp 256 5948 6584
intro 6585
dne 6586
mp 311 859 6587
intro 6588
= 5 5
imp 187 6590
+ 56 17
= 6592 17
imp 6593 80
all 6594
imp 6595 80
imp 6596 80
imp 182 6597
imp 6598 80
imp 216 6599
imp 6600 80
imp 6591 6601
imp 6602 80
spec 309 5 859
intro 1789
mp 6591 859 6605
mp 6600 6606 6004
intro 6607
mp 6603 6604 6608
intro 6609
mp 311 859 6610
intro 6611
mp 188 6589 6612
intro 6613
dne 6614
gen 6615
gen 6616
mp 313 6555 6617
intro 6618
mp 263 859 6044
mp 246 859 6035
spec 271 5 859
mp 250 859 5193
intro 6623
dne 6624
mp 248 6622 6625
intro 6626
mp 273 6621 6627
intro 6628
intro 6629
mp 277 6620 6630
intro 6631
intro 6632
gen 6633
gen 6634
gen 6635
gen 6636
mp 285 6619 6637
intro 6638
spec 217 1 859
mp 216 6640 859
imp 755 80
all 6642
imp 6643 80
imp 5017 80
all 6645
imp 6646 80
subst 287 5 189 859 1789
= 7 164
imp 6649 80
all 6650
imp 6651 80
+ 5380 5
= 6653 123
imp 6654 80
all 6655
imp 6656 80
imp 6657 80
imp 6652 6658
imp 6659 80
imp 6660 80
all 6661
spec 241 1 859
spec 240 17 6663
= 7 418
imp 6665 80
all 6666
imp 6667 80
+ 5391 1
= 6669 420
imp 6670 80
imp 6668 6671
imp 6672 80
imp 6673 80
all 6674
imp 6675 80
imp 6676 80
all 6677
imp 6678 80
= 7 421
imp 6680 80
all 6681
imp 6682 80
+ 426 1
= 6684 677
imp 6685 80
imp 6683 6686
imp 6687 80
imp 6688 80
all 6689
imp 6690 80
imp 6691 80
all 6692
imp 6693 80
spec 6692 1 859
= 165 224
imp 6696 80
all 6697
imp 6698 80
imp 6699 6655
imp 6700 80
spec 6674 5 859
mp 6699 859 859
mp 6654 6703 859
intro 6704
mp 6701 6702 6705
intro 6706
mp 6676 6695 6707
intro 6708
mp 6694 859 6709
intro 6710
gen 6711
mp 6656 859 6712
intro 6713
dne 6714
intro 6715
mp 6657 859 859
intro 6717
intro 6718
mp 6659 859 6719
intro 6720
dne 6721
mp 6657 6716 6722
intro 6723
mp 6652 859 859
intro 6725
intro 6726
mp 6659 859 6727
intro 6728
dne 6729
mp 6652 6724 6730
intro 6731
mp 6660 6732 859
mp 6679 859 6733
intro 6734
gen 6735
mp 6662 6664 6736
intro 6737
dne 6738
subst 6647 189 5 6648 6739
mp 6644 859 6740
intro 6741
gen 6742
mp 192 6641 6743
intro 6744
dne 6745
intro 6746
gen 6747
gen 6748
mp 260 6639 6749
intro 6750
= 230 164
imp 6752 80
all 6753
imp 6754 80
imp 6755 80
imp 228 6756
imp 6757 80
imp 6758 80
all 6759
imp 6760 80
imp 240 6761
all 6762
= 6653 0
imp 6764 80
all 6765
imp 6766 80
imp 6767 80
imp 6652 6768
imp 6769 80
imp 6770 80
all 6771
imp 6772 80
ind 240
+ 55 0
= 6775 0
imp 6776 80
all 6777
imp 6778 80
imp 6779 80
imp 222 6780
imp 6781 80
spec 6771 0 859
spec 222 1 859
mp 222 859 6784
* 189 0
+ 6786 0
= 6787 0
spec 6777 0 859
* 6 0
+ 6790 0
= 6791 1
mul0 189
law 6793
add0 6786
law 6795
subst 6792 6786 0 6794 6796
mp 6788 6789 6797
intro 6798
mp 6779 6785 6799
intro 6800
mp 6782 6783 6801
intro 6802
mp 6773 6774 6803
+ 429 5
= 6805 224
imp 6806 80
all 6807
imp 6808 80
imp 6809 80
imp 6668 6810
imp 6811 80
imp 6812 80
all 6813
imp 6814 80
mp 234 859 859
intro 6816
intro 6817
mp 236 859 6818
intro 6819
dne 6820
* 421 1
+ 6822 5
= 6823 418
imp 6824 80
all 6825
imp 6826 80
imp 6827 80
imp 6683 6828
imp 6829 80
imp 6830 80
all 6831
imp 6832 80
= 6 224
imp 6834 80
s 164
+ 6836 1
= 6837 418
imp 6838 80
all 6839
imp 6840 80
+ 429 164
= 6842 224
imp 6843 80
all 6844
imp 6845 80
imp 6846 80
imp 6841 6847
imp 6848 80
spec 6831 6 859
= 165 418
imp 6851 80
all 6852
imp 6853 80
= 164 1
imp 6855 80
s 224
+ 6857 1
= 6858 5
imp 6859 80
all 6860
imp 6861 80
imp 6856 6862
imp 4059 6863
spec 206 6 859
spec 6864 224 6865
mp 6854 6866 859
mp 6835 6867 859
mp 6841 859 6868
+ 229 6
= 6870 164
spec 6844 1 859
+ 426 164
= 6873 1
s 230
+ 426 17
s 6876
= 6877 189
refl 6875
law 6879
subst 6878 230 17 859 6880
addS 229 5
law 6882
subst 6874 6875 164 6881 6883
mp 6871 6872 6884
intro 6885
mp 6846 6869 6886
intro 6887
mp 6849 6850 6888
intro 6889
mp 6833 859 6890
intro 6891
+ 429 0
= 6893 224
imp 6894 80
all 6895
imp 6896 80
imp 6897 80
imp 5300 6898
imp 6899 80
spec 6831 0 859
spec 222 108 859
mp 5300 859 6902
* 224 189
+ 6904 0
= 6905 164
spec 6895 189 859
+ 5806 0
= 6908 1
+ 229 224
= 5649 1
+ 61 1
+ 61 164
= 6912 6913
= 1 418
= 1 164
refl 6
law 6917
subst 6916 6 224 859 6918
refl 224
law 6920
subst 6915 224 6 6919 6921
+ 55 6
refl 6923
law 6924
subst 6914 6 224 6922 6925
subst 6911 6870 164 6884 6926
mulS 224 1
law 6928
add0 6904
law 6930
subst 6909 6904 6910 6929 6931
subst 6909 6910 164 6927 6932
mp 6906 6907 6933
intro 6934
mp 6897 6903 6935
intro 6936
mp 6900 6901 6937
intro 6938
mp 6833 859 6939
intro 6940
mp 6835 6892 6941
intro 6942
dne 6943
mp 6833 859 6944
intro 6945
gen 6946
mp 233 6821 6947
intro 6948
dne 6949
intro 6950
mp 228 859 859
intro 6952
intro 6953
mp 236 859 6954
intro 6955
dne 6956
mp 228 6951 6957
mp 6815 859 6958
intro 6959
gen 6960
mp 239 859 6961
intro 6962
dne 6963
intro 6964
gen 6965
mp 6763 6804 6966
gen 6967
mp 242 6751 6968
intro 6969
gen 6028
mp 223 6970 6971
intro 6972
spec 194 1 859
mp 188 6974 6002
intro 6975
gen 6976
mp 218 6973 6977
intro 6978
spec 4072 1 4073
spec 4129 5 6980
imp 463 4059
imp 117 6982
spec 206 5 859
spec 6983 1 6984
mp 104 6985 859
mp 183 6986 859
mp 182 6981 6987
mp 200 6988 859
mp 4154 4155 6989
intro 6990
dne 6991
intro 6992
intro 6993
gen 6994
gen 6995
mp 211 6979 6996
intro 6997
mp 188 6974 859
= 419 108
imp 7000 80
all 7001
imp 7002 80
spec 7001 1 859
+ 418 5
= 7005 1
= 1 129
refl 131
law 7008
subst 7007 131 17 859 7009
subst 262 17 131 7010 6039
= 7005 124
+ 51 2092
+ 108 189
+ 123 6
= 1 7015
= 7015 1
+ 108 212
+ 51 5
+ 123 7019
= 7020 1
+ 51 109
+ 51 4288
= 7023 212
spec 2056 1 2057
refl 7022
law 7026
subst 7024 109 2092 7025 7027
+ 123 212
+ 51 124
= 7029 7030
spec 2069 51 2070
spec 7031 1 7032
subst 7021 7022 7013 7028 7033
= 7015 124
= 6 1
+ 1 51
spec 15 1 859
spec 14 51 7038
+ 5 51
= 1 7040
= 7040 1
s 1768
s 1615
= 7044 189
add0 1
law 7046
refl 7043
law 7048
subst 7045 1768 1 7047 7049
addS 1 0
law 7051
subst 7042 7043 189 7050 7052
refl 7037
law 7054
subst 7041 7037 189 7053 7055
subst 7036 7037 212 7039 7056
refl 7014
law 7058
subst 7035 189 212 7057 7059
subst 7017 7018 7013 7034 7060
subst 7016 7014 7013 7061 7059
+ 51 108
+ 7063 1
+ 51 123
+ 7065 5
= 7066 1
+ 7065 1
= 7068 7030
+ 7019 1
+ 51 8
= 7070 7071
all 7072
spec 23 51 859
spec 7073 108 7074
spec 7069 1 7075
subst 7067 7022 7013 7028 7076
= 7005 13
= 418 1
+ 108 51
spec 2056 51 2057
+ 123 51
= 1 7082
= 7082 1
s 3481
s 4542
= 7086 189
refl 7085
law 7088
subst 7087 3481 108 3483 7089
addS 108 0
law 7091
subst 7084 7085 224 7090 7092
refl 7080
law 7094
subst 7083 7080 224 7093 7095
subst 7079 7080 7063 7081 7096
refl 441
law 7098
subst 7078 224 7063 7097 7099
subst 7006 7064 7013 7077 7100
subst 7006 7013 7014 7062 7101
subst 7012 189 5 6648 7102
subst 7006 131 17 7011 7103
mp 4124 7004 7104
intro 7105
mp 7003 859 7106
intro 7107
gen 7108
mp 192 6999 7109
intro 7110
dne 7111
mp 4127 859 7112
intro 7113
= 108 109
subst 7115 0 1 4412 4418
subst 1745 25 5 859 7116
mp 37 859 7117
intro 7118
dne 7119
mp 4127 859 7120
intro 7121
mp 188 7114 7122
intro 7123
dne 7124
mp 4127 859 7125
intro 7126
gen 7127
mp 103 859 7128
intro 7129
dne 7130
intro 7131
intro 7132
gen 7133
gen 7134
mp 207 6998 7135
intro 7136
imp 182 80
= 8 164
imp 7139 80
all 7140
imp 7141 80
imp 7138 7142
all 7143
imp 202 7144
all 7145
imp 93 80
imp 7147 317
all 7148
ind 202
mp 93 859 4898
intro 7151
dne 7152
intro 7153
gen 7154
mp 7149 7150 7155
= 25 224
imp 7157 80
all 7158
imp 7159 80
= 8 418
imp 7161 80
all 7162
imp 7163 80
spec 171 1 859
spec 170 17 7165
imp 4055 80
imp 7167 5369
spec 7168 1 859
imp 4055 5328
spec 171 17 859
spec 7170 1 7171
mp 117 7172 859
subst 4069 189 5 6648 7173
mp 4127 859 7174
intro 7175
mp 4190 7169 7176
mp 4024 7166 7177
subst 7164 189 5 6648 7178
mp 7160 859 7179
intro 7180
gen 7181
mp 192 6999 7182
intro 7183
dne 7184
mp 7142 859 7185
intro 7186
= 8 224
imp 7188 80
all 7189
imp 7190 80
spec 93 6 859
subst 7191 0 1 4412 7192
mp 7142 859 7193
intro 7194
mp 188 7187 7195
intro 7196
dne 7197
intro 7198
gen 7199
intro 7200
gen 7201
mp 7146 7156 7202
mp 203 7137 7203
intro 7204
= 189 0
imp 7206 80
= 6 189
imp 7208 80
all 7209
imp 7210 80
imp 7207 7211
imp 194 7212
all 7213
imp 2761 80
= 0 189
imp 7216 80
all 7217
imp 7218 80
imp 7215 7219
ind 194
mp 2761 859 1717
intro 7222
dne 7223
intro 7224
mp 7220 7221 7225
= 189 189
spec 7209 1 859
refl 189
law 7229
mp 7227 7228 7230
intro 7231
intro 7232
intro 7233
gen 7234
mp 7214 7226 7235
mp 195 7205 7236
intro 7237
mp 182 6981 859
spec 106 1 859
spec 105 5 7240
mp 1618 7241 3452
mp 200 7239 7242
mp 4154 4155 7243
intro 7244
intro 7245
gen 7246
gen 7247
mp 186 7238 7248
intro 7249
nz 1
law 7251
+ 5 189
= 7253 1615
+ 1 6
= 7255 1768
= 6 0
imp 7256 7257
+ 1 164
= 7259 13
= 164 5
imp 7260 7261
all 7262
spec 46 189 859
spec 7263 0 7264
spec 7258 5 7265
+ 17 6
= 7267 1
+ 164 5
= 7269 1
subst 7270 5 1615 1694 859
+ 51 13
= 1 7269
+ 51 17
+ 7274 5
= 7275 1
+ 51 18
= 7277 212
refl 7071
law 7279
subst 7278 8 13 2169 7280
+ 7274 1
+ 51 25
= 7282 7283
spec 7073 5 7074
spec 7284 1 7285
subst 7276 7071 7272 7281 7286
= 7269 13
spec 2167 51 2168
+ 17 51
= 1 7290
= 7290 1
s 1616
= 7293 189
refl 7044
law 7295
subst 7294 1615 5 1693 7296
addS 5 0
law 7298
subst 7292 7044 6 7297 7299
refl 7040
law 7301
subst 7291 7040 6 7300 7302
subst 6855 7040 7019 7289 7303
refl 7
law 7305
subst 7288 6 7019 7304 7306
subst 7270 7070 7272 7287 7307
subst 7273 7 7272 7308 7306
+ 5 212
+ 17 7019
= 7311 1
+ 17 212
= 7313 7283
+ 108 8
+ 5 109
= 7315 7316
all 7317
spec 34 5 859
spec 7318 51 7319
spec 7314 1 7320
subst 7312 7071 7272 7281 7321
= 7267 25
refl 7253
law 7324
subst 7323 189 212 7057 7325
subst 7268 7310 7272 7322 7326
subst 7268 7272 7 7309 7327
subst 7268 7 1615 7271 7328
mp 7254 7266 7329
mp 7206 7252 7330
mp 80 859 7331
intro 7332
gen 7333
mp 175 859 7334
intro 7335
dne 7336
intro 7337
gen 7338
mp 178 7250 7339
intro 7340
spec 5358 1 859
+ 224 5
= 7343 189
subst 287 5 25 4392 1789
= 7343 1
+ 51 42
s 25
s 131
= 1 7349
= 7349 1
+ 42 51
+ 572 51
= 7353 1
+ 1 7274
= 7310 7071
spec 34 1 859
spec 33 51 7357
spec 7356 17 7358
+ 1 7290
+ 5 7080
= 7361 8
spec 3683 51 3684
refl 7360
law 7364
subst 7362 7290 7274 7363 7365
= 4156 7316
spec 23 1 859
spec 22 17 7368
spec 7367 51 7369
subst 7354 7360 7355 7366 7370
subst 7354 7355 7347 7359 7371
s 42
= 1 7353
+ 42 0
s 7375
+ 572 0
s 7377
= 7378 189
add0 42
law 7380
refl 7376
law 7382
subst 7379 7375 42 7381 7383
addS 42 0
law 7385
subst 7354 7376 7373 7384 7386
refl 7352
law 7388
subst 7374 7352 7373 7387 7389
= 7349 189
refl 7348
law 7392
subst 7391 25 42 3685 7393
subst 7351 7373 7352 7390 7394
subst 7351 7352 7347 7372 7395
subst 7350 7348 7347 7396 7393
+ 7063 5
= 7398 1
+ 51 131
= 7400 212
refl 7283
law 7402
subst 7401 25 42 3685 7403
= 7064 7022
spec 7073 17 7074
spec 7405 1 7406
subst 7399 7283 7347 7404 7407
= 7343 13
= 224 1
= 1 7080
= 7080 1
= 7085 189
refl 7293
law 7414
subst 7413 1616 17 3472 7415
addS 17 0
law 7417
subst 7412 7293 164 7416 7418
refl 7290
law 7420
subst 7411 7290 164 7419 7421
subst 7410 7290 7274 7363 7422
refl 165
law 7424
subst 7409 164 7274 7423 7425
subst 7346 7282 7347 7408 7426
subst 7346 7347 7348 7397 7427
subst 7344 25 5 7345 7428
mp 166 7342 7429
intro 7430
mp 5360 859 7431
intro 7432
gen 7433
mp 103 859 7434
intro 7435
dne 7436
intro 7437
gen 7438
gen 7439
mp 172 7341 7440
intro 7441
spec 126 1 859
+ 109 5
= 7444 18
= 4706 109
= 4288 108
imp 7446 7447
= 4300 8
= 4299 5
imp 7449 7450
all 7451
spec 40 109 859
spec 7452 17 7453
spec 7448 5 7454
+ 4288 17
= 7456 1
+ 1 572
+ 129 5
= 1 7459
= 7459 1
+ 510 5
= 7462 1
+ 5 2092
spec 7318 1 7319
spec 32 108 7465
+ 17 4288
= 7467 25
refl 7316
law 7469
subst 7468 109 2092 7025 7470
+ 17 124
= 4165 7472
= 155 7315
all 7474
spec 23 5 859
spec 7475 108 7476
spec 7473 1 7477
subst 7463 7316 7464 7471 7478
subst 7463 7464 7458 7466 7479
= 7459 13
refl 155
law 7482
subst 7481 131 572 3974 7483
subst 7461 4156 7458 7480 7484
subst 7460 155 7458 7485 7483
+ 2092 5
+ 4029 17
= 7488 1
+ 1 131
+ 5 129
= 7491 8
refl 7490
law 7493
subst 7492 131 572 3974 7494
+ 4029 1
= 7496 4689
spec 22 108 7368
spec 7497 5 7498
subst 7489 7490 7458 7495 7499
= 7456 42
refl 7444
law 7502
subst 7501 109 2092 7025 7503
subst 7457 7487 7458 7500 7504
subst 7457 7458 155 7486 7505
subst 7457 155 18 859 7506
mp 7445 7455 7507
mp 110 7443 7508
intro 7509
mp 128 859 7510
intro 7511
gen 7512
mp 158 859 7513
intro 7514
dne 7515
intro 7516
gen 7517
gen 7518
gen 7519
mp 163 7442 7520
intro 7521
= 2266 142
imp 7523 80
all 7524
imp 7525 80
= 1127 2265
imp 7527 80
all 7528
imp 7529 80
* 5 108
+ 7531 360
+ 2265 7532
= 7533 142
spec 7528 7532 859
* 17 123
+ 7536 61
+ 1126 7537
= 7538 4601
= 1 4313
refl 4301
law 7541
subst 7540 4301 123 859 7542
subst 3164 123 4301 7543 5487
* 4313 5
+ 7536 7545
+ 1126 7546
* 4313 1
= 7547 7548
= 1 4288
refl 109
law 7551
subst 7550 109 17 859 7552
subst 262 17 109 7553 6039
= 7547 1
* 108 420
+ 7531 7556
+ 2094 7557
+ 61 7558
* 4301 109
* 4313 4288
= 1 7561
= 7561 1
* 4036 2092
+ 17 677
* 7565 4029
= 7566 1
+ 61 7531
+ 2094 7556
+ 7568 7569
* 5 17
+ 7571 7536
* 123 677
+ 4679 7573
+ 7572 7574
= 7575 1
+ 7531 7569
+ 61 7577
+ 7536 7574
+ 7571 7579
+ 7571 1
= 7580 7581
+ 7536 4684
+ 7536 1
+ 4679 7584
= 7583 7585
+ 7556 8
+ 7556 1
+ 5 7588
= 7587 7589
all 7590
spec 34 7531 859
spec 7591 2094 7592
spec 7586 7556 7593
refl 7578
law 7595
subst 7582 7577 7558 7594 7596
+ 7572 1
+ 7571 7584
= 7598 7599
* 17 108
+ 7601 5
+ 7602 1
+ 7601 8
= 7603 7604
all 7605
spec 23 61 859
spec 7606 7531 7607
spec 7600 7569 7608
subst 7576 7578 7559 7597 7609
* 5 2092
* 420 2092
+ 7611 7612
* 17 4029
* 677 4029
+ 7614 7615
= 7616 1
+ 7568 7612
+ 7572 7615
= 7619 7598
= 7615 1
+ 514 2265
+ 678 1126
= 7623 1
+ 2094 2265
+ 4679 1126
= 7626 4684
spec 4716 108 4717
refl 7625
law 7629
subst 7627 2265 7556 7628 7630
+ 1 1126
= 7623 7632
refl 7622
law 7634
subst 7633 514 2094 4718 7635
subst 7624 7625 7569 7631 7636
spec 6500 1 6501
spec 2160 108 7638
subst 7621 7622 7569 7637 7639
refl 7618
law 7641
subst 7620 7612 7569 7640 7642
+ 1 7615
= 7616 7644
= 7614 1
+ 56 7531
+ 66 7536
+ 1 7536
= 7648 7649
= 67 4594
spec 63 5 859
spec 7651 1 7652
refl 7647
law 7654
subst 7650 56 61 7653 7655
* 108 8
+ 144 268
= 7657 7658
all 7659
spec 71 5 859
spec 7660 1 7661
spec 69 108 7662
subst 7646 7647 7568 7656 7663
refl 7613
law 7665
subst 7645 7611 7568 7664 7666
subst 7617 7618 7570 7643 7667
* 7565 1
+ 67 680
= 7669 7670
* 131 1
+ 268 56
= 7672 7673
all 7674
spec 77 5 859
spec 7675 420 7676
spec 7671 2092 7677
subst 7567 7613 7570 7668 7678
subst 7567 7570 7559 7610 7679
* 4036 109
* 7565 4288
= 7682 7669
refl 7681
law 7684
subst 7683 109 2092 7025 7685
* 1 4288
= 7561 7687
spec 3755 5 3756
refl 7560
law 7690
subst 7688 4301 4036 7689 7691
subst 7563 7681 7564 7686 7692
subst 7563 7564 7559 7680 7693
subst 7562 7560 7559 7694 7691
+ 2094 7531
+ 61 7696
+ 7556 7697
+ 4679 7536
+ 7571 7699
+ 7573 7700
= 7701 1
+ 7556 7696
+ 61 7703
+ 7573 7699
+ 7571 7705
= 7706 7581
= 7705 1
+ 7556 7531
+ 2094 7709
+ 7573 7536
+ 4679 7711
= 7712 4684
+ 7573 1
+ 1 7573
= 7714 7715
spec 15 7556 859
spec 7716 7531 7717
refl 7710
law 7719
subst 7713 7709 7557 7718 7720
+ 7573 4684
+ 4679 7714
= 7722 7723
* 420 773
+ 7725 8
+ 7725 1
+ 5 7727
= 7726 7728
all 7729
spec 34 7556 859
spec 7730 2094 7731
spec 7724 7531 7732
subst 7708 7710 7558 7721 7733
refl 7704
law 7735
subst 7707 7703 7558 7734 7736
+ 7573 7581
+ 7571 7714
= 7738 7739
spec 7730 61 7731
spec 7740 7696 7741
subst 7702 7704 7559 7737 7742
* 4301 1
+ 7531 7744
+ 7556 7745
+ 7573 7546
= 7747 7714
= 7546 1
+ 61 2094
+ 7531 7750
+ 7571 4679
+ 7536 7752
= 7753 1
+ 7531 2094
+ 61 7755
+ 7536 4679
+ 7571 7757
= 7758 7581
= 7584 7649
spec 15 7531 859
spec 7760 2094 7761
refl 7756
law 7763
subst 7759 7755 7696 7762 7764
+ 7536 7581
= 7766 7599
spec 7591 61 7592
spec 7767 2094 7768
subst 7754 7756 7697 7765 7769
= 7546 7584
= 7545 1
* 4036 1
* 7565 5
= 7774 1
+ 56 514
+ 66 678
= 7777 1
+ 61 514
+ 7571 678
= 7780 7581
refl 7779
law 7782
subst 7781 514 2094 4718 7783
= 7777 6470
refl 7776
law 7786
subst 7785 56 61 7653 7787
subst 7778 7779 7750 7784 7788
spec 7671 1 7677
subst 7775 7776 7750 7789 7790
= 7545 61
refl 7744
law 7793
subst 7792 4301 4036 7689 7794
subst 7772 7773 7750 7791 7795
refl 7745
law 7797
subst 7771 7744 7750 7796 7798
subst 7749 7751 7697 7770 7799
refl 7746
law 7801
subst 7748 7745 7697 7800 7802
+ 1 7546
= 7547 7804
+ 2265 7745
refl 7806
law 7807
subst 7805 2265 7556 7628 7808
subst 7555 7746 7698 7803 7809
subst 7555 7698 7559 7743 7810
subst 7555 7559 7560 7695 7811
subst 7549 109 17 7554 7812
subst 7539 4301 123 7544 7813
mp 7534 7535 7814
intro 7815
mp 7530 859 7816
intro 7817
gen 7818
mp 112 859 7819
intro 7820
dne 7821
mp 7526 859 7822
intro 7823
gen 7824
mp 127 859 7825
intro 7826
dne 7827
intro 7828
intro 7829
gen 7830
gen 7831
gen 7832
gen 7833
mp 154 7522 7834
intro 7835
+ 1384 1
= 7837 129
imp 7838 80
all 7839
imp 7840 80
+ 677 123
+ 7842 1
= 7843 1384
imp 7844 80
all 7845
imp 7846 80
+ 1384 8
= 7848 129
spec 7845 8 859
+ 7842 18
= 7851 2092
= 7851 4314
= 7851 1
+ 5 4639
+ 1 7855
+ 4301 109
+ 4313 4288
= 1 7858
= 7858 1
+ 4036 2092
+ 7565 4029
= 7862 1
+ 1 4639
+ 5 7864
spec 32 4639 7465
+ 420 2092
+ 5 7867
+ 677 4029
+ 17 7869
= 7870 25
= 7869 1
+ 1 1384
+ 5 7842
= 7874 8
spec 3755 108 3756
refl 7873
law 7877
subst 7875 1384 4639 7876 7878
+ 773 8
+ 5 1849
= 7880 7881
all 7882
spec 34 420 859
spec 7883 1 7884
spec 3642 108 7885
subst 7872 7873 7864 7879 7886
refl 7868
law 7888
subst 7871 7867 7864 7887 7889
+ 7565 1
+ 17 3640
= 7891 7892
spec 7475 420 7476
spec 7893 2092 7894
subst 7863 7868 7865 7890 7895
subst 7863 7865 7856 7866 7896
+ 4036 109
+ 7565 4288
= 7899 7891
refl 7898
law 7901
subst 7900 109 2092 7025 7902
+ 1 4288
= 7858 7904
refl 7857
law 7906
subst 7905 4301 4036 7689 7907
subst 7860 7898 7861 7903 7908
subst 7860 7861 7856 7897 7909
subst 7859 7857 7856 7910 7907
+ 4639 13
+ 4649 2137
= 7913 1
+ 1 4036
+ 108 7915
+ 5 7565
+ 123 7917
= 7918 1
+ 108 4036
+ 1 7920
+ 123 7565
+ 5 7922
= 7923 8
+ 123 25
= 7925 7472
spec 2069 5 2070
spec 7926 420 7927
refl 7921
law 7929
subst 7924 7920 7855 7928 7930
spec 2069 1 2070
spec 4690 4036 7932
subst 7919 7921 7856 7931 7933
+ 420 13
+ 108 7935
+ 677 2137
+ 123 7937
= 7938 124
= 7937 1
+ 1 4301
+ 5 4313
= 7942 8
refl 7941
law 7944
subst 7943 4301 4036 7689 7945
spec 3642 5 7885
subst 7940 7941 7915 7946 7947
refl 7936
law 7949
subst 7939 7935 7915 7948 7950
+ 4649 1
+ 123 3640
= 7952 7953
= 6263 2065
all 7955
spec 23 108 859
spec 7956 420 7957
spec 7954 13 7958
subst 7914 7936 7916 7951 7959
subst 7914 7916 7856 7934 7960
+ 4639 8
+ 4649 18
= 7963 7952
refl 7962
law 7965
subst 7964 8 13 2169 7966
+ 1 18
= 7851 7968
refl 7848
law 7970
subst 7969 1384 4639 7876 7971
subst 7854 7962 7912 7967 7972
subst 7854 7912 7856 7961 7973
subst 7854 7856 7857 7911 7974
subst 7853 109 17 7554 7975
subst 7852 4301 123 7544 7976
mp 7849 7850 7977
intro 7978
mp 7847 859 7979
intro 7980
gen 7981
mp 112 859 7982
intro 7983
dne 7984
mp 7841 859 7985
intro 7986
gen 7987
mp 127 859 7988
intro 7989
dne 7990
intro 7991
intro 7992
gen 7993
gen 7994
gen 7995
gen 7996
mp 141 7836 7997
intro 7998
= 4688 17
spec 4985 8 859
+ 420 18
= 8002 1
= 8002 13
= 1 4299
refl 4288
law 8006
subst 8005 4288 108 859 8007
refl 108
law 8009
subst 2474 108 4288 8008 8010
+ 1 4029
+ 4299 5
= 1 8013
= 8013 1
+ 4177 5
= 8016 1
+ 5 2055
spec 32 123 7465
+ 17 4301
= 8020 25
spec 3630 1 3631
refl 4689
law 8023
subst 8021 124 2055 8022 8024
+ 17 2066
= 4178 8026
spec 7475 123 7476
spec 8027 1 8028
subst 8017 4689 8018 8025 8029
subst 8017 8018 8012 8019 8030
= 8013 13
spec 3630 5 3631
refl 4706
law 8034
subst 8032 4288 4029 8033 8035
subst 8015 7496 8012 8031 8036
subst 8014 4706 8012 8037 8035
+ 123 13
+ 420 2137
= 8040 1
+ 5 4299
= 8042 8
refl 7904
law 8044
subst 8043 4288 4029 8033 8045
spec 3643 1 3644
spec 2068 5 8047
subst 8041 7904 8012 8046 8048
= 8002 2066
refl 4688
law 8051
subst 8050 8 13 2169 8052
subst 8003 8039 8012 8049 8053
subst 8003 8012 4706 8038 8054
subst 8004 4288 108 8011 8055
subst 8003 109 17 7554 8056
mp 8000 8001 8057
intro 8058
mp 4987 859 8059
intro 8060
gen 8061
mp 112 859 8062
intro 8063
dne 8064
mp 4220 859 8065
intro 8066
gen 8067
mp 112 859 8068
intro 8069
dne 8070
intro 8071
intro 8072
gen 8073
gen 8074
gen 8075
mp 122 7999 8076
intro 8077
= 1615 1
spec 102 0 859
= 1616 1
subst 8081 5 1 859 1693
mp 8079 8080 8082
intro 8083
intro 8084
gen 8085
gen 8086
mp 107 8078 8087
intro 8088
= 7037 189
spec 96 51 859
= 1 6
subst 8092 189 212 7057 7230
subst 7042 212 189 8093 7039
mp 8090 8091 8094
intro 8095
gen 8096
mp 99 8089 8097
intro 8098
spec 91 1 859
mp 3 8100 5201
intro 8101
gen 8102
mp 94 8099 8103
intro 8104
= 1768 1
spec 86 0 859
mp 8106 8107 7047
intro 8108
gen 8109
mp 89 8105 8110
intro 8111
* 1 0
= 8113 0
spec 81 0 859
mul0 1
law 8116
mp 8114 8115 8117
intro 8118
gen 8119
mp 84 8112 8120
intro 8121
* 545 5
= 8123 1
* 1 18
* 5 545
= 8126 1
+ 4594 61
+ 7531 7571
= 8129 1
+ 67 61
+ 144 7571
= 8132 748
spec 63 1 859
spec 62 5 8134
refl 8131
law 8136
subst 8133 61 56 8135 8137
+ 1 7571
= 8129 8139
spec 62 17 8134
refl 8128
law 8142
subst 8140 4594 67 8141 8143
subst 8130 8131 74 8138 8144
* 5 109
+ 7531 56
= 8146 8147
spec 71 1 859
spec 70 17 8149
spec 8148 5 8150
subst 8127 8128 74 8145 8151
* 545 1
* 1 545
= 8153 8154
spec 63 18 859
spec 8155 1 8156
subst 8124 8125 74 8152 8157
gen 8158
gen 8159
gen 8160
mp 78 8122 8161
intro 8162
* 17 7253
* 17 189
+ 66 8165
= 8164 8166
imp 69 8167
all 8168
* 5 1768
+ 56 2816
= 8170 8171
ind 69
* 17 1615
= 8174 1
= 66 1
+ 56 0
+ 66 0
= 8178 247
= 1 2820
refl 2816
law 8181
subst 8180 2816 0 2825 8182
refl 8177
law 8184
subst 8179 0 2816 8183 8185
= 1 8178
add0 56
law 8188
subst 8187 8177 56 8189 8185
subst 8176 8177 8171 8186 8190
= 8174 67
refl 8170
law 8193
subst 8192 1768 1 7047 8194
subst 8175 56 8171 8191 8195
mp 8172 8173 8196
* 108 7267
= 8198 1
* 17 9
* 108 917
= 8201 1
+ 65 17
* 108 18
+ 8204 108
= 8205 1
+ 68 17
+ 387 144
+ 8208 108
= 8209 1
+ 67 17
+ 66 8211
+ 144 108
+ 387 8213
= 8214 388
* 108 6
= 1 8216
mulS 17 1
law 8218
refl 8165
law 8220
subst 8217 8165 8211 8219 8221
refl 8212
law 8223
subst 8215 8211 8165 8222 8224
+ 8208 1
+ 387 748
= 8226 8227
+ 2250 1
+ 446 8
= 8229 8230
all 8231
spec 23 66 859
spec 8232 67 8233
spec 8228 17 8234
subst 8210 8212 8166 8225 8235
= 8205 2092
refl 8203
law 8238
subst 8237 65 68 859 8239
subst 8206 8207 8166 8236 8240
mulS 17 8
law 8242
subst 8202 8203 8166 8241 8243
= 8198 268
addS 5 1
law 8246
refl 8164
law 8248
subst 8245 7253 9 8247 8249
subst 8199 8200 8166 8244 8250
intro 8251
gen 8252
mp 8169 8197 8253
gen 8254
gen 8255
mp 72 8163 8256
intro 8257
* 5 189
* 189 5
= 8259 8260
imp 62 8261
all 8262
= 8113 48
ind 62
= 2816 1
= 1 624
refl 48
law 8268
subst 8267 48 0 3474 8269
subst 8266 0 48 8270 8117
mp 8264 8265 8271
* 17 6
= 8273 1
+ 56 5
+ 66 17
= 8276 1
+ 61 5
* 6 17
= 1 8279
spec 59 1 859
spec 58 5 8281
refl 8260
law 8283
subst 8280 8260 8278 8282 8284
= 8276 42
refl 8275
law 8287
subst 8286 56 61 859 8288
subst 8277 8278 8260 8285 8289
mulS 5 1
law 8291
subst 8274 8275 8260 8290 8292
intro 8293
gen 8294
mp 8263 8272 8295
gen 8296
mp 64 8258 8297
intro 8298
* 6 189
+ 8259 189
= 8300 8301
imp 58 8302
all 8303
+ 8113 0
= 6786 8305
ind 58
= 6790 1
= 1 2817
add0 8113
law 8310
refl 8305
law 8312
subst 8309 8305 8113 8311 8313
= 1 2816
refl 8113
law 8316
subst 8315 8113 0 8117 8317
subst 1708 8113 8305 8314 8318
subst 8308 0 8305 8319 6794
mp 8306 8307 8320
* 164 6
= 8322 1
+ 5377 164
= 8324 1
+ 57 6
+ 66 5
+ 8327 164
= 8328 1
+ 57 5
s 8330
+ 8327 17
s 8332
= 8333 1
+ 8275 1
s 8335
+ 8276 5
s 8337
= 8338 1
+ 8275 189
+ 8276 6
= 8341 7255
= 1 8273
refl 8259
law 8344
subst 8343 8259 8275 8292 8345
refl 8340
law 8347
subst 8342 8275 8259 8346 8348
= 1 8341
addS 8275 1
law 8351
subst 8350 8340 8336 8352 8348
subst 8339 8340 8301 8349 8353
= 8333 189
+ 8327 1
+ 247 5
= 8356 8357
+ 5199 1
+ 388 5
= 8359 8360
all 8361
spec 29 56 859
spec 8362 1 8363
spec 8358 5 8364
refl 8331
law 8366
subst 8355 8330 8335 8365 8367
subst 8334 8336 8301 8354 8368
addS 57 5
law 8370
subst 8329 8331 8301 8369 8371
= 8324 7259
subst 8373 55 57 859 6925
subst 8325 8326 8301 8372 8374
mulS 6 1
law 8376
subst 8323 6923 8301 8375 8377
intro 8378
gen 8379
mp 8304 8321 8380
gen 8381
mp 60 8299 8382
intro 8383
= 4953 1
+ 8113 1
+ 2816 5
= 8387 1
= 8387 13
refl 8386
law 8390
subst 8389 8113 0 8117 8391
subst 8388 2 1 5201 8392
mulS 1 0
law 8394
subst 8385 8386 1 8393 8395
gen 8396
mp 54 8384 8397
intro 8398
* 0 189
= 8400 0
imp 49 8401
all 8402
* 0 0
= 8404 0
ind 49
mul0 0
law 8407
mp 8405 8406 8408
* 0 6
= 8410 1
+ 48 0
+ 624 0
= 8413 1
add0 48
law 8415
subst 8414 48 0 859 8416
mulS 0 1
law 8418
subst 8411 8412 0 8417 8419
intro 8420
gen 8421
mp 8403 8409 8422
mp 50 8399 8423
intro 8424
= 109 25
imp 8426 2248
= 124 8
imp 8428 2897
all 8429
spec 40 17 859
spec 8430 5 8431
spec 8427 1 8432
= 572 1
spec 14 5 7038
subst 8434 13 8 8435 859
subst 4399 42 8 8436 3685
mp 36 8433 8437
intro 8438
gen 8439
gen 8440
gen 8441
mp 47 8425 8442
intro 8443
+ 17 189
= 8445 7253
imp 8446 37
imp 38 8447
all 8448
= 1615 1768
imp 8450 100
ind 38
subst 8081 1768 1 7047 859
subst 462 1615 1 8453 1694
intro 8454
mp 8451 8452 8455
= 7348 9
inj 25 8
law 8458
+ 108 6
= 8460 1
subst 8461 7253 9 8247 859
= 1 8460
addS 17 1
law 8464
refl 8445
law 8466
subst 8463 8445 7348 8465 8467
subst 7351 8445 9 8462 8468
mp 8457 8459 8469
mp 36 859 8470
intro 8471
intro 8472
gen 8473
mp 8449 8456 8474
gen 8475
gen 8476
mp 41 8444 8477
intro 8478
+ 108 18
= 8480 1
+ 545 5
= 8482 1
+ 2137 1
+ 17 109
= 562 8485
spec 7475 17 7476
spec 8486 1 8487
= 8482 13
refl 19
law 8490
subst 8489 18 2137 4137 8491
subst 8483 8484 31 8488 8492
= 1 8482
+ 545 1
+ 108 25
= 8495 8496
spec 4708 5 4709
spec 8497 1 8498
subst 8494 19 20 8499 8491
subst 8481 19 31 8493 8500
gen 8501
gen 8502
gen 8503
mp 35 8479 8504
intro 8505
+ 17 13
+ 131 17
= 1 8508
spec 4708 1 4709
spec 7474 5 8510
refl 26
law 8512
subst 8509 26 8507 8511 8513
= 8480 109
refl 20
law 8516
subst 8515 8 13 2169 8517
subst 8481 8507 26 8514 8518
subst 8483 20 26 8519 8499
gen 8520
gen 8521
gen 8522
mp 30 8506 8523
intro 8524
+ 18 189
+ 17 7253
= 8526 8527
imp 21 8528
all 8529
+ 8 0
+ 5 1768
= 8531 8532
ind 21
+ 18 0
= 8535 1
= 18 25
= 1 1615
refl 1768
law 8539
subst 8538 1768 1 7047 8540
subst 8537 1 1768 8541 4515
add0 8
law 8543
subst 8536 8 8532 8542 8544
mp 8533 8534 8545
+ 545 6
= 8547 1
s 19
s 8482
= 8550 1
s 20
s 8480
= 8553 1
+ 17 9
+ 108 917
= 8556 109
= 1 7267
subst 8558 7253 9 8247 7325
refl 8555
law 8560
subst 8557 9 7253 8559 8561
= 1 8556
addS 17 8
law 8564
subst 8563 8555 8552 8565 8561
subst 8554 8555 8527 8562 8566
= 8550 189
refl 8549
law 8569
subst 8568 19 20 859 8570
subst 8551 8552 8527 8567 8571
addS 18 1
law 8573
subst 8548 8549 8527 8572 8574
intro 8575
gen 8576
mp 8530 8546 8577
gen 8578
gen 8579
mp 24 8525 8580
intro 8581
+ 189 5
= 7253 8583
imp 14 8584
all 8585
= 1768 2
ind 14
= 1 6253
refl 2
law 8590
subst 8589 2 1 5201 8591
subst 8079 1 2 8592 7047
mp 8587 8588 8593
= 917 1
s 13
+ 6 17
= 1 8597
spec 11 1 859
spec 10 5 8599
refl 8583
law 8601
subst 8598 8583 8596 8600 8602
= 917 189
refl 9
law 8605
subst 8604 8 13 859 8606
subst 8595 8596 8583 8603 8607
subst 7268 9 8583 8608 8247
intro 8609
gen 8610
mp 8586 8594 8611
gen 8612
mp 16 8582 8613
intro 8614
+ 6 189
s 7253
= 8616 8617
imp 10 8618
all 8619
+ 189 0
= 8621 7043
ind 10
+ 6 0
= 8624 1
subst 7208 1 1768 8541 7230
add0 189
law 8627
subst 8625 189 7043 8626 8628
mp 8622 8623 8629
+ 164 6
= 8631 1
s 7
s 7269
= 8634 1
s 9
s 917
= 8637 189
refl 8636
law 8639
subst 8638 9 7253 8559 8640
= 8634 189
refl 8633
law 8643
subst 8642 7 9 859 8644
subst 8635 8636 8617 8641 8645
addS 6 1
law 8647
subst 8632 8633 8617 8646 8648
intro 8649
gen 8650
mp 8620 8630 8651
gen 8652
mp 12 8615 8653
intro 8654
+ 0 189
= 8656 189
imp 3 8657
all 8658
= 1746 0
ind 3
mp 8660 8661 1797
+ 0 6
= 8663 1
s 2
s 6253
= 8666 189
refl 8665
law 8668
subst 8667 2 1 859 8669
addS 0 1
law 8671
subst 8664 8665 189 8670 8672
intro 8673
gen 8674
mp 8659 8662 8675
mp 4 8655 8676"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 11
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 7
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part5.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 11 result3
    (link Peanis.Theory.pa target part3.rest 7 result4
    (link Peanis.Theory.pa target part4.rest 2 result5 bodyOk))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n2 = 0) → (n3 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → ((((n2 * n3) + n6) = (n0 + n1)) → False)) → False) → False)) → False)) → False)) → False) → (((((n2 = 0) → (n4 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → ((((n2 * n4) + n6) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n2 = 0) → (n5 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → ((((n2 * n5) + n6) = n1) → False)) → False) → False)) → False)) → False)) → False) → (n3 = (n4 + n5)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((n2 = 0) → (n3 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) ∧ (((n2 * n3) + n6) = (n0 + n1)))))) → ((((n2 = 0) → (n4 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) ∧ (((n2 * n4) + n6) = n0))))) → ((((n2 = 0) → (n5 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) ∧ (((n2 * n5) + n6) = n1))))) → (n3 = (n4 + n5)))))))))))) :=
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
