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
z
= 3 9
v n2
= 11 9
imp 10 12
s 9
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
* 16 3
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
= 0 9
imp 10 43
* 16 11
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
= 1 9
imp 10 58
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
= 11 73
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
+ 0 5
= 1615 13
= 680 877
imp 1617 80
all 1618
imp 1619 80
imp 286 1620
imp 1620 286
imp 1622 80
imp 1621 1623
= 1 877
imp 957 1625
+ 1163 5
= 1627 969
imp 1628 80
all 1629
imp 1630 80
imp 1631 80
imp 928 1632
imp 1633 80
imp 962 1634
imp 1635 80
imp 1626 1636
imp 1637 80
= 1163 969
imp 1639 80
all 1640
imp 1641 80
imp 187 1642
imp 1642 187
imp 1644 80
imp 1643 1645
imp 1646 80
imp 1638 1647
= 1 969
imp 286 1649
= 297 1011
imp 1651 80
all 1652
imp 1653 80
imp 1654 80
imp 296 1655
imp 1656 80
imp 292 1657
imp 1658 80
imp 1650 1659
imp 1660 80
= 67 1011
imp 1662 80
all 1663
imp 1664 80
imp 187 1665
imp 1665 187
imp 1667 80
imp 1666 1668
imp 1669 80
imp 1661 1670
all 1671
spec 745 773 859
spec 1672 420 1673
spec 1648 5 1674
mp 1156 1675 859
mp 1622 859 859
intro 1677
intro 1678
mp 1624 1676 1679
intro 1680
dne 1681
mp 1620 1682 859
refl 5
law 1684
subst 287 5 0 1683 1685
refl 2
law 1687
subst 1616 0 5 1686 1688
= 1 1615
spec 3 1 859
subst 1690 2 1 1691 1688
subst 100 2 8 1689 1692
mp 909 859 859
intro 1694
intro 1695
mp 911 859 1696
intro 1697
dne 1698
= 0 420
imp 1700 80
= 2 677
imp 1702 80
all 1703
imp 1704 80
= 0 1
imp 1706 80
imp 1707 216
imp 93 1708
spec 206 0 859
spec 1709 420 1710
spec 93 420 859
mp 1705 1711 1712
refl 0
law 1714
subst 187 0 420 859 1715
mp 895 859 1716
intro 1717
mp 1701 1713 1718
mp 900 1699 1719
mp 803 859 859
intro 1721
intro 1722
mp 907 1720 1723
intro 1724
dne 1725
subst 928 1 8 1693 1726
mp 922 1614 1727
mp 916 859 1728
intro 1729
gen 1730
mp 914 915 1731
intro 1732
dne 1733
mp 894 859 1734
intro 1735
gen 1736
mp 874 893 1737
intro 1738
dne 1739
mp 858 859 1740
intro 1741
= 108 1
+ 0 0
= 1744 1
+ 5 0
+ 17 0
= 1747 25
= 1 5
imp 856 187
= 212 123
imp 1751 80
all 1752
imp 1753 80
imp 460 80
all 1755
imp 1756 80
imp 1754 1757
imp 1758 80
imp 1750 1759
mp 1750 859 859
intro 1761
intro 1762
mp 1760 859 1763
intro 1764
dne 1765
mp 856 1766 859
refl 1
law 1768
subst 1749 1 0 1767 1769
refl 1746
law 1771
subst 1748 0 1 1770 1772
+ 1 0
= 1744 1774
imp 856 286
= 143 677
imp 1777 80
imp 455 1778
imp 1779 80
imp 1780 80
all 1781
imp 1782 80
imp 1754 1783
imp 1784 80
imp 1776 1785
mp 1776 859 859
intro 1787
intro 1788
mp 1786 859 1789
intro 1790
dne 1791
mp 856 1792 859
subst 287 5 0 1793 1685
refl 1744
law 1795
subst 1775 0 5 1794 1796
subst 1745 1746 8 1773 1797
= 1 1744
add0 0
law 1800
subst 1799 1744 0 1801 1796
subst 1706 1744 8 1798 1802
imp 856 261
+ 446 1
= 1805 839
imp 1806 80
imp 455 1807
imp 1808 80
imp 1809 80
all 1810
imp 1811 80
imp 1754 1812
imp 1813 80
imp 1804 1814
mp 1804 859 859
intro 1816
intro 1817
mp 1815 859 1818
intro 1819
dne 1820
mp 856 1821 859
subst 1743 0 8 1803 1822
mp 858 859 1823
intro 1824
mp 857 1742 1825
intro 1826
dne 1827
intro 1828
intro 1829
intro 1830
gen 1831
gen 1832
gen 1833
intro 1834
gen 1835
gen 1836
gen 1837
intro 1838
mp 836 859 859
* 420 18
+ 1841 830
= 1842 1
+ 358 108
+ 360 17
+ 1844 1845
+ 804 123
+ 511 108
+ 1847 1848
= 1849 1
+ 677 1845
+ 773 1848
+ 773 1
= 1852 1853
imp 895 286
* 677 17
+ 1856 1
= 1857 773
imp 1858 80
imp 928 1859
imp 1860 80
imp 1861 80
all 1862
imp 1863 80
imp 900 1864
imp 1865 80
imp 1855 1866
imp 1867 80
imp 912 819
imp 1868 1869
imp 957 286
* 773 17
+ 1872 1
= 1873 877
imp 1874 80
imp 966 1875
imp 1876 80
imp 1877 80
all 1878
imp 1879 80
imp 962 1880
imp 1881 80
imp 1871 1882
imp 1883 80
imp 957 875
= 1627 877
imp 1886 80
all 1887
imp 1888 80
imp 1889 80
imp 928 1890
imp 1891 80
imp 962 1892
imp 1893 80
imp 1885 1894
imp 1895 80
+ 678 1
= 1897 773
imp 1896 1898
imp 1884 1899
all 1900
= 388 969
imp 1902 80
imp 386 1903
imp 1904 80
imp 1905 80
all 1906
imp 1907 80
imp 267 1908
imp 1909 80
imp 382 1910
imp 1911 80
imp 261 1625
= 269 969
imp 1914 80
all 1915
imp 1916 80
imp 1917 80
imp 246 1918
imp 1919 80
imp 267 1920
imp 1921 80
imp 1913 1922
imp 1923 80
= 247 877
imp 1924 1925
imp 1912 1926
all 1927
all 1928
spec 485 420 859
spec 1929 123 1930
spec 1901 1 1931
spec 1870 17 1932
mp 829 1933 859
mp 798 1934 859
refl 1851
law 1936
subst 1854 1845 420 1935 1937
+ 1 1848
= 1849 1939
= 1113 877
imp 1941 80
imp 928 1942
imp 1943 80
imp 1944 80
all 1945
imp 1946 80
imp 900 1947
imp 1948 80
imp 1111 1949
imp 1950 80
imp 895 875
= 901 877
imp 1953 80
all 1954
imp 1955 80
imp 1956 80
imp 803 1957
imp 1958 80
imp 900 1959
imp 1960 80
imp 1952 1961
imp 1962 80
imp 1963 806
imp 1951 1964
= 1873 969
imp 1966 80
imp 966 1967
imp 1968 80
imp 1969 80
all 1970
imp 1971 80
imp 962 1972
imp 1973 80
imp 1871 1974
imp 1975 80
= 1897 877
imp 1638 1977
imp 1976 1978
all 1979
= 388 1011
imp 1981 80
imp 386 1982
imp 1983 80
imp 1984 80
all 1985
imp 1986 80
imp 267 1987
imp 1988 80
imp 382 1989
imp 1990 80
imp 261 1649
= 269 1011
imp 1993 80
all 1994
imp 1995 80
imp 1996 80
imp 246 1997
imp 1998 80
imp 267 1999
imp 2000 80
imp 1992 2001
imp 2002 80
= 247 969
imp 2003 2004
imp 1991 2005
all 2006
all 2007
spec 485 677 859
spec 2008 123 2009
spec 1980 5 2010
spec 1965 108 2011
mp 816 2012 859
mp 784 2013 859
refl 1846
law 2015
subst 1940 1844 677 2014 2016
subst 1850 1851 839 1938 2017
* 1 123
* 5 123
+ 2020 513
+ 2019 2021
= 1 1849
+ 2020 108
+ 2019 17
+ 2024 2025
* 17 420
+ 2027 123
* 5 420
+ 2029 108
+ 2028 2030
= 2031 1
+ 2019 513
+ 2020 2033
+ 2029 1
+ 2027 2035
+ 2027 1
+ 2029 2037
= 2036 2038
* 108 677
+ 2040 8
+ 2040 1
+ 5 2042
= 2041 2043
all 2044
spec 34 2020 859
spec 2045 2019 2046
spec 2039 513 2047
+ 108 2025
+ 2020 2049
+ 123 2030
+ 2027 2051
= 2052 2037
= 2051 1
+ 2019 545
+ 2029 830
= 2056 2035
+ 1 123
= 124 2058
spec 15 108 859
spec 2059 17 2060
refl 2055
law 2062
subst 2057 545 513 2061 2063
+ 123 2035
+ 2029 124
= 2065 2066
+ 420 8
+ 420 1
+ 5 2069
= 2068 2070
all 2071
spec 34 108 859
spec 2072 2019 2073
spec 2067 17 2074
subst 2054 2055 2033 2064 2075
refl 2050
law 2077
subst 2053 2049 2033 2076 2078
+ 2028 1
+ 2027 124
= 2080 2081
+ 2040 5
+ 2083 1
= 2084 2041
all 2085
spec 23 2020 859
spec 2086 108 2087
spec 2082 2025 2088
subst 2032 2050 2034 2079 2089
subst 2032 2034 2022 2048 2090
+ 2024 1845
+ 2028 1848
= 2093 2080
+ 1 108
= 1848 2095
* 1 420
= 514 2097
spec 63 123 859
spec 2098 1 2099
refl 1845
law 2101
subst 2096 360 2019 2100 2102
refl 2092
law 2104
subst 2094 1845 2025 2103 2105
= 1847 2058
spec 2098 5 2099
refl 1844
law 2109
subst 2107 358 2020 2108 2110
subst 1940 1844 2024 2111 2016
subst 1850 2092 2026 2106 2112
subst 1850 2026 2022 2091 2113
subst 2023 1846 2022 2114 2016
+ 2019 2020
+ 2116 513
+ 2029 2027
+ 2118 1
= 2119 2038
* 17 677
+ 2121 5
+ 2122 1
+ 2121 8
= 2123 2124
all 2125
spec 23 2019 859
spec 2126 2020 2127
spec 2120 513 2128
+ 2116 545
+ 2118 830
= 2131 2119
refl 2130
law 2133
subst 2132 545 513 2061 2134
+ 1 830
= 1842 2136
= 1841 1
* 123 13
+ 5 17
* 420 2140
= 2141 1
+ 360 358
+ 511 804
= 2144 1
+ 2019 358
+ 2029 804
= 2147 2035
refl 2146
law 2149
subst 2148 358 2020 2108 2150
+ 1 804
= 2144 2152
refl 2143
law 2154
subst 2153 360 2019 2100 2155
subst 2145 2146 2116 2151 2156
* 420 8
+ 511 514
= 2158 2159
* 677 8
+ 678 680
= 2161 2162
all 2163
spec 71 123 859
spec 2164 1 2165
spec 2160 5 2166
subst 2142 2143 2116 2157 2167
= 1841 514
= 25 42
spec 15 5 859
spec 2170 1 2171
refl 837
law 2173
subst 2169 8 13 2172 2174
subst 2138 2139 2116 2168 2175
refl 838
law 2177
subst 2137 837 2116 2176 2178
subst 1843 2130 2117 2135 2179
subst 1843 2117 2022 2129 2180
subst 1843 2022 1846 2115 2181
subst 1843 1846 839 2018 2182
mp 840 1840 2183
intro 2184
intro 2185
intro 2186
intro 2187
intro 2188
intro 2189
gen 2190
gen 2191
gen 2192
gen 2193
gen 2194
gen 2195
gen 2196
mp 855 1839 2197
intro 2198
imp 261 80
mp 396 859 859
intro 2201
intro 2202
mp 398 859 2203
intro 2204
dne 2205
= 0 17
imp 2207 80
= 2 108
imp 2209 80
all 2210
imp 2211 80
spec 1709 17 1710
spec 93 17 859
mp 2212 2213 2214
subst 187 0 17 859 1715
mp 261 859 2216
intro 2217
mp 2208 2215 2218
mp 267 2206 2219
= 143 420
imp 2221 80
imp 455 2222
imp 2223 80
imp 2224 80
all 2225
imp 2226 80
imp 1754 2227
imp 2228 80
imp 1776 2229
mp 2228 859 859
intro 2231
intro 2232
mp 2230 859 2233
intro 2234
dne 2235
= 0 108
imp 2237 80
= 2 123
imp 2239 80
all 2240
imp 2241 80
spec 1709 108 1710
spec 93 108 859
mp 2242 2243 2244
subst 187 0 108 859 1715
mp 856 859 2246
intro 2247
mp 2238 2245 2248
mp 1754 2236 2249
= 108 17
imp 2251 183
+ 446 5
= 2253 420
imp 2254 80
imp 651 2255
imp 2256 80
= 441 677
imp 2258 80
all 2259
imp 2260 80
* 420 123
+ 2262 17
= 2263 677
imp 2264 80
imp 2261 2265
imp 2266 80
* 420 108
+ 2268 1
= 2269 677
imp 2270 80
imp 803 2271
imp 2272 80
= 123 108
imp 2274 463
imp 2275 80
imp 2273 2276
imp 2267 2277
= 419 773
imp 2279 80
all 2280
imp 2281 80
+ 944 108
= 2283 773
imp 2284 80
imp 2282 2285
imp 2286 80
imp 1898 80
imp 928 2288
imp 2289 80
= 420 5
imp 1743 80
imp 2291 2292
imp 2293 80
imp 2290 2294
imp 2287 2295
all 2296
+ 967 17
= 2298 877
imp 2299 80
imp 1258 2300
imp 2301 80
= 677 5
imp 2303 463
imp 2304 80
imp 1210 2305
imp 2302 2306
all 2307
all 2308
* 877 108
+ 2310 17
= 2311 969
imp 2312 80
imp 1339 2313
imp 2314 80
imp 1285 465
imp 2315 2316
all 2317
all 2318
all 2319
= 447 1011
imp 2321 80
imp 445 2322
imp 2323 80
= 456 1011
imp 2325 80
imp 455 2326
imp 2327 80
imp 2328 465
imp 2324 2329
all 2330
all 2331
all 2332
all 2333
spec 472 420 859
spec 2334 123 2335
spec 2320 108 2336
spec 2309 5 2337
spec 2297 17 2338
spec 2278 1 2339
mp 2257 2340 859
mp 2224 2341 859
mp 2251 859 859
intro 2343
intro 2344
mp 2252 2342 2345
intro 2346
dne 2347
intro 2348
mp 2221 859 859
intro 2350
intro 2351
mp 2223 859 2352
intro 2353
dne 2354
mp 2221 2349 2355
intro 2356
mp 455 859 859
intro 2358
intro 2359
mp 2223 859 2360
intro 2361
dne 2362
mp 455 2357 2363
intro 2364
mp 2224 2365 859
mp 2251 859 2366
intro 2367
gen 2368
mp 2226 2250 2369
intro 2370
dne 2371
intro 2372
mp 389 859 859
intro 2374
intro 2375
mp 391 859 2376
intro 2377
dne 2378
mp 389 2373 2379
intro 2380
mp 386 859 859
intro 2382
intro 2383
mp 391 859 2384
intro 2385
dne 2386
mp 386 2381 2387
intro 2388
mp 392 2389 859
mp 37 859 2390
intro 2391
gen 2392
mp 394 2220 2393
intro 2394
dne 2395
mp 100 859 2396
intro 2397
mp 747 859 859
intro 2399
intro 2400
mp 758 859 2401
intro 2402
dne 2403
mp 261 2404 859
subst 1749 1 0 2405 1769
mp 382 859 859
intro 2407
intro 2408
mp 398 859 2409
intro 2410
dne 2411
mp 261 2412 859
subst 462 0 1 2406 2413
mp 100 859 2414
intro 2415
mp 2200 2398 2416
intro 2417
dne 2418
intro 2419
intro 2420
gen 2421
gen 2422
gen 2423
gen 2424
mp 765 2199 2425
intro 2426
+ 123 144
= 2428 343
imp 2429 80
all 2430
imp 2431 80
imp 2432 80
all 2433
imp 2434 80
+ 0 360
= 369 2436
imp 2437 80
all 2438
imp 2439 80
imp 2440 80
all 2441
imp 2442 80
imp 2443 331
spec 356 5 859
spec 2444 17 2445
+ 420 358
= 2447 361
imp 2448 80
all 2449
imp 2450 80
imp 2451 80
all 2452
imp 2453 80
+ 17 511
= 2455 524
imp 2456 80
all 2457
imp 2458 80
imp 2459 80
all 2460
imp 2461 80
imp 600 2462
all 2463
spec 380 5 859
spec 2464 1 2465
spec 378 17 2466
+ 420 360
= 369 2468
imp 2469 80
all 2470
imp 2471 80
imp 2472 80
all 2473
imp 2474 80
imp 280 2475
= 1 123
imp 286 2477
= 297 420
imp 2479 80
all 2480
imp 2481 80
imp 2482 80
imp 296 2483
imp 2484 80
imp 292 2485
imp 2486 80
imp 2478 2487
imp 2488 80
+ 677 268
= 342 2490
imp 2491 80
all 2492
imp 2493 80
imp 2494 80
all 2495
imp 2496 80
imp 2489 2497
all 2498
spec 497 17 859
spec 2499 5 2500
spec 2476 1 2501
mp 308 2502 859
mp 494 2467 2503
subst 2454 1 0 859 2504
mp 2435 2446 2505
intro 2506
mp 738 859 2507
= 269 0
imp 2509 80
all 2510
imp 2511 80
imp 2512 80
imp 246 2513
imp 2514 80
imp 267 2515
imp 2516 80
imp 747 2517
imp 2518 80
imp 2519 80
all 2520
imp 730 80
all 2522
imp 2523 80
spec 312 0 859
spec 2524 5 2525
+ 360 5
= 2527 0
imp 2528 80
all 2529
imp 2530 80
imp 2531 80
imp 386 2532
imp 2533 80
imp 1754 2534
imp 2535 80
imp 1750 2536
imp 2537 80
imp 2538 187
spec 732 17 859
spec 2539 1 2540
mp 2519 2541 859
= 2447 2436
imp 2543 80
all 2544
imp 2545 80
imp 2546 80
all 2547
imp 2548 80
imp 2549 100
imp 100 2549
imp 2551 80
imp 2550 2552
= 17 123
imp 856 2554
= 441 123
imp 2556 80
all 2557
imp 2558 80
+ 360 108
= 2560 420
imp 2561 80
all 2562
imp 2563 80
imp 2564 80
imp 2559 2565
imp 2566 80
imp 1754 2567
imp 2568 80
imp 2555 2569
imp 2570 80
+ 677 511
+ 0 514
= 2572 2573
imp 2574 80
all 2575
imp 2576 80
imp 2577 80
all 2578
imp 2579 80
imp 2580 462
imp 462 2580
imp 2582 80
imp 2581 2583
imp 2584 80
imp 2538 2585
imp 2571 2586
= 5 420
imp 641 2588
= 652 677
imp 2590 80
all 2591
imp 2592 80
imp 2593 80
imp 651 2594
imp 2595 80
imp 647 2596
imp 2597 80
imp 2589 2598
imp 2599 80
= 665 0
imp 2601 80
all 2602
imp 2603 80
imp 2604 80
imp 455 2605
imp 2606 80
imp 647 2607
imp 2608 80
imp 817 2609
imp 2610 80
+ 773 678
+ 0 680
= 2612 2613
imp 2614 80
all 2615
imp 2616 80
imp 2617 80
all 2618
imp 2619 80
imp 2620 100
imp 100 2620
imp 2622 80
imp 2621 2623
imp 2624 80
imp 2611 2625
imp 2600 2626
all 2627
= 5 677
imp 895 2629
= 1145 773
imp 2631 80
all 2632
imp 2633 80
imp 2634 80
imp 1144 2635
imp 2636 80
imp 900 2637
imp 2638 80
imp 2630 2639
imp 2640 80
imp 895 287
= 901 108
imp 2643 80
all 2644
imp 2645 80
imp 2646 80
imp 803 2647
imp 2648 80
imp 900 2649
imp 2650 80
imp 2642 2651
imp 2652 80
+ 877 983
+ 123 1163
= 2654 2655
imp 2656 80
all 2657
imp 2658 80
imp 2659 80
all 2660
imp 2661 80
imp 2662 100
imp 100 2662
imp 2664 80
imp 2663 2665
imp 2666 80
imp 2653 2667
imp 2641 2668
all 2669
all 2670
imp 957 642
= 1181 123
imp 2673 80
all 2674
imp 2675 80
imp 2676 80
imp 1180 2677
imp 2678 80
imp 962 2679
imp 2680 80
imp 2672 2681
imp 2682 80
imp 957 287
= 1627 108
imp 2685 80
all 2686
imp 2687 80
imp 2688 80
imp 928 2689
imp 2690 80
imp 962 2691
imp 2692 80
imp 2684 2693
imp 2694 80
+ 420 1025
+ 123 1241
= 2696 2697
imp 2698 80
all 2699
imp 2700 80
imp 2701 80
all 2702
imp 2703 80
imp 2704 100
imp 100 2704
imp 2706 80
imp 2705 2707
imp 2708 80
imp 2695 2709
imp 2683 2710
all 2711
all 2712
all 2713
spec 699 17 859
spec 2714 108 2715
spec 2671 0 2716
spec 2628 5 2717
spec 2587 1 2718
mp 713 2719 859
mp 2519 2720 859
mp 2550 859 859
intro 2722
intro 2723
mp 2553 2721 2724
intro 2725
dne 2726
= 268 123
imp 2728 80
all 2729
imp 2730 80
= 360 5
imp 2732 80
all 2733
imp 2734 80
= 2455 2573
imp 2736 80
all 2737
imp 2738 80
imp 2739 80
all 2740
imp 2741 80
imp 2735 2742
spec 543 17 859
spec 2743 108 2744
mp 2731 2745 859
mp 2549 2727 2746
subst 462 1 0 2542 2747
mp 286 859 2748
intro 2749
gen 2750
mp 2521 2526 2751
intro 2752
dne 2753
intro 2754
mp 739 2508 2755
intro 2756
intro 2757
gen 2758
gen 2759
gen 2760
mp 746 2427 2761
intro 2762
= 0 0
imp 286 2764
+ 67 0
= 2766 0
imp 2767 80
all 2768
imp 2769 80
imp 2770 80
imp 292 2771
imp 2772 80
imp 292 2773
imp 2774 80
imp 2765 2775
imp 2776 80
= 702 0
imp 2778 80
all 2779
imp 2780 80
imp 2781 80
imp 585 2782
imp 2783 80
imp 267 2784
imp 2785 80
imp 382 2786
imp 2787 80
imp 2519 100
imp 2788 2789
= 165 123
imp 2791 80
all 2792
imp 2793 80
= 1845 0
imp 2795 80
all 2796
imp 2797 80
imp 2798 80
imp 2794 2799
imp 2800 80
imp 1754 2801
imp 2802 80
imp 1776 2803
imp 2804 80
imp 2538 100
imp 2805 2806
all 2807
all 2790
all 2809
spec 718 0 859
spec 2810 5 2811
spec 2808 1 2812
spec 2790 0 2813
mp 730 2814 859
intro 1715
mp 2765 859 2816
mp 292 859 859
* 5 0
+ 2819 0
= 2820 0
spec 2768 0 859
* 17 0
+ 2823 0
= 2824 1
= 2824 1774
mul0 5
law 2827
refl 2820
law 2829
subst 2826 2819 0 2828 2830
subst 2825 1744 0 1801 2831
mp 2821 2822 2832
intro 2833
mp 2770 2818 2834
intro 2835
intro 2836
mp 2774 2817 2837
intro 2838
mp 2777 2815 2839
intro 2840
gen 2841
gen 2842
mp 733 2763 2843
intro 2844
imp 2559 704
imp 2846 80
= 1845 420
imp 2848 80
all 2849
imp 2850 80
imp 2851 80
imp 2794 2852
imp 2853 80
imp 445 2849
imp 2855 80
imp 2251 80
imp 100 2857
= 1844 420
imp 2859 80
imp 771 2860
imp 2861 80
= 1316 677
imp 2863 80
all 2864
imp 2865 80
= 1847 677
imp 2867 80
imp 2866 2868
imp 2869 80
= 123 1
imp 2871 80
imp 37 2872
imp 2873 80
imp 822 2874
imp 2870 2875
s 677
+ 2877 1
= 2878 773
imp 2879 80
all 2880
imp 2881 80
+ 1112 420
= 2883 773
imp 2884 80
imp 2882 2885
imp 2886 80
imp 996 80
imp 461 2888
imp 2889 80
imp 2290 2890
imp 2887 2891
all 2892
* 773 123
+ 2894 17
= 2895 877
imp 2896 80
imp 1258 2897
imp 2898 80
= 123 5
imp 2900 463
imp 2901 80
imp 1210 2902
imp 2899 2903
all 2904
all 2905
spec 2320 5 2336
spec 2906 108 2907
spec 2893 1 2908
spec 2876 17 2909
mp 2862 2910 859
mp 2856 2911 859
mp 2858 2912 2345
intro 2913
dne 2914
intro 2915
mp 445 859 859
mp 2848 2917 859
intro 2918
mp 2856 2916 2919
mp 2251 859 2920
intro 2921
gen 2922
mp 2850 859 2923
intro 2924
dne 2925
intro 2926
mp 2851 859 859
intro 2928
intro 2929
mp 2853 859 2930
intro 2931
dne 2932
mp 2851 2927 2933
intro 2934
mp 2794 859 859
intro 2936
intro 2937
mp 2853 859 2938
intro 2939
dne 2940
mp 2794 2935 2941
intro 2942
= 5 123
imp 856 2944
imp 1754 2854
imp 2946 80
imp 2945 2947
mp 2946 859 859
intro 2949
intro 2950
mp 2948 859 2951
intro 2952
dne 2953
mp 1754 2954 2249
mp 2854 2943 2955
intro 2956
mp 2559 859 859
mp 703 2958 859
intro 2959
mp 2847 2957 2960
mp 37 859 2961
intro 2962
gen 2963
mp 705 859 2964
intro 2965
dne 2966
intro 2967
mp 706 859 859
intro 2969
intro 2970
mp 708 859 2971
intro 2972
dne 2973
mp 706 2968 2974
intro 2975
mp 585 859 859
intro 2977
intro 2978
mp 708 859 2979
intro 2980
dne 2981
mp 585 2976 2982
intro 2983
mp 710 859 859
intro 2985
intro 2986
mp 712 859 2987
intro 2988
dne 2989
mp 267 2990 2219
mp 709 2984 2991
mp 100 859 2992
intro 2993
mp 263 859 859
intro 2995
intro 2996
mp 279 859 2997
intro 2998
dne 2999
mp 261 3000 859
subst 1749 1 108 3001 1769
mp 701 859 859
intro 3003
intro 3004
mp 712 859 3005
intro 3006
dne 3007
mp 261 3008 859
subst 462 108 1 3002 3009
mp 100 859 3010
intro 3011
mp 2200 2994 3012
intro 3013
dne 3014
intro 3015
intro 3016
gen 3017
gen 3018
gen 3019
gen 3020
mp 719 2845 3021
intro 3022
imp 641 80
+ 108 678
+ 17 680
= 3025 3026
imp 3027 80
all 3028
imp 3029 80
imp 3030 80
all 3031
imp 3032 80
+ 123 983
+ 17 1163
= 3034 3035
imp 3036 80
all 3037
imp 3038 80
imp 3039 80
all 3040
imp 3041 80
imp 803 462
imp 2261 3043
imp 3042 3044
+ 108 1025
+ 17 1241
= 3046 3047
imp 3048 80
all 3049
imp 3050 80
imp 3051 80
all 3052
imp 3053 80
imp 928 100
imp 1180 3055
imp 3054 3056
all 3057
spec 590 123 859
spec 3058 5 3059
spec 3045 1 3060
= 679 3026
imp 3062 80
all 3063
imp 3064 80
imp 3065 80
all 3066
imp 3067 80
+ 420 680
= 3025 3069
imp 3070 80
all 3071
imp 3072 80
imp 3073 80
all 3074
imp 3075 80
+ 677 1163
= 3034 3077
imp 3078 80
all 3079
imp 3080 80
imp 3081 80
all 3082
imp 3083 80
+ 677 983
= 3085 3035
imp 3086 80
all 3087
imp 3088 80
imp 3089 80
all 3090
imp 3091 80
imp 3092 3042
imp 3084 3093
+ 108 1241
= 2696 3095
imp 3096 80
all 3097
imp 3098 80
imp 3099 80
all 3100
imp 3101 80
= 2696 3047
imp 3103 80
all 3104
imp 3105 80
imp 3106 80
all 3107
imp 3108 80
imp 3054 3109
imp 3102 3110
all 3111
+ 123 1371
+ 108 1321
= 3113 3114
imp 3115 80
all 3116
imp 3117 80
imp 3118 80
all 3119
imp 3120 80
+ 108 1371
+ 17 1321
= 3122 3123
imp 3124 80
all 3125
imp 3126 80
imp 3127 80
all 3128
imp 3129 80
= 3113 3123
imp 3131 80
all 3132
imp 3133 80
imp 3134 80
all 3135
imp 3136 80
imp 3130 3137
imp 3121 3138
all 3139
all 3140
spec 612 123 859
spec 3141 5 3142
spec 3112 108 3143
spec 3094 1 3144
imp 895 2477
= 901 420
imp 3147 80
all 3148
imp 3149 80
imp 3150 80
imp 803 3151
imp 3152 80
imp 900 3153
imp 3154 80
imp 3146 3155
imp 3156 80
+ 17 983
= 3158 3077
imp 3159 80
all 3160
imp 3161 80
imp 3162 80
all 3163
imp 3164 80
imp 3157 3165
= 1 420
imp 286 3167
= 297 677
imp 3169 80
all 3170
imp 3171 80
imp 3172 80
imp 296 3173
imp 3174 80
imp 292 3175
imp 3176 80
imp 3168 3177
imp 3178 80
+ 773 268
= 342 3180
imp 3181 80
all 3182
imp 3183 80
imp 3184 80
all 3185
imp 3186 80
imp 3179 3187
all 3188
spec 497 108 859
spec 3189 123 3190
spec 3166 5 3191
mp 663 3192 859
mp 3076 3145 3193
+ 123 678
= 3195 3026
imp 3196 80
all 3197
imp 3198 80
imp 3199 80
all 3200
imp 3201 80
+ 420 1163
= 3085 3203
imp 3204 80
all 3205
imp 3206 80
imp 3207 80
all 3208
imp 3209 80
+ 420 983
= 3211 3035
imp 3212 80
all 3213
imp 3214 80
imp 3215 80
all 3216
imp 3217 80
imp 3218 3092
imp 3210 3219
+ 773 1025
= 3221 3095
imp 3222 80
all 3223
imp 3224 80
imp 3225 80
all 3226
imp 3227 80
= 3221 3047
imp 3229 80
all 3230
imp 3231 80
imp 3232 80
all 3233
imp 3234 80
imp 3054 3235
imp 3228 3236
all 3237
spec 3141 108 3142
spec 3238 17 3239
spec 3220 1 3240
mp 688 3241 859
+ 17 678
= 3243 681
imp 3244 80
all 3245
imp 3246 80
imp 3247 80
all 3248
imp 3249 80
+ 108 983
= 3251 3035
imp 3252 80
all 3253
imp 3254 80
imp 3255 80
all 3256
imp 3257 80
+ 108 1163
= 3158 3259
imp 3260 80
all 3261
imp 3262 80
imp 3263 80
all 3264
imp 3265 80
imp 3258 3266
+ 17 1025
= 3268 3095
imp 3269 80
all 3270
imp 3271 80
imp 3272 80
all 3273
imp 3274 80
imp 3054 3275
all 3276
spec 380 123 859
spec 3277 1 3278
spec 3267 17 3279
imp 895 262
= 901 123
imp 3282 80
all 3283
imp 3284 80
imp 3285 80
imp 803 3286
imp 3287 80
imp 900 3288
imp 3289 80
imp 3281 3290
imp 3291 80
= 3158 3203
imp 3293 80
all 3294
imp 3295 80
imp 3296 80
all 3297
imp 3298 80
imp 3292 3299
spec 2499 123 2500
spec 3300 1 3301
mp 676 3302 859
mp 3250 3280 3303
mp 3202 3242 3304
mp 3068 3194 3305
mp 3033 3061 3306
mp 660 859 859
intro 3308
intro 3309
mp 662 859 3310
intro 3311
dne 3312
= 0 123
imp 3314 80
= 2 420
imp 3316 80
all 3317
imp 3318 80
spec 1709 123 1710
spec 93 123 859
mp 3319 3320 3321
subst 187 0 123 859 1715
mp 641 859 3323
intro 3324
mp 3315 3322 3325
mp 647 3313 3326
mp 651 859 859
intro 3328
intro 3329
mp 658 3327 3330
intro 3331
dne 3332
mp 651 3307 3333
mp 673 859 859
intro 3335
intro 3336
mp 675 859 3337
intro 3338
dne 3339
mp 647 3340 3326
mp 671 3341 2360
intro 3342
dne 3343
mp 455 3334 3344
mp 100 859 3345
intro 3346
mp 664 859 859
intro 3348
intro 3349
mp 675 859 3350
intro 3351
dne 3352
mp 641 3353 859
subst 1749 1 17 3354 1769
+ 420 624
+ 123 48
= 3356 3357
imp 3358 80
all 3359
imp 3360 80
imp 3361 80
all 3362
imp 3363 80
imp 3364 2251
imp 2251 3364
imp 3366 80
imp 3365 3367
+ 677 624
= 3369 626
imp 3370 80
all 3371
imp 3372 80
imp 3373 80
all 3374
imp 3375 80
imp 3376 2871
imp 2871 3376
imp 3378 80
imp 3377 3379
imp 3380 80
spec 639 108 859
spec 3381 17 3382
mp 3365 859 859
intro 3384
intro 3385
mp 3368 3383 3386
intro 3387
dne 3388
+ 677 66
+ 420 67
= 3390 3391
imp 3392 80
all 3393
imp 3394 80
imp 3395 80
all 3396
imp 3397 80
subst 3398 123 0 859 859
mp 3364 3389 3399
subst 2871 17 1 3355 3400
mp 643 859 859
intro 3402
intro 3403
mp 662 859 3404
intro 3405
dne 3406
mp 641 3407 859
subst 462 108 1 3401 3408
mp 100 859 3409
intro 3410
mp 3024 3347 3411
intro 3412
dne 3413
intro 3414
mp 689 859 3415
= 3025 681
imp 3417 80
all 3418
imp 3419 80
imp 3420 80
all 3421
imp 3422 80
+ 108 680
= 679 3424
imp 3425 80
all 3426
imp 3427 80
imp 3428 80
all 3429
imp 3430 80
= 3085 2655
imp 3432 80
all 3433
imp 3434 80
imp 3435 80
all 3436
imp 3437 80
imp 3042 3092
imp 3438 3439
spec 3238 5 3239
spec 3440 17 3441
= 3158 2655
imp 3443 80
all 3444
imp 3445 80
imp 3446 80
all 3447
imp 3448 80
imp 3042 3449
spec 3277 5 3278
spec 3450 108 3451
mp 3076 3452 3193
mp 3431 3442 3453
subst 287 5 1 859 1685
subst 3299 1 5 3455 3303
mp 3423 3454 3456
intro 3457
mp 690 3416 3458
intro 3459
intro 3460
intro 3461
gen 3462
gen 3463
gen 3464
gen 3465
gen 3466
mp 700 3023 3467
intro 3468
* 0 17
+ 123 3470
= 3471 1
= 625 1
add0 17
law 3474
= 625 109
spec 49 1 859
refl 626
law 3478
subst 3476 48 0 3477 3479
subst 3473 1747 17 3475 3480
subst 3472 626 17 3481 859
= 1 3471
+ 108 0
add0 108
law 3485
= 3471 124
spec 49 5 859
refl 625
law 3489
subst 3487 624 0 3488 3490
subst 3472 3484 108 3486 3491
subst 3483 625 108 3492 3490
subst 2871 625 17 3482 3493
mp 2251 859 3494
intro 3495
gen 3496
mp 629 859 3497
intro 3498
dne 3499
mp 37 859 3500
intro 3501
gen 3502
mp 632 859 3503
intro 3504
dne 3505
intro 3506
mp 634 859 3507
+ 123 624
= 3509 626
imp 3510 80
all 3511
imp 3512 80
imp 3513 80
all 3514
imp 3515 80
+ 17 624
= 3517 626
imp 3518 80
all 3519
imp 3520 80
imp 3521 80
all 3522
imp 3523 80
spec 622 0 859
spec 3524 5 3525
subst 3516 5 1 859 3526
intro 3527
mp 635 3508 3528
intro 3529
gen 3530
gen 3531
mp 640 3469 3532
intro 3533
+ 5 2823
+ 5 67
= 3535 3536
imp 3537 80
all 3538
imp 3539 80
spec 619 0 859
+ 1 2819
= 3542 3542
spec 3538 0 859
refl 3542
law 3545
mp 3543 3544 3546
intro 3547
mp 3540 3541 3548
intro 3549
gen 3550
gen 3551
mp 623 3534 3552
intro 3553
= 3211 2655
imp 3555 80
all 3556
imp 3557 80
imp 3558 80
all 3559
+ 420 1241
= 3221 3561
imp 3562 80
all 3563
imp 3564 80
imp 3565 80
all 3566
imp 3567 80
+ 877 1371
+ 677 1321
= 3569 3570
imp 3571 80
all 3572
imp 3573 80
imp 3574 80
all 3575
imp 3576 80
* 877 129
+ 773 3578
= 3579 3561
imp 3580 80
all 3581
imp 3582 80
spec 3575 131 859
* 773 131
+ 677 3585
* 773 25
+ 123 3587
= 3586 3588
spec 3581 25 859
= 3579 1
* 773 108
+ 677 3592
+ 3593 983
* 877 123
+ 773 3595
+ 3596 1009
= 3597 1
+ 420 1872
+ 3599 983
+ 677 2310
+ 3601 1009
= 3602 1
+ 3211 1872
+ 677 1009
+ 3605 2310
= 3606 1
+ 2655 1872
+ 2696 2310
= 3609 1
* 1 773
* 17 773
+ 3612 123
+ 3611 3613
* 877 131
+ 420 3615
= 1 3616
= 3616 1
+ 3611 3612
+ 123 3619
* 5 877
* 108 877
+ 3621 3622
+ 420 3623
= 3624 1
+ 123 3612
+ 3611 3626
+ 420 3622
+ 3621 3628
+ 3621 1
= 3629 3630
+ 1 420
= 2069 3632
spec 15 123 859
spec 3633 3612 3634
refl 3627
law 3636
subst 3631 3626 3613 3635 3637
+ 420 3630
+ 3621 2069
= 3639 3640
+ 677 8
+ 677 1
+ 5 3643
= 3642 3644
all 3645
spec 34 123 859
spec 3646 3611 3647
spec 3641 3612 3648
subst 3625 3627 3614 3638 3649
= 3616 2069
= 3615 1
* 773 42
* 877 572
= 3654 1
+ 1163 1872
+ 1025 2310
= 3657 1
+ 3611 1872
+ 3621 2310
= 3660 3630
* 1 877
= 1241 3662
spec 63 773 859
spec 3663 17 3664
refl 3659
law 3666
subst 3661 1872 3612 3665 3667
+ 1 2310
= 3657 3669
spec 3663 1 3664
refl 3656
law 3672
subst 3670 1163 3611 3671 3673
subst 3658 3659 3619 3668 3674
+ 1025 1241
= 1391 3676
+ 1371 1321
= 1483 3678
all 3679
spec 71 773 859
spec 3680 1 3681
spec 3677 17 3682
subst 3655 3656 3619 3675 3683
= 3615 1241
= 109 2095
spec 15 17 859
spec 3686 1 3687
refl 3587
law 3689
subst 3685 25 42 3688 3690
subst 3652 3653 3619 3684 3691
refl 3588
law 3693
subst 3651 3587 3619 3692 3694
subst 3618 3620 3614 3650 3695
subst 3617 3588 3614 3696 3694
+ 3611 123
+ 3698 3612
+ 3621 420
+ 3700 3622
= 3701 1
+ 3700 1
= 3703 3640
* 17 969
+ 3705 5
+ 3706 1
+ 3705 8
= 3707 3708
all 3709
spec 23 3611 859
spec 3710 123 3711
spec 3704 3612 3712
subst 3702 3627 3614 3638 3713
+ 3698 1872
+ 3700 2310
= 3716 3703
refl 3715
law 3718
subst 3717 1872 3612 3665 3719
= 3609 3669
= 2696 1
+ 123 3611
spec 3633 3611 3634
= 2696 2069
refl 2655
law 3726
subst 3725 1163 3611 3671 3727
subst 3722 3723 3698 3724 3728
refl 3608
law 3730
subst 3721 2655 3698 3729 3731
subst 3610 3715 3699 3720 3732
subst 3610 3699 3614 3714 3733
subst 3610 3614 3588 3697 3734
= 3606 3669
refl 3604
law 3737
subst 3736 3211 2655 859 3738
subst 3607 3608 3588 3735 3739
* 5 773
+ 3612 420
+ 3741 3742
= 1 3606
+ 3741 420
+ 3745 3612
* 17 877
+ 3747 677
+ 3748 3622
= 3749 1
+ 420 3612
+ 3741 3751
+ 677 3622
+ 3747 3753
+ 3747 1
= 3754 3755
+ 1 677
= 3643 3757
spec 15 420 859
spec 3758 3612 3759
refl 3752
law 3761
subst 3756 3751 3742 3760 3762
+ 3748 1
+ 3747 3643
= 3764 3765
* 108 969
+ 3767 5
+ 3768 1
+ 3767 8
= 3769 3770
all 3771
spec 23 3741 859
spec 3772 420 3773
spec 3766 3612 3774
subst 3750 3752 3743 3763 3775
+ 3745 1872
+ 3748 2310
= 3778 3764
refl 3777
law 3780
subst 3779 1872 3612 3665 3781
= 3605 1
+ 420 3741
spec 3758 3741 3759
= 3605 3643
spec 3663 5 3664
refl 3211
law 3788
subst 3786 983 3741 3787 3789
subst 3783 3784 3745 3785 3790
subst 3736 3211 3745 3791 3738
subst 3607 3777 3746 3782 3792
subst 3607 3746 3743 3776 3793
subst 3744 3604 3743 3794 3738
+ 3742 3741
+ 3622 677
+ 3797 3747
= 3798 1
+ 3612 3745
+ 3622 3755
+ 3622 1
+ 3747 3802
= 3801 3803
* 123 969
+ 3805 8
+ 3805 1
+ 5 3807
= 3806 3808
all 3809
spec 34 3612 859
spec 3810 3741 3811
spec 3804 420 3812
+ 3612 3784
+ 677 3747
+ 3622 3815
= 3816 3802
refl 3814
law 3818
subst 3817 3784 3745 3785 3819
+ 3797 1
+ 3622 3643
= 3821 3822
+ 3805 5
+ 3824 1
= 3825 3806
all 3826
spec 23 3612 859
spec 3827 420 3828
spec 3823 3741 3829
subst 3799 3814 3800 3820 3830
subst 3799 3800 3743 3813 3831
+ 3742 983
+ 3797 1009
= 3834 3821
refl 3833
law 3836
subst 3835 983 3741 3787 3837
+ 1 1009
= 3602 3839
= 3601 1
= 3601 3643
refl 3599
law 3843
subst 3842 1872 3612 3665 3844
subst 3841 3751 3742 3760 3845
refl 3600
law 3847
subst 3840 3599 3742 3846 3848
subst 3603 3833 3796 3838 3849
subst 3603 3796 3743 3832 3850
subst 3603 3743 3604 3795 3851
subst 3603 3604 3588 3740 3852
= 3597 3839
refl 3594
law 3855
subst 3854 3593 3599 859 3856
subst 3598 3600 3588 3853 3857
* 108 773
+ 3859 677
+ 3741 3860
= 1 3597
+ 3860 3741
* 123 877
+ 3864 773
+ 3865 3747
= 3866 1
+ 3741 677
+ 3859 3868
+ 3864 3755
+ 3864 1
+ 3747 3871
= 3870 3872
* 420 969
+ 3874 8
+ 3874 1
+ 5 3876
= 3875 3877
all 3878
spec 34 3859 859
spec 3879 3741 3880
spec 3873 677 3881
+ 677 3741
+ 3859 3883
+ 773 3747
+ 3864 3885
= 3886 3871
+ 1 773
= 1853 3888
spec 15 677 859
spec 3889 3741 3890
refl 3884
law 3892
subst 3887 3883 3868 3891 3893
+ 3865 1
+ 3864 1853
= 3895 3896
+ 3874 5
+ 3898 1
= 3899 3875
all 3900
spec 23 3859 859
spec 3901 677 3902
spec 3897 3741 3903
subst 3867 3884 3869 3894 3904
subst 3867 3869 3861 3882 3905
+ 3860 983
+ 3865 1009
= 3908 3895
refl 3907
law 3910
subst 3909 983 3741 3787 3911
= 3596 1
+ 677 3859
spec 3889 3859 3890
= 3596 1853
spec 3663 108 3664
refl 3593
law 3918
subst 3916 3592 3859 3917 3919
subst 3913 3914 3860 3915 3920
subst 3854 3593 3860 3921 3856
subst 3598 3907 3863 3912 3922
subst 3598 3863 3861 3906 3923
subst 3862 3594 3861 3924 3856
+ 3741 3859
+ 677 3926
+ 3747 3864
+ 773 3928
= 3929 1
+ 3741 3914
+ 773 3864
+ 3747 3932
= 3933 3755
refl 3931
law 3935
subst 3934 3914 3860 3915 3936
+ 773 3755
+ 3747 1853
= 3938 3939
+ 877 8
+ 877 1
+ 5 3942
= 3941 3943
all 3944
spec 34 677 859
spec 3945 3741 3946
spec 3940 3859 3947
subst 3930 3931 3861 3937 3948
= 3579 1853
= 3578 1
* 773 572
* 877 510
= 3953 1
+ 983 3592
+ 1009 3595
= 3956 1
+ 3741 3592
+ 3747 3595
= 3959 3755
refl 3958
law 3961
subst 3960 3592 3859 3917 3962
+ 1 3595
= 3956 3964
refl 3955
law 3966
subst 3965 983 3741 3787 3967
subst 3957 3958 3926 3963 3968
* 877 25
+ 1009 1241
= 3970 3971
spec 3680 5 3681
spec 3972 108 3973
subst 3954 3955 3926 3969 3974
= 3578 1241
spec 2059 5 2060
refl 3585
law 3978
subst 3976 131 572 3977 3979
subst 3951 3952 3926 3975 3980
refl 3586
law 3982
subst 3950 3585 3926 3981 3983
subst 3591 3927 3861 3949 3984
subst 3591 3861 3594 3925 3985
subst 3591 3594 3588 3858 3986
mp 3589 3590 3987
intro 3988
mp 3583 3584 3989
intro 3990
mp 3577 859 3991
intro 3992
gen 3993
mp 3557 859 3994
intro 3995
dne 3996
mp 3568 859 3997
intro 3998
gen 3999
mp 3560 859 4000
intro 4001
dne 4002
mp 3438 859 4003
intro 4004
gen 4005
mp 527 859 4006
intro 4007
dne 4008
mp 3431 859 4009
intro 4010
gen 4011
mp 530 859 4012
intro 4013
dne 4014
intro 4015
intro 4016
gen 4017
gen 4018
gen 4019
gen 4020
mp 613 3554 4021
intro 4022
= 8 108
imp 4024 80
all 4025
imp 4026 80
imp 4027 462
imp 117 4028
spec 210 5 859
spec 4029 1 4030
+ 5 123
= 441 4032
imp 4033 80
all 4034
imp 4035 80
imp 4036 117
imp 607 4037
+ 5 420
= 165 4039
imp 4040 80
all 4041
imp 4042 80
imp 4043 104
imp 3033 4044
all 4045
spec 580 17 859
spec 4046 5 4047
spec 4038 1 4048
mp 368 4049 859
= 109 572
imp 4051 80
all 4052
imp 4053 80
= 124 5
imp 4055 80
all 4056
imp 4057 80
= 441 5
imp 4059 80
all 4060
imp 4061 80
imp 4058 4062
imp 2559 4063
= 419 17
imp 4065 80
all 4066
imp 4067 80
= 419 5
imp 4069 80
all 4070
imp 4071 80
imp 104 4072
imp 4068 4073
all 4074
spec 121 6 859
spec 4075 17 4076
spec 4064 42 4077
mp 585 4078 859
spec 4052 1 859
mp 2170 4080 3688
intro 4081
mp 4054 4079 4082
mp 576 4050 4083
mp 104 4031 4084
= 7 513
imp 4086 80
all 4087
imp 4088 80
= 165 4032
imp 4090 80
all 4091
imp 4092 80
imp 4093 104
imp 600 4094
spec 4046 1 4047
spec 4095 5 4096
+ 123 514
= 2455 4098
imp 4099 80
all 4100
imp 4101 80
imp 4102 80
all 4103
imp 4104 80
imp 607 4105
= 3243 3424
imp 4107 80
all 4108
imp 4109 80
imp 4110 80
all 4111
imp 4112 80
imp 3033 4113
all 4114
spec 380 17 859
spec 4115 5 4116
spec 4106 1 4117
mp 368 4118 859
mp 377 4097 4119
= 109 513
imp 4121 80
all 4122
imp 4123 80
imp 4058 182
imp 2794 4125
= 441 17
imp 4127 80
all 4128
imp 4129 80
imp 104 4062
imp 4130 4131
all 4132
spec 121 189 859
spec 4133 17 4134
spec 4126 2140 4135
mp 246 4136 859
= 18 2140
spec 4122 5 859
spec 3686 5 3687
mp 4138 4139 4140
intro 4141
mp 4124 4137 4142
mp 4089 4120 4143
mp 200 4085 4144
intro 4145
intro 4146
intro 4147
gen 4148
gen 4149
gen 4150
mp 591 4023 4151
intro 4152
= 165 17
imp 4154 80
all 4155
imp 4156 80
spec 177 5 859
+ 572 1
= 4159 17
imp 4160 80
all 4161
imp 4162 80
= 441 510
imp 4164 80
all 4165
imp 4166 80
+ 510 1
= 4168 5
imp 4169 80
all 4170
imp 4171 80
imp 4172 4062
imp 4167 4173
spec 4075 42 4076
spec 4174 5 4175
mp 576 4176 859
imp 182 4172
imp 600 4178
+ 17 420
+ 4180 1
= 4181 5
imp 4182 80
all 4183
imp 4184 80
imp 182 4185
imp 3033 4186
all 4187
spec 570 17 859
spec 4188 1 4189
spec 4179 5 4190
mp 377 4191 4119
imp 117 80
imp 4193 246
spec 416 5 859
spec 4194 1 4195
mp 196 4196 859
mp 296 4192 4197
mp 4163 4177 4198
mp 4157 4158 4199
intro 4200
dne 4201
intro 4202
intro 4203
gen 4204
gen 4205
gen 4206
mp 581 4153 4207
intro 4208
= 25 164
imp 4210 80
all 4211
imp 4212 80
= 109 224
imp 4214 80
all 4215
imp 4216 80
imp 4062 117
imp 4217 4218
= 124 17
imp 4220 80
all 4221
imp 4222 80
imp 104 4058
imp 4223 4224
all 4225
spec 121 5 859
spec 4226 6 4227
spec 4219 1 4228
spec 98 5 859
mp 4213 4229 4230
mp 182 4231 859
+ 108 123
+ 4233 1
= 4234 17
imp 4235 80
all 4236
imp 4237 80
= 155 17
imp 4239 80
all 4240
imp 4241 80
= 4234 131
imp 4243 80
all 4244
imp 4245 80
+ 123 420
+ 4247 1
= 4248 129
imp 4249 80
all 4250
imp 4251 80
= 130 5
imp 4253 80
all 4254
imp 4255 80
= 4248 5
imp 4257 80
all 4258
imp 4259 80
imp 4256 4260
imp 4252 4261
+ 420 677
+ 4263 1
= 4264 17
imp 4265 80
all 4266
imp 4267 80
= 4264 5
imp 4269 80
all 4270
imp 4271 80
imp 104 4272
imp 4268 4273
all 4274
spec 121 513 859
spec 4275 25 4276
spec 4262 5 4277
= 109 108
imp 4279 80
all 4280
imp 4281 80
= 124 123
imp 4283 80
all 4284
imp 4285 80
= 2069 5
imp 4287 80
all 4288
imp 4289 80
+ 123 5
= 4248 4291
imp 4292 80
all 4293
imp 4294 80
imp 4290 4295
imp 4286 4296
= 2069 420
imp 4298 80
all 4299
imp 4300 80
+ 420 17
+ 4302 1
+ 420 5
= 4303 4304
imp 4305 80
all 4306
imp 4307 80
imp 104 4308
imp 4301 4309
all 4310
= 3643 108
imp 4312 80
all 4313
imp 4314 80
+ 677 17
+ 4316 1
= 4317 131
imp 4318 80
all 4319
imp 4320 80
imp 104 4321
imp 4315 4322
all 4323
all 4324
spec 140 17 859
spec 4325 17 4326
spec 4311 108 4327
spec 4297 1 4328
spec 88 17 859
mp 4282 4329 4330
= 514 5
imp 4332 80
all 4333
imp 4334 80
imp 188 4290
imp 4335 4336
spec 508 108 859
spec 4337 1 4338
+ 129 514
= 523 4340
imp 4341 80
all 4342
imp 4343 80
imp 4344 80
all 4345
imp 4346 80
imp 4347 2735
imp 2735 4347
imp 4349 80
imp 4348 4350
+ 4302 680
= 679 4352
imp 4353 80
all 4354
imp 4355 80
imp 4356 80
all 4357
imp 4358 80
imp 4359 4335
imp 4335 4359
imp 4361 80
imp 4360 4362
imp 4363 80
+ 545 1163
= 3251 4365
imp 4366 80
all 4367
imp 4368 80
imp 4369 80
all 4370
imp 4371 80
= 680 5
imp 4373 80
all 4374
imp 4375 80
imp 4372 4376
imp 4376 4372
imp 4378 80
imp 4377 4379
imp 4380 80
all 4381
spec 560 108 859
spec 4382 17 4383
spec 4364 1 4384
mp 4348 859 859
intro 4386
intro 4387
mp 4351 4385 4388
intro 4389
dne 4390
= 1 131
refl 25
law 4393
subst 4392 25 5 859 4394
subst 3068 5 25 4395 859
mp 4347 4391 4396
mp 2735 4339 4397
mp 188 4398 859
mp 4058 4331 4399
mp 4246 4278 4400
= 131 1
imp 4402 4256
spec 106 25 859
spec 4403 5 4404
mp 101 4405 859
mp 4242 4401 4406
intro 4407
imp 4072 2292
spec 185 17 859
spec 4409 5 4410
mp 4130 4411 859
= 3484 1
= 3484 109
subst 1749 1 0 859 1769
refl 1747
law 4416
subst 4414 0 1 4415 4417
subst 4413 25 5 859 4418
= 1 3484
subst 4420 1747 17 3475 4417
subst 1743 1747 5 4419 4421
mp 37 4412 4422
intro 4423
mp 188 4408 4424
mp 4238 859 4425
intro 4426
gen 4427
mp 103 4232 4428
intro 4429
dne 4430
intro 4431
intro 4432
gen 4433
gen 4434
gen 4435
mp 571 4209 4436
intro 4437
imp 2742 2735
spec 356 17 859
spec 4439 1 4440
+ 545 358
+ 3484 360
= 4442 4443
imp 4444 80
all 4445
imp 4446 80
imp 4447 80
all 4448
imp 4449 80
+ 513 511
+ 1747 514
= 4451 4452
imp 4453 80
all 4454
imp 4455 80
imp 4456 80
all 4457
imp 4458 80
= 592 2573
imp 4460 80
all 4461
imp 4462 80
imp 4463 80
all 4464
imp 4465 80
imp 4459 4466
+ 510 678
+ 513 680
= 4468 4469
imp 4470 80
all 4471
imp 4472 80
imp 4473 80
all 4474
imp 4475 80
= 3195 3424
imp 4477 80
all 4478
imp 4479 80
imp 4480 80
all 4481
imp 4482 80
imp 4476 4483
all 4484
+ 510 983
+ 513 1163
= 4486 4487
imp 4488 80
all 4489
imp 4490 80
imp 4491 80
all 4492
imp 4493 80
= 3034 3259
imp 4495 80
all 4496
imp 4497 80
imp 4498 80
all 4499
imp 4500 80
imp 4494 4501
all 4502
all 4503
spec 535 17 859
spec 4504 1 4505
spec 4485 0 4506
spec 4467 5 4507
+ 830 511
= 4509 593
imp 4510 80
all 4511
imp 4512 80
imp 4513 80
all 4514
imp 4515 80
= 1 1747
add0 5
law 4518
subst 4517 1746 5 4519 1772
refl 8
law 4521
spec 4106 8 4117
mp 553 4523 859
subst 4105 8 8 4522 4524
subst 4516 5 1746 4520 4525
mp 4450 4508 4526
mp 2443 4441 4527
intro 4528
mp 554 859 4529
= 4442 370
imp 4531 80
all 4532
imp 4533 80
imp 4534 80
all 4535
imp 4536 80
+ 830 514
= 2455 4538
imp 4539 80
all 4540
imp 4541 80
imp 4542 80
all 4543
imp 4544 80
imp 4516 4545
spec 4115 8 4116
spec 4546 5 4547
+ 123 0
+ 4549 514
= 2455 4550
imp 4551 80
all 4552
imp 4553 80
imp 4554 80
all 4555
imp 4556 80
imp 4466 4459
imp 4483 4476
all 4559
imp 4501 4494
all 4561
all 4562
spec 540 17 859
spec 4563 1 4564
spec 4560 0 4565
spec 4558 5 4566
spec 2743 1 2744
mp 331 4568 859
mp 2443 4567 4569
subst 4557 8 8 4522 4570
subst 4516 1746 5 4519 4571
mp 4537 4548 4572
intro 4573
mp 555 4530 4574
intro 4575
gen 4576
gen 4577
gen 4578
mp 561 4438 4579
intro 4580
= 359 2436
imp 4582 80
all 4583
imp 4584 80
imp 4585 80
all 4586
imp 4587 80
* 108 0
+ 17 4589
= 4590 343
imp 4591 80
all 4592
imp 4593 80
spec 4586 0 859
+ 0 67
= 3535 4596
spec 4592 1 859
= 4590 1
= 144 1
* 1 17
+ 0 144
= 1 4602
= 4602 1
+ 0 4601
spec 3 4601 859
= 4602 2
* 1 108
= 268 4608
spec 63 17 859
spec 4609 1 4610
refl 4596
law 4612
subst 4607 67 4601 4611 4613
subst 4604 4605 4601 4606 4614
subst 4603 4596 4601 4615 4613
subst 4600 4601 4596 4616 4611
= 1 144
refl 67
law 4619
subst 4618 67 5 859 4620
subst 462 67 4596 4617 4621
= 4590 25
mul0 17
law 4624
refl 3535
law 4626
subst 4623 2823 0 4625 4627
subst 4599 1746 5 4519 4628
subst 4599 5 4596 4622 4629
mp 4597 4598 4630
intro 4631
mp 4594 4595 4632
intro 4633
mp 4588 859 4634
intro 4635
gen 4636
mp 353 859 4637
intro 4638
dne 4639
intro 4640
gen 4641
gen 4642
mp 544 4581 4643
intro 4644
+ 108 420
+ 4646 678
+ 4233 680
= 4647 4648
imp 4649 80
all 4650
imp 4651 80
imp 4652 80
all 4653
imp 4654 80
+ 123 677
+ 4656 983
+ 4247 1163
= 4657 4658
imp 4659 80
all 4660
imp 4661 80
imp 4662 80
all 4663
imp 4664 80
+ 4646 1856
= 4666 4648
imp 4667 80
all 4668
imp 4669 80
spec 4663 5 859
spec 4668 1 859
= 4666 1
+ 17 523
+ 420 1856
+ 108 4675
= 4676 1
+ 17 524
+ 108 3195
= 4679 1
+ 2097 513
+ 4233 678
= 1 4682
= 4682 1
+ 513 2097
* 5 677
+ 4233 4686
= 4687 1
+ 2097 108
+ 17 4689
+ 4686 1
+ 108 4691
+ 4686 109
= 4692 4693
+ 123 8
+ 5 124
= 4695 4696
all 4697
spec 34 17 859
spec 4698 2097 4699
spec 4694 108 4700
+ 108 2097
+ 17 4702
+ 123 4686
+ 108 4704
= 4705 109
spec 2059 2097 2060
refl 4703
law 4708
subst 4706 4702 4689 4707 4709
+ 108 124
= 4234 4711
+ 4291 1
= 4713 4695
all 4714
spec 23 17 859
spec 4715 108 4716
spec 4712 2097 4717
subst 4688 4703 4690 4710 4718
subst 4688 4690 4681 4701 4719
= 4682 4234
* 1 677
= 680 4722
spec 63 420 859
spec 4723 1 4724
refl 515
law 4726
subst 4721 514 2097 4725 4727
subst 4684 4685 4681 4720 4728
subst 4683 515 4681 4729 4727
= 4679 109
= 3195 1
= 3195 124
refl 524
law 4734
subst 4733 514 2097 4725 4735
subst 4732 4702 4689 4707 4736
refl 4678
law 4738
subst 4731 524 4689 4737 4739
subst 4680 4690 4681 4701 4740
subst 4680 4681 515 4730 4741
= 4676 109
refl 4674
law 4744
subst 4743 523 524 859 4745
subst 4677 4678 515 4742 4746
+ 2029 510
= 1 4676
+ 2029 123
+ 17 4750
+ 2121 1
+ 108 4752
+ 2121 109
= 4753 4754
spec 4698 2029 4699
spec 4755 123 4756
= 4675 1
+ 123 2029
spec 3633 2029 3634
= 4675 2069
spec 4723 5 4724
refl 523
law 4763
subst 4761 511 2029 4762 4764
subst 4758 4759 4750 4760 4765
subst 4743 523 4750 4766 4745
subst 4677 4751 4748 4757 4767
subst 4749 4674 4748 4768 4745
+ 510 2029
+ 4646 2121
= 4771 1
+ 17 4759
+ 420 2121
+ 108 4774
= 4775 109
refl 4773
law 4777
subst 4776 4759 4750 4760 4778
+ 4646 1
+ 108 2069
= 4780 4781
spec 4715 123 4716
spec 4782 2029 4783
subst 4772 4773 4751 4779 4784
subst 4772 4751 4748 4757 4785
= 4666 4780
refl 512
law 4788
subst 4787 511 2029 4762 4789
subst 4673 4770 4748 4786 4790
subst 4673 4748 4674 4769 4791
subst 4673 4674 515 4747 4792
mp 516 4672 4793
intro 4794
mp 4670 4671 4795
intro 4796
mp 4665 859 4797
intro 4798
gen 4799
mp 527 859 4800
intro 4801
dne 4802
mp 4655 859 4803
intro 4804
gen 4805
mp 530 859 4806
intro 4807
dne 4808
intro 4809
gen 4810
gen 4811
gen 4812
gen 4813
mp 541 4645 4814
intro 4815
= 4675 681
imp 4817 80
all 4818
imp 4819 80
spec 3208 5 859
spec 4818 1 859
= 4674 4678
+ 1 4675
+ 1 3195
= 4824 4825
= 4675 3195
imp 4826 4827
+ 1 3593
= 4829 13
= 3593 5
imp 4830 4831
all 4832
spec 46 523 859
spec 4833 524 4834
spec 4828 17 4835
= 1 4679
subst 4837 4678 4681 4741 4739
subst 4684 4681 4678 4838 4729
subst 4673 515 4678 4839 859
= 1 4666
subst 4841 512 4748 4791 4789
subst 4677 4748 512 4842 4768
subst 4677 512 4678 4840 4843
mp 4823 4836 4844
mp 525 4822 4845
intro 4846
mp 4820 4821 4847
intro 4848
mp 3210 859 4849
intro 4850
gen 4851
mp 518 859 4852
intro 4853
dne 4854
mp 688 859 4855
intro 4856
gen 4857
mp 521 859 4858
intro 4859
dne 4860
intro 4861
gen 4862
gen 4863
gen 4864
gen 4865
mp 536 4816 4866
intro 4867
= 748 17
imp 4869 80
all 4870
imp 4871 80
= 109 144
imp 4873 80
all 4874
imp 4875 80
= 124 142
imp 4877 80
all 4878
imp 4879 80
= 143 5
imp 4881 80
all 4882
imp 4883 80
imp 4884 4058
imp 4880 4885
= 2069 17
imp 4887 80
all 4888
imp 4889 80
imp 104 4290
imp 4890 4891
all 4892
spec 121 17 859
spec 4893 67 4894
spec 4886 5 4895
= 124 358
imp 4897 80
all 4898
imp 4899 80
imp 216 4900
spec 504 17 859
spec 4901 1 4902
spec 1709 1 1710
spec 93 1 859
mp 93 4904 4905
subst 187 0 1 859 1715
mp 187 859 4907
intro 4908
mp 1707 4906 4909
mp 216 4903 4910
mp 4876 4896 4911
imp 4600 4884
spec 106 67 859
spec 4913 5 4914
mp 351 4915 859
mp 4872 4912 4916
intro 4917
= 144 268
subst 4919 1 0 859 4620
subst 4600 2823 0 4625 4920
subst 462 67 0 4921 4621
mp 286 859 4922
intro 4923
mp 188 4918 4924
mp 113 859 4925
intro 4926
gen 4927
mp 353 859 4928
intro 4929
dne 4930
intro 4931
intro 4932
gen 4933
gen 4934
mp 509 4868 4935
intro 4936
* 17 51
+ 4938 1
= 4939 66
imp 4940 80
all 4941
imp 4942 80
= 25 4938
imp 4944 80
all 4945
imp 4946 80
* 108 51
= 109 4948
imp 4949 80
all 4950
imp 4951 80
+ 4948 1
= 4953 5
imp 4954 80
all 4955
imp 4956 80
imp 4957 117
imp 4952 4958
* 5 51
spec 4226 4960 4227
spec 4959 56 4961
= 5 4960
imp 462 117
spec 106 5 859
spec 4964 4960 4965
= 1 4938
spec 53 5 859
refl 4960
law 4969
subst 4967 4960 5 4968 4970
mp 4963 4966 4971
mp 4947 4962 4972
= 25 17
imp 4974 80
all 4975
imp 4976 80
= 4953 144
imp 4978 80
all 4979
imp 4980 80
imp 216 4981
imp 4282 4982
= 143 358
imp 4984 80
all 4985
imp 4986 80
imp 104 4987
imp 4286 4988
all 4989
= 2069 108
imp 4991 80
all 4992
imp 4993 80
= 805 144
imp 4995 80
all 4996
imp 4997 80
imp 104 4998
imp 4994 4999
all 5000
all 5001
spec 153 5 859
spec 5002 5 5003
spec 4990 51 5004
spec 4983 1 5005
spec 88 5 859
mp 4977 5006 5007
mp 216 5008 859
mp 4943 4973 5009
intro 5010
gen 5011
gen 5012
mp 505 4937 5013
intro 5014
imp 759 80
all 5016
= 247 420
imp 5018 80
imp 246 5019
imp 5020 80
imp 5021 80
all 5022
imp 5023 80
imp 292 5024
imp 5025 80
imp 405 5026
imp 5027 80
imp 5028 80
all 5029
imp 5030 80
spec 413 17 859
spec 5031 5 5032
= 359 2468
imp 5034 80
all 5035
imp 5036 80
imp 5037 80
all 5038
imp 5039 80
spec 5038 1 859
+ 108 2823
= 3536 5042
spec 489 0 859
= 342 1
+ 144 17
= 5046 1
+ 123 4589
= 1 5048
= 5048 1
= 5048 124
refl 5042
law 5052
subst 5051 2823 0 4625 5053
subst 5050 3484 108 3486 5054
subst 5049 5042 108 5055 5053
imp 2230 80
imp 856 2477
= 2527 420
imp 5059 80
all 5060
imp 5061 80
imp 5062 80
imp 386 5063
imp 5064 80
imp 1754 5065
imp 5066 80
imp 5058 5067
imp 5068 80
imp 5069 749
imp 5057 5070
= 805 677
imp 5072 80
imp 803 5073
imp 5074 80
imp 5075 80
all 5076
imp 5077 80
imp 647 5078
imp 5079 80
imp 799 5080
imp 5081 80
imp 641 3167
= 665 677
imp 5084 80
all 5085
imp 5086 80
imp 5087 80
imp 455 5088
imp 5089 80
imp 647 5090
imp 5091 80
imp 5083 5092
imp 5093 80
imp 5094 457
imp 5082 5095
all 5096
= 388 773
imp 5098 80
imp 386 5099
imp 5100 80
imp 5101 80
all 5102
imp 5103 80
imp 267 5104
imp 5105 80
imp 382 5106
imp 5107 80
imp 261 860
= 269 773
imp 5110 80
all 5111
imp 5112 80
imp 5113 80
imp 246 5114
imp 5115 80
imp 267 5116
imp 5117 80
imp 5109 5118
imp 5119 80
= 247 677
imp 5120 5121
imp 5108 5122
all 5123
all 5124
spec 485 108 859
spec 5125 17 5126
spec 5097 1 5127
spec 5071 5 5128
mp 759 5129 859
mp 713 5130 859
subst 5047 108 5042 5056 5131
+ 4601 5
= 1 5046
= 5046 42
refl 297
law 5136
subst 5135 67 4601 4611 5137
subst 5134 297 5133 5138 5137
+ 5 4601
spec 2170 4601 2171
= 342 25
refl 3536
law 5143
subst 5142 67 4601 4611 5144
subst 5045 5140 5133 5141 5145
subst 5045 5133 297 5139 5146
subst 5045 297 5042 5132 5147
mp 5043 5044 5148
intro 5149
mp 491 5041 5150
intro 5151
mp 5040 859 5152
intro 5153
gen 5154
mp 5017 5033 5155
intro 5156
dne 5157
intro 5158
gen 5159
gen 5160
gen 5161
mp 498 5015 5162
intro 5163
= 1805 420
imp 5165 80
imp 455 5166
imp 5167 80
imp 5168 80
all 5169
imp 5170 80
imp 1754 5171
imp 5172 80
imp 1804 5173
imp 5174 80
imp 5069 392
imp 5175 5176
imp 1754 5177
imp 5094 460
imp 5082 5179
imp 647 5180
all 5181
imp 5121 80
imp 246 5183
imp 5184 80
imp 5120 5185
imp 5108 5186
imp 267 5187
all 5188
all 5189
spec 479 108 859
spec 5190 17 5191
spec 5182 5 5192
spec 5178 1 5193
mp 267 5194 2219
mp 399 5195 859
mp 280 5196 859
mp 248 859 859
intro 5198
intro 5199
mp 250 5197 5200
intro 5201
dne 5202
mp 248 859 5203
intro 5204
+ 387 5
= 5206 1
= 5206 13
= 387 1
= 387 4601
refl 66
law 5211
subst 5210 17 0 859 5212
subst 5209 624 0 3488 5213
refl 247
law 5215
subst 5208 66 0 5214 5216
subst 5207 2 1 1691 5217
subst 5207 1 108 3001 5218
mp 248 859 5219
intro 5220
mp 2200 5205 5221
intro 5222
dne 5223
intro 5224
intro 5225
gen 5226
gen 5227
gen 5228
gen 5229
mp 486 5164 5230
intro 5231
mp 267 2206 859
= 5206 123
imp 5234 80
imp 2794 5235
imp 5236 80
+ 2262 1
= 5238 677
imp 5239 80
imp 803 5240
imp 5241 80
= 5 17
imp 5243 80
imp 1743 5244
imp 822 2902
imp 2267 5246
spec 2297 1 2338
spec 5247 17 5248
mp 2257 5249 859
mp 2856 5250 859
mp 5243 859 859
intro 5252
intro 5253
mp 5245 5251 5254
intro 5255
dne 5256
subst 5242 5 17 5257 859
intro 5258
mp 2856 5259 2919
mp 451 859 5260
intro 5261
gen 5262
mp 2850 859 5263
intro 5264
dne 5265
intro 5266
mp 2851 5267 2933
intro 5268
mp 2794 5269 2941
intro 5270
mp 1754 2954 859
mp 2854 5271 5272
intro 5273
mp 389 5274 2379
intro 5275
mp 386 5276 2387
intro 5277
mp 392 5278 859
mp 5237 859 5279
intro 5280
gen 5281
mp 394 5233 5282
intro 5283
dne 5284
intro 5285
intro 5286
intro 5287
gen 5288
gen 5289
gen 5290
gen 5291
mp 480 5232 5292
intro 5293
= 420 189
imp 5295 80
all 5296
spec 217 123 859
= 212 224
imp 5299 80
all 5300
imp 5301 80
= 212 418
imp 5303 80
all 5304
imp 5305 80
imp 4072 216
imp 5306 5307
imp 104 216
imp 292 5309
all 5310
spec 121 51 859
spec 5311 164 5312
spec 5308 123 5313
imp 93 222
spec 171 0 859
spec 5315 17 5316
mp 2212 5317 2214
mp 5302 5314 5318
intro 2917
intro 5320
mp 450 859 5321
intro 5322
dne 5323
mp 445 5319 5324
mp 647 5298 5325
= 123 17
imp 461 80
imp 5327 5328
imp 5329 80
= 419 6
imp 5331 80
all 5332
imp 5333 80
* 189 123
+ 5335 108
= 5336 677
imp 5337 80
imp 5334 5338
imp 5339 80
* 189 17
+ 5341 5
= 5342 677
imp 5343 80
imp 169 5344
imp 5345 80
= 109 420
imp 5347 80
all 5348
imp 5349 80
= 3643 5
imp 5351 80
all 5352
imp 5353 80
= 8 677
imp 5355 80
all 5356
imp 5357 80
imp 5358 996
imp 5354 5359
spec 210 123 859
spec 5360 17 5361
= 441 164
imp 5363 80
all 5364
imp 5365 80
* 6 108
+ 5367 17
= 5368 773
+ 55 123
= 5370 773
= 8 123
imp 5372 80
all 5373
imp 5374 80
imp 5371 5375
imp 5369 5376
imp 5366 5377
= 419 224
imp 5379 80
all 5380
imp 5381 80
* 164 5
+ 5383 108
= 5384 877
* 164 1
+ 5386 420
= 5387 877
imp 5388 200
imp 5385 5389
imp 5382 5390
all 5391
= 1316 418
imp 5393 80
all 5394
imp 5395 80
* 224 5
+ 5397 123
= 5398 969
+ 229 17
= 5400 969
imp 5401 200
imp 5399 5402
imp 5396 5403
all 5404
all 5405
= 427 1011
= 430 1011
imp 5408 200
imp 5407 5409
imp 425 5410
all 5411
all 5412
all 5413
= 427 1041
= 430 1041
imp 5416 200
imp 5415 5417
imp 425 5418
all 5419
all 5420
all 5421
all 5422
spec 439 677 859
spec 5423 1 5424
spec 5414 5 5425
spec 5406 108 5426
spec 5392 17 5427
spec 5378 123 5428
mp 169 5429 859
mp 5343 5430 859
mp 5337 5431 859
mp 4994 5362 5432
= 1316 164
imp 5434 80
all 5435
imp 5436 80
* 6 420
+ 5438 123
= 5439 773
+ 55 17
= 5441 773
imp 5442 5358
imp 5440 5443
imp 5437 5444
= 2878 224
imp 5446 80
all 5447
imp 5448 80
+ 5383 420
= 5450 877
+ 5386 108
= 5452 877
imp 5453 200
imp 5451 5454
imp 5449 5455
all 5456
s 773
+ 5458 1
= 5459 418
imp 5460 80
all 5461
imp 5462 80
+ 5397 677
= 5464 969
imp 5465 5402
imp 5463 5466
all 5467
all 5468
spec 5414 108 5425
spec 5469 5 5470
spec 5457 123 5471
spec 5445 17 5472
mp 5334 5473 859
mp 5337 5474 859
mp 5343 5475 859
mp 5350 5433 5476
mp 5327 859 5477
+ 5335 5
= 5336 5479
= 2058 42
imp 5481 5327
= 3632 13
imp 5483 2291
all 5484
spec 46 108 859
spec 5485 5 5486
spec 5482 5335 5487
= 5439 1
= 773 1
= 5368 5441
refl 123
law 5492
subst 3167 123 17 5477 5493
refl 5342
law 5495
subst 5491 17 123 5494 5496
= 1 5368
subst 5498 5342 677 859 5496
subst 5490 5342 5479 5497 5499
subst 5489 677 5479 5500 859
mp 5480 5488 5501
mp 461 5478 5502
intro 5503
intro 5504
mp 5343 859 859
intro 5506
intro 5507
mp 5345 859 5508
intro 5509
dne 5510
mp 5343 5505 5511
intro 5512
mp 169 859 859
intro 5514
intro 5515
mp 5345 859 5516
intro 5517
dne 5518
mp 169 5513 5519
intro 5520
+ 4608 17
= 5522 773
imp 5523 80
imp 4062 5524
imp 5525 80
subst 5526 420 189 859 859
mp 5346 5521 5527
intro 5528
mp 5337 859 859
intro 5530
intro 5531
mp 5339 859 5532
intro 5533
dne 5534
mp 5337 5529 5535
intro 5536
mp 5334 859 859
intro 5538
intro 5539
mp 5339 859 5540
intro 5541
dne 5542
mp 5334 5537 5543
intro 5544
= 1316 5
imp 5546 80
all 5547
imp 5548 80
+ 2097 123
= 5550 773
imp 5551 80
imp 5549 5552
imp 5553 80
subst 5554 420 189 859 859
mp 5340 5545 5555
mp 5330 859 5556
intro 5557
gen 5558
mp 5297 5326 5559
intro 5560
dne 5561
intro 5562
intro 5563
gen 5564
gen 5565
gen 5566
gen 5567
gen 5568
gen 5569
mp 473 5294 5570
intro 5571
* 421 17
+ 5573 123
s 5574
+ 5575 1
= 5576 5574
imp 5577 80
all 5578
imp 5579 80
spec 177 427 859
* 421 5
+ 5582 108
+ 5583 1
= 5584 5574
imp 5585 80
all 5586
imp 5587 80
= 5576 5583
imp 5589 80
all 5590
imp 5591 80
* 2877 108
+ 5593 420
s 5594
+ 5595 1
* 2877 17
+ 5597 123
= 5596 5598
imp 5599 80
all 5600
imp 5601 80
+ 5598 1
= 5603 5
imp 5604 80
all 5605
imp 5606 80
= 5596 5
imp 5608 80
all 5609
imp 5610 80
imp 5607 5611
imp 5602 5612
* 5458 123
+ 5614 677
s 5615
+ 5616 1
= 5617 17
imp 5618 80
all 5619
imp 5620 80
= 5617 5
imp 5622 80
all 5623
imp 5624 80
imp 104 5625
imp 5621 5626
all 5627
s 427
spec 121 5629 859
spec 5628 430 5630
spec 5613 427 5631
+ 5573 421
+ 5633 1
= 5634 5583
imp 5635 80
all 5636
imp 5637 80
= 5576 5633
imp 5639 80
all 5640
imp 5641 80
+ 5593 2877
= 5596 5643
imp 5644 80
all 5645
imp 5646 80
+ 5643 1
= 5648 5
imp 5649 80
all 5650
imp 5651 80
imp 5652 5611
imp 5647 5653
+ 426 418
spec 5628 5655 5630
spec 5654 430 5656
+ 5573 418
+ 5658 1
= 5659 5633
imp 5660 80
all 5661
imp 5662 80
= 5576 5658
imp 5664 80
all 5665
imp 5666 80
+ 5593 421
= 5596 5668
imp 5669 80
all 5670
imp 5671 80
+ 5668 1
= 5673 5
imp 5674 80
all 5675
imp 5676 80
imp 5677 5611
imp 5672 5678
+ 426 224
spec 5628 5680 5630
spec 5679 5655 5681
= 5629 5680
= 5575 1
imp 5684 5611
spec 106 5629 859
spec 5685 5680 5686
= 1 5658
addS 426 108
law 5689
refl 5680
law 5691
subst 5688 5680 5629 5690 5692
mp 5683 5687 5693
mp 5667 5682 5694
+ 5573 1
= 5696 5573
imp 5697 80
all 5698
imp 5699 80
+ 5593 1
= 5701 5593
imp 5702 80
all 5703
imp 5704 80
+ 5593 5
= 5673 5706
imp 5707 80
all 5708
imp 5709 80
imp 5549 5710
imp 5705 5711
+ 5614 1
= 5713 5614
imp 5714 80
all 5715
imp 5716 80
+ 5614 17
+ 5718 1
+ 5614 5
= 5719 5720
imp 5721 80
all 5722
imp 5723 80
imp 104 5724
imp 5717 5725
all 5726
s 877
* 5728 420
+ 5729 1
= 5730 108
imp 5731 80
all 5732
imp 5733 80
+ 5729 17
+ 5735 1
= 5736 131
imp 5737 80
all 5738
imp 5739 80
imp 104 5740
imp 5734 5741
all 5742
all 5743
spec 140 426 859
spec 5744 426 5745
spec 5727 224 5746
spec 5712 418 5747
spec 88 426 859
mp 5700 5748 5749
mp 425 5750 859
mp 5663 5695 5751
mp 5642 5657 5752
+ 5582 1
= 5754 5583
imp 5755 80
all 5756
imp 5757 80
= 5634 5582
imp 5759 80
all 5760
imp 5761 80
= 5648 5597
imp 5763 80
all 5764
imp 5765 80
+ 5597 1
= 5767 5
imp 5768 80
all 5769
imp 5770 80
imp 5771 5652
imp 5766 5772
+ 5614 5458
+ 5774 1
= 5775 17
imp 5776 80
all 5777
imp 5778 80
= 5775 5
imp 5780 80
all 5781
imp 5782 80
imp 104 5783
imp 5779 5784
all 5785
spec 121 5655 859
spec 5786 429 5787
spec 5773 430 5788
* 421 164
+ 5790 1
= 5791 5582
imp 5792 80
all 5793
imp 5794 80
= 5634 5790
imp 5796 80
all 5797
imp 5798 80
* 2877 224
= 5648 5800
imp 5801 80
all 5802
imp 5803 80
+ 5800 1
= 5805 5
imp 5806 80
all 5807
imp 5808 80
imp 5809 5652
imp 5804 5810
* 418 6
spec 5786 5812 5787
spec 5811 429 5813
= 5655 5812
= 5633 1
imp 5816 5652
spec 106 5655 859
spec 5817 5812 5818
= 1 5790
mulS 418 5
law 5821
refl 5812
law 5823
subst 5820 5812 5655 5822 5824
mp 5815 5819 5825
mp 5799 5814 5826
= 1316 421
imp 5828 80
all 5829
imp 5830 80
= 2878 2877
imp 5832 80
all 5833
imp 5834 80
* 2877 5
= 5805 5836
imp 5837 80
all 5838
imp 5839 80
imp 4062 5840
imp 5835 5841
= 5459 5458
imp 5843 80
all 5844
imp 5845 80
* 5458 17
+ 5847 1
* 5458 5
= 5848 5849
imp 5850 80
all 5851
imp 5852 80
imp 104 5853
imp 5846 5854
all 5855
+ 5728 1
= 5857 108
imp 5858 80
all 5859
imp 5860 80
* 5728 17
+ 5862 1
= 5863 144
imp 5864 80
all 5865
imp 5866 80
imp 104 5867
imp 5861 5868
all 5869
all 5870
spec 153 418 859
spec 5871 418 5872
spec 5856 6 5873
spec 5842 1 5874
spec 88 418 859
mp 5831 5875 5876
mp 182 5877 859
mp 5795 5827 5878
mp 5762 5789 5879
= 430 430
spec 5756 17 859
refl 430
law 5883
mp 5881 5882 5884
intro 5885
mp 5758 5880 5886
mp 5638 5753 5887
mp 5592 5632 5888
= 430 427
= 5583 1
imp 5891 5607
spec 106 430 859
spec 5892 427 5893
= 1 5574
refl 427
law 5896
subst 5895 427 420 859 5897
subst 5891 420 427 5898 859
mp 5890 5894 5899
mp 5588 5889 5900
mp 5580 5581 5901
intro 5902
imp 200 80
spec 416 1 859
spec 415 5 5905
mp 5904 5906 859
mp 182 5903 5907
intro 5908
dne 5909
intro 5910
intro 5911
intro 5912
gen 5913
gen 5914
gen 5915
gen 5916
gen 5917
gen 5918
mp 440 5572 5919
intro 5920
imp 1749 80
spec 206 1 859
spec 205 5 5923
imp 4193 4027
spec 202 5 859
spec 5925 1 5926
mp 196 5927 859
mp 200 5924 5928
spec 4964 1 4965
subst 1749 1 5 859 1769
mp 100 5930 5931
mp 104 859 5932
intro 5933
mp 5922 5929 5934
intro 5935
gen 5936
gen 5937
mp 417 5921 5938
intro 5939
= 247 123
imp 5941 80
imp 246 5942
imp 5943 80
imp 5944 80
all 5945
imp 5946 80
imp 5947 80
all 5948
imp 5949 80
imp 216 5950
spec 259 5 859
spec 5951 1 5952
mp 216 5953 4910
imp 5017 80
imp 1760 80
imp 5956 80
all 5957
imp 5958 80
spec 5957 5 859
imp 392 5175
imp 460 5082
all 5962
imp 5185 5108
all 5964
all 5965
spec 403 108 859
spec 5966 17 5967
spec 5963 5 5968
spec 5961 1 5969
mp 251 5970 859
mp 399 5960 5971
intro 5972
mp 5959 859 5973
intro 5974
gen 5975
mp 253 859 5976
intro 5977
dne 5978
mp 5955 859 5979
intro 5980
gen 5981
mp 256 5954 5982
intro 5983
dne 5984
mp 412 859 5985
intro 5986
imp 187 2764
+ 2819 1
= 5989 17
imp 5990 80
imp 296 5991
imp 5992 80
imp 5993 80
all 5994
imp 5995 80
imp 216 5996
imp 5997 80
imp 5988 5998
imp 5999 80
spec 410 0 859
mp 5988 859 2816
imp 216 1707
spec 185 0 859
spec 6003 1 6004
mp 216 6005 859
mp 1706 6006 4415
intro 6007
dne 6008
intro 6009
mp 5997 6002 6010
intro 6011
mp 6000 6001 6012
intro 6013
mp 412 859 6014
intro 6015
mp 188 5987 6016
intro 6017
dne 6018
gen 6019
gen 6020
mp 414 5940 6021
intro 6022
spec 6003 17 6004
= 212 164
imp 6025 80
all 6026
imp 6027 80
imp 182 216
imp 6028 6029
spec 5311 189 5312
spec 6030 17 6031
spec 5315 1 5316
mp 93 6033 4905
mp 222 6032 6034
mp 246 859 859
intro 6036
intro 6037
mp 250 859 6038
intro 6039
dne 6040
mp 246 6035 6041
mp 267 6024 6042
refl 17
law 6044
subst 262 17 0 859 6045
mp 2207 6043 6046
intro 6047
dne 6048
intro 6049
mp 382 859 6050
spec 393 1 859
mp 251 6052 859
intro 6053
intro 6054
mp 396 6051 6055
intro 6056
intro 6057
gen 6058
gen 6059
gen 6060
gen 6061
mp 404 6023 6062
intro 6063
= 592 4098
imp 6065 80
all 6066
imp 6067 80
imp 6068 80
all 6069
imp 6070 80
= 3195 3069
imp 6072 80
all 6073
imp 6074 80
imp 6075 80
all 6076
imp 6077 80
spec 6076 1 859
= 361 359
spec 6066 5 859
+ 123 804
= 1 6082
refl 359
law 6084
subst 6083 359 361 859 6085
mp 6080 6081 6086
intro 6087
mp 6068 6079 6088
intro 6089
mp 6078 859 6090
intro 6091
gen 6092
mp 364 859 6093
intro 6094
dne 6095
mp 6071 859 6096
intro 6097
gen 6098
mp 367 859 6099
intro 6100
dne 6101
intro 6102
gen 6103
gen 6104
gen 6105
mp 381 6064 6106
intro 6107
= 360 108
imp 6109 80
all 6110
imp 6111 80
+ 108 142
= 360 6113
imp 6114 80
all 6115
imp 6116 80
= 360 142
imp 6118 80
all 6119
imp 6120 80
= 514 4291
imp 6122 80
all 6123
imp 6124 80
= 514 123
imp 6126 80
all 6127
imp 6128 80
imp 6125 6129
imp 4335 6130
= 680 18
imp 6132 80
all 6133
imp 6134 80
= 680 17
imp 6136 80
all 6137
imp 6138 80
imp 6135 6139
imp 4376 6140
all 6141
spec 340 108 859
spec 6142 17 6143
spec 6131 144 6144
= 144 144
spec 6119 5 859
refl 144
law 6148
mp 6146 6147 6149
intro 6150
mp 6121 6145 6151
= 268 342
spec 6115 1 859
= 358 1
= 1 6113
refl 342
law 6157
subst 6156 342 343 859 6158
+ 0 358
= 1 6160
= 6160 1
+ 0 4608
spec 3 4608 859
= 6160 2
= 360 2019
spec 63 108 859
spec 6166 1 6167
refl 343
law 6169
subst 6165 268 4608 6168 6170
subst 6162 6163 4608 6164 6171
subst 6161 343 4608 6172 6170
subst 6155 4608 343 6173 6168
subst 6155 343 342 6159 6174
mp 6153 6154 6175
intro 6176
mp 6117 6152 6177
mp 6112 859 6178
intro 6179
gen 6180
mp 346 859 6181
intro 6182
dne 6183
mp 323 859 6184
intro 6185
gen 6186
mp 349 859 6187
intro 6188
dne 6189
intro 6190
gen 6191
gen 6192
mp 357 6108 6193
intro 6194
= 268 2140
imp 6196 80
all 6197
imp 6198 80
= 360 17
imp 6200 80
all 6201
imp 6202 80
= 360 18
imp 6204 80
all 6205
imp 6206 80
imp 6207 2735
imp 6203 6208
= 514 17
imp 6210 80
all 6211
imp 6212 80
= 514 18
imp 6214 80
all 6215
imp 6216 80
imp 6217 4335
imp 6213 6218
all 6219
spec 335 17 859
spec 6220 1 6221
spec 6209 5 6222
mp 331 6223 859
subst 2735 8 13 2172 859
mp 6199 6224 6225
intro 6226
intro 6227
gen 6228
gen 6229
gen 6230
mp 341 6195 6231
intro 6232
= 360 545
imp 6234 80
all 6235
= 514 108
imp 6237 80
all 6238
imp 6239 80
+ 830 1
= 6241 123
imp 6242 80
all 6243
imp 6244 80
spec 83 123 859
subst 4376 0 17 6046 6246
intro 6247
= 109 0
imp 6249 80
all 6250
imp 6251 80
spec 318 17 859
+ 0 123
= 4234 6254
imp 6255 80
all 6256
imp 6257 80
= 4713 1615
imp 6259 80
all 6260
imp 6261 80
= 124 0
imp 6263 80
all 6264
imp 6265 80
imp 6262 6266
+ 4304 1
= 6268 18
imp 6269 80
all 6270
imp 6271 80
imp 6272 4890
all 6273
spec 162 17 859
spec 6274 0 6275
spec 6267 108 6276
= 6241 6254
imp 6278 80
all 6279
imp 6280 80
= 4234 830
imp 6282 80
all 6283
imp 6284 80
= 4248 1083
imp 6286 80
all 6287
imp 6288 80
+ 1083 1
= 6290 5
imp 6291 80
all 6292
imp 6293 80
imp 6294 4260
imp 6289 6295
+ 0 108
spec 4275 545 4276
spec 6296 6297 6298
= 513 545
= 4233 1
imp 6301 4260
spec 106 513 859
spec 6302 545 6303
= 1 830
refl 545
law 6306
subst 6305 545 513 2061 6307
mp 6300 6304 6308
mp 6285 6299 6309
= 124 6254
imp 6311 80
all 6312
imp 6313 80
= 6290 420
imp 6315 80
all 6316
imp 6317 80
imp 4290 6294
imp 6318 6319
+ 839 1
= 6321 17
imp 6322 80
all 6323
imp 6324 80
= 6321 5
imp 6326 80
all 6327
imp 6328 80
imp 104 6329
imp 6325 6330
all 6331
spec 121 545 859
spec 6332 108 6333
spec 6320 6297 6334
mp 6245 6335 859
= 108 6297
imp 2871 4290
spec 106 108 859
spec 6338 6297 6339
= 1 6254
spec 3 108 859
refl 6297
law 6343
subst 6341 6297 108 6342 6344
mp 6337 6340 6345
mp 6314 6336 6346
mp 6281 6310 6347
mp 6258 6277 6348
mp 6252 6253 6349
mp 261 6248 6350
intro 6351
= 818 123
imp 6353 80
all 6354
imp 6355 80
= 6241 511
imp 6357 80
all 6358
imp 6359 80
= 6290 1856
imp 6361 80
all 6362
imp 6363 80
= 1857 5
imp 6365 80
all 6366
imp 6367 80
imp 6368 6294
imp 6364 6369
spec 6332 360 6333
spec 6370 108 6371
= 545 360
= 830 1
imp 6374 6294
spec 106 545 859
spec 6375 360 6376
= 1 511
refl 360
law 6379
subst 6378 360 545 859 6380
mp 6373 6377 6381
mp 6360 6372 6382
= 805 123
imp 6384 80
all 6385
imp 6386 80
= 818 804
imp 6388 80
all 6389
imp 6390 80
= 1857 1112
imp 6392 80
all 6393
imp 6394 80
= 1113 5
imp 6396 80
all 6397
imp 6398 80
imp 6399 6368
imp 6395 6400
+ 3592 1
= 6402 17
imp 6403 80
all 6404
imp 6405 80
= 6402 5
imp 6407 80
all 6408
imp 6409 80
imp 104 6410
imp 6406 6411
all 6412
spec 121 360 859
spec 6413 358 6414
spec 6401 108 6415
= 3643 677
imp 6417 80
all 6418
imp 6419 80
= 1857 678
imp 6421 80
all 6422
imp 6423 80
imp 104 6424
imp 6420 6425
= 1853 773
imp 6427 80
all 6428
imp 6429 80
= 1873 983
imp 6431 80
all 6432
imp 6433 80
imp 104 6434
imp 6430 6435
all 6436
= 3942 108
imp 6438 80
all 6439
imp 6440 80
= 1010 144
imp 6442 80
all 6443
imp 6444 80
imp 104 6445
imp 6441 6446
all 6447
all 6448
spec 153 123 859
spec 6449 123 6450
spec 6437 1 6451
spec 6426 5 6452
spec 88 123 859
mp 4301 6453 6454
mp 200 6455 5928
mp 6391 6416 6456
= 358 108
= 804 1
imp 6459 6399
spec 106 358 859
spec 6460 108 6461
mp 6458 6462 859
mp 6387 6457 6463
mp 6356 6383 6464
mp 6245 6352 6465
mp 6240 859 6466
intro 6467
= 680 123
imp 6469 80
all 6470
imp 6471 80
spec 6470 1 859
= 4098 830
+ 1 678
= 6475 2058
= 678 123
imp 6476 6477
+ 1 1872
= 6479 13
= 1872 5
imp 6480 6481
all 6482
spec 46 514 859
spec 6483 108 6484
spec 6478 123 6485
= 679 1
+ 804 514
+ 1112 678
= 6489 1
* 420 25
* 677 131
= 6492 1
= 6492 680
refl 6491
law 6495
subst 6494 25 5 859 6496
subst 6493 511 830 859 6497
= 1 6492
* 677 109
+ 1112 680
= 6500 6501
+ 983 1163
= 1297 6503
all 6504
spec 71 420 859
spec 6505 17 6506
spec 6502 1 6507
subst 6499 6491 6488 6508 6496
subst 6490 6491 830 6498 6509
= 679 6475
= 1 1112
refl 804
law 6513
subst 6512 804 123 859 6514
refl 4098
law 6516
subst 6511 123 804 6515 6517
subst 6487 6488 830 6510 6518
mp 6474 6486 6519
mp 6237 6473 6520
intro 6521
mp 6472 859 6522
intro 6523
gen 6524
mp 103 859 6525
intro 6526
dne 6527
mp 6240 859 6528
intro 6529
mp 196 6468 6530
intro 6531
dne 6532
mp 6240 859 6533
intro 6534
gen 6535
mp 6236 859 6536
intro 6537
dne 6538
mp 6203 859 6539
intro 6540
gen 6541
mp 322 859 6542
intro 6543
dne 6544
intro 6545
intro 6546
gen 6547
gen 6548
gen 6549
mp 336 6233 6550
intro 6551
spec 210 1 859
spec 209 0 6553
mp 317 6554 859
mp 93 6555 4905
intro 6556
gen 6557
mp 319 6552 6558
intro 6559
imp 280 80
all 6561
imp 6562 80
imp 5069 80
all 6564
imp 6565 80
spec 6564 1 859
imp 392 5069
imp 460 5094
all 6569
imp 5185 5120
all 6571
all 6572
spec 284 108 859
spec 6573 17 6574
spec 6570 5 6575
spec 6568 1 6576
mp 251 6577 859
mp 280 6567 6578
intro 6579
mp 6566 859 6580
intro 6581
gen 6582
mp 253 859 6583
intro 6584
dne 6585
mp 6563 859 6586
intro 6587
gen 6588
mp 256 5954 6589
intro 6590
dne 6591
mp 311 859 6592
intro 6593
= 5 5
imp 187 6595
+ 56 17
= 6597 17
imp 6598 80
all 6599
imp 6600 80
imp 6601 80
imp 182 6602
imp 6603 80
imp 216 6604
imp 6605 80
imp 6596 6606
imp 6607 80
spec 309 5 859
intro 1685
mp 6596 859 6610
mp 6605 6611 6010
intro 6612
mp 6608 6609 6613
intro 6614
mp 311 859 6615
intro 6616
mp 188 6594 6617
intro 6618
dne 6619
gen 6620
gen 6621
mp 313 6560 6622
intro 6623
mp 263 859 6050
mp 246 859 6041
spec 271 5 859
mp 250 859 5200
intro 6628
dne 6629
mp 248 6627 6630
intro 6631
mp 273 6626 6632
intro 6633
intro 6634
mp 277 6625 6635
intro 6636
intro 6637
gen 6638
gen 6639
gen 6640
gen 6641
mp 285 6624 6642
intro 6643
spec 217 1 859
mp 216 6645 859
imp 755 80
all 6647
imp 6648 80
imp 5024 80
all 6650
imp 6651 80
subst 287 5 189 859 1685
= 7 164
imp 6654 80
all 6655
imp 6656 80
+ 5386 5
= 6658 123
imp 6659 80
all 6660
imp 6661 80
imp 6662 80
imp 6657 6663
imp 6664 80
imp 6665 80
all 6666
spec 241 1 859
spec 240 17 6668
= 7 418
imp 6670 80
all 6671
imp 6672 80
+ 5397 1
= 6674 420
imp 6675 80
imp 6673 6676
imp 6677 80
imp 6678 80
all 6679
imp 6680 80
imp 6681 80
all 6682
imp 6683 80
= 7 421
imp 6685 80
all 6686
imp 6687 80
+ 426 1
= 6689 677
imp 6690 80
imp 6688 6691
imp 6692 80
imp 6693 80
all 6694
imp 6695 80
imp 6696 80
all 6697
imp 6698 80
spec 6697 1 859
= 165 224
imp 6701 80
all 6702
imp 6703 80
imp 6704 6660
imp 6705 80
spec 6679 5 859
mp 6704 859 859
mp 6659 6708 859
intro 6709
mp 6706 6707 6710
intro 6711
mp 6681 6700 6712
intro 6713
mp 6699 859 6714
intro 6715
gen 6716
mp 6661 859 6717
intro 6718
dne 6719
intro 6720
mp 6662 859 859
intro 6722
intro 6723
mp 6664 859 6724
intro 6725
dne 6726
mp 6662 6721 6727
intro 6728
mp 6657 859 859
intro 6730
intro 6731
mp 6664 859 6732
intro 6733
dne 6734
mp 6657 6729 6735
intro 6736
mp 6665 6737 859
mp 6684 859 6738
intro 6739
gen 6740
mp 6667 6669 6741
intro 6742
dne 6743
subst 6652 189 5 6653 6744
mp 6649 859 6745
intro 6746
gen 6747
mp 192 6646 6748
intro 6749
dne 6750
intro 6751
gen 6752
gen 6753
mp 260 6644 6754
intro 6755
= 230 164
imp 6757 80
all 6758
imp 6759 80
imp 6760 80
imp 228 6761
imp 6762 80
imp 6763 80
all 6764
imp 6765 80
imp 240 6766
all 6767
= 6658 0
imp 6769 80
all 6770
imp 6771 80
imp 6772 80
imp 6657 6773
imp 6774 80
imp 6775 80
all 6776
imp 6777 80
ind 240
+ 55 0
= 6780 0
imp 6781 80
all 6782
imp 6783 80
imp 6784 80
imp 222 6785
imp 6786 80
spec 6776 0 859
spec 222 1 859
mp 222 859 6789
* 189 0
+ 6791 0
= 6792 0
spec 6782 0 859
* 6 0
+ 6795 0
= 6796 1
mul0 189
law 6798
add0 6791
law 6800
subst 6797 6791 0 6799 6801
mp 6793 6794 6802
intro 6803
mp 6784 6790 6804
intro 6805
mp 6787 6788 6806
intro 6807
mp 6778 6779 6808
+ 429 5
= 6810 224
imp 6811 80
all 6812
imp 6813 80
imp 6814 80
imp 6673 6815
imp 6816 80
imp 6817 80
all 6818
imp 6819 80
mp 234 859 859
intro 6821
intro 6822
mp 236 859 6823
intro 6824
dne 6825
* 421 1
+ 6827 5
= 6828 418
imp 6829 80
all 6830
imp 6831 80
imp 6832 80
imp 6688 6833
imp 6834 80
imp 6835 80
all 6836
imp 6837 80
= 6 224
imp 6839 80
s 164
+ 6841 1
= 6842 418
imp 6843 80
all 6844
imp 6845 80
+ 429 164
= 6847 224
imp 6848 80
all 6849
imp 6850 80
imp 6851 80
imp 6846 6852
imp 6853 80
spec 6836 6 859
= 165 418
imp 6856 80
all 6857
imp 6858 80
= 164 1
imp 6860 80
s 224
+ 6862 1
= 6863 5
imp 6864 80
all 6865
imp 6866 80
imp 6861 6867
imp 4062 6868
spec 206 6 859
spec 6869 224 6870
mp 6859 6871 859
mp 6840 6872 859
mp 6846 859 6873
+ 229 6
= 6875 164
spec 6849 1 859
+ 426 164
= 6878 1
s 230
+ 426 17
s 6881
= 6882 189
refl 6880
law 6884
subst 6883 230 17 859 6885
addS 229 5
law 6887
subst 6879 6880 164 6886 6888
mp 6876 6877 6889
intro 6890
mp 6851 6874 6891
intro 6892
mp 6854 6855 6893
intro 6894
mp 6838 859 6895
intro 6896
+ 429 0
= 6898 224
imp 6899 80
all 6900
imp 6901 80
imp 6902 80
imp 5306 6903
imp 6904 80
spec 6836 0 859
spec 222 108 859
mp 5306 859 6907
* 224 189
+ 6909 0
= 6910 164
spec 6900 189 859
+ 5812 0
= 6913 1
+ 229 224
= 5655 1
+ 61 1
+ 61 164
= 6917 6918
= 1 418
= 1 164
refl 6
law 6922
subst 6921 6 224 859 6923
refl 224
law 6925
subst 6920 224 6 6924 6926
+ 55 6
refl 6928
law 6929
subst 6919 6 224 6927 6930
subst 6916 6875 164 6889 6931
mulS 224 1
law 6933
add0 6909
law 6935
subst 6914 6909 6915 6934 6936
subst 6914 6915 164 6932 6937
mp 6911 6912 6938
intro 6939
mp 6902 6908 6940
intro 6941
mp 6905 6906 6942
intro 6943
mp 6838 859 6944
intro 6945
mp 6840 6897 6946
intro 6947
dne 6948
mp 6838 859 6949
intro 6950
gen 6951
mp 233 6826 6952
intro 6953
dne 6954
intro 6955
mp 228 859 859
intro 6957
intro 6958
mp 236 859 6959
intro 6960
dne 6961
mp 228 6956 6962
mp 6820 859 6963
intro 6964
gen 6965
mp 239 859 6966
intro 6967
dne 6968
intro 6969
gen 6970
mp 6768 6809 6971
gen 6972
mp 242 6756 6973
intro 6974
gen 6034
mp 223 6975 6976
intro 6977
spec 194 1 859
mp 188 6979 6008
intro 6980
gen 6981
mp 218 6978 6982
intro 6983
spec 4075 1 4076
spec 4132 5 6985
imp 463 4062
imp 117 6987
spec 206 5 859
spec 6988 1 6989
mp 104 6990 859
mp 183 6991 859
mp 182 6986 6992
mp 200 6993 859
mp 4157 4158 6994
intro 6995
dne 6996
intro 6997
intro 6998
gen 6999
gen 7000
mp 211 6984 7001
intro 7002
mp 188 6979 859
= 419 108
imp 7005 80
all 7006
imp 7007 80
spec 7006 1 859
+ 418 5
= 7010 1
= 1 129
refl 131
law 7013
subst 7012 131 17 859 7014
subst 262 17 131 7015 6045
= 7010 124
+ 51 2095
+ 108 189
+ 123 6
= 1 7020
= 7020 1
+ 108 212
+ 51 5
+ 123 7024
= 7025 1
+ 51 109
+ 51 4291
= 7028 212
spec 2059 1 2060
refl 7027
law 7031
subst 7029 109 2095 7030 7032
+ 123 212
+ 51 124
= 7034 7035
spec 2072 51 2073
spec 7036 1 7037
subst 7026 7027 7018 7033 7038
= 7020 124
= 6 1
+ 1 51
spec 15 1 859
spec 14 51 7043
+ 5 51
= 1 7045
= 7045 1
s 1774
s 1746
= 7049 189
add0 1
law 7051
refl 7048
law 7053
subst 7050 1774 1 7052 7054
addS 1 0
law 7056
subst 7047 7048 189 7055 7057
refl 7042
law 7059
subst 7046 7042 189 7058 7060
subst 7041 7042 212 7044 7061
refl 7019
law 7063
subst 7040 189 212 7062 7064
subst 7022 7023 7018 7039 7065
subst 7021 7019 7018 7066 7064
+ 51 108
+ 7068 1
+ 51 123
+ 7070 5
= 7071 1
+ 7070 1
= 7073 7035
+ 7024 1
+ 51 8
= 7075 7076
all 7077
spec 23 51 859
spec 7078 108 7079
spec 7074 1 7080
subst 7072 7027 7018 7033 7081
= 7010 13
= 418 1
+ 108 51
spec 2059 51 2060
+ 123 51
= 1 7087
= 7087 1
s 3484
s 4549
= 7091 189
refl 7090
law 7093
subst 7092 3484 108 3486 7094
addS 108 0
law 7096
subst 7089 7090 224 7095 7097
refl 7085
law 7099
subst 7088 7085 224 7098 7100
subst 7084 7085 7068 7086 7101
refl 441
law 7103
subst 7083 224 7068 7102 7104
subst 7011 7069 7018 7082 7105
subst 7011 7018 7019 7067 7106
subst 7017 189 5 6653 7107
subst 7011 131 17 7016 7108
mp 4127 7009 7109
intro 7110
mp 7008 859 7111
intro 7112
gen 7113
mp 192 7004 7114
intro 7115
dne 7116
mp 4130 859 7117
intro 7118
= 108 109
subst 7120 0 1 4415 4421
subst 1743 25 5 859 7121
mp 37 859 7122
intro 7123
dne 7124
mp 4130 859 7125
intro 7126
mp 188 7119 7127
intro 7128
dne 7129
mp 4130 859 7130
intro 7131
gen 7132
mp 103 859 7133
intro 7134
dne 7135
intro 7136
intro 7137
gen 7138
gen 7139
mp 207 7003 7140
intro 7141
imp 182 80
= 8 164
imp 7144 80
all 7145
imp 7146 80
imp 7143 7147
all 7148
imp 202 7149
all 7150
imp 93 80
imp 7152 317
all 7153
ind 202
mp 93 859 4905
intro 7156
dne 7157
intro 7158
gen 7159
mp 7154 7155 7160
= 25 224
imp 7162 80
all 7163
imp 7164 80
= 8 418
imp 7166 80
all 7167
imp 7168 80
spec 171 1 859
spec 170 17 7170
imp 4058 80
imp 7172 5375
spec 7173 1 859
imp 4058 5334
spec 171 17 859
spec 7175 1 7176
mp 117 7177 859
subst 4072 189 5 6653 7178
mp 4130 859 7179
intro 7180
mp 4193 7174 7181
mp 4027 7171 7182
subst 7169 189 5 6653 7183
mp 7165 859 7184
intro 7185
gen 7186
mp 192 7004 7187
intro 7188
dne 7189
mp 7147 859 7190
intro 7191
= 8 224
imp 7193 80
all 7194
imp 7195 80
spec 93 6 859
subst 7196 0 1 4415 7197
mp 7147 859 7198
intro 7199
mp 188 7192 7200
intro 7201
dne 7202
intro 7203
gen 7204
intro 7205
gen 7206
mp 7151 7161 7207
mp 203 7142 7208
intro 7209
= 189 0
imp 7211 80
= 6 189
imp 7213 80
all 7214
imp 7215 80
imp 7212 7216
imp 194 7217
all 7218
imp 2764 80
= 0 189
imp 7221 80
all 7222
imp 7223 80
imp 7220 7224
ind 194
mp 2764 859 1715
intro 7227
dne 7228
intro 7229
mp 7225 7226 7230
= 189 189
spec 7214 1 859
refl 189
law 7234
mp 7232 7233 7235
intro 7236
intro 7237
intro 7238
gen 7239
mp 7219 7231 7240
mp 195 7210 7241
intro 7242
mp 182 6986 859
spec 106 1 859
spec 105 5 7245
mp 1749 7246 3455
mp 200 7244 7247
mp 4157 4158 7248
intro 7249
intro 7250
gen 7251
gen 7252
mp 186 7243 7253
intro 7254
nz 1
law 7256
+ 5 189
= 7258 1746
+ 1 6
= 7260 1774
= 6 0
imp 7261 7262
+ 1 164
= 7264 13
= 164 5
imp 7265 7266
all 7267
spec 46 189 859
spec 7268 0 7269
spec 7263 5 7270
+ 17 6
= 7272 1
+ 164 5
= 7274 1
subst 7275 5 1746 4520 859
+ 51 13
= 1 7274
+ 51 17
+ 7279 5
= 7280 1
+ 51 18
= 7282 212
refl 7076
law 7284
subst 7283 8 13 2172 7285
+ 7279 1
+ 51 25
= 7287 7288
spec 7078 5 7079
spec 7289 1 7290
subst 7281 7076 7277 7286 7291
= 7274 13
spec 2170 51 2171
+ 17 51
= 1 7295
= 7295 1
s 1747
= 7298 189
refl 7049
law 7300
subst 7299 1746 5 4519 7301
addS 5 0
law 7303
subst 7297 7049 6 7302 7304
refl 7045
law 7306
subst 7296 7045 6 7305 7307
subst 6860 7045 7024 7294 7308
refl 7
law 7310
subst 7293 6 7024 7309 7311
subst 7275 7075 7277 7292 7312
subst 7278 7 7277 7313 7311
+ 5 212
+ 17 7024
= 7316 1
+ 17 212
= 7318 7288
+ 108 8
+ 5 109
= 7320 7321
all 7322
spec 34 5 859
spec 7323 51 7324
spec 7319 1 7325
subst 7317 7076 7277 7286 7326
= 7272 25
refl 7258
law 7329
subst 7328 189 212 7062 7330
subst 7273 7315 7277 7327 7331
subst 7273 7277 7 7314 7332
subst 7273 7 1746 7276 7333
mp 7259 7271 7334
mp 7211 7257 7335
mp 80 859 7336
intro 7337
gen 7338
mp 175 859 7339
intro 7340
dne 7341
intro 7342
gen 7343
mp 178 7255 7344
intro 7345
spec 5364 1 859
+ 224 5
= 7348 189
subst 287 5 25 4395 1685
= 7348 1
+ 51 42
s 25
s 131
= 1 7354
= 7354 1
+ 42 51
+ 572 51
= 7358 1
+ 1 7279
= 7315 7076
spec 34 1 859
spec 33 51 7362
spec 7361 17 7363
+ 1 7295
+ 5 7085
= 7366 8
spec 3686 51 3687
refl 7365
law 7369
subst 7367 7295 7279 7368 7370
= 4159 7321
spec 23 1 859
spec 22 17 7373
spec 7372 51 7374
subst 7359 7365 7360 7371 7375
subst 7359 7360 7352 7364 7376
s 42
= 1 7358
+ 42 0
s 7380
+ 572 0
s 7382
= 7383 189
add0 42
law 7385
refl 7381
law 7387
subst 7384 7380 42 7386 7388
addS 42 0
law 7390
subst 7359 7381 7378 7389 7391
refl 7357
law 7393
subst 7379 7357 7378 7392 7394
= 7354 189
refl 7353
law 7397
subst 7396 25 42 3688 7398
subst 7356 7378 7357 7395 7399
subst 7356 7357 7352 7377 7400
subst 7355 7353 7352 7401 7398
+ 7068 5
= 7403 1
+ 51 131
= 7405 212
refl 7288
law 7407
subst 7406 25 42 3688 7408
= 7069 7027
spec 7078 17 7079
spec 7410 1 7411
subst 7404 7288 7352 7409 7412
= 7348 13
= 224 1
= 1 7085
= 7085 1
= 7090 189
refl 7298
law 7419
subst 7418 1747 17 3475 7420
addS 17 0
law 7422
subst 7417 7298 164 7421 7423
refl 7295
law 7425
subst 7416 7295 164 7424 7426
subst 7415 7295 7279 7368 7427
refl 165
law 7429
subst 7414 164 7279 7428 7430
subst 7351 7287 7352 7413 7431
subst 7351 7352 7353 7402 7432
subst 7349 25 5 7350 7433
mp 166 7347 7434
intro 7435
mp 5366 859 7436
intro 7437
gen 7438
mp 103 859 7439
intro 7440
dne 7441
intro 7442
gen 7443
gen 7444
mp 172 7346 7445
intro 7446
spec 126 1 859
+ 109 5
= 7449 18
= 4713 109
= 4291 108
imp 7451 7452
= 4303 8
= 4302 5
imp 7454 7455
all 7456
spec 40 109 859
spec 7457 17 7458
spec 7453 5 7459
+ 4291 17
= 7461 1
+ 1 572
+ 129 5
= 1 7464
= 7464 1
+ 510 5
= 7467 1
+ 5 2095
spec 7323 1 7324
spec 32 108 7470
+ 17 4291
= 7472 25
refl 7321
law 7474
subst 7473 109 2095 7030 7475
+ 17 124
= 4168 7477
= 155 7320
all 7479
spec 23 5 859
spec 7480 108 7481
spec 7478 1 7482
subst 7468 7321 7469 7476 7483
subst 7468 7469 7463 7471 7484
= 7464 13
refl 155
law 7487
subst 7486 131 572 3977 7488
subst 7466 4159 7463 7485 7489
subst 7465 155 7463 7490 7488
+ 2095 5
+ 4032 17
= 7493 1
+ 1 131
+ 5 129
= 7496 8
refl 7495
law 7498
subst 7497 131 572 3977 7499
+ 4032 1
= 7501 4696
spec 22 108 7373
spec 7502 5 7503
subst 7494 7495 7463 7500 7504
= 7461 42
refl 7449
law 7507
subst 7506 109 2095 7030 7508
subst 7462 7492 7463 7505 7509
subst 7462 7463 155 7491 7510
subst 7462 155 18 859 7511
mp 7450 7460 7512
mp 110 7448 7513
intro 7514
mp 128 859 7515
intro 7516
gen 7517
mp 158 859 7518
intro 7519
dne 7520
intro 7521
gen 7522
gen 7523
gen 7524
mp 163 7447 7525
intro 7526
= 2269 142
imp 7528 80
all 7529
imp 7530 80
= 1127 2268
imp 7532 80
all 7533
imp 7534 80
* 5 108
+ 7536 360
+ 2268 7537
= 7538 142
spec 7533 7537 859
* 17 123
+ 7541 61
+ 1126 7542
= 7543 4608
= 1 4316
refl 4304
law 7546
subst 7545 4304 123 859 7547
subst 3167 123 4304 7548 5493
* 4316 5
+ 7541 7550
+ 1126 7551
* 4316 1
= 7552 7553
= 1 4291
refl 109
law 7556
subst 7555 109 17 859 7557
subst 262 17 109 7558 6045
= 7552 1
* 108 420
+ 7536 7561
+ 2097 7562
+ 61 7563
* 4304 109
* 4316 4291
= 1 7566
= 7566 1
* 4039 2095
+ 17 677
* 7570 4032
= 7571 1
+ 61 7536
+ 2097 7561
+ 7573 7574
* 5 17
+ 7576 7541
* 123 677
+ 4686 7578
+ 7577 7579
= 7580 1
+ 7536 7574
+ 61 7582
+ 7541 7579
+ 7576 7584
+ 7576 1
= 7585 7586
+ 7541 4691
+ 7541 1
+ 4686 7589
= 7588 7590
+ 7561 8
+ 7561 1
+ 5 7593
= 7592 7594
all 7595
spec 34 7536 859
spec 7596 2097 7597
spec 7591 7561 7598
refl 7583
law 7600
subst 7587 7582 7563 7599 7601
+ 7577 1
+ 7576 7589
= 7603 7604
* 17 108
+ 7606 5
+ 7607 1
+ 7606 8
= 7608 7609
all 7610
spec 23 61 859
spec 7611 7536 7612
spec 7605 7574 7613
subst 7581 7583 7564 7602 7614
* 5 2095
* 420 2095
+ 7616 7617
* 17 4032
* 677 4032
+ 7619 7620
= 7621 1
+ 7573 7617
+ 7577 7620
= 7624 7603
= 7620 1
+ 514 2268
+ 678 1126
= 7628 1
+ 2097 2268
+ 4686 1126
= 7631 4691
spec 4723 108 4724
refl 7630
law 7634
subst 7632 2268 7561 7633 7635
+ 1 1126
= 7628 7637
refl 7627
law 7639
subst 7638 514 2097 4725 7640
subst 7629 7630 7574 7636 7641
spec 6505 1 6506
spec 2163 108 7643
subst 7626 7627 7574 7642 7644
refl 7623
law 7646
subst 7625 7617 7574 7645 7647
+ 1 7620
= 7621 7649
= 7619 1
+ 56 7536
+ 66 7541
+ 1 7541
= 7653 7654
= 67 4601
spec 63 5 859
spec 7656 1 7657
refl 7652
law 7659
subst 7655 56 61 7658 7660
* 108 8
+ 144 268
= 7662 7663
all 7664
spec 71 5 859
spec 7665 1 7666
spec 69 108 7667
subst 7651 7652 7573 7661 7668
refl 7618
law 7670
subst 7650 7616 7573 7669 7671
subst 7622 7623 7575 7648 7672
* 7570 1
+ 67 680
= 7674 7675
* 131 1
+ 268 56
= 7677 7678
all 7679
spec 77 5 859
spec 7680 420 7681
spec 7676 2095 7682
subst 7572 7618 7575 7673 7683
subst 7572 7575 7564 7615 7684
* 4039 109
* 7570 4291
= 7687 7674
refl 7686
law 7689
subst 7688 109 2095 7030 7690
* 1 4291
= 7566 7692
spec 3758 5 3759
refl 7565
law 7695
subst 7693 4304 4039 7694 7696
subst 7568 7686 7569 7691 7697
subst 7568 7569 7564 7685 7698
subst 7567 7565 7564 7699 7696
+ 2097 7536
+ 61 7701
+ 7561 7702
+ 4686 7541
+ 7576 7704
+ 7578 7705
= 7706 1
+ 7561 7701
+ 61 7708
+ 7578 7704
+ 7576 7710
= 7711 7586
= 7710 1
+ 7561 7536
+ 2097 7714
+ 7578 7541
+ 4686 7716
= 7717 4691
+ 7578 1
+ 1 7578
= 7719 7720
spec 15 7561 859
spec 7721 7536 7722
refl 7715
law 7724
subst 7718 7714 7562 7723 7725
+ 7578 4691
+ 4686 7719
= 7727 7728
* 420 773
+ 7730 8
+ 7730 1
+ 5 7732
= 7731 7733
all 7734
spec 34 7561 859
spec 7735 2097 7736
spec 7729 7536 7737
subst 7713 7715 7563 7726 7738
refl 7709
law 7740
subst 7712 7708 7563 7739 7741
+ 7578 7586
+ 7576 7719
= 7743 7744
spec 7735 61 7736
spec 7745 7701 7746
subst 7707 7709 7564 7742 7747
* 4304 1
+ 7536 7749
+ 7561 7750
+ 7578 7551
= 7752 7719
= 7551 1
+ 61 2097
+ 7536 7755
+ 7576 4686
+ 7541 7757
= 7758 1
+ 7536 2097
+ 61 7760
+ 7541 4686
+ 7576 7762
= 7763 7586
= 7589 7654
spec 15 7536 859
spec 7765 2097 7766
refl 7761
law 7768
subst 7764 7760 7701 7767 7769
+ 7541 7586
= 7771 7604
spec 7596 61 7597
spec 7772 2097 7773
subst 7759 7761 7702 7770 7774
= 7551 7589
= 7550 1
* 4039 1
* 7570 5
= 7779 1
+ 56 514
+ 66 678
= 7782 1
+ 61 514
+ 7576 678
= 7785 7586
refl 7784
law 7787
subst 7786 514 2097 4725 7788
= 7782 6475
refl 7781
law 7791
subst 7790 56 61 7658 7792
subst 7783 7784 7755 7789 7793
spec 7676 1 7682
subst 7780 7781 7755 7794 7795
= 7550 61
refl 7749
law 7798
subst 7797 4304 4039 7694 7799
subst 7777 7778 7755 7796 7800
refl 7750
law 7802
subst 7776 7749 7755 7801 7803
subst 7754 7756 7702 7775 7804
refl 7751
law 7806
subst 7753 7750 7702 7805 7807
+ 1 7551
= 7552 7809
+ 2268 7750
refl 7811
law 7812
subst 7810 2268 7561 7633 7813
subst 7560 7751 7703 7808 7814
subst 7560 7703 7564 7748 7815
subst 7560 7564 7565 7700 7816
subst 7554 109 17 7559 7817
subst 7544 4304 123 7549 7818
mp 7539 7540 7819
intro 7820
mp 7535 859 7821
intro 7822
gen 7823
mp 112 859 7824
intro 7825
dne 7826
mp 7531 859 7827
intro 7828
gen 7829
mp 127 859 7830
intro 7831
dne 7832
intro 7833
intro 7834
gen 7835
gen 7836
gen 7837
gen 7838
mp 154 7527 7839
intro 7840
+ 1384 1
= 7842 129
imp 7843 80
all 7844
imp 7845 80
+ 677 123
+ 7847 1
= 7848 1384
imp 7849 80
all 7850
imp 7851 80
+ 1384 8
= 7853 129
spec 7850 8 859
+ 7847 18
= 7856 2095
= 7856 4317
= 7856 1
+ 5 4646
+ 1 7860
+ 4304 109
+ 4316 4291
= 1 7863
= 7863 1
+ 4039 2095
+ 7570 4032
= 7867 1
+ 1 4646
+ 5 7869
spec 32 4646 7470
+ 420 2095
+ 5 7872
+ 677 4032
+ 17 7874
= 7875 25
= 7874 1
+ 1 1384
+ 5 7847
= 7879 8
spec 3758 108 3759
refl 7878
law 7882
subst 7880 1384 4646 7881 7883
+ 773 8
+ 5 1853
= 7885 7886
all 7887
spec 34 420 859
spec 7888 1 7889
spec 3645 108 7890
subst 7877 7878 7869 7884 7891
refl 7873
law 7893
subst 7876 7872 7869 7892 7894
+ 7570 1
+ 17 3643
= 7896 7897
spec 7480 420 7481
spec 7898 2095 7899
subst 7868 7873 7870 7895 7900
subst 7868 7870 7861 7871 7901
+ 4039 109
+ 7570 4291
= 7904 7896
refl 7903
law 7906
subst 7905 109 2095 7030 7907
+ 1 4291
= 7863 7909
refl 7862
law 7911
subst 7910 4304 4039 7694 7912
subst 7865 7903 7866 7908 7913
subst 7865 7866 7861 7902 7914
subst 7864 7862 7861 7915 7912
+ 4646 13
+ 4656 2140
= 7918 1
+ 1 4039
+ 108 7920
+ 5 7570
+ 123 7922
= 7923 1
+ 108 4039
+ 1 7925
+ 123 7570
+ 5 7927
= 7928 8
+ 123 25
= 7930 7477
spec 2072 5 2073
spec 7931 420 7932
refl 7926
law 7934
subst 7929 7925 7860 7933 7935
spec 2072 1 2073
spec 4697 4039 7937
subst 7924 7926 7861 7936 7938
+ 420 13
+ 108 7940
+ 677 2140
+ 123 7942
= 7943 124
= 7942 1
+ 1 4304
+ 5 4316
= 7947 8
refl 7946
law 7949
subst 7948 4304 4039 7694 7950
spec 3645 5 7890
subst 7945 7946 7920 7951 7952
refl 7941
law 7954
subst 7944 7940 7920 7953 7955
+ 4656 1
+ 123 3643
= 7957 7958
= 6268 2068
all 7960
spec 23 108 859
spec 7961 420 7962
spec 7959 13 7963
subst 7919 7941 7921 7956 7964
subst 7919 7921 7861 7939 7965
+ 4646 8
+ 4656 18
= 7968 7957
refl 7967
law 7970
subst 7969 8 13 2172 7971
+ 1 18
= 7856 7973
refl 7853
law 7975
subst 7974 1384 4646 7881 7976
subst 7859 7967 7917 7972 7977
subst 7859 7917 7861 7966 7978
subst 7859 7861 7862 7916 7979
subst 7858 109 17 7559 7980
subst 7857 4304 123 7549 7981
mp 7854 7855 7982
intro 7983
mp 7852 859 7984
intro 7985
gen 7986
mp 112 859 7987
intro 7988
dne 7989
mp 7846 859 7990
intro 7991
gen 7992
mp 127 859 7993
intro 7994
dne 7995
intro 7996
intro 7997
gen 7998
gen 7999
gen 8000
gen 8001
mp 141 7841 8002
intro 8003
= 4695 17
spec 4992 8 859
+ 420 18
= 8007 1
= 8007 13
= 1 4302
refl 4291
law 8011
subst 8010 4291 108 859 8012
refl 108
law 8014
subst 2477 108 4291 8013 8015
+ 1 4032
+ 4302 5
= 1 8018
= 8018 1
+ 4180 5
= 8021 1
+ 5 2058
spec 32 123 7470
+ 17 4304
= 8025 25
spec 3633 1 3634
refl 4696
law 8028
subst 8026 124 2058 8027 8029
+ 17 2069
= 4181 8031
spec 7480 123 7481
spec 8032 1 8033
subst 8022 4696 8023 8030 8034
subst 8022 8023 8017 8024 8035
= 8018 13
spec 3633 5 3634
refl 4713
law 8039
subst 8037 4291 4032 8038 8040
subst 8020 7501 8017 8036 8041
subst 8019 4713 8017 8042 8040
+ 123 13
+ 420 2140
= 8045 1
+ 5 4302
= 8047 8
refl 7909
law 8049
subst 8048 4291 4032 8038 8050
spec 3646 1 3647
spec 2071 5 8052
subst 8046 7909 8017 8051 8053
= 8007 2069
refl 4695
law 8056
subst 8055 8 13 2172 8057
subst 8008 8044 8017 8054 8058
subst 8008 8017 4713 8043 8059
subst 8009 4291 108 8016 8060
subst 8008 109 17 7559 8061
mp 8005 8006 8062
intro 8063
mp 4994 859 8064
intro 8065
gen 8066
mp 112 859 8067
intro 8068
dne 8069
mp 4223 859 8070
intro 8071
gen 8072
mp 112 859 8073
intro 8074
dne 8075
intro 8076
intro 8077
gen 8078
gen 8079
gen 8080
mp 122 8004 8081
intro 8082
= 1746 1
spec 102 0 859
= 1747 1
subst 8086 5 1 859 4519
mp 8084 8085 8087
intro 8088
intro 8089
gen 8090
gen 8091
mp 107 8083 8092
intro 8093
= 7042 189
spec 96 51 859
= 1 6
subst 8097 189 212 7062 7235
subst 7047 212 189 8098 7044
mp 8095 8096 8099
intro 8100
gen 8101
mp 99 8094 8102
intro 8103
spec 91 1 859
mp 3 8105 1691
intro 8106
gen 8107
mp 94 8104 8108
intro 8109
= 1774 1
spec 86 0 859
mp 8111 8112 7052
intro 8113
gen 8114
mp 89 8110 8115
intro 8116
* 1 0
= 8118 0
spec 81 0 859
mul0 1
law 8121
mp 8119 8120 8122
intro 8123
gen 8124
mp 84 8117 8125
intro 8126
* 545 5
= 8128 1
* 1 18
* 5 545
= 8131 1
+ 4601 61
+ 7536 7576
= 8134 1
+ 67 61
+ 144 7576
= 8137 748
spec 63 1 859
spec 62 5 8139
refl 8136
law 8141
subst 8138 61 56 8140 8142
+ 1 7576
= 8134 8144
spec 62 17 8139
refl 8133
law 8147
subst 8145 4601 67 8146 8148
subst 8135 8136 74 8143 8149
* 5 109
+ 7536 56
= 8151 8152
spec 71 1 859
spec 70 17 8154
spec 8153 5 8155
subst 8132 8133 74 8150 8156
* 545 1
* 1 545
= 8158 8159
spec 63 18 859
spec 8160 1 8161
subst 8129 8130 74 8157 8162
gen 8163
gen 8164
gen 8165
mp 78 8127 8166
intro 8167
* 17 7258
* 17 189
+ 66 8170
= 8169 8171
imp 69 8172
all 8173
* 5 1774
+ 56 2819
= 8175 8176
ind 69
* 17 1746
= 8179 1
= 66 1
+ 56 0
+ 66 0
= 8183 247
= 1 2823
refl 2819
law 8186
subst 8185 2819 0 2828 8187
refl 8182
law 8189
subst 8184 0 2819 8188 8190
= 1 8183
add0 56
law 8193
subst 8192 8182 56 8194 8190
subst 8181 8182 8176 8191 8195
= 8179 67
refl 8175
law 8198
subst 8197 1774 1 7052 8199
subst 8180 56 8176 8196 8200
mp 8177 8178 8201
* 108 7272
= 8203 1
* 17 9
* 108 917
= 8206 1
+ 65 17
* 108 18
+ 8209 108
= 8210 1
+ 68 17
+ 387 144
+ 8213 108
= 8214 1
+ 67 17
+ 66 8216
+ 144 108
+ 387 8218
= 8219 388
* 108 6
= 1 8221
mulS 17 1
law 8223
refl 8170
law 8225
subst 8222 8170 8216 8224 8226
refl 8217
law 8228
subst 8220 8216 8170 8227 8229
+ 8213 1
+ 387 748
= 8231 8232
+ 2253 1
+ 446 8
= 8234 8235
all 8236
spec 23 66 859
spec 8237 67 8238
spec 8233 17 8239
subst 8215 8217 8171 8230 8240
= 8210 2095
refl 8208
law 8243
subst 8242 65 68 859 8244
subst 8211 8212 8171 8241 8245
mulS 17 8
law 8247
subst 8207 8208 8171 8246 8248
= 8203 268
addS 5 1
law 8251
refl 8169
law 8253
subst 8250 7258 9 8252 8254
subst 8204 8205 8171 8249 8255
intro 8256
gen 8257
mp 8174 8202 8258
gen 8259
gen 8260
mp 72 8168 8261
intro 8262
* 5 189
* 189 5
= 8264 8265
imp 62 8266
all 8267
= 8118 48
ind 62
= 2819 1
= 1 624
refl 48
law 8273
subst 8272 48 0 3477 8274
subst 8271 0 48 8275 8122
mp 8269 8270 8276
* 17 6
= 8278 1
+ 56 5
+ 66 17
= 8281 1
+ 61 5
* 6 17
= 1 8284
spec 59 1 859
spec 58 5 8286
refl 8265
law 8288
subst 8285 8265 8283 8287 8289
= 8281 42
refl 8280
law 8292
subst 8291 56 61 859 8293
subst 8282 8283 8265 8290 8294
mulS 5 1
law 8296
subst 8279 8280 8265 8295 8297
intro 8298
gen 8299
mp 8268 8277 8300
gen 8301
mp 64 8263 8302
intro 8303
* 6 189
+ 8264 189
= 8305 8306
imp 58 8307
all 8308
+ 8118 0
= 6791 8310
ind 58
= 6795 1
= 1 2820
add0 8118
law 8315
refl 8310
law 8317
subst 8314 8310 8118 8316 8318
= 1 2819
refl 8118
law 8321
subst 8320 8118 0 8122 8322
subst 1706 8118 8310 8319 8323
subst 8313 0 8310 8324 6799
mp 8311 8312 8325
* 164 6
= 8327 1
+ 5383 164
= 8329 1
+ 57 6
+ 66 5
+ 8332 164
= 8333 1
+ 57 5
s 8335
+ 8332 17
s 8337
= 8338 1
+ 8280 1
s 8340
+ 8281 5
s 8342
= 8343 1
+ 8280 189
+ 8281 6
= 8346 7260
= 1 8278
refl 8264
law 8349
subst 8348 8264 8280 8297 8350
refl 8345
law 8352
subst 8347 8280 8264 8351 8353
= 1 8346
addS 8280 1
law 8356
subst 8355 8345 8341 8357 8353
subst 8344 8345 8306 8354 8358
= 8338 189
+ 8332 1
+ 247 5
= 8361 8362
+ 5206 1
+ 388 5
= 8364 8365
all 8366
spec 29 56 859
spec 8367 1 8368
spec 8363 5 8369
refl 8336
law 8371
subst 8360 8335 8340 8370 8372
subst 8339 8341 8306 8359 8373
addS 57 5
law 8375
subst 8334 8336 8306 8374 8376
= 8329 7264
subst 8378 55 57 859 6930
subst 8330 8331 8306 8377 8379
mulS 6 1
law 8381
subst 8328 6928 8306 8380 8382
intro 8383
gen 8384
mp 8309 8326 8385
gen 8386
mp 60 8304 8387
intro 8388
= 4960 1
+ 8118 1
+ 2819 5
= 8392 1
= 8392 13
refl 8391
law 8395
subst 8394 8118 0 8122 8396
subst 8393 2 1 1691 8397
mulS 1 0
law 8399
subst 8390 8391 1 8398 8400
gen 8401
mp 54 8389 8402
intro 8403
* 0 189
= 8405 0
imp 49 8406
all 8407
* 0 0
= 8409 0
ind 49
mul0 0
law 8412
mp 8410 8411 8413
* 0 6
= 8415 1
+ 48 0
+ 624 0
= 8418 1
add0 48
law 8420
subst 8419 48 0 859 8421
mulS 0 1
law 8423
subst 8416 8417 0 8422 8424
intro 8425
gen 8426
mp 8408 8414 8427
mp 50 8404 8428
intro 8429
= 109 25
imp 8431 2251
= 124 8
imp 8433 2900
all 8434
spec 40 17 859
spec 8435 5 8436
spec 8432 1 8437
= 572 1
spec 14 5 7043
subst 8439 13 8 8440 859
subst 4402 42 8 8441 3688
mp 36 8438 8442
intro 8443
gen 8444
gen 8445
gen 8446
mp 47 8430 8447
intro 8448
+ 17 189
= 8450 7258
imp 8451 37
imp 38 8452
all 8453
= 1746 1774
imp 8455 100
ind 38
subst 8086 1774 1 7052 859
subst 462 1746 1 8458 4520
intro 8459
mp 8456 8457 8460
= 7353 9
inj 25 8
law 8463
+ 108 6
= 8465 1
subst 8466 7258 9 8252 859
= 1 8465
addS 17 1
law 8469
refl 8450
law 8471
subst 8468 8450 7353 8470 8472
subst 7356 8450 9 8467 8473
mp 8462 8464 8474
mp 36 859 8475
intro 8476
intro 8477
gen 8478
mp 8454 8461 8479
gen 8480
gen 8481
mp 41 8449 8482
intro 8483
+ 108 18
= 8485 1
+ 545 5
= 8487 1
+ 2140 1
+ 17 109
= 562 8490
spec 7480 17 7481
spec 8491 1 8492
= 8487 13
refl 19
law 8495
subst 8494 18 2140 4140 8496
subst 8488 8489 31 8493 8497
= 1 8487
+ 545 1
+ 108 25
= 8500 8501
spec 4715 5 4716
spec 8502 1 8503
subst 8499 19 20 8504 8496
subst 8486 19 31 8498 8505
gen 8506
gen 8507
gen 8508
mp 35 8484 8509
intro 8510
+ 17 13
+ 131 17
= 1 8513
spec 4715 1 4716
spec 7479 5 8515
refl 26
law 8517
subst 8514 26 8512 8516 8518
= 8485 109
refl 20
law 8521
subst 8520 8 13 2172 8522
subst 8486 8512 26 8519 8523
subst 8488 20 26 8524 8504
gen 8525
gen 8526
gen 8527
mp 30 8511 8528
intro 8529
+ 18 189
+ 17 7258
= 8531 8532
imp 21 8533
all 8534
+ 8 0
+ 5 1774
= 8536 8537
ind 21
+ 18 0
= 8540 1
= 18 25
= 1 1746
refl 1774
law 8544
subst 8543 1774 1 7052 8545
subst 8542 1 1774 8546 4522
add0 8
law 8548
subst 8541 8 8537 8547 8549
mp 8538 8539 8550
+ 545 6
= 8552 1
s 19
s 8487
= 8555 1
s 20
s 8485
= 8558 1
+ 17 9
+ 108 917
= 8561 109
= 1 7272
subst 8563 7258 9 8252 7330
refl 8560
law 8565
subst 8562 9 7258 8564 8566
= 1 8561
addS 17 8
law 8569
subst 8568 8560 8557 8570 8566
subst 8559 8560 8532 8567 8571
= 8555 189
refl 8554
law 8574
subst 8573 19 20 859 8575
subst 8556 8557 8532 8572 8576
addS 18 1
law 8578
subst 8553 8554 8532 8577 8579
intro 8580
gen 8581
mp 8535 8551 8582
gen 8583
gen 8584
mp 24 8530 8585
intro 8586
+ 189 5
= 7258 8588
imp 14 8589
all 8590
= 1774 2
ind 14
subst 8084 1 2 1692 7052
mp 8592 8593 8594
= 917 1
s 13
+ 6 17
= 1 8598
spec 11 1 859
spec 10 5 8600
refl 8588
law 8602
subst 8599 8588 8597 8601 8603
= 917 189
refl 9
law 8606
subst 8605 8 13 859 8607
subst 8596 8597 8588 8604 8608
subst 7273 9 8588 8609 8252
intro 8610
gen 8611
mp 8591 8595 8612
gen 8613
mp 16 8587 8614
intro 8615
+ 6 189
s 7258
= 8617 8618
imp 10 8619
all 8620
+ 189 0
= 8622 7048
ind 10
+ 6 0
= 8625 1
subst 7213 1 1774 8546 7235
add0 189
law 8628
subst 8626 189 7048 8627 8629
mp 8623 8624 8630
+ 164 6
= 8632 1
s 7
s 7274
= 8635 1
s 9
s 917
= 8638 189
refl 8637
law 8640
subst 8639 9 7258 8564 8641
= 8635 189
refl 8634
law 8644
subst 8643 7 9 859 8645
subst 8636 8637 8618 8642 8646
addS 6 1
law 8648
subst 8633 8634 8618 8647 8649
intro 8650
gen 8651
mp 8621 8631 8652
gen 8653
mp 12 8616 8654
intro 8655
+ 0 189
= 8657 189
imp 3 8658
all 8659
= 1744 0
ind 3
mp 8661 8662 1801
+ 0 6
= 8664 1
s 2
s 1615
= 8667 189
refl 8666
law 8669
subst 8668 2 1 859 8670
addS 0 1
law 8672
subst 8665 8666 189 8671 8673
intro 8674
gen 8675
mp 8660 8663 8676
mp 4 8656 8677"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n2 = 0) → (n3 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → ((((n2 * n3) + n6) = (n0 + n1)) → False)) → False) → False)) → False)) → False)) → False) → (((((n2 = 0) → (n4 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → ((((n2 * n4) + n6) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n2 = 0) → (n5 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → ((((n2 * n5) + n6) = n1) → False)) → False) → False)) → False)) → False)) → False) → (n3 = (n4 + n5)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((n2 = 0) → (n3 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) ∧ (((n2 * n3) + n6) = (n0 + n1)))))) → ((((n2 = 0) → (n4 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) ∧ (((n2 * n4) + n6) = n0))))) → ((((n2 = 0) → (n5 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) ∧ (((n2 * n5) + n6) = n1))))) → (n3 = (n4 + n5)))))))))))) :=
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
