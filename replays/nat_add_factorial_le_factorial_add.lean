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
v n1
= 3 4
bot
imp 5 6
all 7
imp 8 6
s 1
+ 10 2
* 1 4
s 12
= 11 13
imp 14 6
all 15
imp 16 6
v n2
* 2 13
+ 19 1
= 18 20
imp 21 6
all 22
imp 23 6
imp 24 6
imp 17 25
imp 26 6
s 18
+ 28 2
v n7
= 29 30
imp 31 6
all 32
imp 33 6
s 4
+ 35 2
v n3
* 28 37
s 38
= 36 39
imp 40 6
all 41
imp 42 6
v n4
* 2 39
+ 45 4
= 44 46
imp 47 6
all 48
imp 49 6
imp 50 6
imp 43 51
imp 52 6
* 28 4
s 54
+ 55 2
s 28
* 57 37
s 58
= 56 59
imp 60 6
all 61
imp 62 6
* 2 59
+ 64 54
= 44 65
imp 66 6
all 67
imp 68 6
imp 69 6
imp 63 70
imp 71 6
imp 53 72
imp 34 73
all 74
all 75
s 44
+ 77 2
v n5
s 79
* 80 4
s 81
= 78 82
imp 83 6
all 84
imp 85 6
* 2 82
+ 87 44
= 18 88
imp 89 6
all 90
imp 91 6
imp 92 6
imp 86 93
imp 94 6
imp 95 6
imp 76 96
imp 97 6
imp 98 6
imp 27 99
imp 100 6
imp 101 6
all 102
imp 103 6
imp 104 6
all 105
imp 106 6
v n8
+ 108 30
= 29 109
imp 110 6
all 111
imp 112 6
imp 113 73
all 114
all 115
s 37
+ 117 2
v n6
+ 119 79
s 120
* 121 4
s 122
= 118 123
imp 124 6
all 125
imp 126 6
* 2 123
+ 128 37
= 18 129
imp 130 6
all 131
imp 132 6
imp 133 6
imp 127 134
imp 135 6
imp 136 6
imp 116 137
imp 138 6
imp 139 6
imp 27 140
imp 141 6
imp 142 6
all 143
imp 144 6
imp 145 6
all 146
imp 147 6
+ 44 18
+ 149 2
= 150 4
imp 151 6
all 152
imp 153 6
imp 148 154
imp 107 155
all 156
all 157
imp 9 158
all 159
all 160"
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
* 51 1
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
= 1 0
imp 165 80
s 1
= 5 167
imp 168 80
all 169
imp 170 80
imp 166 171
all 172
imp 99 80
= 8 17
imp 175 80
all 176
imp 177 80
imp 174 178
all 179
all 180
imp 95 80
= 151 5
imp 183 80
all 184
imp 185 80
imp 182 186
imp 99 187
all 188
all 189
imp 178 95
imp 99 191
all 192
all 193
= 7 17
imp 195 80
all 196
imp 197 80
imp 174 198
all 199
all 200
s 118
+ 202 1
v n5
s 204
= 203 205
imp 206 80
all 207
imp 208 80
* 202 5
+ 210 103
= 211 204
* 202 1
+ 213 17
= 214 204
imp 215 178
imp 212 216
imp 209 217
all 218
all 219
all 220
all 221
all 222
all 223
s 103
= 151 225
imp 226 80
all 227
imp 228 80
* 225 1
+ 230 17
= 231 118
imp 232 80
all 233
imp 234 80
imp 235 80
imp 229 236
imp 237 80
= 7 225
imp 239 80
all 240
imp 241 80
+ 230 5
= 243 118
imp 244 80
all 245
imp 246 80
imp 247 80
imp 242 248
imp 249 80
imp 250 95
imp 238 251
all 252
all 253
all 254
all 255
* 150 103
s 257
= 7 258
imp 259 80
all 260
imp 261 80
* 1 258
+ 263 5
= 118 264
imp 265 80
all 266
imp 267 80
imp 268 80
imp 262 269
imp 270 80
* 258 1
+ 272 5
= 273 118
imp 274 80
all 275
imp 276 80
imp 277 80
imp 262 278
imp 279 80
imp 271 280
all 281
all 282
all 283
all 284
* 225 118
s 286
= 151 287
imp 288 80
all 289
imp 290 80
* 1 287
+ 292 17
= 204 293
imp 294 80
all 295
imp 296 80
imp 297 80
imp 291 298
imp 299 80
= 7 287
imp 301 80
all 302
imp 303 80
+ 292 5
= 204 305
imp 306 80
all 307
imp 308 80
imp 309 80
imp 304 310
imp 311 80
imp 312 95
imp 300 313
all 314
all 315
all 316
all 317
all 318
s 51
+ 320 1
* 51 5
s 322
= 321 323
imp 324 80
all 325
imp 326 80
* 1 323
+ 328 51
= 17 329
imp 330 80
all 331
imp 332 80
imp 333 80
imp 327 334
imp 335 80
= 151 0
imp 337 80
all 338
imp 339 80
* 150 5
s 341
+ 342 1
s 150
* 344 103
s 345
= 343 346
imp 347 80
all 348
imp 349 80
* 1 346
+ 351 341
= 118 352
imp 353 80
all 354
imp 355 80
imp 356 80
imp 350 357
imp 358 80
imp 271 359
imp 340 360
all 361
all 362
+ 225 1
= 364 323
imp 365 80
all 366
imp 367 80
+ 328 103
= 17 369
imp 370 80
all 371
imp 372 80
imp 373 80
imp 368 374
imp 375 80
imp 376 80
imp 363 377
imp 378 80
imp 379 80
imp 336 380
imp 381 80
imp 382 80
all 383
imp 384 80
imp 385 80
all 386
imp 387 80
= 1 51
imp 388 389
all 390
+ 51 1
= 392 6
imp 393 80
all 394
imp 395 80
all 396
= 243 17
imp 398 80
all 399
imp 400 80
imp 401 80
imp 242 402
imp 403 80
imp 404 80
all 405
imp 406 80
all 407
all 408
imp 280 271
all 410
all 411
all 412
all 413
imp 271 80
all 415
imp 416 80
all 417
all 418
all 419
v n6
s 421
= 151 422
imp 423 80
all 424
imp 425 80
imp 426 360
all 427
all 428
s 202
* 430 5
s 431
= 364 432
imp 433 80
all 434
imp 435 80
* 1 432
+ 437 103
= 17 438
imp 439 80
all 440
imp 441 80
imp 442 80
imp 436 443
imp 444 80
imp 445 80
imp 429 446
imp 447 80
imp 448 80
imp 336 449
imp 450 80
imp 451 80
all 452
imp 453 80
imp 454 80
all 455
imp 456 80
v n7
= 151 458
imp 459 80
all 460
imp 461 80
imp 462 360
all 463
all 464
* 205 5
s 466
= 364 467
imp 468 80
all 469
imp 470 80
* 1 467
+ 472 103
= 17 473
imp 474 80
all 475
imp 476 80
imp 477 80
imp 471 478
imp 479 80
imp 480 80
imp 465 481
imp 482 80
imp 483 80
imp 336 484
imp 485 80
imp 486 80
all 487
imp 488 80
imp 489 80
all 490
imp 491 80
* 150 1
= 5 493
imp 494 80
imp 492 495
imp 496 80
imp 497 80
all 498
imp 499 80
imp 457 500
all 501
all 502
= 203 467
imp 504 80
all 505
imp 506 80
+ 472 118
= 17 508
imp 509 80
all 510
imp 511 80
imp 512 80
imp 507 513
imp 514 80
imp 515 80
imp 465 516
imp 517 80
imp 518 80
imp 336 519
imp 520 80
imp 521 80
all 522
imp 523 80
imp 524 80
all 525
imp 526 80
imp 492 95
imp 527 528
all 529
all 530
all 531
= 203 103
imp 533 80
all 534
imp 535 80
= 392 17
imp 537 80
all 538
imp 539 80
s 137
+ 541 1
= 542 139
imp 543 80
all 544
imp 545 80
imp 99 546
imp 540 547
imp 536 548
all 549
all 550
all 551
all 552
= 392 5
imp 554 80
all 555
imp 556 80
= 392 66
imp 558 80
all 559
imp 560 80
imp 557 561
imp 540 562
all 563
all 564
= 151 421
imp 566 80
all 567
imp 568 80
imp 569 360
all 570
all 571
s 210
= 364 573
imp 574 80
all 575
imp 576 80
* 1 573
+ 578 103
= 17 579
imp 580 80
all 581
imp 582 80
imp 583 80
imp 577 584
imp 585 80
imp 586 80
imp 572 587
imp 588 80
imp 589 80
imp 336 590
imp 591 80
imp 592 80
all 593
imp 594 80
imp 595 80
all 596
imp 597 80
imp 598 557
all 599
all 600
= 7 341
imp 602 80
all 603
imp 604 80
imp 598 605
imp 540 606
all 607
all 608
v n8
+ 421 610
= 151 611
imp 612 80
all 613
imp 614 80
imp 615 360
all 616
all 617
+ 118 421
s 619
* 620 5
s 621
= 364 622
imp 623 80
all 624
imp 625 80
* 1 622
+ 627 103
= 17 628
imp 629 80
all 630
imp 631 80
imp 632 80
imp 626 633
imp 634 80
imp 635 80
imp 618 636
imp 637 80
imp 638 80
imp 336 639
imp 640 80
imp 641 80
all 642
imp 643 80
imp 644 80
all 645
imp 646 80
+ 17 103
+ 648 1
= 649 5
imp 650 80
all 651
imp 652 80
imp 647 653
all 654
all 655
imp 598 656
imp 540 657
all 658
all 659
+ 610 458
= 151 661
imp 662 80
all 663
imp 664 80
imp 665 360
all 666
all 667
+ 421 204
s 669
* 670 5
s 671
= 364 672
imp 673 80
all 674
imp 675 80
* 1 672
+ 677 103
= 17 678
imp 679 80
all 680
imp 681 80
imp 682 80
imp 676 683
imp 684 80
imp 685 80
imp 668 686
imp 687 80
imp 688 80
imp 336 689
imp 690 80
imp 691 80
all 692
imp 693 80
imp 694 80
all 695
imp 696 80
v n9
+ 698 610
= 151 699
imp 700 80
all 701
imp 702 80
imp 703 360
all 704
all 705
+ 458 421
s 707
* 708 5
s 709
= 364 710
imp 711 80
all 712
imp 713 80
* 1 710
+ 715 103
= 17 716
imp 717 80
all 718
imp 719 80
imp 720 80
imp 714 721
imp 722 80
imp 723 80
imp 706 724
imp 725 80
imp 726 80
imp 336 727
imp 728 80
imp 729 80
all 730
imp 731 80
imp 732 80
all 733
imp 734 80
+ 204 103
+ 736 1
= 737 5
imp 738 80
all 739
imp 740 80
imp 735 741
+ 421 698
= 151 743
imp 744 80
all 745
imp 746 80
imp 747 360
all 748
all 749
+ 118 458
s 751
* 752 5
s 753
= 364 754
imp 755 80
all 756
imp 757 80
* 1 754
+ 759 103
= 17 760
imp 761 80
all 762
imp 763 80
imp 764 80
imp 758 765
imp 766 80
imp 767 80
imp 750 768
imp 769 80
imp 770 80
imp 336 771
imp 772 80
imp 773 80
all 774
imp 775 80
imp 776 80
all 777
imp 778 80
+ 17 118
+ 780 1
= 781 5
imp 782 80
all 783
imp 784 80
imp 779 785
all 786
= 392 103
imp 788 80
all 789
imp 790 80
= 392 118
imp 792 80
all 793
imp 794 80
= 151 610
imp 796 80
all 797
imp 798 80
imp 799 360
all 800
all 801
* 422 5
s 803
= 364 804
imp 805 80
all 806
imp 807 80
* 1 804
+ 809 103
= 17 810
imp 811 80
all 812
imp 813 80
imp 814 80
imp 808 815
imp 816 80
imp 817 80
imp 802 818
imp 819 80
imp 820 80
imp 336 821
imp 822 80
imp 823 80
all 824
imp 825 80
imp 826 80
all 827
imp 828 80
v n10
+ 421 830
= 151 831
imp 832 80
all 833
imp 834 80
imp 835 360
all 836
all 837
+ 118 610
s 839
* 840 5
s 841
= 364 842
imp 843 80
all 844
imp 845 80
* 1 842
+ 847 103
= 17 848
imp 849 80
all 850
imp 851 80
imp 852 80
imp 846 853
imp 854 80
imp 855 80
imp 838 856
imp 857 80
imp 858 80
imp 336 859
imp 860 80
imp 861 80
all 862
imp 863 80
imp 864 80
all 865
imp 866 80
imp 867 653
all 868
all 869
imp 829 870
imp 795 871
hyp
spec 659 17 873
spec 872 5 874
mp 791 875 873
mp 527 876 873
spec 787 103 877
spec 742 1 878
= 151 204
imp 880 80
all 881
imp 882 80
imp 883 360
all 884
all 885
* 225 5
s 887
= 203 888
imp 889 80
all 890
imp 891 80
* 1 888
+ 893 118
= 17 894
imp 895 80
all 896
imp 897 80
imp 898 80
imp 892 899
imp 900 80
imp 901 80
imp 886 902
imp 903 80
imp 904 80
imp 336 905
imp 906 80
imp 907 80
all 908
imp 909 80
imp 910 80
all 911
imp 912 80
+ 103 17
refl 914
law 915
subst 913 914 914 916 873
mp 697 879 917
intro 918
intro 919
gen 920
gen 921
intro 922
gen 923
gen 924
intro 925
+ 422 610
= 151 927
imp 928 80
all 929
imp 930 80
imp 931 360
all 932
all 933
+ 202 421
s 935
* 936 5
s 937
= 364 938
imp 939 80
all 940
imp 941 80
* 1 938
+ 943 103
= 17 944
imp 945 80
all 946
imp 947 80
imp 948 80
imp 942 949
imp 950 80
imp 951 80
imp 934 952
imp 953 80
imp 954 80
imp 336 955
imp 956 80
imp 957 80
all 958
imp 959 80
imp 960 80
all 961
imp 962 80
+ 150 103
+ 964 1
= 965 5
imp 966 80
all 967
imp 968 80
imp 963 969
all 970
imp 655 971
all 972
+ 0 458
= 151 974
imp 975 80
all 976
imp 977 80
imp 978 360
all 979
all 980
+ 0 204
s 982
* 983 5
s 984
= 364 985
imp 986 80
all 987
imp 988 80
* 1 985
+ 990 103
= 17 991
imp 992 80
all 993
imp 994 80
imp 995 80
imp 989 996
imp 997 80
imp 998 80
imp 981 999
imp 1000 80
imp 1001 80
imp 336 1002
imp 1003 80
imp 1004 80
all 1005
imp 1006 80
imp 1007 80
all 1008
imp 1009 80
+ 0 17
+ 1011 1
= 1012 5
imp 1013 80
all 1014
imp 1015 80
imp 1010 1016
all 1017
ind 655
+ 0 5
= 1020 1
= 1011 1
+ 0 103
+ 1023 1
= 1024 5
imp 1025 80
all 1026
imp 1027 80
imp 1022 1028
spec 101 1020 873
spec 1029 1 1030
+ 205 1
= 1032 804
imp 1033 80
all 1034
imp 1035 80
+ 809 204
= 17 1037
imp 1038 80
all 1039
imp 1040 80
imp 1041 80
imp 1036 1042
imp 1043 80
imp 1044 80
imp 802 1045
imp 1046 80
imp 1047 80
imp 336 1048
imp 1049 80
imp 1050 80
all 1051
imp 1052 80
imp 1053 80
all 1054
imp 1055 80
= 17 1
imp 829 1057
imp 1056 1058
= 151 698
imp 1060 80
all 1061
imp 1062 80
imp 1063 360
all 1064
all 1065
s 458
* 1067 5
s 1068
= 203 1069
imp 1070 80
all 1071
imp 1072 80
* 1 1069
+ 1074 118
= 17 1075
imp 1076 80
all 1077
imp 1078 80
imp 1079 80
imp 1073 1080
imp 1081 80
imp 1082 80
imp 1066 1083
imp 1084 80
imp 1085 80
imp 336 1086
imp 1087 80
imp 1088 80
all 1089
imp 1090 80
imp 1091 80
all 1092
imp 1093 80
= 364 1069
imp 1095 80
all 1096
imp 1097 80
+ 1074 103
= 17 1099
imp 1100 80
all 1101
imp 1102 80
imp 1103 80
imp 1098 1104
imp 1105 80
imp 1106 80
imp 1066 1107
imp 1108 80
imp 1109 80
imp 336 1110
imp 1111 80
imp 1112 80
all 1113
imp 1114 80
imp 1115 80
all 1116
imp 1117 80
imp 1118 95
imp 1094 1119
all 1120
spec 531 17 873
spec 1121 5 1122
spec 1059 1 1123
mp 527 1124 873
spec 3 17 873
subst 913 1011 17 1126 873
mp 492 1125 1127
spec 3 5 873
subst 1022 5 1 1128 1129
mp 1021 1031 1130
intro 1131
gen 1132
mp 1018 1019 1133
+ 458 698
= 151 1135
imp 1136 80
all 1137
imp 1138 80
imp 1139 360
all 1140
all 1141
+ 204 458
s 1143
* 1144 5
s 1145
= 364 1146
imp 1147 80
all 1148
imp 1149 80
* 1 1146
+ 1151 103
= 17 1152
imp 1153 80
all 1154
imp 1155 80
imp 1156 80
imp 1150 1157
imp 1158 80
imp 1159 80
imp 1142 1160
imp 1161 80
imp 1162 80
imp 336 1163
imp 1164 80
imp 1165 80
all 1166
imp 1167 80
imp 1168 80
all 1169
imp 1170 80
s 780
* 1172 1
= 5 1173
imp 1174 80
imp 1171 1175
imp 1176 80
imp 1177 80
all 1178
s 611
= 151 1180
imp 1181 80
all 1182
imp 1183 80
imp 1184 360
all 1185
all 1186
s 620
* 1188 5
s 1189
= 364 1190
imp 1191 80
all 1192
imp 1193 80
* 1 1190
+ 1195 103
= 17 1196
imp 1197 80
all 1198
imp 1199 80
imp 1200 80
imp 1194 1201
imp 1202 80
imp 1203 80
imp 1187 1204
imp 1205 80
imp 1206 80
imp 336 1207
imp 1208 80
imp 1209 80
all 1210
imp 1211 80
imp 1212 80
all 1213
imp 1214 80
s 1135
= 151 1216
imp 1217 80
all 1218
imp 1219 80
imp 1220 360
all 1221
all 1222
s 1144
* 1224 5
s 1225
= 364 1226
imp 1227 80
all 1228
imp 1229 80
* 1 1226
+ 1231 103
= 17 1232
imp 1233 80
all 1234
imp 1235 80
imp 1236 80
imp 1230 1237
imp 1238 80
imp 1239 80
imp 1223 1240
imp 1241 80
imp 1242 80
imp 336 1243
imp 1244 80
imp 1245 80
all 1246
imp 1247 80
imp 1248 80
all 1249
imp 1250 80
+ 610 830
= 151 1252
imp 1253 80
all 1254
imp 1255 80
imp 1256 360
all 1257
all 1258
* 1180 5
s 1260
= 364 1261
imp 1262 80
all 1263
imp 1264 80
* 1 1261
+ 1266 103
= 17 1267
imp 1268 80
all 1269
imp 1270 80
imp 1271 80
imp 1265 1272
imp 1273 80
imp 1274 80
imp 1259 1275
imp 1276 80
imp 1277 80
imp 336 1278
imp 1279 80
imp 1280 80
all 1281
imp 1282 80
imp 1283 80
all 1284
imp 1285 80
+ 103 204
s 1287
* 1288 1
= 5 1289
imp 1290 80
imp 1286 1291
imp 1292 80
imp 1293 80
all 1294
imp 1295 80
imp 1251 1296
+ 5 103
spec 502 1298 873
spec 1297 1 1299
+ 6 103
s 1298
+ 150 118
= 1303 1
+ 51 1298
= 1 1172
= 1172 1
+ 1298 51
+ 780 51
= 1309 1
+ 51 103
+ 5 1311
+ 17 392
+ 51 25
= 1313 1314
+ 103 8
+ 5 104
= 1316 1317
all 1318
spec 34 5 873
spec 1319 51 1320
spec 1315 103 1321
+ 103 51
+ 5 1323
+ 118 51
+ 17 1325
= 1326 25
+ 1 118
= 119 1328
spec 15 103 873
spec 1329 51 1330
refl 1324
law 1332
subst 1327 1323 1311 1331 1333
+ 17 119
= 781 1335
+ 126 1
= 1337 1316
all 1338
spec 23 5 873
spec 1339 103 1340
spec 1336 51 1341
subst 1310 1324 1312 1334 1342
subst 1310 1312 1305 1322 1343
= 1 1309
+ 1298 0
s 1346
+ 780 0
s 1348
= 1349 167
add0 1298
law 1351
refl 1347
law 1353
subst 1350 1346 1298 1352 1354
addS 1298 0
law 1356
subst 1310 1347 1302 1355 1357
refl 1308
law 1359
subst 1345 1308 1302 1358 1360
subst 1307 1308 1305 1344 1361
refl 1302
law 1363
subst 1306 1302 1305 1362 1364
+ 51 5
+ 1366 103
+ 51 17
+ 1368 1
= 1369 1314
+ 1366 1
+ 51 8
= 1371 1372
all 1373
spec 23 51 873
spec 1374 5 1375
spec 1370 103 1376
= 1303 1328
= 150 1
+ 5 51
= 25 42
spec 15 5 873
spec 1381 51 1382
+ 17 51
= 1 1384
= 1384 1
+ 5 0
s 1387
+ 17 0
s 1389
= 1390 167
add0 5
law 1392
refl 1388
law 1394
subst 1391 1387 5 1393 1395
addS 5 0
law 1397
subst 1386 1388 6 1396 1398
refl 1380
law 1400
subst 1385 1380 6 1399 1401
subst 1379 1380 1366 1383 1402
refl 1301
law 1404
subst 1378 6 1366 1403 1405
subst 1304 1367 1305 1377 1406
subst 1304 1305 1302 1365 1407
subst 913 1301 1302 1408 873
mp 1215 1300 1409
+ 225 118
+ 1411 1
= 1412 17
imp 1413 80
all 1414
imp 1415 80
+ 103 118
s 1417
+ 1418 1
= 1419 17
imp 1420 80
all 1421
imp 1422 80
= 1412 1418
imp 1424 80
all 1425
imp 1426 80
+ 202 204
+ 1428 1
+ 118 204
s 1430
= 1429 1431
imp 1432 80
all 1433
imp 1434 80
+ 1431 1
= 1436 5
imp 1437 80
all 1438
imp 1439 80
= 1429 5
imp 1441 80
all 1442
imp 1443 80
imp 1440 1444
imp 1435 1445
+ 205 421
+ 1447 1
= 1448 17
imp 1449 80
all 1450
imp 1451 80
= 1448 5
imp 1453 80
all 1454
imp 1455 80
imp 99 1456
imp 1452 1457
all 1458
s 648
spec 116 964 873
spec 1459 1460 1461
spec 1446 5 1462
= 964 1460
= 1411 1
imp 1465 1444
spec 101 964 873
spec 1466 1460 1467
+ 51 648
= 1 1418
= 1418 1
+ 648 51
+ 1417 51
= 1473 1
+ 17 1311
+ 103 392
+ 51 104
= 1476 1477
+ 118 8
+ 5 119
= 1479 1480
all 1481
spec 34 17 873
spec 1482 51 1483
spec 1478 103 1484
+ 17 1323
+ 103 1325
= 1487 104
refl 1486
law 1489
subst 1488 1323 1311 1331 1490
+ 1417 1
+ 103 119
= 1492 1493
+ 118 5
+ 1495 1
= 1496 1479
all 1497
spec 23 17 873
spec 1498 103 1499
spec 1494 51 1500
subst 1474 1486 1475 1491 1501
subst 1474 1475 1469 1485 1502
= 1 1473
+ 648 0
s 1505
+ 1417 0
s 1507
= 1508 167
add0 648
law 1510
refl 1506
law 1512
subst 1509 1505 648 1511 1513
addS 648 0
law 1515
subst 1474 1506 1460 1514 1516
refl 1472
law 1518
subst 1504 1472 1460 1517 1519
subst 1471 1472 1469 1503 1520
refl 1460
law 1522
subst 1470 1460 1469 1521 1523
+ 1368 103
+ 1311 1
= 1526 1477
spec 1374 17 1375
spec 1527 103 1528
= 1411 1328
= 225 1
+ 1 103
= 104 1532
spec 15 17 873
spec 1533 51 1534
= 1 1323
= 1323 1
+ 103 0
s 1538
= 1539 167
add0 17
law 1541
refl 1390
law 1543
subst 1540 1389 17 1542 1544
addS 17 0
law 1546
subst 1537 1390 150 1545 1547
refl 1384
law 1549
subst 1536 1384 150 1548 1550
subst 1531 1384 1368 1535 1551
refl 964
law 1553
subst 1530 150 1368 1552 1554
subst 1465 1525 1469 1529 1555
subst 1465 1469 1460 1524 1556
mp 1464 1468 1557
mp 1427 1463 1558
* 1288 5
+ 1560 1
= 1561 17
imp 1562 80
all 1563
imp 1564 80
= 1419 1560
imp 1566 80
all 1567
imp 1568 80
* 620 17
= 1436 1570
imp 1571 80
all 1572
imp 1573 80
+ 1570 1
= 1575 5
imp 1576 80
all 1577
imp 1578 80
imp 1579 1440
imp 1574 1580
+ 204 421
s 1582
+ 1583 1
= 1584 17
imp 1585 80
all 1586
imp 1587 80
= 1584 5
imp 1589 80
all 1590
imp 1591 80
imp 99 1592
imp 1588 1593
all 1594
spec 116 1460 873
spec 1595 1173 1596
spec 1581 5 1597
= 7 1560
imp 1599 80
all 1600
imp 1601 80
= 1419 6
imp 1603 80
all 1604
imp 1605 80
= 1436 150
imp 1607 80
all 1608
imp 1609 80
imp 186 1440
imp 1610 1611
spec 1595 167 1596
spec 1612 1173 1613
= 1492 5
imp 1615 80
all 1616
imp 1617 80
+ 1430 1
= 1619 5
imp 1620 80
all 1621
imp 1622 80
= 1436 6
imp 1624 80
all 1625
imp 1626 80
imp 1623 1627
spec 157 648 873
spec 1628 1 1629
imp 1286 1623
spec 1631 1 873
mp 1171 1632 873
mp 1618 1630 1633
mp 1606 1614 1634
= 392 1287
imp 1636 80
all 1637
imp 1638 80
= 392 619
imp 1640 80
all 1641
imp 1642 80
= 7 621
imp 1644 80
all 1645
imp 1646 80
imp 1286 1647
imp 1643 1648
spec 608 780 873
spec 1649 1 1650
+ 204 1
= 1652 1287
imp 1653 80
all 1654
imp 1655 80
= 392 204
imp 1657 80
all 1658
imp 1659 80
= 392 421
imp 1661 80
all 1662
imp 1663 80
+ 421 1
= 1665 5
imp 1666 80
all 1667
imp 1668 80
imp 1669 557
imp 1664 1670
imp 99 557
imp 540 1672
all 1673
spec 116 51 873
spec 1674 118 1675
spec 1671 780 1676
mp 1660 1677 873
= 124 780
spec 1654 17 873
+ 1 204
= 1652 1681
spec 15 118 873
spec 1682 17 1683
mp 1679 1680 1684
intro 1685
mp 1656 1678 1686
mp 1639 1651 1687
mp 1171 1688 873
mp 1602 1635 1689
mp 1569 1598 1690
= 1173 5
= 1560 1
imp 1693 1579
spec 101 1173 873
spec 1694 5 1695
= 1 17
refl 5
law 1698
subst 1697 5 1173 873 1699
mp 1692 1696 1700
mp 1565 1691 1701
mp 1423 1559 1702
intro 1703
mp 1174 873 873
intro 1705
intro 1706
mp 1176 873 1707
intro 1708
dne 1709
mp 1174 1704 1710
intro 1711
mp 1171 873 873
intro 1713
intro 1714
mp 1176 873 1715
intro 1716
dne 1717
mp 1171 1712 1718
intro 1719
mp 1177 1720 873
mp 1416 873 1721
intro 1722
gen 1723
mp 1179 1410 1724
intro 1725
dne 1726
intro 1727
gen 1728
intro 1729
gen 1730
mp 973 1134 1731
intro 1732
intro 1733
gen 1734
gen 1735
mp 660 926 1736
intro 1737
* 225 17
= 7 1739
imp 1740 80
all 1741
imp 1742 80
spec 53 1 873
= 321 150
imp 1745 80
all 1746
imp 1747 80
= 321 225
imp 1749 80
all 1750
imp 1751 80
* 51 17
s 1753
+ 1754 1
= 1755 887
imp 1756 80
all 1757
imp 1758 80
imp 99 1759
imp 540 1760
imp 1752 1761
= 321 202
imp 1763 80
all 1764
imp 1765 80
= 1755 210
imp 1767 80
all 1768
imp 1769 80
imp 99 1770
imp 540 1771
imp 1766 1772
all 1773
= 321 103
imp 1775 80
all 1776
imp 1777 80
= 1755 139
imp 1779 80
all 1780
imp 1781 80
imp 99 1782
imp 540 1783
imp 1778 1784
all 1785
all 1786
spec 552 51 873
spec 1787 6 1788
spec 1774 1 1789
spec 1762 1 1790
= 321 6
imp 1792 80
all 1793
imp 1794 80
imp 557 1795
spec 157 51 873
spec 1796 5 1797
mp 540 1798 873
mp 1748 1791 1799
imp 492 557
spec 600 5 873
spec 1801 1 1802
mp 598 1803 873
mp 557 1800 1804
spec 83 1 873
mp 83 1805 1806
subst 1743 52 1 1744 1807
intro 1808
intro 1809
gen 1810
gen 1811
mp 609 1738 1812
intro 1813
imp 457 557
all 1815
imp 600 1816
all 1817
imp 388 557
all 1819
ind 600
= 1 5
spec 390 1 873
mp 388 1823 873
refl 1
law 1825
subst 1822 1 51 1824 1826
spec 396 0 873
subst 557 51 1 1827 1828
intro 1829
gen 1830
mp 1820 1821 1831
= 151 1067
imp 1833 80
all 1834
imp 1835 80
imp 1836 360
all 1837
all 1838
s 205
* 1840 5
s 1841
= 364 1842
imp 1843 80
all 1844
imp 1845 80
* 1 1842
+ 1847 103
= 17 1848
imp 1849 80
all 1850
imp 1851 80
imp 1852 80
imp 1846 1853
imp 1854 80
imp 1855 80
imp 1839 1856
imp 1857 80
imp 1858 80
imp 336 1859
imp 1860 80
imp 1861 80
all 1862
imp 1863 80
imp 1864 80
all 1865
imp 1866 80
= 5 230
imp 1868 80
imp 829 1869
imp 1870 80
imp 1871 80
all 1872
imp 1873 80
imp 1867 1874
spec 502 5 873
spec 1875 1 1876
mp 457 1877 873
subst 1697 5 493 873 1699
= 392 225
imp 1880 80
all 1881
imp 1882 80
= 392 202
imp 1884 80
all 1885
imp 1886 80
= 392 210
imp 1888 80
all 1889
imp 1890 80
imp 557 1891
imp 1887 1892
spec 564 150 873
spec 1893 1 1894
spec 396 17 873
mp 1883 1895 1896
imp 829 557
spec 1898 1 873
mp 492 1899 873
mp 557 1897 1900
subst 557 493 5 1879 1901
intro 1902
mp 494 873 873
intro 1904
intro 1905
mp 496 873 1906
intro 1907
dne 1908
mp 494 1903 1909
intro 1910
mp 492 873 873
intro 1912
intro 1913
mp 496 873 1914
intro 1915
dne 1916
mp 492 1911 1917
intro 1918
mp 497 1919 873
mp 540 873 1920
intro 1921
gen 1922
mp 499 1878 1923
intro 1924
dne 1925
intro 1926
gen 1927
intro 1928
gen 1929
mp 1818 1832 1930
mp 601 1814 1931
intro 1932
* 51 51
+ 1934 1
= 1935 66
imp 1936 80
all 1937
imp 1938 80
= 392 1934
imp 1940 80
all 1941
imp 1942 80
= 1935 5
imp 1944 80
all 1945
imp 1946 80
imp 1947 557
imp 1943 1948
spec 1674 1934 1675
spec 1949 56 1950
= 51 1934
= 51 1
imp 1953 557
spec 101 51 873
spec 1954 1934 1955
= 1 1934
spec 53 51 873
refl 1934
law 1959
subst 1957 1934 51 1958 1960
mp 1952 1956 1961
mp 1943 1951 1962
= 1935 139
imp 1964 80
all 1965
imp 1966 80
imp 557 1967
imp 791 1968
+ 1753 1
* 118 5
= 1970 1971
imp 1972 80
all 1973
imp 1974 80
imp 99 1975
imp 795 1976
all 1977
= 1970 139
imp 1979 80
all 1980
imp 1981 80
imp 99 1982
imp 791 1983
all 1984
all 1985
spec 148 51 873
spec 1986 5 1987
spec 1978 51 1988
spec 1969 1 1989
mp 540 1990 873
mp 557 1991 873
mp 1939 1963 1992
intro 1993
intro 1994
gen 1995
gen 1996
mp 565 1933 1997
intro 1998
* 202 17
+ 2000 1
= 2001 139
imp 2002 80
all 2003
imp 2004 80
= 542 2000
imp 2006 80
all 2007
imp 2008 80
* 204 103
s 2010
+ 2011 1
* 205 103
= 2012 2013
imp 2014 80
all 2015
imp 2016 80
+ 2013 1
= 2018 5
imp 2019 80
all 2020
imp 2021 80
= 2012 5
imp 2023 80
all 2024
imp 2025 80
imp 2022 2026
imp 2017 2027
* 421 118
s 2029
+ 2030 1
= 2031 17
imp 2032 80
all 2033
imp 2034 80
= 2031 5
imp 2036 80
all 2037
imp 2038 80
imp 99 2039
imp 2035 2040
all 2041
s 139
spec 116 2043 873
spec 2042 887 2044
spec 2028 67 2045
+ 137 51
+ 2047 1
= 2048 2000
imp 2049 80
all 2050
imp 2051 80
= 542 2047
imp 2053 80
all 2054
imp 2055 80
+ 2010 51
= 2012 2057
imp 2058 80
all 2059
imp 2060 80
+ 2057 1
= 2062 5
imp 2063 80
all 2064
imp 2065 80
imp 2066 2026
imp 2061 2067
+ 139 51
spec 2042 2069 2044
spec 2068 887 2070
= 2043 2069
= 541 1
imp 2073 2026
spec 101 2043 873
spec 2074 2069 2075
* 5 103
+ 51 2077
= 1 2047
= 2047 1
+ 2077 51
* 17 118
+ 2082 1
+ 1 2082
= 2083 2084
spec 15 2077 873
spec 2085 51 2086
+ 1 51
= 2047 2088
* 118 1
* 1 118
= 2090 2091
spec 63 103 873
spec 2092 5 2093
refl 2069
law 2095
subst 2089 139 2077 2094 2096
subst 2080 2081 2078 2087 2097
subst 2079 2069 2078 2098 2096
s 2077
+ 2082 51
= 1 2101
= 2101 1
+ 2077 0
s 2104
+ 2082 0
s 2106
= 2107 167
add0 2077
law 2109
refl 2105
law 2111
subst 2108 2104 2077 2110 2112
addS 2077 0
law 2114
subst 2103 2105 2100 2113 2115
refl 2081
law 2117
subst 2102 2081 2100 2116 2118
= 541 167
refl 2043
law 2121
subst 2120 139 2077 2094 2122
subst 2073 2100 2081 2119 2123
subst 2073 2081 2078 2087 2124
subst 2073 2078 2069 2099 2125
mp 2072 2076 2126
mp 2056 2071 2127
+ 137 17
+ 2129 1
= 2130 2000
imp 2131 80
all 2132
imp 2133 80
= 2048 2129
imp 2135 80
all 2136
imp 2137 80
+ 2010 103
= 2062 2139
imp 2140 80
all 2141
imp 2142 80
+ 2139 1
= 2144 5
imp 2145 80
all 2146
imp 2147 80
imp 2148 2066
imp 2143 2149
+ 2029 51
+ 2151 1
= 2152 17
imp 2153 80
all 2154
imp 2155 80
= 2152 5
imp 2157 80
all 2158
imp 2159 80
imp 99 2160
imp 2156 2161
all 2162
+ 139 5
spec 116 2069 873
spec 2163 2164 2165
spec 2150 887 2166
= 138 137
imp 2168 80
all 2169
imp 2170 80
+ 2010 1
= 2172 2010
imp 2173 80
all 2174
imp 2175 80
+ 2010 5
= 2062 2177
imp 2178 80
all 2179
imp 2180 80
imp 557 2181
imp 2176 2182
+ 2029 1
= 2184 2029
imp 2185 80
all 2186
imp 2187 80
+ 2029 17
+ 2189 1
+ 2029 5
= 2190 2191
imp 2192 80
all 2193
imp 2194 80
imp 99 2195
imp 2188 2196
all 2197
* 458 204
+ 2199 1
= 2200 103
imp 2201 80
all 2202
imp 2203 80
+ 2199 17
+ 2205 1
= 2206 126
imp 2207 80
all 2208
imp 2209 80
imp 99 2210
imp 2204 2211
all 2212
all 2213
spec 135 139 873
spec 2214 139 2215
spec 2198 51 2216
spec 2183 5 2217
spec 83 139 873
mp 2171 2218 2219
mp 540 2220 873
mp 2138 2167 2221
= 2164 887
= 2129 1
imp 2224 2148
spec 101 2164 873
spec 2225 887 2226
+ 5 2077
= 1 2000
= 2000 1
* 1311 5
+ 51 118
* 2232 17
= 2233 1
+ 322 139
+ 1753 137
= 2236 1
+ 5 139
+ 17 137
= 2239 25
refl 2238
law 2241
subst 2240 139 2077 2094 2242
+ 1 137
= 2236 2244
spec 53 5 873
refl 2235
law 2247
subst 2245 322 5 2246 2248
subst 2237 2238 2228 2243 2249
* 2232 1
+ 52 2090
= 2251 2252
* 1366 1
+ 52 56
= 2254 2255
all 2256
spec 77 51 873
spec 2257 103 2258
spec 2253 5 2259
subst 2234 2235 2228 2250 2260
* 1 17
= 2000 2262
= 202 1
= 1 1325
= 1325 1
+ 118 0
s 2267
= 2268 167
add0 103
law 2270
refl 1539
law 2272
subst 2269 1538 103 2271 2273
addS 103 0
law 2275
subst 2266 1539 225 2274 2276
refl 1323
law 2278
subst 2265 1323 225 2277 2279
subst 2264 1323 1311 1331 2280
refl 887
law 2282
subst 2263 225 1311 2281 2283
subst 2230 2231 2228 2261 2284
subst 2229 887 2228 2285 2283
+ 2077 5
spec 2085 5 2086
= 2129 42
refl 2164
law 2290
subst 2289 139 2077 2094 2291
subst 2224 2287 2228 2288 2292
subst 2224 2228 887 2286 2293
mp 2223 2227 2294
mp 2134 2222 2295
mp 2052 2128 2296
mp 2009 2046 2297
= 1032 118
imp 2299 80
all 2300
imp 2301 80
= 2018 1971
imp 2303 80
all 2304
imp 2305 80
imp 112 2306
imp 2302 2307
+ 422 1
= 2309 204
imp 2310 80
all 2311
imp 2312 80
* 422 17
+ 2314 1
* 204 5
= 2315 2316
imp 2317 80
all 2318
imp 2319 80
imp 99 2320
imp 2313 2321
all 2322
+ 1067 1
= 2324 103
imp 2325 80
all 2326
imp 2327 80
* 1067 17
+ 2329 1
= 2330 139
imp 2331 80
all 2332
imp 2333 80
imp 99 2334
imp 2328 2335
all 2336
all 2337
spec 148 225 873
spec 2338 17 2339
spec 2323 5 2340
spec 2308 1 2341
mp 536 2342 873
mp 99 2343 873
mp 2005 2298 2344
intro 2345
intro 2346
intro 2347
gen 2348
gen 2349
gen 2350
gen 2351
mp 553 1999 2352
intro 2353
= 203 1842
imp 2355 80
all 2356
imp 2357 80
+ 1847 118
= 17 2359
imp 2360 80
all 2361
imp 2362 80
imp 2363 80
imp 2358 2364
imp 2365 80
imp 2366 80
imp 1839 2367
imp 2368 80
imp 2369 80
imp 336 2370
imp 2371 80
imp 2372 80
all 2373
imp 2374 80
imp 2375 80
all 2376
imp 2377 80
imp 1867 95
imp 2378 2379
all 2380
all 2381
imp 531 2382
all 2383
= 203 323
imp 2385 80
all 2386
imp 2387 80
+ 328 118
= 17 2389
imp 2390 80
all 2391
imp 2392 80
imp 2393 80
imp 2388 2394
imp 2395 80
imp 2396 80
imp 363 2397
imp 2398 80
imp 2399 80
imp 336 2400
imp 2401 80
imp 2402 80
all 2403
imp 2404 80
imp 2405 80
all 2406
imp 2407 80
imp 388 95
imp 2408 2409
all 2410
all 2411
ind 531
spec 390 5 873
mp 2408 2414 873
subst 1057 51 1 1827 2415
intro 2416
intro 2417
gen 2418
gen 2419
mp 2412 2413 2420
= 17 230
imp 2422 80
imp 829 2423
imp 2424 80
imp 2425 80
all 2426
s 610
= 151 2428
imp 2429 80
all 2430
imp 2431 80
imp 2432 360
all 2433
all 2434
s 422
* 2436 5
s 2437
= 364 2438
imp 2439 80
all 2440
imp 2441 80
* 1 2438
+ 2443 103
= 17 2444
imp 2445 80
all 2446
imp 2447 80
imp 2448 80
imp 2442 2449
imp 2450 80
imp 2451 80
imp 2435 2452
imp 2453 80
imp 2454 80
imp 336 2455
imp 2456 80
imp 2457 80
all 2458
imp 2459 80
imp 2460 80
all 2461
imp 2462 80
= 5 213
imp 2464 80
imp 1118 2465
imp 2466 80
imp 2467 80
all 2468
imp 2469 80
imp 2463 2470
spec 502 17 873
spec 2471 5 2472
mp 2378 2473 873
= 17 213
imp 2475 80
imp 1118 2476
imp 2477 80
imp 2478 80
all 2479
= 203 2438
imp 2481 80
all 2482
imp 2483 80
+ 2443 118
= 17 2485
imp 2486 80
all 2487
imp 2488 80
imp 2489 80
imp 2484 2490
imp 2491 80
imp 2492 80
imp 2435 2493
imp 2494 80
imp 2495 80
imp 336 2496
imp 2497 80
imp 2498 80
all 2499
imp 2500 80
imp 2501 80
all 2502
imp 2503 80
s 698
= 151 2505
imp 2506 80
all 2507
imp 2508 80
imp 2509 360
all 2510
all 2511
s 1067
* 2513 5
s 2514
= 364 2515
imp 2516 80
all 2517
imp 2518 80
* 1 2515
+ 2520 103
= 17 2521
imp 2522 80
all 2523
imp 2524 80
imp 2525 80
imp 2519 2526
imp 2527 80
imp 2528 80
imp 2512 2529
imp 2530 80
imp 2531 80
imp 336 2532
imp 2533 80
imp 2534 80
all 2535
imp 2536 80
imp 2537 80
all 2538
imp 2539 80
= 151 830
imp 2541 80
all 2542
imp 2543 80
imp 2544 360
all 2545
all 2546
* 2428 5
s 2548
= 364 2549
imp 2550 80
all 2551
imp 2552 80
* 1 2549
+ 2554 103
= 17 2555
imp 2556 80
all 2557
imp 2558 80
imp 2559 80
imp 2553 2560
imp 2561 80
imp 2562 80
imp 2547 2563
imp 2564 80
imp 2565 80
imp 336 2566
imp 2567 80
imp 2568 80
all 2569
imp 2570 80
imp 2571 80
all 2572
imp 2573 80
* 205 1
= 5 2575
imp 2576 80
imp 2574 2577
imp 2578 80
imp 2579 80
all 2580
imp 2581 80
imp 2540 2582
spec 502 103 873
spec 2583 5 2584
mp 2504 2585 873
= 103 17
= 118 1
* 205 17
= 2589 1
= 1 103
mp 2475 873 873
intro 2592
intro 2593
mp 2477 873 2594
intro 2595
dne 2596
refl 17
law 2598
subst 2591 17 213 2597 2599
= 2589 2575
= 1032 2549
imp 2602 80
all 2603
imp 2604 80
+ 2554 204
= 17 2606
imp 2607 80
all 2608
imp 2609 80
imp 2610 80
imp 2605 2611
imp 2612 80
imp 2613 80
imp 2547 2614
imp 2615 80
imp 2616 80
imp 336 2617
imp 2618 80
imp 2619 80
all 2620
imp 2621 80
imp 2622 80
all 2623
imp 2624 80
imp 2574 1057
imp 2625 2626
v n11
= 151 2628
imp 2629 80
all 2630
imp 2631 80
imp 2632 360
all 2633
all 2634
* 2505 5
s 2636
= 203 2637
imp 2638 80
all 2639
imp 2640 80
* 1 2637
+ 2642 118
= 17 2643
imp 2644 80
all 2645
imp 2646 80
imp 2647 80
imp 2641 2648
imp 2649 80
imp 2650 80
imp 2635 2651
imp 2652 80
imp 2653 80
imp 336 2654
imp 2655 80
imp 2656 80
all 2657
imp 2658 80
imp 2659 80
all 2660
imp 2661 80
= 364 2637
imp 2663 80
all 2664
imp 2665 80
+ 2642 103
= 17 2667
imp 2668 80
all 2669
imp 2670 80
imp 2671 80
imp 2666 2672
imp 2673 80
imp 2674 80
imp 2635 2675
imp 2676 80
imp 2677 80
imp 336 2678
imp 2679 80
imp 2680 80
all 2681
imp 2682 80
imp 2683 80
all 2684
imp 2685 80
imp 2686 95
imp 2662 2687
all 2688
spec 2689 5 873
spec 2627 1 2690
= 103 210
imp 2692 80
imp 1094 2693
mp 1094 873 873
intro 2695
intro 2696
mp 2694 873 2697
intro 2698
dne 2699
mp 1094 2691 2700
mp 1118 873 873
intro 2702
intro 2703
mp 2477 873 2704
intro 2705
dne 2706
mp 1118 2701 2707
refl 210
law 2709
subst 2601 5 1 2708 2710
subst 2590 213 17 2600 2711
mp 2692 873 873
intro 2713
intro 2714
mp 2694 873 2715
intro 2716
dne 2717
subst 2588 210 17 2712 2718
mp 2587 873 2719
intro 2720
gen 2721
mp 2480 2586 2722
intro 2723
dne 2724
mp 37 873 2725
intro 2726
gen 2727
mp 2427 2474 2728
intro 2729
dne 2730
intro 2731
intro 2732
gen 2733
gen 2734
intro 2735
gen 2736
mp 2384 2421 2737
mp 532 2354 2738
intro 2739
imp 2427 80
= 103 213
imp 2742 80
imp 1118 2743
imp 2744 80
imp 2745 80
all 2746
imp 2747 80
s 2589
= 7 2749
imp 2750 80
all 2751
imp 2752 80
* 1 2749
+ 2754 5
= 103 2755
imp 2756 80
all 2757
imp 2758 80
imp 2759 80
imp 2753 2760
imp 2761 80
imp 2762 80
all 2763
= 204 264
imp 2765 80
all 2766
imp 2767 80
imp 2768 80
imp 262 2769
imp 2770 80
imp 2771 80
all 2772
imp 2773 80
all 2774
spec 419 5 873
spec 2775 1 2776
spec 417 103 2777
= 118 2575
imp 2779 80
imp 2574 2780
imp 2781 80
imp 2782 80
all 2783
imp 2784 80
spec 2783 1 873
= 118 329
imp 2787 80
all 2788
imp 2789 80
imp 2790 80
imp 327 2791
imp 2792 80
= 421 264
imp 2794 80
all 2795
imp 2796 80
imp 2797 80
imp 262 2798
imp 2799 80
= 421 352
imp 2801 80
all 2802
imp 2803 80
imp 2804 80
imp 350 2805
imp 2806 80
imp 2800 2807
imp 799 2808
all 2809
all 2810
= 151 804
imp 2812 80
all 2813
imp 2814 80
+ 809 17
= 118 2816
imp 2817 80
all 2818
imp 2819 80
imp 2820 80
imp 2815 2821
imp 2822 80
imp 2823 80
imp 2811 2824
imp 2825 80
imp 2826 80
imp 2793 2827
imp 2828 80
imp 2829 80
all 2830
imp 2831 80
spec 1116 17 873
= 321 1754
imp 2834 80
all 2835
imp 2836 80
* 1 1754
+ 2838 51
= 103 2839
imp 2840 80
all 2841
imp 2842 80
imp 2843 80
imp 2837 2844
imp 2845 80
* 150 118
s 2847
= 7 2848
imp 2849 80
all 2850
imp 2851 80
* 1 2848
+ 2853 5
= 204 2854
imp 2855 80
all 2856
imp 2857 80
imp 2858 80
imp 2852 2859
imp 2860 80
* 344 118
s 2862
= 343 2863
imp 2864 80
all 2865
imp 2866 80
* 1 2863
+ 2868 341
= 204 2869
imp 2870 80
all 2871
imp 2872 80
imp 2873 80
imp 2867 2874
imp 2875 80
imp 2861 2876
imp 462 2877
all 2878
all 2879
imp 2880 2763
imp 2881 80
imp 2882 80
imp 2846 2883
imp 2884 80
spec 2830 5 873
mp 2846 873 873
= 364 2428
imp 2888 80
all 2889
imp 2890 80
* 225 204
s 2892
= 7 2893
imp 2894 80
all 2895
imp 2896 80
* 1 2893
+ 2898 5
= 421 2899
imp 2900 80
all 2901
imp 2902 80
imp 2903 80
imp 2897 2904
imp 2905 80
+ 888 1
s 225
* 2908 204
s 2909
= 2907 2910
imp 2911 80
all 2912
imp 2913 80
* 1 2910
+ 2915 887
= 421 2916
imp 2917 80
all 2918
imp 2919 80
imp 2920 80
imp 2914 2921
imp 2922 80
imp 2906 2923
imp 2891 2924
* 150 421
s 2926
= 7 2927
imp 2928 80
all 2929
imp 2930 80
* 1 2927
+ 2932 5
= 458 2933
imp 2934 80
all 2935
imp 2936 80
imp 2937 80
imp 2931 2938
imp 2939 80
* 344 421
s 2941
= 343 2942
imp 2943 80
all 2944
imp 2945 80
* 1 2942
+ 2947 341
= 458 2948
imp 2949 80
all 2950
imp 2951 80
imp 2952 80
imp 2946 2953
imp 2954 80
imp 2940 2955
imp 2509 2956
all 2957
spec 2958 5 873
spec 2925 1 2959
+ 458 1
= 2961 1067
imp 2962 80
all 2963
imp 2964 80
= 364 610
imp 2966 80
all 2967
imp 2968 80
+ 610 1
= 2970 5
imp 2971 80
all 2972
imp 2973 80
= 364 5
imp 2975 80
all 2976
imp 2977 80
imp 2974 2978
imp 2969 2979
= 203 17
imp 2981 80
all 2982
imp 2983 80
= 203 5
imp 2985 80
all 2986
imp 2987 80
imp 99 2988
imp 2984 2989
all 2990
spec 116 6 873
spec 2991 421 2992
spec 2980 422 2993
mp 462 2994 873
spec 93 421 873
mp 2965 2995 2996
mp 1836 2960 2997
mp 2861 2998 873
intro 2999
intro 3000
gen 3001
gen 3002
mp 2880 873 3003
mp 2762 3004 873
intro 3005
mp 2882 2887 3006
intro 3007
mp 2885 2886 3008
intro 3009
mp 2832 2833 3010
intro 3011
mp 1118 873 3012
+ 467 1
* 1840 17
s 3015
= 3014 3016
imp 3017 80
all 3018
imp 3019 80
* 1 3016
+ 3021 466
= 103 3022
imp 3023 80
all 3024
imp 3025 80
imp 3026 80
imp 3020 3027
imp 3028 80
= 203 3016
imp 3030 80
all 3031
imp 3032 80
+ 3021 118
= 103 3034
imp 3035 80
all 3036
imp 3037 80
imp 3038 80
imp 3033 3039
imp 3040 80
* 2436 103
s 3042
= 1032 3043
imp 3044 80
all 3045
imp 3046 80
* 1 3043
+ 3048 204
= 118 3049
imp 3050 80
all 3051
imp 3052 80
imp 3053 80
imp 3047 3054
imp 3055 80
= 7 3043
imp 3057 80
all 3058
imp 3059 80
+ 3048 5
= 118 3061
imp 3062 80
all 3063
imp 3064 80
imp 3065 80
imp 3060 3066
imp 3067 80
imp 3068 2588
imp 3056 3069
* 2513 118
s 3071
= 151 3072
imp 3073 80
all 3074
imp 3075 80
* 1 3072
+ 3077 17
= 204 3078
imp 3079 80
all 3080
imp 3081 80
imp 3082 80
imp 3076 3083
imp 3084 80
= 7 3072
imp 3086 80
all 3087
imp 3088 80
+ 3077 5
= 204 3090
imp 3091 80
all 3092
imp 3093 80
imp 3094 80
imp 3089 3095
imp 3096 80
imp 3097 95
imp 3085 3098
all 3099
= 151 2893
imp 3101 80
all 3102
imp 3103 80
+ 2898 17
= 421 3105
imp 3106 80
all 3107
imp 3108 80
imp 3109 80
imp 3104 3110
imp 3111 80
imp 2906 95
imp 3112 3113
all 3114
all 3115
= 458 293
imp 3117 80
all 3118
imp 3119 80
imp 3120 80
imp 291 3121
imp 3122 80
= 458 305
imp 3124 80
all 3125
imp 3126 80
imp 3127 80
imp 304 3128
imp 3129 80
imp 3130 95
imp 3123 3131
all 3132
all 3133
all 3134
spec 318 17 873
spec 3135 5 3136
spec 3116 202 3137
spec 3100 103 3138
spec 3070 213 3139
mp 3041 3140 873
= 1032 205
imp 3142 80
all 3143
imp 3144 80
= 2309 422
imp 3146 80
all 3147
imp 3148 80
* 422 103
s 3150
= 7 3151
imp 3152 80
all 3153
imp 3154 80
* 1 3151
+ 3156 5
= 118 3157
imp 3158 80
all 3159
imp 3160 80
imp 3161 80
imp 3155 3162
imp 3163 80
+ 804 1
= 3165 3043
imp 3166 80
all 3167
imp 3168 80
+ 3048 803
= 118 3170
imp 3171 80
all 3172
imp 3173 80
imp 3174 80
imp 3169 3175
imp 3176 80
imp 3164 3177
imp 3149 3178
imp 1836 2877
all 3180
spec 3181 118 873
spec 3179 1 3182
spec 83 202 873
mp 3145 3183 3184
mp 2762 3185 873
mp 3029 3141 3186
mp 2742 3013 3187
intro 3188
mp 2745 2786 3189
intro 3190
mp 2785 873 3191
intro 3192
gen 3193
mp 2764 2778 3194
intro 3195
dne 3196
intro 3197
mp 445 873 873
intro 3199
intro 3200
mp 447 873 3201
intro 3202
dne 3203
mp 445 3198 3204
intro 3205
mp 429 873 873
intro 3207
intro 3208
mp 447 873 3209
intro 3210
dne 3211
mp 429 3206 3212
intro 3213
mp 448 873 873
intro 3215
intro 3216
mp 450 873 3217
intro 3218
dne 3219
mp 448 3214 3220
intro 3221
mp 336 873 873
intro 3223
intro 3224
mp 450 873 3225
intro 3226
dne 3227
mp 336 3222 3228
intro 3229
mp 451 3230 873
mp 2748 873 3231
intro 3232
gen 3233
mp 453 873 3234
intro 3235
dne 3236
mp 2741 873 3237
intro 3238
gen 3239
mp 456 873 3240
intro 3241
dne 3242
intro 3243
gen 3244
gen 3245
mp 503 2740 3246
intro 3247
imp 280 80
all 3249
* 287 1
+ 3251 5
= 3252 17
imp 3253 80
all 3254
imp 3255 80
imp 3256 80
imp 304 3257
imp 3258 80
imp 3259 80
all 3260
imp 3261 80
* 167 5
spec 408 3263 873
spec 3262 17 3264
imp 312 80
all 3266
imp 3267 80
spec 3266 1 873
= 3252 204
imp 3270 80
all 3271
imp 3272 80
imp 3273 80
imp 304 3274
imp 3275 80
imp 3276 312
* 150 204
s 3278
= 7 3279
imp 3280 80
all 3281
imp 3282 80
* 3279 1
+ 3284 5
= 3285 421
imp 3286 80
all 3287
imp 3288 80
imp 3289 80
imp 3283 3290
imp 3291 80
* 1 3279
+ 3293 5
= 421 3294
imp 3295 80
all 3296
imp 3297 80
imp 3298 80
imp 3283 3299
imp 3300 80
imp 3292 3301
all 3302
= 273 458
imp 3304 80
all 3305
imp 3306 80
imp 3307 80
imp 262 3308
imp 3309 80
= 458 264
imp 3311 80
all 3312
imp 3313 80
imp 3314 80
imp 262 3315
imp 3316 80
imp 3310 3317
all 3318
all 3319
spec 413 103 873
spec 3320 17 3321
spec 3303 5 3322
spec 3277 1 3323
mp 280 3324 873
mp 271 3269 3325
intro 3326
mp 3268 873 3327
intro 3328
gen 3329
mp 3250 3265 3330
intro 3331
dne 3332
gen 3333
gen 3334
gen 3335
mp 420 3248 3336
intro 3337
mp 262 873 873
intro 3339
intro 3340
mp 279 873 3341
intro 3342
dne 3343
mp 262 873 3344
mp 277 873 873
intro 3346
intro 3347
mp 279 873 3348
intro 3349
dne 3350
spec 295 1 873
= 204 1
* 287 5
+ 3354 17
= 3355 42
= 3251 292
spec 63 258 873
spec 3357 1 3358
refl 273
law 3360
subst 3356 272 263 3359 3361
= 1 3355
subst 3363 273 118 873 3361
subst 3353 273 264 3362 3364
mp 265 3352 3365
intro 3366
mp 297 873 3367
intro 3368
gen 3369
mp 276 3351 3370
intro 3371
dne 3372
mp 268 3345 3373
intro 3374
intro 3375
gen 3376
gen 3377
gen 3378
gen 3379
mp 414 3338 3380
intro 3381
= 243 150
imp 3383 80
all 3384
imp 3385 80
imp 3386 80
imp 242 3387
imp 3388 80
imp 3389 80
all 3390
imp 3391 80
imp 407 3392
all 3393
= 7 150
imp 3395 80
all 3396
imp 3397 80
+ 493 5
= 3399 0
imp 3400 80
all 3401
imp 3402 80
imp 3403 80
imp 3398 3404
imp 3405 80
imp 3406 80
all 3407
imp 3408 80
ind 407
+ 55 0
= 3411 0
imp 3412 80
all 3413
imp 3414 80
imp 3415 80
imp 396 3416
imp 3417 80
spec 3407 0 873
spec 396 1 873
mp 396 873 3420
* 167 0
+ 3422 0
= 3423 0
spec 3413 0 873
* 6 0
+ 3426 0
= 3427 1
mul0 167
law 3429
add0 3422
law 3431
subst 3428 3422 0 3430 3432
mp 3424 3425 3433
intro 3434
mp 3415 3421 3435
intro 3436
mp 3418 3419 3437
intro 3438
mp 3409 3410 3439
= 7 202
imp 3441 80
all 3442
imp 3443 80
+ 213 5
= 3445 225
imp 3446 80
all 3447
imp 3448 80
imp 3449 80
imp 3444 3450
imp 3451 80
imp 3452 80
all 3453
imp 3454 80
mp 401 873 873
intro 3456
intro 3457
mp 403 873 3458
intro 3459
dne 3460
= 7 205
imp 3462 80
all 3463
imp 3464 80
+ 2575 5
= 3466 202
imp 3467 80
all 3468
imp 3469 80
imp 3470 80
imp 3465 3471
imp 3472 80
imp 3473 80
all 3474
imp 3475 80
= 6 225
imp 3477 80
+ 344 1
= 3479 202
imp 3480 80
all 3481
imp 3482 80
+ 213 150
= 3484 225
imp 3485 80
all 3486
imp 3487 80
imp 3488 80
imp 3483 3489
imp 3490 80
spec 3474 6 873
= 151 202
imp 3493 80
all 3494
imp 3495 80
imp 1379 80
+ 2908 1
= 3498 5
imp 3499 80
all 3500
imp 3501 80
imp 3497 3502
imp 2978 3503
spec 189 6 873
spec 3504 225 3505
mp 3496 3506 873
mp 3478 3507 873
mp 3483 873 3508
+ 230 6
= 3510 150
spec 3486 1 873
+ 210 150
= 3513 1
s 243
+ 210 17
s 3516
= 3517 167
refl 3515
law 3519
subst 3518 243 17 873 3520
addS 230 5
law 3522
subst 3514 3515 150 3521 3523
mp 3511 3512 3524
intro 3525
mp 3488 3509 3526
intro 3527
mp 3491 3492 3528
intro 3529
mp 3476 873 3530
intro 3531
+ 213 0
= 3533 225
imp 3534 80
all 3535
imp 3536 80
imp 3537 80
imp 1887 3538
imp 3539 80
spec 3474 0 873
spec 396 103 873
mp 1887 873 3542
* 225 167
+ 3544 0
= 3545 150
spec 3535 167 873
* 202 6
+ 3548 0
= 3549 1
+ 230 225
+ 210 202
= 3552 1
+ 61 1
+ 61 150
= 3554 3555
= 1 202
= 1 150
refl 6
law 3559
subst 3558 6 225 873 3560
refl 225
law 3562
subst 3557 225 6 3561 3563
+ 55 6
refl 3565
law 3566
subst 3556 6 225 3564 3567
subst 3553 3510 150 3524 3568
mulS 225 1
law 3570
add0 3544
law 3572
subst 3550 3544 3551 3571 3573
subst 3550 3551 150 3569 3574
mp 3546 3547 3575
intro 3576
mp 3537 3543 3577
intro 3578
mp 3540 3541 3579
intro 3580
mp 3476 873 3581
intro 3582
mp 3478 3532 3583
intro 3584
dne 3585
mp 3476 873 3586
intro 3587
gen 3588
mp 400 3461 3589
intro 3590
dne 3591
intro 3592
mp 242 873 873
intro 3594
intro 3595
mp 403 873 3596
intro 3597
dne 3598
mp 242 3593 3599
mp 3455 873 3600
intro 3601
gen 3602
mp 406 873 3603
intro 3604
dne 3605
intro 3606
gen 3607
mp 3394 3440 3608
gen 3609
mp 409 3382 3610
intro 3611
imp 88 396
spec 157 0 873
spec 3613 1 3614
spec 88 1 873
mp 88 3615 3616
gen 3617
mp 397 3612 3618
intro 3619
= 5 51
= 17 51
= 203 1754
imp 3623 80
all 3624
imp 3625 80
+ 2838 118
= 103 3627
imp 3628 80
all 3629
imp 3630 80
imp 3631 80
imp 3626 3632
imp 3633 80
= 7 1754
imp 3635 80
all 3636
imp 3637 80
+ 2838 5
= 103 3639
imp 3640 80
all 3641
imp 3642 80
imp 3643 80
imp 3638 3644
imp 3645 80
= 103 1
imp 3646 3647
imp 3634 3648
* 51 103
s 3650
= 151 3651
imp 3652 80
all 3653
imp 3654 80
* 1 3651
+ 3656 17
= 118 3657
imp 3658 80
all 3659
imp 3660 80
imp 3661 80
imp 3655 3662
imp 3663 80
= 7 3651
imp 3665 80
all 3666
imp 3667 80
+ 3656 5
= 118 3669
imp 3670 80
all 3671
imp 3672 80
imp 3673 80
imp 3668 3674
imp 3675 80
imp 3676 95
imp 3664 3677
all 3678
= 421 293
imp 3680 80
all 3681
imp 3682 80
imp 3683 80
imp 291 3684
imp 3685 80
= 421 305
imp 3687 80
all 3688
imp 3689 80
imp 3690 80
imp 304 3691
imp 3692 80
imp 3693 95
imp 3686 3694
all 3695
all 3696
all 3697
spec 318 5 873
spec 3698 1 3699
spec 316 0 3700
spec 3679 17 3701
spec 3649 51 3702
mp 376 3703 873
mp 336 3704 873
intro 3705
mp 376 873 873
intro 3707
intro 3708
mp 378 873 3709
intro 3710
dne 3711
mp 376 3706 3712
intro 3713
mp 363 873 873
intro 3715
intro 3716
mp 378 873 3717
intro 3718
dne 3719
mp 363 3714 3720
intro 3721
mp 379 873 873
intro 3723
intro 3724
mp 381 873 3725
intro 3726
dne 3727
mp 379 3722 3728
intro 3729
mp 381 873 3225
intro 3731
dne 3732
mp 336 3730 3733
intro 3734
mp 382 3735 873
mp 3622 873 3736
intro 3737
gen 3738
mp 384 873 3739
intro 3740
dne 3741
mp 3621 873 3742
intro 3743
gen 3744
mp 387 873 3745
intro 3746
dne 3747
intro 3748
gen 3749
mp 391 3620 3750
intro 3751
+ 3251 17
= 3753 204
imp 3754 80
all 3755
imp 3756 80
imp 3757 80
imp 291 3758
imp 3759 80
* 202 204
s 3761
= 364 3762
imp 3763 80
all 3764
imp 3765 80
* 3762 1
+ 3767 103
= 3768 421
imp 3769 80
all 3770
imp 3771 80
imp 3772 80
imp 3766 3773
imp 3774 80
= 7 3762
imp 3776 80
all 3777
imp 3778 80
+ 3767 5
= 3780 421
imp 3781 80
all 3782
imp 3783 80
imp 3784 80
imp 3779 3785
imp 3786 80
imp 3787 1057
imp 3775 3788
* 205 421
s 3790
= 151 3791
imp 3792 80
all 3793
imp 3794 80
* 3791 1
+ 3796 17
= 3797 458
imp 3798 80
all 3799
imp 3800 80
imp 3801 80
imp 3795 3802
imp 3803 80
= 7 3791
imp 3805 80
all 3806
imp 3807 80
+ 3796 5
= 3809 458
imp 3810 80
all 3811
imp 3812 80
imp 3813 80
imp 3808 3814
imp 3815 80
imp 3816 95
imp 3804 3817
all 3818
= 231 610
imp 3820 80
all 3821
imp 3822 80
imp 3823 80
imp 229 3824
imp 3825 80
= 243 610
imp 3827 80
all 3828
imp 3829 80
imp 3830 80
imp 242 3831
imp 3832 80
imp 3833 95
imp 3826 3834
all 3835
all 3836
spec 255 118 873
spec 3837 257 3838
spec 3819 5 3839
spec 3789 1 3840
* 1 3762
+ 3842 5
= 421 3843
imp 3844 80
all 3845
imp 3846 80
imp 3847 80
imp 3779 3848
imp 3849 80
imp 3850 3787
* 2927 1
+ 3852 5
= 3853 458
imp 3854 80
all 3855
imp 3856 80
imp 3857 80
imp 2931 3858
imp 3859 80
imp 2940 3860
all 3861
= 610 264
imp 3863 80
all 3864
imp 3865 80
imp 3866 80
imp 262 3867
imp 3868 80
= 273 610
imp 3870 80
all 3871
imp 3872 80
imp 3873 80
imp 262 3874
imp 3875 80
imp 3869 3876
all 3877
all 3878
spec 284 118 873
spec 3879 103 3880
spec 3862 17 3881
spec 3851 5 3882
mp 300 3883 873
mp 3760 3841 3884
spec 3851 1 3882
mp 312 3886 873
mp 3276 3885 3887
intro 3888
intro 3889
gen 3890
gen 3891
gen 3892
gen 3893
gen 3894
mp 319 3752 3895
intro 3896
mp 270 873 3341
intro 3898
dne 3899
mp 262 873 3900
mp 268 873 873
intro 3902
intro 3903
mp 270 873 3904
intro 3905
dne 3906
spec 3755 1 873
= 3355 1
= 1 204
refl 118
law 3911
subst 3910 118 264 873 3912
subst 3909 264 118 3913 3362
mp 274 3908 3914
intro 3915
mp 3757 873 3916
intro 3917
gen 3918
mp 267 3907 3919
intro 3920
dne 3921
mp 277 3901 3922
intro 3923
intro 3924
gen 3925
gen 3926
gen 3927
gen 3928
mp 285 3897 3929
intro 3930
imp 215 80
all 3932
= 211 3516
= 1328 1532
= 118 103
imp 3935 3936
= 1681 13
= 204 5
imp 3938 3939
all 3940
spec 46 103 873
spec 3941 17 3942
spec 3937 210 3943
+ 2589 118
= 3945 1
= 421 1
+ 2575 103
+ 2589 103
= 3948 3949
= 8 103
imp 3951 80
all 3952
imp 3953 80
imp 3954 1057
imp 112 3955
spec 193 5 873
spec 3956 1 3957
= 364 205
imp 3959 80
all 3960
imp 3961 80
= 203 422
imp 3963 80
all 3964
imp 3965 80
+ 466 103
= 3967 421
+ 2575 118
= 3969 421
imp 3970 178
imp 3968 3971
imp 3966 3972
= 1032 1067
imp 3974 80
all 3975
imp 3976 80
+ 803 118
= 3978 458
* 422 1
+ 3980 204
= 3981 458
imp 3982 178
imp 3979 3983
imp 3977 3984
all 3985
= 2309 2428
imp 3987 80
all 3988
imp 3989 80
+ 1068 204
= 3991 610
* 1067 1
+ 3993 17
= 3994 610
imp 3995 178
imp 3992 3996
imp 3990 3997
all 3998
all 3999
= 203 2505
imp 4001 80
all 4002
imp 4003 80
+ 2548 103
= 4005 698
* 2428 1
+ 4007 17
= 4008 698
imp 4009 178
imp 4006 4010
imp 4004 4011
all 4012
all 4013
all 4014
= 211 830
= 214 830
imp 4017 178
imp 4016 4018
imp 209 4019
all 4020
all 4021
all 4022
all 4023
spec 223 204 873
spec 4024 118 4025
spec 4015 17 4026
spec 4000 103 4027
spec 3986 1 4028
spec 3973 5 4029
mp 3962 4030 873
mp 215 4031 873
mp 212 4032 873
mp 99 3958 4033
= 1032 422
imp 4035 80
all 4036
imp 4037 80
= 3945 421
= 3948 421
imp 4040 3954
imp 4039 4041
imp 4038 4042
= 2309 1067
imp 4044 80
all 4045
imp 4046 80
+ 803 204
= 4048 458
+ 3980 118
= 4050 458
imp 4051 178
imp 4049 4052
imp 4047 4053
all 4054
= 2324 2428
imp 4056 80
all 4057
imp 4058 80
+ 1068 421
= 4060 610
imp 4061 3996
imp 4059 4062
all 4063
all 4064
spec 4015 103 4026
spec 4065 17 4066
spec 4055 5 4067
spec 4043 1 4068
mp 209 4069 873
mp 212 4070 873
mp 215 4071 873
mp 178 4034 4072
subst 1697 5 1 4073 1699
subst 1822 1 5 4074 1826
refl 3516
law 4076
subst 3950 5 1 4075 4077
= 1 3967
refl 214
law 4080
subst 4079 214 204 873 4081
subst 3947 214 3516 4078 4082
subst 3946 204 3516 4083 873
mp 3934 3944 4084
mp 2587 873 4085
intro 4086
gen 4087
mp 3933 873 4088
intro 4089
dne 4090
mp 37 873 4091
intro 4092
gen 4093
mp 234 873 4094
intro 4095
dne 4096
intro 4097
mp 247 873 873
intro 4099
intro 4100
mp 249 873 4101
intro 4102
dne 4103
mp 247 4098 4104
intro 4105
mp 249 873 3596
intro 4107
dne 4108
mp 242 4106 4109
intro 4110
mp 250 4111 873
intro 4112
mp 235 873 873
intro 4114
intro 4115
mp 237 873 4116
intro 4117
dne 4118
mp 235 4113 4119
intro 4120
mp 229 873 873
intro 4122
intro 4123
mp 237 873 4124
intro 4125
dne 4126
mp 229 4121 4127
intro 4128
mp 238 4129 873
intro 4130
intro 4131
gen 4132
gen 4133
gen 4134
gen 4135
mp 256 3931 4136
intro 4137
s 3945
+ 4139 1
= 4140 3945
imp 4141 80
all 4142
imp 4143 80
spec 163 211 873
+ 3967 1
= 4146 3945
imp 4147 80
all 4148
imp 4149 80
= 4140 3967
imp 4151 80
all 4152
imp 4153 80
+ 3150 204
s 4155
+ 4156 1
+ 2314 118
= 4157 4158
imp 4159 80
all 4160
imp 4161 80
+ 4158 1
= 4163 5
imp 4164 80
all 4165
imp 4166 80
= 4157 5
imp 4168 80
all 4169
imp 4170 80
imp 4167 4171
imp 4162 4172
* 1067 118
+ 4174 421
s 4175
+ 4176 1
= 4177 17
imp 4178 80
all 4179
imp 4180 80
= 4177 5
imp 4182 80
all 4183
imp 4184 80
imp 99 4185
imp 4181 4186
all 4187
s 211
spec 116 4189 873
spec 4188 214 4190
spec 4173 211 4191
+ 2589 205
+ 4193 1
= 4194 3967
imp 4195 80
all 4196
imp 4197 80
= 4140 4193
imp 4199 80
all 4200
imp 4201 80
+ 3150 422
= 4157 4203
imp 4204 80
all 4205
imp 4206 80
+ 4203 1
= 4208 5
imp 4209 80
all 4210
imp 4211 80
imp 4212 4171
imp 4207 4213
spec 4188 3552 4190
spec 4214 214 4215
+ 2589 202
+ 4217 1
= 4218 4193
imp 4219 80
all 4220
imp 4221 80
= 4140 4217
imp 4223 80
all 4224
imp 4225 80
+ 3150 205
= 4157 4227
imp 4228 80
all 4229
imp 4230 80
+ 4227 1
= 4232 5
imp 4233 80
all 4234
imp 4235 80
imp 4236 4171
imp 4231 4237
+ 210 225
spec 4188 4239 4190
spec 4238 3552 4240
= 4189 4239
= 4139 1
imp 4243 4171
spec 101 4189 873
spec 4244 4239 4245
= 1 4217
addS 210 103
law 4248
refl 4239
law 4250
subst 4247 4239 4189 4249 4251
mp 4242 4246 4252
mp 4226 4241 4253
+ 2589 1
= 4255 2589
imp 4256 80
all 4257
imp 4258 80
+ 3150 1
= 4260 3150
imp 4261 80
all 4262
imp 4263 80
= 1032 5
imp 4265 80
all 4266
imp 4267 80
+ 3150 5
= 4232 4269
imp 4270 80
all 4271
imp 4272 80
imp 4268 4273
imp 4264 4274
+ 4174 1
= 4276 4174
imp 4277 80
all 4278
imp 4279 80
+ 4174 17
+ 4281 1
+ 4174 5
= 4282 4283
imp 4284 80
all 4285
imp 4286 80
imp 99 4287
imp 4280 4288
all 4289
* 2428 204
+ 4291 1
= 4292 103
imp 4293 80
all 4294
imp 4295 80
+ 4291 17
+ 4297 1
= 4298 126
imp 4299 80
all 4300
imp 4301 80
imp 99 4302
imp 4296 4303
all 4304
all 4305
spec 135 210 873
spec 4306 210 4307
spec 4290 225 4308
spec 4275 202 4309
spec 83 210 873
mp 4259 4310 4311
mp 209 4312 873
mp 4222 4254 4313
mp 4202 4216 4314
+ 466 1
= 4316 3967
imp 4317 80
all 4318
imp 4319 80
= 4194 466
imp 4321 80
all 4322
imp 4323 80
= 4208 2314
imp 4325 80
all 4326
imp 4327 80
= 2315 5
imp 4329 80
all 4330
imp 4331 80
imp 4332 4212
imp 4328 4333
+ 4174 1067
+ 4335 1
= 4336 17
imp 4337 80
all 4338
imp 4339 80
= 4336 5
imp 4341 80
all 4342
imp 4343 80
imp 99 4344
imp 4340 4345
all 4346
spec 116 3552 873
spec 4347 213 4348
spec 4334 214 4349
* 205 150
+ 4351 1
= 4352 466
imp 4353 80
all 4354
imp 4355 80
= 4194 4351
imp 4357 80
all 4358
imp 4359 80
* 422 225
= 4208 4361
imp 4362 80
all 4363
imp 4364 80
+ 4361 1
= 4366 5
imp 4367 80
all 4368
imp 4369 80
imp 4370 4212
imp 4365 4371
spec 4347 3548 4348
spec 4372 213 4373
= 3552 3548
= 4193 1
imp 4376 4212
spec 101 3552 873
spec 4377 3548 4378
= 1 4351
mulS 202 5
law 4381
refl 3548
law 4383
subst 4380 3548 3552 4382 4384
mp 4375 4379 4385
mp 4360 4374 4386
= 4366 803
imp 4388 80
all 4389
imp 4390 80
imp 2978 4391
imp 3149 4392
= 2324 1067
imp 4394 80
all 4395
imp 4396 80
= 2330 1068
imp 4398 80
all 4399
imp 4400 80
imp 99 4401
imp 4397 4402
all 4403
+ 2428 1
= 4405 103
imp 4406 80
all 4407
imp 4408 80
* 2428 17
+ 4410 1
= 4411 139
imp 4412 80
all 4413
imp 4414 80
imp 99 4415
imp 4409 4416
all 4417
all 4418
spec 148 202 873
spec 4419 202 4420
spec 4404 6 4421
spec 4393 1 4422
mp 3145 4423 3184
mp 186 4424 873
mp 4356 4387 4425
mp 4324 4350 4426
= 214 214
spec 4318 17 873
mp 4428 4429 4081
intro 4430
mp 4320 4427 4431
mp 4198 4315 4432
mp 4154 4192 4433
= 214 211
= 3967 1
imp 4436 4167
spec 101 214 873
spec 4437 211 4438
= 1 3945
refl 211
law 4441
subst 4440 211 204 873 4442
subst 4436 204 211 4443 873
mp 4435 4439 4444
mp 4150 4434 4445
mp 4144 4145 4446
intro 4447
imp 178 80
spec 200 1 873
spec 199 5 4450
mp 4449 4451 873
mp 186 4448 4452
intro 4453
dne 4454
intro 4455
intro 4456
intro 4457
gen 4458
gen 4459
gen 4460
gen 4461
gen 4462
gen 4463
mp 224 4138 4464
intro 4465
imp 1822 80
spec 189 1 873
spec 188 5 4468
imp 112 80
imp 4470 3954
spec 180 5 873
spec 4471 1 4472
mp 174 4473 873
mp 178 4469 4474
imp 1057 112
spec 101 5 873
spec 4476 1 4477
subst 1822 1 5 873 1826
mp 95 4478 4479
mp 99 873 4480
intro 4481
mp 4467 4475 4482
intro 4483
gen 4484
gen 4485
mp 201 4466 4486
intro 4487
= 151 17
imp 4489 80
all 4490
imp 4491 80
spec 163 5 873
= 364 17
imp 4494 80
all 4495
imp 4496 80
imp 99 2978
imp 4497 4498
spec 2991 1 2992
spec 4499 5 4500
imp 1057 80
imp 4502 2978
imp 112 4503
spec 189 5 873
spec 4504 1 4505
mp 99 4506 873
mp 182 4507 873
mp 186 4501 4508
mp 178 4509 873
mp 4492 4493 4510
intro 4511
dne 4512
intro 4513
intro 4514
gen 4515
gen 4516
mp 194 4488 4517
intro 4518
spec 172 1 873
mp 166 4520 873
spec 534 1 873
+ 202 5
= 4523 1
= 1 124
refl 126
law 4526
subst 4525 126 17 873 4527
subst 2591 17 126 4528 2599
= 4523 119
subst 1697 5 167 873 1699
+ 51 1532
+ 103 167
+ 118 6
= 1 4534
= 4534 1
+ 118 1366
= 4537 1
+ 51 1495
= 4539 392
spec 1329 1 1330
refl 1477
law 4542
subst 4540 104 1532 4541 4543
+ 118 392
+ 51 119
= 4545 4546
+ 204 8
+ 5 1652
= 4548 4549
all 4550
spec 34 103 873
spec 4551 51 4552
spec 4547 1 4553
subst 4538 1477 4532 4544 4554
= 4534 119
= 6 1
spec 15 1 873
spec 14 51 4558
= 1 1380
= 1380 1
+ 1 0
s 4562
= 1388 167
add0 1
law 4565
refl 4563
law 4567
subst 4564 4562 1 4566 4568
addS 1 0
law 4570
subst 4561 4563 167 4569 4571
refl 2088
law 4573
subst 4560 2088 167 4572 4574
subst 4557 2088 392 4559 4575
refl 4533
law 4577
subst 4556 167 392 4576 4578
subst 4536 1476 4532 4555 4579
subst 4535 4533 4532 4580 4578
+ 2232 5
= 4582 1
+ 2232 1
= 4584 4546
spec 1374 103 1375
spec 4585 1 4586
subst 4583 1477 4532 4544 4587
= 4523 13
refl 364
law 4590
subst 4589 225 1311 2281 4591
subst 4524 1526 4532 4588 4592
subst 4524 4532 4533 4581 4593
subst 4530 167 5 4531 4594
subst 4524 126 17 4529 4595
mp 4494 4522 4596
intro 4597
mp 536 873 4598
intro 4599
gen 4600
mp 170 4521 4601
intro 4602
dne 4603
mp 4497 873 4604
intro 4605
= 103 104
subst 1822 1 0 873 1826
= 1 1538
refl 1389
law 4610
subst 4609 1389 17 1542 4611
subst 4607 0 1 4608 4612
subst 3647 25 5 873 4613
mp 37 873 4614
intro 4615
dne 4616
mp 4497 873 4617
intro 4618
mp 166 4606 4619
intro 4620
dne 4621
mp 4497 873 4622
intro 4623
gen 4624
mp 98 873 4625
intro 4626
dne 4627
intro 4628
intro 4629
gen 4630
gen 4631
mp 190 4519 4632
intro 4633
imp 186 80
= 8 150
imp 4636 80
all 4637
imp 4638 80
imp 4635 4639
all 4640
imp 180 4641
all 4642
imp 88 80
= 8 0
imp 4645 80
all 4646
imp 4647 80
imp 4644 4648
all 4649
ind 180
mp 88 873 3616
intro 4652
dne 4653
intro 4654
gen 4655
mp 4650 4651 4656
= 25 225
imp 4658 80
all 4659
imp 4660 80
= 8 202
imp 4662 80
all 4663
imp 4664 80
spec 157 1 873
spec 156 17 4666
= 119 5
imp 4668 80
all 4669
imp 4670 80
imp 4671 80
= 8 118
imp 4673 80
all 4674
imp 4675 80
imp 4672 4676
spec 4677 1 873
= 203 6
imp 4679 80
all 4680
imp 4681 80
imp 4671 4682
spec 157 17 873
spec 4683 1 4684
mp 112 4685 873
subst 2988 167 5 4531 4686
mp 4497 873 4687
intro 4688
mp 4470 4678 4689
mp 3954 4667 4690
subst 4665 167 5 4531 4691
mp 4661 873 4692
intro 4693
gen 4694
mp 170 4521 4695
intro 4696
dne 4697
mp 4639 873 4698
intro 4699
= 8 225
imp 4701 80
all 4702
imp 4703 80
spec 88 6 873
subst 4704 0 1 4608 4705
mp 4639 873 4706
intro 4707
mp 166 4700 4708
intro 4709
dne 4710
intro 4711
gen 4712
intro 4713
gen 4714
mp 4643 4657 4715
mp 181 4634 4716
intro 4717
= 167 0
imp 4719 80
= 6 167
imp 4721 80
all 4722
imp 4723 80
imp 4720 4724
imp 172 4725
all 4726
= 0 0
imp 4728 80
= 0 167
imp 4730 80
all 4731
imp 4732 80
imp 4729 4733
ind 172
refl 0
law 4736
mp 4728 873 4737
intro 4738
dne 4739
intro 4740
mp 4734 4735 4741
= 167 167
spec 4722 1 873
refl 167
law 4745
mp 4743 4744 4746
intro 4747
intro 4748
intro 4749
gen 4750
mp 4727 4742 4751
mp 173 4718 4752
intro 4753
nz 1
law 4755
+ 5 167
= 4757 1387
+ 1 6
= 4759 4562
= 6 0
imp 4760 4761
+ 1 150
= 4763 13
= 150 5
imp 4764 4765
all 4766
spec 46 167 873
spec 4767 0 4768
spec 4762 5 4769
+ 17 6
= 4771 1
+ 150 5
= 4773 1
= 1 1389
refl 1387
law 4776
subst 4775 1387 5 1393 4777
subst 4774 5 1387 4778 873
+ 51 13
= 1 4773
+ 1368 5
= 4782 1
+ 51 18
= 4784 392
spec 1381 1 1382
refl 1372
law 4787
subst 4785 8 13 4786 4788
spec 1370 1 1376
subst 4783 1372 4780 4789 4790
= 4773 13
refl 7
law 4793
subst 4792 6 1366 1403 4794
subst 4774 1371 4780 4791 4795
subst 4781 7 4780 4796 4794
+ 5 392
+ 17 1366
= 4799 1
spec 1315 1 1321
subst 4800 1372 4780 4789 4801
= 4771 25
refl 4757
law 4804
subst 4803 167 392 4576 4805
subst 4772 4798 4780 4802 4806
subst 4772 4780 7 4797 4807
subst 4772 7 1387 4779 4808
mp 4758 4770 4809
mp 4719 4756 4810
mp 80 873 4811
intro 4812
gen 4813
mp 161 873 4814
intro 4815
dne 4816
intro 4817
gen 4818
mp 164 4754 4819
intro 4820
= 364 150
imp 4822 80
all 4823
imp 4824 80
spec 4823 1 873
+ 225 5
= 4827 167
= 1 126
refl 25
law 4830
subst 4829 25 5 873 4831
subst 1697 5 25 4832 1699
= 4827 1
+ 51 42
s 25
s 126
= 1 4837
= 4837 1
+ 42 51
= 1308 1
+ 1 1368
= 4798 1372
spec 34 1 873
spec 33 51 4844
spec 4843 17 4845
+ 1 1384
= 1324 8
refl 4847
law 4849
subst 4848 1384 1368 1535 4850
+ 1298 1
= 4852 1317
spec 23 1 873
spec 22 17 4854
spec 4853 51 4855
subst 4841 4847 4842 4851 4856
subst 4841 4842 4835 4846 4857
s 42
= 1 1308
+ 42 0
s 4861
= 1347 167
add0 42
law 4864
refl 4862
law 4866
subst 4863 4861 42 4865 4867
addS 42 0
law 4869
subst 4841 4862 4859 4868 4870
refl 4840
law 4872
subst 4860 4840 4859 4871 4873
= 4837 167
spec 1533 1 1534
refl 4836
law 4877
subst 4875 25 42 4876 4878
subst 4839 4859 4840 4874 4879
subst 4839 4840 4835 4858 4880
subst 4838 4836 4835 4881 4878
+ 1311 5
= 4883 1
+ 51 126
= 4885 392
refl 1314
law 4887
subst 4886 25 42 4876 4888
spec 1527 1 1528
subst 4884 1314 4835 4889 4890
= 4827 13
refl 151
law 4893
subst 4892 150 1368 1552 4894
subst 4834 1369 4835 4891 4895
subst 4834 4835 4836 4882 4896
subst 4828 25 5 4833 4897
mp 152 4826 4898
intro 4899
mp 4825 873 4900
intro 4901
gen 4902
mp 98 873 4903
intro 4904
dne 4905
intro 4906
gen 4907
gen 4908
mp 158 4821 4909
intro 4910
= 2172 137
imp 4912 80
all 4913
imp 4914 80
= 2184 2010
imp 4916 80
all 4917
imp 4918 80
+ 2077 2090
+ 2010 4920
= 4921 137
spec 4917 4920 873
+ 2082 61
+ 2029 4924
* 1 103
= 4925 4926
+ 204 5
+ 421 17
= 1 4929
refl 4928
law 4931
subst 4930 4928 118 873 4932
subst 3910 118 4928 4933 3912
* 4929 5
+ 2082 4935
+ 2029 4936
* 4929 1
= 4937 4938
= 1 1495
refl 104
law 4941
subst 4940 104 17 873 4942
subst 2591 17 104 4943 2599
= 4937 1
* 1 204
* 103 204
+ 2077 4947
+ 4946 4948
+ 61 4949
* 4928 104
* 4929 1495
= 1 4952
= 4952 1
+ 5 204
* 4955 1532
+ 17 421
+ 5 118
* 4957 4958
= 4959 1
+ 61 2077
+ 4946 4947
+ 4961 4962
* 5 17
+ 4964 2082
* 5 421
* 118 421
+ 4966 4967
+ 4965 4968
= 4969 1
+ 2077 4962
+ 61 4971
+ 2082 4968
+ 4964 4973
+ 4964 1
= 4974 4975
+ 4966 1
+ 2082 4977
+ 4966 2083
= 4978 4979
+ 4947 8
+ 4947 1
+ 5 4982
= 4981 4983
all 4984
spec 34 2077 873
spec 4985 4946 4986
spec 4980 4947 4987
refl 4972
law 4989
subst 4976 4971 4949 4988 4990
+ 4965 1
+ 4964 2083
= 4992 4993
* 17 103
+ 4995 5
+ 4996 1
+ 4995 8
= 4997 4998
all 4999
spec 23 61 873
spec 5000 2077 5001
spec 4994 4962 5002
subst 4970 4972 4950 4991 5003
* 5 1532
* 204 1532
+ 5005 5006
* 17 4958
* 421 4958
+ 5008 5009
= 5010 1
+ 4961 5006
+ 4965 5009
= 5013 4992
= 5009 1
* 204 1
+ 5016 2010
* 421 5
+ 5018 2029
= 5019 1
+ 4946 2010
+ 4966 2029
= 5022 4977
* 421 1
* 1 421
= 5024 5025
spec 63 204 873
spec 5026 103 5027
refl 5021
law 5029
subst 5023 2010 4947 5028 5030
+ 1 2029
= 5019 5032
spec 5026 1 5027
refl 5017
law 5035
subst 5033 5016 4946 5034 5036
subst 5020 5021 4962 5031 5037
* 421 8
+ 5018 5024
= 5039 5040
* 458 8
* 458 5
* 458 1
+ 5043 5044
= 5042 5045
all 5046
spec 71 204 873
spec 5047 1 5048
spec 5041 103 5049
subst 5015 5017 4962 5038 5050
refl 5012
law 5052
subst 5014 5006 4962 5051 5053
+ 1 5009
= 5010 5055
= 5008 1
+ 56 2077
+ 66 2082
= 5059 2084
= 67 2262
spec 63 5 873
spec 5061 1 5062
refl 5058
law 5064
subst 5060 56 61 5063 5065
* 103 8
* 103 1
+ 139 5068
= 5067 5069
all 5070
spec 71 5 873
spec 5071 1 5072
spec 69 103 5073
subst 5057 5058 4961 5066 5074
refl 5007
law 5076
subst 5056 5005 4961 5075 5077
subst 5011 5012 4963 5054 5078
* 4957 1
+ 67 5024
= 5080 5081
* 126 1
+ 5068 56
= 5083 5084
all 5085
spec 77 5 873
spec 5086 204 5087
spec 5082 1532 5088
subst 4960 5007 4963 5079 5089
subst 4960 4963 4950 5004 5090
* 4955 104
* 4957 1495
= 5093 5080
refl 5092
law 5095
subst 5094 104 1532 4541 5096
* 1 1495
= 4952 5098
+ 1 421
= 1665 5100
spec 15 204 873
spec 5101 5 5102
refl 4951
law 5104
subst 5099 4928 4955 5103 5105
subst 4954 5092 4956 5097 5106
subst 4954 4956 4950 5091 5107
subst 4953 4951 4950 5108 5105
+ 4946 2077
+ 61 5110
+ 4947 5111
+ 4966 2082
+ 4964 5113
+ 4967 5114
= 5115 1
+ 4947 5110
+ 61 5117
+ 4967 5113
+ 4964 5119
= 5120 4975
= 5119 1
+ 4947 2077
+ 4946 5123
+ 4967 2082
+ 4966 5125
= 5126 4977
+ 4967 1
+ 1 4967
= 5128 5129
spec 15 4947 873
spec 5130 2077 5131
refl 5124
law 5133
subst 5127 5123 4948 5132 5134
+ 4967 4977
+ 4966 5128
= 5136 5137
* 204 458
+ 5139 8
+ 5139 1
+ 5 5141
= 5140 5142
all 5143
spec 34 4947 873
spec 5144 4946 5145
spec 5138 2077 5146
subst 5122 5124 4949 5135 5147
refl 5118
law 5149
subst 5121 5117 4949 5148 5150
+ 4967 4975
+ 4964 5128
= 5152 5153
spec 5144 61 5145
spec 5154 5110 5155
subst 5116 5118 4950 5151 5156
* 4928 1
+ 2077 5158
+ 4947 5159
+ 4967 4936
= 5161 5128
= 4936 1
+ 61 4946
+ 2077 5164
+ 4964 4966
+ 2082 5166
= 5167 1
+ 2077 4946
+ 61 5169
+ 2082 4966
+ 4964 5171
= 5172 4975
spec 2085 4946 2086
refl 5170
law 5175
subst 5173 5169 5110 5174 5176
+ 2082 4975
= 5178 4993
spec 4985 61 4986
spec 5179 4946 5180
subst 5168 5170 5111 5177 5181
= 4936 2083
= 4935 1
* 4955 1
* 4957 5
= 5186 1
+ 56 5016
+ 66 5018
= 5189 1
+ 61 5016
+ 4964 5018
= 5192 4975
refl 5191
law 5194
subst 5193 5016 4946 5034 5195
+ 1 5018
= 5189 5197
refl 5188
law 5199
subst 5198 56 61 5063 5200
subst 5190 5191 5164 5196 5201
spec 5082 1 5088
subst 5187 5188 5164 5202 5203
= 4935 61
refl 5158
law 5206
subst 5205 4928 4955 5103 5207
subst 5184 5185 5164 5204 5208
refl 5159
law 5210
subst 5183 5158 5164 5209 5211
subst 5163 5165 5111 5182 5212
refl 5160
law 5214
subst 5162 5159 5111 5213 5215
+ 1 4936
= 4937 5217
+ 2010 5159
refl 5219
law 5220
subst 5218 2010 4947 5028 5221
subst 4945 5160 5112 5216 5222
subst 4945 5112 4950 5157 5223
subst 4945 4950 4951 5109 5224
subst 4939 104 17 4944 5225
subst 4927 4928 118 4934 5226
mp 4922 4923 5227
intro 5228
mp 4919 873 5229
intro 5230
gen 5231
mp 107 873 5232
intro 5233
dne 5234
mp 4915 873 5235
intro 5236
gen 5237
mp 122 873 5238
intro 5239
dne 5240
intro 5241
intro 5242
gen 5243
gen 5244
gen 5245
gen 5246
mp 149 4911 5247
intro 5248
= 737 124
imp 5250 80
all 5251
imp 5252 80
+ 421 118
+ 5254 1
= 5255 736
imp 5256 80
all 5257
imp 5258 80
+ 736 8
= 5260 124
spec 5257 8 873
+ 5254 18
= 5263 1532
+ 4929 1
= 5263 5265
= 5263 1
+ 5 1287
+ 1 5268
+ 4928 104
+ 4929 1495
= 1 5271
= 5271 1
+ 4955 1532
+ 4957 4958
= 5275 1
+ 1 1287
+ 5 5277
spec 1319 1 1320
spec 32 1287 5279
+ 204 1532
+ 5 5281
+ 421 4958
+ 17 5283
= 5284 25
= 5283 1
+ 1 736
+ 5 5254
= 5288 8
spec 5101 103 5102
refl 5287
law 5291
subst 5289 736 1287 5290 5292
+ 421 8
+ 5 1665
= 5294 5295
+ 458 8
+ 5 2961
= 5297 5298
all 5299
spec 34 204 873
spec 5300 1 5301
spec 5296 103 5302
subst 5286 5287 5277 5293 5303
refl 5282
law 5305
subst 5285 5281 5277 5304 5306
+ 4957 1
+ 17 1665
= 5308 5309
spec 1339 204 1340
spec 5310 1532 5311
subst 5276 5282 5278 5307 5312
subst 5276 5278 5269 5280 5313
+ 4955 104
+ 4957 1495
= 5316 5308
refl 5315
law 5318
subst 5317 104 1532 4541 5319
+ 1 1495
= 5271 5321
refl 5270
law 5323
subst 5322 4928 4955 5103 5324
subst 5273 5315 5274 5320 5325
subst 5273 5274 5269 5314 5326
subst 5272 5270 5269 5327 5324
+ 1287 13
+ 5 17
+ 619 5330
= 5331 1
+ 1 4955
+ 103 5333
+ 5 4957
+ 118 5335
= 5336 1
+ 103 4955
+ 1 5338
+ 118 4957
+ 5 5340
= 5341 8
+ 118 25
= 5343 1335
spec 4551 5 4552
spec 5344 204 5345
refl 5339
law 5347
subst 5342 5338 5268 5346 5348
spec 4551 1 4552
spec 1481 4955 5350
subst 5337 5339 5269 5349 5351
+ 204 13
+ 103 5353
+ 421 5330
+ 118 5355
= 5356 119
= 5355 1
+ 1 4928
+ 5 4929
= 5360 8
refl 5359
law 5362
subst 5361 4928 4955 5103 5363
spec 5296 5 5302
subst 5358 5359 5333 5364 5365
refl 5354
law 5367
subst 5357 5353 5333 5366 5368
+ 619 1
+ 118 1665
= 5370 5371
+ 4928 1
= 5373 4548
all 5374
spec 23 103 873
spec 5375 204 5376
spec 5372 13 5377
subst 5332 5354 5334 5369 5378
subst 5332 5334 5269 5352 5379
+ 1287 8
+ 619 18
= 5382 5370
refl 5381
law 5384
subst 5383 8 13 4786 5385
+ 1 18
= 5263 5387
refl 5260
law 5389
subst 5388 736 1287 5290 5390
subst 5267 5381 5329 5386 5391
subst 5267 5329 5269 5380 5392
subst 5267 5269 5270 5328 5393
subst 5266 104 17 4944 5394
subst 5264 4928 118 4934 5395
mp 5261 5262 5396
intro 5397
mp 5259 873 5398
intro 5399
gen 5400
mp 107 873 5401
intro 5402
dne 5403
mp 5253 873 5404
intro 5405
gen 5406
mp 122 873 5407
intro 5408
dne 5409
intro 5410
intro 5411
gen 5412
gen 5413
gen 5414
gen 5415
mp 136 5249 5416
intro 5417
= 119 17
imp 5419 80
all 5420
imp 5421 80
= 1652 103
imp 5423 80
all 5424
imp 5425 80
= 1479 17
spec 5424 8 873
+ 204 18
= 5429 1
= 5429 13
= 1 118
+ 204 17
= 1 5433
refl 1495
law 5435
subst 5434 1495 103 873 5436
refl 103
law 5438
subst 5432 103 1495 5437 5439
+ 1 4958
+ 5433 5
= 1 5442
= 5442 1
+ 4958 1
+ 17 204
+ 5446 5
= 5447 1
+ 5 1328
spec 32 118 5279
+ 17 4928
= 5451 25
spec 1682 1 1683
refl 1480
law 5454
subst 5452 119 1328 5453 5455
+ 5446 1
+ 17 1652
= 5457 5458
spec 1339 118 1340
spec 5459 1 5460
subst 5448 1480 5449 5456 5461
subst 5448 5449 5441 5450 5462
= 5442 13
spec 1682 5 1683
refl 1496
law 5466
subst 5464 1495 4958 5465 5467
subst 5444 5445 5441 5463 5468
subst 5443 1496 5441 5469 5467
+ 118 13
+ 204 5330
= 5472 1
+ 5 5433
= 5474 8
refl 5321
law 5476
subst 5475 1495 4958 5465 5477
all 5296
spec 34 118 873
spec 5479 1 5480
spec 4550 5 5481
subst 5473 5321 5441 5478 5482
= 5429 1652
refl 1479
law 5485
subst 5484 8 13 4786 5486
subst 5430 5471 5441 5483 5487
subst 5430 5441 1496 5470 5488
subst 5431 1495 103 5440 5489
subst 5430 104 17 4944 5490
mp 5427 5428 5491
intro 5492
mp 5426 873 5493
intro 5494
gen 5495
mp 107 873 5496
intro 5497
dne 5498
mp 5422 873 5499
intro 5500
gen 5501
mp 107 873 5502
intro 5503
dne 5504
intro 5505
intro 5506
gen 5507
gen 5508
gen 5509
mp 117 5418 5510
intro 5511
= 1387 1
spec 97 0 873
= 1389 1
subst 5515 5 1 873 1393
mp 5513 5514 5516
intro 5517
intro 5518
gen 5519
gen 5520
mp 102 5512 5521
intro 5522
= 2088 167
spec 91 51 873
= 1 6
subst 5526 167 392 4576 4746
subst 4561 392 167 5527 4559
mp 5524 5525 5528
intro 5529
gen 5530
mp 94 5523 5531
intro 5532
spec 86 1 873
spec 3 1 873
mp 3 5534 5535
intro 5536
gen 5537
mp 89 5533 5538
intro 5539
= 4562 1
spec 81 0 873
mp 5541 5542 4566
intro 5543
gen 5544
mp 84 5540 5545
intro 5546
* 914 5
= 5548 1
* 1 18
* 5 914
= 5551 1
+ 2262 61
+ 2077 4964
= 5554 1
+ 67 61
+ 139 4964
+ 139 1
= 5557 5558
spec 63 1 873
spec 62 5 5560
refl 5556
law 5562
subst 5559 61 56 5561 5563
+ 1 4964
= 5554 5565
spec 62 17 5560
refl 5553
law 5568
subst 5566 2262 67 5567 5569
subst 5555 5556 74 5564 5570
* 5 104
+ 2077 56
= 5572 5573
spec 71 1 873
spec 70 17 5575
spec 5574 5 5576
subst 5552 5553 74 5571 5577
* 914 1
* 1 914
= 5579 5580
spec 63 18 873
spec 5581 1 5582
subst 5549 5550 74 5578 5583
gen 5584
gen 5585
gen 5586
mp 78 5547 5587
intro 5588
* 17 4757
* 17 167
+ 66 5591
= 5590 5592
imp 69 5593
all 5594
* 5 4562
* 5 0
+ 56 5597
= 5596 5598
ind 69
* 17 1387
= 5601 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 5605 5606
* 17 0
= 1 5608
mul0 5
law 5610
refl 5597
law 5612
subst 5609 5597 0 5611 5613
refl 5604
law 5615
subst 5607 0 5597 5614 5616
= 1 5605
add0 56
law 5619
subst 5618 5604 56 5620 5616
subst 5603 5604 5598 5617 5621
= 5601 67
refl 5596
law 5624
subst 5623 4562 1 4566 5625
subst 5602 56 5598 5622 5626
mp 5599 5600 5627
* 103 4771
= 5629 1
* 17 9
s 18
* 103 5632
= 5633 1
+ 65 17
* 103 18
+ 5636 103
= 5637 1
+ 68 17
* 103 17
+ 5640 139
+ 5641 103
= 5642 1
+ 67 17
+ 66 5644
+ 139 103
+ 5640 5646
+ 5640 1
= 5647 5648
* 103 6
= 1 5650
mulS 17 1
law 5652
refl 5591
law 5654
subst 5651 5591 5644 5653 5655
refl 5645
law 5657
subst 5649 5644 5591 5656 5658
+ 5641 1
+ 5640 5558
= 5660 5661
* 118 103
+ 5663 5
+ 5664 1
+ 5663 8
= 5665 5666
all 5667
spec 23 66 873
spec 5668 67 5669
spec 5662 17 5670
subst 5643 5645 5592 5659 5671
= 5637 1532
refl 5635
law 5674
subst 5673 65 68 873 5675
subst 5638 5639 5592 5672 5676
mulS 17 8
law 5678
subst 5634 5635 5592 5677 5679
= 5629 5068
addS 5 1
law 5682
refl 5590
law 5684
subst 5681 4757 9 5683 5685
subst 5630 5631 5592 5680 5686
intro 5687
gen 5688
mp 5595 5628 5689
gen 5690
gen 5691
mp 72 5589 5692
intro 5693
* 5 167
= 5695 3263
imp 62 5696
all 5697
* 1 0
= 5699 48
ind 62
= 5597 1
* 0 5
= 1 5703
spec 49 1 873
refl 48
law 5706
subst 5704 48 0 5705 5707
mul0 1
law 5709
subst 5702 0 48 5708 5710
mp 5700 5701 5711
* 17 6
= 5713 1
+ 56 5
+ 66 17
= 5716 1
+ 61 5
* 6 17
= 1 5719
spec 59 1 873
spec 58 5 5721
refl 3263
law 5723
subst 5720 3263 5718 5722 5724
= 5716 42
refl 5715
law 5727
subst 5726 56 61 873 5728
subst 5717 5718 3263 5725 5729
mulS 5 1
law 5731
subst 5714 5715 3263 5730 5732
intro 5733
gen 5734
mp 5698 5712 5735
gen 5736
mp 64 5694 5737
intro 5738
* 6 167
+ 5695 167
= 5740 5741
imp 58 5742
all 5743
+ 5699 0
= 3422 5745
ind 58
= 3426 1
= 0 1
+ 5597 0
= 1 5750
add0 5699
law 5752
refl 5745
law 5754
subst 5751 5745 5699 5753 5755
= 1 5597
refl 5699
law 5758
subst 5757 5699 0 5710 5759
subst 5749 5699 5745 5756 5760
subst 5748 0 5745 5761 3430
mp 5746 5747 5762
* 150 6
= 5764 1
+ 341 150
= 5766 1
+ 57 6
+ 66 5
+ 5769 150
= 5770 1
+ 57 5
s 5772
+ 5769 17
s 5774
= 5775 1
+ 5715 1
s 5777
+ 5716 5
s 5779
= 5780 1
+ 5715 167
+ 5716 6
= 5783 4759
= 1 5713
refl 5695
law 5786
subst 5785 5695 5715 5732 5787
refl 5782
law 5789
subst 5784 5715 5695 5788 5790
= 1 5783
addS 5715 1
law 5793
subst 5792 5782 5778 5794 5790
subst 5781 5782 5741 5791 5795
= 5775 167
+ 5769 1
+ 5606 5
= 5798 5799
+ 5640 5
+ 5801 1
+ 5648 5
= 5802 5803
all 5804
spec 29 56 873
spec 5805 1 5806
spec 5800 5 5807
refl 5773
law 5809
subst 5797 5772 5777 5808 5810
subst 5776 5778 5741 5796 5811
addS 57 5
law 5813
subst 5771 5773 5741 5812 5814
= 5766 4763
subst 5816 55 57 873 3567
subst 5767 5768 5741 5815 5817
mulS 6 1
law 5819
subst 5765 3565 5741 5818 5820
intro 5821
gen 5822
mp 5744 5763 5823
gen 5824
mp 60 5739 5825
intro 5826
* 51 167
= 5828 167
imp 53 5829
all 5830
* 51 0
= 5832 0
ind 53
mul0 51
law 5835
mp 5833 5834 5836
* 51 6
= 5838 1
+ 52 51
+ 322 51
= 5841 1
+ 52 0
s 5843
+ 322 0
s 5845
= 5846 1
s 52
= 323 167
refl 5848
law 5850
subst 5849 52 1 873 5851
= 5846 167
add0 52
law 5854
refl 5844
law 5856
subst 5853 5843 52 5855 5857
subst 5847 5848 167 5852 5858
addS 52 0
law 5860
subst 5842 5844 167 5859 5861
mulS 51 1
law 5863
subst 5839 5840 167 5862 5864
intro 5865
gen 5866
mp 5831 5837 5867
mp 54 5827 5868
intro 5869
* 0 167
= 5871 0
imp 49 5872
all 5873
* 0 0
= 5875 0
ind 49
mul0 0
law 5878
mp 5876 5877 5879
* 0 6
= 5881 1
+ 48 0
+ 5703 0
= 5884 1
add0 48
law 5886
subst 5885 48 0 873 5887
mulS 0 1
law 5889
subst 5882 5883 0 5888 5890
intro 5891
gen 5892
mp 5874 5880 5893
mp 50 5870 5894
intro 5895
= 104 25
imp 5897 2587
= 119 8
= 118 5
imp 5899 5900
all 5901
spec 40 17 873
spec 5902 5 5903
spec 5898 1 5904
= 126 1
= 1298 1
spec 14 5 4558
subst 5907 13 8 5908 873
subst 5906 42 8 5909 4876
mp 36 5905 5910
intro 5911
gen 5912
gen 5913
gen 5914
mp 47 5896 5915
intro 5916
+ 17 167
= 5918 4757
imp 5919 37
imp 38 5920
all 5921
= 1387 4562
imp 5923 95
ind 38
subst 5515 4562 1 4566 873
subst 1057 1387 1 5926 4778
intro 5927
mp 5924 5925 5928
= 4836 9
inj 25 8
law 5931
+ 103 6
= 5933 1
subst 5934 4757 9 5683 873
= 1 5933
addS 17 1
law 5937
refl 5918
law 5939
subst 5936 5918 4836 5938 5940
subst 4839 5918 9 5935 5941
mp 5930 5932 5942
mp 36 873 5943
intro 5944
intro 5945
gen 5946
mp 5922 5929 5947
gen 5948
gen 5949
mp 41 5917 5950
intro 5951
+ 103 18
= 5953 1
+ 914 5
= 5955 1
+ 5330 1
+ 17 104
= 649 5958
spec 1339 17 1340
spec 5959 1 5960
= 5955 13
spec 1533 5 1534
refl 19
law 5964
subst 5962 18 5330 5963 5965
subst 5956 5957 31 5961 5966
= 1 5955
+ 914 1
+ 103 25
= 5969 5970
spec 1498 5 1499
spec 5971 1 5972
subst 5968 19 20 5973 5965
subst 5954 19 31 5967 5974
gen 5975
gen 5976
gen 5977
mp 35 5952 5978
intro 5979
+ 17 13
+ 126 17
= 1 5982
spec 1498 1 1499
spec 1338 5 5984
refl 26
law 5986
subst 5983 26 5981 5985 5987
= 5953 104
refl 20
law 5990
subst 5989 8 13 4786 5991
subst 5954 5981 26 5988 5992
subst 5956 20 26 5993 5973
gen 5994
gen 5995
gen 5996
mp 30 5980 5997
intro 5998
+ 18 167
+ 17 4757
= 6000 6001
imp 21 6002
all 6003
+ 8 0
+ 5 4562
= 6005 6006
ind 21
+ 18 0
= 6009 1
= 18 25
= 1 1387
refl 4562
law 6013
subst 6012 4562 1 4566 6014
refl 8
law 6016
subst 6011 1 4562 6015 6017
add0 8
law 6019
subst 6010 8 6006 6018 6020
mp 6007 6008 6021
+ 914 6
= 6023 1
s 19
s 5955
= 6026 1
s 20
s 5953
= 6029 1
+ 17 9
+ 103 5632
= 6032 104
= 1 4771
subst 6034 4757 9 5683 4805
refl 6031
law 6036
subst 6033 9 4757 6035 6037
= 1 6032
addS 17 8
law 6040
subst 6039 6031 6028 6041 6037
subst 6030 6031 6001 6038 6042
= 6026 167
refl 6025
law 6045
subst 6044 19 20 873 6046
subst 6027 6028 6001 6043 6047
addS 18 1
law 6049
subst 6024 6025 6001 6048 6050
intro 6051
gen 6052
mp 6004 6022 6053
gen 6054
gen 6055
mp 24 5999 6056
intro 6057
+ 167 5
= 4757 6059
imp 14 6060
all 6061
= 4562 2
ind 14
= 1 1020
refl 2
law 6066
subst 6065 2 1 5535 6067
subst 5513 1 2 6068 4566
mp 6063 6064 6069
= 5632 1
s 13
+ 6 17
= 1 6073
spec 11 1 873
spec 10 5 6075
refl 6059
law 6077
subst 6074 6059 6072 6076 6078
= 5632 167
refl 9
law 6081
subst 6080 8 13 873 6082
subst 6071 6072 6059 6079 6083
subst 4772 9 6059 6084 5683
intro 6085
gen 6086
mp 6062 6070 6087
gen 6088
mp 16 6058 6089
intro 6090
+ 6 167
s 4757
= 6092 6093
imp 10 6094
all 6095
+ 167 0
= 6097 4563
ind 10
+ 6 0
= 6100 1
subst 4721 1 4562 6015 4746
add0 167
law 6103
subst 6101 167 4563 6102 6104
mp 6098 6099 6105
+ 150 6
= 6107 1
s 7
s 4773
= 6110 1
s 9
s 5632
= 6113 167
refl 6112
law 6115
subst 6114 9 4757 6035 6116
= 6110 167
refl 6109
law 6119
subst 6118 7 9 873 6120
subst 6111 6112 6093 6117 6121
addS 6 1
law 6123
subst 6108 6109 6093 6122 6124
intro 6125
gen 6126
mp 6096 6106 6127
gen 6128
mp 12 6091 6129
intro 6130
+ 0 167
= 6132 167
imp 3 6133
all 6134
+ 0 0
= 6136 0
ind 3
add0 0
law 6139
mp 6137 6138 6140
+ 0 6
= 6142 1
s 2
s 1020
= 6145 167
refl 6144
law 6147
subst 6146 2 1 873 6148
addS 0 1
law 6150
subst 6143 6144 167 6149 6151
intro 6152
gen 6153
mp 6135 6141 6154
mp 4 6131 6155"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 1
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 1 result3 bodyOk))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (n0 + n1)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (n0 + n1)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (n0 + n1)) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((n0 + n2) + n4) = n3) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) → (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (n0 + n1))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (n0 + n1)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (n0 + n1)) * n5))) + n3)))))))) → (∃ n4 : Nat, (((n0 + n2) + n4) = n3))))))))) :=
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
