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
v n2
= 4 5
bot
imp 6 7
all 8
imp 9 7
+ 1 3
v n1
= 11 12
imp 13 7
all 14
imp 15 7
* 1 12
s 17
= 4 18
imp 19 7
all 20
imp 21 7
* 3 18
+ 23 1
= 5 24
imp 25 7
all 26
imp 27 7
imp 28 7
imp 22 29
imp 30 7
s 5
+ 32 3
v n7
= 33 34
imp 35 7
all 36
imp 37 7
s 12
+ 39 3
v n3
* 32 41
s 42
= 40 43
imp 44 7
all 45
imp 46 7
v n4
* 3 43
+ 49 12
= 48 50
imp 51 7
all 52
imp 53 7
imp 54 7
imp 47 55
imp 56 7
* 32 12
s 58
+ 59 3
s 32
* 61 41
s 62
= 60 63
imp 64 7
all 65
imp 66 7
* 3 63
+ 68 58
= 48 69
imp 70 7
all 71
imp 72 7
imp 73 7
imp 67 74
imp 75 7
imp 57 76
imp 38 77
all 78
all 79
s 48
+ 81 3
v n5
s 83
* 84 12
s 85
= 82 86
imp 87 7
all 88
imp 89 7
* 3 86
+ 91 48
= 5 92
imp 93 7
all 94
imp 95 7
imp 96 7
imp 90 97
imp 98 7
imp 99 7
imp 80 100
imp 101 7
imp 102 7
imp 31 103
imp 104 7
imp 105 7
all 106
imp 107 7
imp 108 7
all 109
imp 110 7
v n8
+ 112 34
= 33 113
imp 114 7
all 115
imp 116 7
imp 117 77
all 118
all 119
s 41
+ 121 3
v n6
+ 123 83
s 124
* 125 12
s 126
= 122 127
imp 128 7
all 129
imp 130 7
* 3 127
+ 132 41
= 5 133
imp 134 7
all 135
imp 136 7
imp 137 7
imp 131 138
imp 139 7
imp 140 7
imp 120 141
imp 142 7
imp 143 7
imp 31 144
imp 145 7
imp 146 7
all 147
imp 148 7
imp 149 7
all 150
imp 151 7
+ 48 5
s 153
+ 154 3
= 155 12
imp 156 7
all 157
imp 158 7
imp 152 159
imp 111 160
all 161
all 162
imp 16 163
imp 10 164
all 165
all 166"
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
= 8 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 2 5
imp 88 83
all 89
imp 90 83
all 91
= 8 6
imp 93 83
all 94
imp 95 83
all 96
= 5 1
= 25 5
imp 99 83
all 100
imp 101 83
imp 98 102
all 103
all 104
v n3
+ 106 1
= 107 17
imp 108 83
all 109
imp 110 83
= 107 5
imp 112 83
all 113
imp 114 83
imp 102 115
imp 111 116
all 117
all 118
all 119
v n4
+ 121 1
= 122 106
imp 123 83
all 124
imp 125 83
+ 121 17
+ 127 1
+ 106 5
= 128 129
imp 130 83
all 131
imp 132 83
imp 102 133
imp 126 134
all 135
all 136
all 137
all 138
* 121 17
+ 140 1
* 106 5
= 141 142
imp 143 83
all 144
imp 145 83
imp 102 146
imp 126 147
all 148
all 149
all 150
all 151
+ 129 1
= 153 18
imp 154 83
all 155
imp 156 83
imp 157 111
all 158
all 159
all 160
s 17
+ 162 1
= 163 6
imp 164 83
all 165
imp 166 83
imp 102 167
all 168
all 169
= 7 5
imp 171 83
all 172
imp 173 83
imp 174 83
all 175
= 163 5
imp 177 83
all 178
imp 179 83
imp 98 83
imp 180 181
all 182
all 183
= 1 0
imp 185 83
s 1
= 5 187
imp 188 83
all 189
imp 190 83
imp 186 191
all 192
imp 102 83
= 8 17
imp 195 83
all 196
imp 197 83
imp 194 198
all 199
all 200
imp 181 180
imp 102 202
all 203
all 204
imp 198 98
imp 102 206
all 207
all 208
+ 51 1
= 210 5
imp 211 83
all 212
imp 213 83
imp 214 191
all 215
= 210 6
imp 217 83
all 218
imp 219 83
all 220
s 106
= 7 222
imp 223 83
all 224
imp 225 83
* 222 1
+ 227 5
= 228 17
imp 229 83
all 230
imp 231 83
imp 232 83
imp 226 233
imp 234 83
imp 235 83
all 236
imp 237 83
all 238
all 239
* 162 106
s 241
= 7 242
imp 243 83
all 244
imp 245 83
* 242 1
+ 247 5
= 248 121
imp 249 83
all 250
imp 251 83
imp 252 83
imp 246 253
imp 254 83
* 1 242
+ 256 5
= 121 257
imp 258 83
all 259
imp 260 83
imp 261 83
imp 246 262
imp 263 83
imp 255 264
all 265
all 266
all 267
all 268
imp 264 83
all 270
imp 271 83
all 272
all 273
all 274
= 7 17
imp 276 83
all 277
imp 278 83
imp 194 279
all 280
all 281
s 121
+ 283 1
v n5
s 285
= 284 286
imp 287 83
all 288
imp 289 83
* 283 5
+ 291 106
= 292 285
* 283 1
+ 294 17
= 295 285
imp 296 198
imp 293 297
imp 290 298
all 299
all 300
all 301
all 302
all 303
all 304
= 163 222
imp 306 83
all 307
imp 308 83
+ 227 17
= 310 121
imp 311 83
all 312
imp 313 83
imp 314 83
imp 309 315
imp 316 83
= 228 121
imp 318 83
all 319
imp 320 83
imp 321 83
imp 226 322
imp 323 83
imp 324 98
imp 317 325
all 326
all 327
all 328
all 329
imp 264 255
all 331
all 332
all 333
all 334
* 222 121
s 336
= 163 337
imp 338 83
all 339
imp 340 83
* 1 337
+ 342 17
= 285 343
imp 344 83
all 345
imp 346 83
imp 347 83
imp 341 348
imp 349 83
= 7 337
imp 351 83
all 352
imp 353 83
+ 342 5
= 285 355
imp 356 83
all 357
imp 358 83
imp 359 83
imp 354 360
imp 361 83
imp 362 98
imp 350 363
all 364
all 365
all 366
all 367
all 368
s 51
+ 370 1
* 51 5
s 372
= 371 373
imp 374 83
all 375
imp 376 83
* 1 373
+ 378 51
= 17 379
imp 380 83
all 381
imp 382 83
imp 383 83
imp 377 384
imp 385 83
v n6
s 387
= 163 388
imp 389 83
all 390
imp 391 83
* 162 5
s 393
+ 394 1
s 162
* 396 106
s 397
= 395 398
imp 399 83
all 400
imp 401 83
* 1 398
+ 403 393
= 121 404
imp 405 83
all 406
imp 407 83
imp 408 83
imp 402 409
imp 410 83
imp 264 411
imp 392 412
all 413
all 414
+ 222 1
s 283
* 417 5
s 418
= 416 419
imp 420 83
all 421
imp 422 83
* 1 419
+ 424 106
= 17 425
imp 426 83
all 427
imp 428 83
imp 429 83
imp 423 430
imp 431 83
imp 432 83
imp 415 433
imp 434 83
imp 435 83
imp 386 436
imp 437 83
imp 438 83
all 439
imp 440 83
imp 441 83
all 442
imp 443 83
v n7
= 163 445
imp 446 83
all 447
imp 448 83
imp 449 412
all 450
all 451
* 286 5
s 453
= 416 454
imp 455 83
all 456
imp 457 83
* 1 454
+ 459 106
= 17 460
imp 461 83
all 462
imp 463 83
imp 464 83
imp 458 465
imp 466 83
imp 467 83
imp 452 468
imp 469 83
imp 470 83
imp 386 471
imp 472 83
imp 473 83
all 474
imp 475 83
imp 476 83
all 477
imp 478 83
* 162 1
= 5 480
imp 481 83
imp 479 482
imp 483 83
imp 484 83
all 485
imp 486 83
imp 444 487
all 488
all 489
= 163 0
imp 491 83
all 492
imp 493 83
imp 494 412
all 495
all 496
= 416 373
imp 498 83
all 499
imp 500 83
+ 378 106
= 17 502
imp 503 83
all 504
imp 505 83
imp 506 83
imp 501 507
imp 508 83
imp 509 83
imp 497 510
imp 511 83
imp 512 83
imp 386 513
imp 514 83
imp 515 83
all 516
imp 517 83
imp 518 83
all 519
imp 520 83
= 1 51
imp 521 522
all 523
= 284 454
imp 525 83
all 526
imp 527 83
+ 459 121
= 17 529
imp 530 83
all 531
imp 532 83
imp 533 83
imp 528 534
imp 535 83
imp 536 83
imp 452 537
imp 538 83
imp 539 83
imp 386 540
imp 541 83
imp 542 83
all 543
imp 544 83
imp 545 83
all 546
imp 547 83
imp 479 98
imp 548 549
all 550
all 551
all 552
= 284 106
imp 554 83
all 555
imp 556 83
= 210 17
imp 558 83
all 559
imp 560 83
s 140
+ 562 1
= 563 142
imp 564 83
all 565
imp 566 83
imp 102 567
imp 561 568
imp 557 569
all 570
all 571
all 572
all 573
= 210 69
imp 575 83
all 576
imp 577 83
imp 214 578
imp 561 579
all 580
all 581
= 163 387
imp 583 83
all 584
imp 585 83
imp 586 412
all 587
all 588
s 291
= 416 590
imp 591 83
all 592
imp 593 83
* 1 590
+ 595 106
= 17 596
imp 597 83
all 598
imp 599 83
imp 600 83
imp 594 601
imp 602 83
imp 603 83
imp 589 604
imp 605 83
imp 606 83
imp 386 607
imp 608 83
imp 609 83
all 610
imp 611 83
imp 612 83
all 613
imp 614 83
imp 615 214
all 616
all 617
= 7 393
imp 619 83
all 620
imp 621 83
imp 615 622
imp 561 623
all 624
all 625
v n8
+ 387 627
= 163 628
imp 629 83
all 630
imp 631 83
imp 632 412
all 633
all 634
+ 121 387
s 636
* 637 5
s 638
= 416 639
imp 640 83
all 641
imp 642 83
* 1 639
+ 644 106
= 17 645
imp 646 83
all 647
imp 648 83
imp 649 83
imp 643 650
imp 651 83
imp 652 83
imp 635 653
imp 654 83
imp 655 83
imp 386 656
imp 657 83
imp 658 83
all 659
imp 660 83
imp 661 83
all 662
imp 663 83
+ 17 106
+ 665 1
= 666 5
imp 667 83
all 668
imp 669 83
imp 664 670
all 671
all 672
imp 615 673
imp 561 674
all 675
all 676
= 371 17
imp 678 83
all 679
imp 680 83
s 6
+ 682 1
= 683 393
imp 684 83
all 685
imp 686 83
imp 615 687
imp 681 688
all 689
all 690
imp 167 102
all 692
all 693
= 371 121
imp 695 83
all 696
imp 697 83
= 210 106
imp 699 83
all 700
imp 701 83
+ 627 445
= 163 703
imp 704 83
all 705
imp 706 83
imp 707 412
all 708
all 709
+ 387 285
s 711
* 712 5
s 713
= 416 714
imp 715 83
all 716
imp 717 83
* 1 714
+ 719 106
= 17 720
imp 721 83
all 722
imp 723 83
imp 724 83
imp 718 725
imp 726 83
imp 727 83
imp 710 728
imp 729 83
imp 730 83
imp 386 731
imp 732 83
imp 733 83
all 734
imp 735 83
imp 736 83
all 737
imp 738 83
s 127
+ 740 1
= 741 5
imp 742 83
all 743
imp 744 83
imp 739 745
imp 548 746
imp 702 747
imp 698 748
all 749
all 750
all 751
all 752
= 371 285
imp 754 83
all 755
imp 756 83
= 210 121
imp 758 83
all 759
imp 760 83
= 163 627
imp 762 83
all 763
imp 764 83
imp 765 412
all 766
all 767
+ 286 1
* 388 5
s 770
= 769 771
imp 772 83
all 773
imp 774 83
* 1 771
+ 776 285
= 17 777
imp 778 83
all 779
imp 780 83
imp 781 83
imp 775 782
imp 783 83
imp 784 83
imp 768 785
imp 786 83
imp 787 83
imp 386 788
imp 789 83
imp 790 83
all 791
imp 792 83
imp 793 83
all 794
imp 795 83
v n9
+ 797 627
= 163 798
imp 799 83
all 800
imp 801 83
imp 802 412
all 803
all 804
+ 445 387
s 806
* 807 5
s 808
= 416 809
imp 810 83
all 811
imp 812 83
* 1 809
+ 814 106
= 17 815
imp 816 83
all 817
imp 818 83
imp 819 83
imp 813 820
imp 821 83
imp 822 83
imp 805 823
imp 824 83
imp 825 83
imp 386 826
imp 827 83
imp 828 83
all 829
imp 830 83
imp 831 83
all 832
imp 833 83
+ 285 106
s 835
+ 836 1
= 837 5
imp 838 83
all 839
imp 840 83
imp 834 841
imp 796 842
imp 761 843
imp 757 844
= 371 387
imp 846 83
all 847
imp 848 83
= 210 285
imp 850 83
all 851
imp 852 83
= 163 797
imp 854 83
all 855
imp 856 83
imp 857 412
all 858
all 859
s 445
* 861 5
s 862
= 284 863
imp 864 83
all 865
imp 866 83
* 1 863
+ 868 121
= 17 869
imp 870 83
all 871
imp 872 83
imp 873 83
imp 867 874
imp 875 83
imp 876 83
imp 860 877
imp 878 83
imp 879 83
imp 386 880
imp 881 83
imp 882 83
all 883
imp 884 83
imp 885 83
all 886
imp 887 83
v n10
+ 889 797
= 163 890
imp 891 83
all 892
imp 893 83
imp 894 412
all 895
all 896
s 703
* 898 5
s 899
= 416 900
imp 901 83
all 902
imp 903 83
* 1 900
+ 905 106
= 17 906
imp 907 83
all 908
imp 909 83
imp 910 83
imp 904 911
imp 912 83
imp 913 83
imp 897 914
imp 915 83
imp 916 83
imp 386 917
imp 918 83
imp 919 83
all 920
imp 921 83
imp 922 83
all 923
imp 924 83
+ 387 17
s 926
+ 927 1
= 928 5
imp 929 83
all 930
imp 931 83
imp 925 932
imp 888 933
imp 853 934
imp 849 935
all 936
= 371 445
imp 938 83
all 939
imp 940 83
v n11
+ 942 445
= 163 943
imp 944 83
all 945
imp 946 83
imp 947 412
all 948
all 949
+ 797 285
s 951
* 952 5
s 953
= 416 954
imp 955 83
all 956
imp 957 83
* 1 954
+ 959 106
= 17 960
imp 961 83
all 962
imp 963 83
imp 964 83
imp 958 965
imp 966 83
imp 967 83
imp 950 968
imp 969 83
imp 970 83
imp 386 971
imp 972 83
imp 973 83
all 974
imp 975 83
imp 976 83
all 977
imp 978 83
+ 445 17
s 980
+ 981 1
= 982 5
imp 983 83
all 984
imp 985 83
imp 979 986
imp 548 987
imp 702 988
imp 941 989
all 990
all 991
hyp
spec 752 106 993
spec 992 17 994
spec 937 5 995
spec 845 1 996
mp 698 997 993
mp 702 998 993
mp 548 999 993
= 163 285
imp 1001 83
all 1002
imp 1003 83
imp 1004 412
all 1005
all 1006
* 222 5
s 1008
= 284 1009
imp 1010 83
all 1011
imp 1012 83
* 1 1009
+ 1014 121
= 17 1015
imp 1016 83
all 1017
imp 1018 83
imp 1019 83
imp 1013 1020
imp 1021 83
imp 1022 83
imp 1007 1023
imp 1024 83
imp 1025 83
imp 386 1026
imp 1027 83
imp 1028 83
all 1029
imp 1030 83
imp 1031 83
all 1032
imp 1033 83
+ 106 17
refl 1035
law 1036
subst 1034 1035 1035 1037 993
mp 739 1000 1038
intro 1039
intro 1040
gen 1041
gen 1042
intro 1043
intro 1044
gen 1045
gen 1046
intro 1047
= 121 187
imp 1049 83
all 1050
spec 215 106 993
= 210 370
imp 1053 83
all 1054
imp 1055 83
= 371 5
imp 1057 83
all 1058
imp 1059 83
imp 1060 214
imp 1056 1061
imp 102 214
imp 561 1063
all 1064
spec 119 51 993
spec 1065 370 1066
spec 1062 106 1067
+ 51 51
= 1069 370
spec 1054 51 993
= 1 370
= 1 1069
= 1069 1
+ 51 0
s 1075
= 1076 187
add0 51
law 1078
refl 1076
law 1080
subst 1077 1075 51 1079 1081
addS 51 0
law 1083
subst 1074 1076 370 1082 1084
refl 1069
law 1086
subst 1073 1069 370 1085 1087
refl 370
law 1089
subst 1072 370 1069 1088 1090
mp 1070 1071 1091
intro 1092
mp 1056 1068 1093
mp 698 1094 993
mp 761 1052 1095
= 837 17
imp 1097 83
all 1098
imp 1099 83
+ 387 797
= 163 1101
imp 1102 83
all 1103
imp 1104 83
imp 1105 412
all 1106
all 1107
+ 121 445
s 1109
* 1110 5
s 1111
= 416 1112
imp 1113 83
all 1114
imp 1115 83
* 1 1112
+ 1117 106
= 17 1118
imp 1119 83
all 1120
imp 1121 83
imp 1122 83
imp 1116 1123
imp 1124 83
imp 1125 83
imp 1108 1126
imp 1127 83
imp 1128 83
imp 386 1129
imp 1130 83
imp 1131 83
all 1132
imp 1133 83
imp 1134 83
all 1135
imp 1136 83
+ 5 121
s 1138
* 1139 1
= 17 1140
imp 1141 83
imp 1137 1142
imp 1143 83
imp 1144 83
all 1145
+ 285 627
s 1147
= 163 1148
imp 1149 83
all 1150
imp 1151 83
imp 1152 412
all 1153
all 1154
+ 106 387
s 1156
s 1157
* 1158 5
s 1159
= 284 1160
imp 1161 83
all 1162
imp 1163 83
* 1 1160
+ 1165 121
= 17 1166
imp 1167 83
all 1168
imp 1169 83
imp 1170 83
imp 1164 1171
imp 1172 83
imp 1173 83
imp 1155 1174
imp 1175 83
imp 1176 83
imp 386 1177
imp 1178 83
imp 1179 83
all 1180
imp 1181 83
imp 1182 83
all 1183
imp 1184 83
s 1101
= 163 1186
imp 1187 83
all 1188
imp 1189 83
imp 1190 412
all 1191
all 1192
s 1110
* 1194 5
s 1195
= 416 1196
imp 1197 83
all 1198
imp 1199 83
* 1 1196
+ 1201 106
= 17 1202
imp 1203 83
all 1204
imp 1205 83
imp 1206 83
imp 1200 1207
imp 1208 83
imp 1209 83
imp 1193 1210
imp 1211 83
imp 1212 83
imp 386 1213
imp 1214 83
imp 1215 83
all 1216
imp 1217 83
imp 1218 83
all 1219
imp 1220 83
+ 445 889
= 163 1222
imp 1223 83
all 1224
imp 1225 83
imp 1226 412
all 1227
all 1228
* 1148 5
s 1230
= 416 1231
imp 1232 83
all 1233
imp 1234 83
* 1 1231
+ 1236 106
= 17 1237
imp 1238 83
all 1239
imp 1240 83
imp 1241 83
imp 1235 1242
imp 1243 83
imp 1244 83
imp 1229 1245
imp 1246 83
imp 1247 83
imp 386 1248
imp 1249 83
imp 1250 83
all 1251
imp 1252 83
imp 1253 83
all 1254
imp 1255 83
+ 17 285
s 1257
* 1258 1
= 5 1259
imp 1260 83
imp 1256 1261
imp 1262 83
imp 1263 83
all 1264
imp 1265 83
imp 1221 1266
+ 1 106
spec 489 1268 993
spec 1267 5 1269
= 769 1009
imp 1271 83
all 1272
imp 1273 83
+ 1014 285
= 17 1275
imp 1276 83
all 1277
imp 1278 83
imp 1279 83
imp 1274 1280
imp 1281 83
imp 1282 83
imp 1007 1283
imp 1284 83
imp 1285 83
imp 386 1286
imp 1287 83
imp 1288 83
all 1289
imp 1290 83
imp 1291 83
all 1292
imp 1293 83
+ 121 106
s 1268
+ 285 121
= 1297 1
+ 187 106
+ 6 121
= 1300 1
+ 51 1268
= 1 1139
= 1139 1
+ 1268 51
+ 1138 51
= 1306 1
+ 51 106
+ 1 1308
+ 5 210
+ 51 8
= 1310 1311
spec 34 1 993
spec 33 51 1313
spec 1312 106 1314
+ 106 51
+ 1 1316
+ 121 51
+ 5 1318
= 1319 8
+ 1 121
= 122 1321
spec 15 106 993
spec 1322 51 1323
refl 1317
law 1325
subst 1320 1316 1308 1324 1326
+ 1138 1
+ 5 122
= 1328 1329
spec 23 1 993
spec 22 106 1331
spec 1330 51 1332
subst 1307 1317 1309 1327 1333
subst 1307 1309 1302 1315 1334
= 1 1306
+ 1268 0
s 1337
+ 1138 0
s 1339
= 1340 187
add0 1268
law 1342
refl 1338
law 1344
subst 1341 1337 1268 1343 1345
addS 1268 0
law 1347
subst 1307 1338 1296 1346 1348
refl 1305
law 1350
subst 1336 1305 1296 1349 1351
subst 1304 1305 1302 1335 1352
refl 1296
law 1354
subst 1303 1296 1302 1353 1355
+ 210 106
+ 51 5
+ 1358 1
= 1359 1311
all 1360
spec 23 51 993
spec 1361 1 1362
spec 1360 106 1363
= 1300 1321
= 6 1
+ 1 51
spec 15 1 993
spec 14 51 1368
+ 5 51
= 1 1370
= 1370 1
+ 1 0
s 1373
+ 5 0
s 1375
= 1376 187
add0 1
law 1378
refl 1374
law 1380
subst 1377 1373 1 1379 1381
addS 1 0
law 1383
subst 1372 1374 187 1382 1384
refl 1367
law 1386
subst 1371 1367 187 1385 1387
subst 1366 1367 210 1369 1388
refl 1299
law 1390
subst 1365 187 210 1389 1391
subst 1301 1357 1302 1364 1392
subst 1301 1302 1296 1356 1393
= 1297 1321
refl 1295
law 1396
subst 1395 121 187 993 1397
subst 1298 1299 1296 1394 1398
subst 1294 1295 1296 1399 993
mp 1185 1270 1400
+ 387 121
s 1402
+ 1403 1
= 1404 106
imp 1405 83
all 1406
imp 1407 83
= 7 121
imp 1409 83
all 1410
imp 1411 83
+ 5 106
s 1413
+ 17 121
s 1415
= 1416 1
+ 6 106
+ 162 121
= 1419 1321
= 1 387
refl 285
law 1422
subst 1421 285 6 993 1423
refl 1418
law 1425
subst 1420 6 285 1424 1426
+ 51 1413
= 1 1419
= 1419 1
+ 1358 106
+ 51 17
+ 1432 1
+ 51 25
= 1433 1434
spec 1361 5 1362
spec 1435 106 1436
= 162 1
= 25 42
spec 15 5 993
spec 1439 51 1440
+ 17 51
= 1 1442
= 1442 1
+ 17 0
s 1445
= 1446 187
add0 5
law 1448
refl 1376
law 1450
subst 1447 1375 5 1449 1451
addS 5 0
law 1453
subst 1444 1376 6 1452 1454
refl 1370
law 1456
subst 1443 1370 6 1455 1457
subst 1438 1370 1358 1441 1458
subst 1420 6 1358 1459 1426
subst 1430 1431 1428 1437 1460
subst 1429 1418 1428 1461 1426
+ 1413 51
+ 1415 51
= 1464 1
+ 5 1308
+ 17 210
= 1467 1434
+ 106 8
+ 5 107
= 1469 1470
all 1471
spec 34 5 993
spec 1472 51 1473
spec 1468 106 1474
+ 5 1316
+ 17 1318
= 1477 25
refl 1476
law 1479
subst 1478 1316 1308 1324 1480
+ 1415 1
+ 17 122
= 1482 1483
= 153 1469
all 1485
spec 23 5 993
spec 1486 106 1487
spec 1484 51 1488
subst 1465 1476 1466 1481 1489
subst 1465 1466 1428 1475 1490
= 1 1464
+ 1413 0
s 1493
+ 1415 0
s 1495
= 1496 187
add0 1413
law 1498
refl 1494
law 1500
subst 1497 1493 1413 1499 1501
addS 1413 0
law 1503
subst 1465 1494 1414 1502 1504
refl 1463
law 1506
subst 1492 1463 1414 1505 1507
subst 1417 1463 1428 1491 1508
subst 1417 1428 1418 1462 1509
subst 1417 1418 835 1427 1510
+ 106 285
s 1512
s 1513
+ 1514 1
= 1515 5
imp 1516 83
all 1517
imp 1518 83
= 1 106
refl 17
law 1521
subst 1520 17 1140 993 1522
* 1258 5
= 683 1524
imp 1525 83
all 1526
imp 1527 83
s 1416
+ 1529 1
= 1530 682
imp 1531 83
all 1532
imp 1533 83
= 1515 396
imp 1535 83
all 1536
imp 1537 83
+ 396 1
= 1539 5
imp 1540 83
all 1541
imp 1542 83
imp 1543 1519
imp 1538 1544
s 637
+ 1546 1
= 1547 17
imp 1548 83
all 1549
imp 1550 83
= 1547 5
imp 1552 83
all 1553
imp 1554 83
imp 102 1555
imp 1551 1556
all 1557
s 187
s 1414
spec 119 1560 993
spec 1558 1559 1561
spec 1545 1140 1562
+ 1416 1
= 1564 6
imp 1565 83
all 1566
imp 1567 83
+ 1513 1
= 1569 5
imp 1570 83
all 1571
imp 1572 83
= 1515 6
imp 1574 83
all 1575
imp 1576 83
imp 1573 1577
spec 169 1414 993
spec 1578 187 1579
= 1482 5
imp 1581 83
all 1582
imp 1583 83
+ 1512 1
= 1585 5
imp 1586 83
all 1587
imp 1588 83
= 1569 6
imp 1590 83
all 1591
imp 1592 83
imp 1589 1593
spec 169 1413 993
spec 1594 1 1595
imp 1256 1589
+ 387 942
= 163 1598
imp 1599 83
all 1600
imp 1601 83
imp 1602 412
all 1603
all 1604
+ 121 797
s 1606
* 1607 5
s 1608
= 416 1609
imp 1610 83
all 1611
imp 1612 83
* 1 1609
+ 1614 106
= 17 1615
imp 1616 83
all 1617
imp 1618 83
imp 1619 83
imp 1613 1620
imp 1621 83
imp 1622 83
imp 1605 1623
imp 1624 83
imp 1625 83
imp 386 1626
imp 1627 83
imp 1628 83
all 1629
imp 1630 83
imp 1631 83
all 1632
imp 1633 83
+ 17 387
+ 1635 1
= 1636 5
imp 1637 83
all 1638
imp 1639 83
imp 1634 1640
all 1641
+ 388 1
= 1643 863
imp 1644 83
all 1645
imp 1646 83
+ 868 387
= 17 1648
imp 1649 83
all 1650
imp 1651 83
imp 1652 83
imp 1647 1653
imp 1654 83
imp 1655 83
imp 860 1656
imp 1657 83
imp 1658 83
imp 386 1659
imp 1660 83
imp 1661 83
all 1662
imp 1663 83
imp 1664 83
all 1665
imp 1666 83
= 210 387
imp 1668 83
all 1669
imp 1670 83
= 163 889
imp 1672 83
all 1673
imp 1674 83
imp 1675 412
all 1676
all 1677
s 627
* 1679 5
s 1680
= 416 1681
imp 1682 83
all 1683
imp 1684 83
* 1 1681
+ 1686 106
= 17 1687
imp 1688 83
all 1689
imp 1690 83
imp 1691 83
imp 1685 1692
imp 1693 83
imp 1694 83
imp 1678 1695
imp 1696 83
imp 1697 83
imp 386 1698
imp 1699 83
imp 1700 83
all 1701
imp 1702 83
imp 1703 83
all 1704
imp 1705 83
v n12
+ 387 1707
= 163 1708
imp 1709 83
all 1710
imp 1711 83
imp 1712 412
all 1713
all 1714
+ 121 889
s 1716
* 1717 5
s 1718
= 416 1719
imp 1720 83
all 1721
imp 1722 83
* 1 1719
+ 1724 106
= 17 1725
imp 1726 83
all 1727
imp 1728 83
imp 1729 83
imp 1723 1730
imp 1731 83
imp 1732 83
imp 1715 1733
imp 1734 83
imp 1735 83
imp 386 1736
imp 1737 83
imp 1738 83
all 1739
imp 1740 83
imp 1741 83
all 1742
imp 1743 83
imp 1744 670
all 1745
all 1746
imp 1706 1747
imp 1671 1748
spec 676 121 993
spec 1749 106 1750
mp 853 1751 993
mp 1667 1752 993
spec 1642 5 1753
spec 1597 1 1754
mp 1137 1755 993
mp 1584 1596 1756
mp 1568 1580 1757
mp 1534 1563 1758
= 371 1257
imp 1760 83
all 1761
imp 1762 83
= 371 1156
imp 1764 83
all 1765
imp 1766 83
* 1157 5
= 683 1768
imp 1769 83
all 1770
imp 1771 83
imp 1256 1772
imp 1767 1773
spec 690 1138 993
spec 1774 1 1775
+ 1069 1
= 1777 1257
imp 1778 83
all 1779
imp 1780 83
= 371 1069
imp 1782 83
all 1783
imp 1784 83
= 1777 5
imp 1786 83
all 1787
imp 1788 83
imp 1789 1060
imp 1785 1790
imp 102 1060
imp 681 1792
all 1793
spec 119 370 993
spec 1794 1069 1795
spec 1791 1138 1796
= 370 1069
= 370 1
imp 1799 1060
spec 104 370 993
spec 1800 1069 1801
mp 1798 1802 1088
mp 1785 1797 1803
+ 1257 1
= 1805 1257
imp 1806 83
all 1807
imp 1808 83
= 1777 1156
imp 1810 83
all 1811
imp 1812 83
+ 1156 1
= 1814 5
imp 1815 83
all 1816
imp 1817 83
imp 1818 1789
imp 1813 1819
= 1777 17
imp 1821 83
all 1822
imp 1823 83
imp 102 1789
imp 1824 1825
all 1826
spec 119 1069 993
spec 1827 1138 1828
spec 1820 1138 1829
= 1777 129
imp 1831 83
all 1832
imp 1833 83
imp 214 1834
imp 702 1835
+ 121 5
= 1433 1837
imp 1838 83
all 1839
imp 1840 83
imp 102 1841
imp 761 1842
all 1843
= 1433 129
imp 1845 83
all 1846
imp 1847 83
imp 102 1848
imp 702 1849
all 1850
all 1851
spec 138 51 993
spec 1852 5 1853
spec 1844 51 1854
spec 1836 121 1855
= 371 162
imp 1857 83
all 1858
imp 1859 83
= 371 6
imp 1861 83
all 1862
imp 1863 83
imp 1864 214
spec 693 51 993
spec 1865 5 1866
subst 1060 285 6 993 993
mp 1860 1867 1868
mp 561 1856 1869
mp 853 1870 993
mp 1781 1830 1871
= 1138 1138
= 1257 1
imp 1874 1818
spec 104 1138 993
spec 1875 1138 1876
refl 1138
law 1878
mp 1873 1877 1879
mp 1809 1872 1880
mp 1781 1804 1881
mp 1763 1776 1882
mp 1137 1883 993
mp 1528 1759 1884
subst 1519 1140 17 1523 1885
subst 1412 1414 835 1511 1886
intro 1887
mp 1141 993 993
intro 1889
intro 1890
mp 1143 993 1891
intro 1892
dne 1893
mp 1141 1888 1894
intro 1895
mp 1137 993 993
intro 1897
intro 1898
mp 1143 993 1899
intro 1900
dne 1901
mp 1137 1896 1902
intro 1903
mp 1144 1904 993
mp 1408 993 1905
intro 1906
gen 1907
mp 1146 1401 1908
intro 1909
dne 1910
mp 1100 993 1911
intro 1912
gen 1913
mp 1051 1096 1914
intro 1915
dne 1916
intro 1917
intro 1918
intro 1919
intro 1920
gen 1921
gen 1922
gen 1923
gen 1924
mp 753 1048 1925
intro 1926
+ 1442 1
= 1928 1370
imp 1929 83
all 1930
imp 1931 83
+ 1837 1
= 1933 18
imp 1934 83
all 1935
imp 1936 83
= 122 17
imp 1938 83
all 1939
imp 1940 83
imp 1937 1941
all 1942
spec 160 5 993
spec 1943 1 1944
spec 158 51 1945
= 163 1370
imp 1947 83
all 1948
imp 1949 83
= 1928 162
imp 1951 83
all 1952
imp 1953 83
+ 1316 1
= 1955 222
imp 1956 83
all 1957
imp 1958 83
= 416 5
imp 1960 83
all 1961
imp 1962 83
= 1955 5
imp 1964 83
all 1965
imp 1966 83
imp 1963 1967
imp 1959 1968
+ 1318 1
= 1970 17
imp 1971 83
all 1972
imp 1973 83
= 1970 5
imp 1975 83
all 1976
imp 1977 83
imp 102 1978
imp 1974 1979
all 1980
spec 119 1370 993
spec 1981 6 1982
spec 1969 1367 1983
= 1370 6
imp 1444 1967
spec 104 1370 993
spec 1986 6 1987
= 1 162
refl 6
law 1990
subst 1989 6 1358 1459 1991
subst 1444 1358 6 1992 1441
mp 1985 1988 1993
mp 1954 1984 1994
= 7 1370
imp 1996 83
all 1997
imp 1998 83
= 416 162
imp 2000 83
all 2001
imp 2002 83
imp 180 1963
imp 2003 2004
= 284 17
imp 2006 83
all 2007
imp 2008 83
= 284 5
imp 2010 83
all 2011
imp 2012 83
imp 102 2013
imp 2009 2014
all 2015
spec 119 6 993
spec 2016 187 2017
spec 2005 1367 2018
mp 167 2019 993
= 187 1367
imp 1366 180
spec 104 187 993
spec 2022 1367 2023
subst 1371 1367 210 1369 1387
subst 1366 210 1367 2025 1389
mp 2021 2024 2026
mp 1999 2020 2027
mp 1950 1995 2028
mp 1932 1946 2029
intro 2030
gen 2031
gen 2032
mp 694 1927 2033
intro 2034
+ 5 370
+ 2036 1
= 2037 393
imp 2038 83
all 2039
imp 2040 83
= 683 2036
imp 2042 83
all 2043
imp 2044 83
+ 17 370
= 1539 2046
imp 2047 83
all 2048
imp 2049 83
+ 2046 1
= 2051 5
imp 2052 83
all 2053
imp 2054 83
imp 2055 1543
imp 2050 2056
s 222
+ 2058 1
= 2059 17
imp 2060 83
all 2061
imp 2062 83
= 2059 5
imp 2064 83
all 2065
imp 2066 83
imp 102 2067
imp 2063 2068
all 2069
+ 1 370
spec 119 1559 993
spec 2070 2071 2072
spec 2057 58 2073
= 1559 2071
= 682 1
imp 2076 1543
spec 104 1559 993
spec 2077 2071 2078
+ 51 210
= 1 2036
= 2036 1
+ 1 1069
+ 5 1069
= 2084 1
+ 51 1367
+ 51 1370
= 2087 210
refl 2086
law 2089
subst 2088 1367 210 1369 2090
spec 1312 51 1314
subst 2085 2086 2080 2091 2092
= 2036 8
refl 2071
law 2095
subst 2094 370 1069 1088 2096
subst 2082 2083 2080 2093 2097
subst 2081 2071 2080 2098 2096
+ 210 51
+ 1358 51
= 2101 1
spec 1360 51 1363
subst 2102 2086 2080 2091 2103
s 210
= 1 2101
+ 210 0
s 2107
+ 1358 0
s 2109
= 2110 187
add0 210
law 2112
refl 2108
law 2114
subst 2111 2107 210 2113 2115
addS 210 0
law 2117
subst 2102 2108 2105 2116 2118
refl 2100
law 2120
subst 2106 2100 2105 2119 2121
= 682 187
refl 1559
law 2124
subst 2123 187 210 1389 2125
subst 2076 2105 2100 2122 2126
subst 2076 2100 2080 2104 2127
subst 2076 2080 2071 2099 2128
mp 2075 2079 2129
mp 2045 2074 2130
+ 5 69
+ 2132 1
= 2133 393
imp 2134 83
all 2135
imp 2136 83
= 2037 2132
imp 2138 83
all 2139
imp 2140 83
* 106 17
+ 17 2142
= 2051 2143
imp 2144 83
all 2145
imp 2146 83
+ 2143 1
= 2148 5
imp 2149 83
all 2150
imp 2151 83
imp 2152 2055
imp 2147 2153
+ 106 370
+ 2155 1
= 2156 17
imp 2157 83
all 2158
imp 2159 83
= 2156 5
imp 2161 83
all 2162
imp 2163 83
imp 102 2164
imp 2160 2165
all 2166
+ 1 59
spec 119 2071 993
spec 2167 2168 2169
spec 2154 58 2170
= 371 69
imp 2172 83
all 2173
imp 2174 83
= 25 17
imp 2176 83
all 2177
imp 2178 83
= 2051 18
imp 2180 83
all 2181
imp 2182 83
imp 1060 2183
imp 2179 2184
= 107 106
imp 2186 83
all 2187
imp 2188 83
+ 1035 1
= 2190 129
imp 2191 83
all 2192
imp 2193 83
imp 102 2194
imp 2189 2195
all 2196
spec 138 1 993
spec 137 1 2198
spec 2197 370 2199
spec 2185 59 2200
spec 86 1 993
mp 86 2201 2202
= 25 69
imp 2204 83
all 2205
imp 2206 83
= 371 106
imp 2208 83
all 2209
imp 2210 83
imp 115 1060
imp 2211 2212
spec 1794 5 1795
spec 2213 59 2214
mp 681 2215 993
* 17 51
+ 2217 1
= 2218 69
imp 2219 83
all 2220
imp 2221 83
= 25 2217
imp 2223 83
all 2224
imp 2225 83
* 106 51
= 107 2227
imp 2228 83
all 2229
imp 2230 83
+ 2227 1
= 2232 5
imp 2233 83
all 2234
imp 2235 83
imp 2236 115
imp 2231 2237
= 122 5
imp 2239 83
all 2240
imp 2241 83
imp 102 2242
imp 1941 2243
all 2244
* 5 51
spec 119 5 993
spec 2245 2246 2247
spec 2238 59 2248
= 5 2246
= 17 1
imp 2251 115
spec 104 5 993
spec 2252 2246 2253
= 1 2217
spec 53 5 993
refl 2246
law 2257
subst 2255 2246 5 2256 2258
mp 2250 2254 2259
mp 2226 2249 2260
+ 69 1
= 2262 69
imp 2263 83
all 2264
imp 2265 83
= 2232 2142
imp 2267 83
all 2268
imp 2269 83
+ 2142 1
= 2271 5
imp 2272 83
all 2273
imp 2274 83
imp 2275 2236
imp 2270 2276
* 121 51
+ 2278 1
= 2279 17
imp 2280 83
all 2281
imp 2282 83
= 2279 5
imp 2284 83
all 2285
imp 2286 83
imp 102 2287
imp 2283 2288
all 2289
spec 119 2246 993
spec 2290 59 2291
spec 2277 59 2292
= 2232 142
imp 2294 83
all 2295
imp 2296 83
imp 214 2297
imp 2189 2298
= 122 121
imp 2300 83
all 2301
imp 2302 83
* 121 5
= 141 2304
imp 2305 83
all 2306
imp 2307 83
imp 102 2308
imp 2303 2309
all 2310
+ 285 1
= 2312 106
imp 2313 83
all 2314
imp 2315 83
* 285 17
+ 2317 1
= 2318 142
imp 2319 83
all 2320
imp 2321 83
imp 102 2322
imp 2316 2323
all 2324
all 2325
spec 151 5 993
spec 2326 5 2327
spec 2311 51 2328
spec 2299 1 2329
spec 86 5 993
mp 2179 2330 2331
imp 479 214
spec 617 5 993
spec 2333 1 2334
mp 615 2335 993
mp 214 2332 2336
mp 2222 2293 2337
= 59 59
= 69 1
imp 2340 2275
spec 104 59 993
spec 2341 59 2342
refl 59
law 2344
mp 2339 2343 2345
mp 2266 2338 2346
mp 2222 2261 2347
mp 2207 2216 2348
mp 2175 2203 2349
mp 2141 2171 2350
= 2168 58
= 2132 1
imp 2353 2152
spec 104 2168 993
spec 2354 58 2355
+ 1 64
= 1 393
= 393 1
* 1358 1
* 1432 5
= 2361 1
+ 55 59
+ 372 69
= 2364 1
= 2132 8
* 1 17
= 70 2367
spec 66 5 993
spec 2368 1 2369
refl 2168
law 2371
subst 2366 59 64 2370 2372
+ 1 69
= 2364 2374
spec 56 1 993
refl 2363
law 2377
subst 2375 55 1 2376 2378
subst 2365 2168 2357 2373 2379
* 1432 1
+ 55 70
= 2381 2382
= 2360 2363
all 2384
spec 80 51 993
spec 2385 5 2386
spec 2383 1 2387
subst 2362 2363 2357 2380 2388
= 393 64
refl 58
law 2391
subst 2390 6 1358 1459 2392
subst 2359 2360 2357 2389 2393
subst 2358 58 2357 2394 2392
subst 2353 2357 58 2395 2373
mp 2352 2356 2396
mp 2137 2351 2397
mp 2041 2131 2398
intro 2399
intro 2400
gen 2401
gen 2402
mp 691 2035 2403
intro 2404
+ 388 627
= 163 2406
imp 2407 83
all 2408
imp 2409 83
imp 2410 412
all 2411
all 2412
+ 283 387
s 2414
* 2415 5
s 2416
= 416 2417
imp 2418 83
all 2419
imp 2420 83
* 1 2417
+ 2422 106
= 17 2423
imp 2424 83
all 2425
imp 2426 83
imp 2427 83
imp 2421 2428
imp 2429 83
imp 2430 83
imp 2413 2431
imp 2432 83
imp 2433 83
imp 386 2434
imp 2435 83
imp 2436 83
all 2437
imp 2438 83
imp 2439 83
all 2440
imp 2441 83
+ 162 106
+ 2443 1
= 2444 5
imp 2445 83
all 2446
imp 2447 83
imp 2442 2448
all 2449
imp 672 2450
all 2451
+ 0 445
= 163 2453
imp 2454 83
all 2455
imp 2456 83
imp 2457 412
all 2458
all 2459
+ 0 285
s 2461
* 2462 5
s 2463
= 416 2464
imp 2465 83
all 2466
imp 2467 83
* 1 2464
+ 2469 106
= 17 2470
imp 2471 83
all 2472
imp 2473 83
imp 2474 83
imp 2468 2475
imp 2476 83
imp 2477 83
imp 2460 2478
imp 2479 83
imp 2480 83
imp 386 2481
imp 2482 83
imp 2483 83
all 2484
imp 2485 83
imp 2486 83
all 2487
imp 2488 83
+ 0 17
+ 2490 1
= 2491 5
imp 2492 83
all 2493
imp 2494 83
imp 2489 2495
all 2496
ind 672
+ 0 5
= 2499 1
= 2490 1
+ 0 106
+ 2502 1
= 2503 5
imp 2504 83
all 2505
imp 2506 83
imp 2501 2507
spec 104 2499 993
spec 2508 1 2509
= 416 771
imp 2511 83
all 2512
imp 2513 83
+ 776 106
= 17 2515
imp 2516 83
all 2517
imp 2518 83
imp 2519 83
imp 2514 2520
imp 2521 83
imp 2522 83
imp 768 2523
imp 2524 83
imp 2525 83
imp 386 2526
imp 2527 83
imp 2528 83
all 2529
imp 2530 83
imp 2531 83
all 2532
imp 2533 83
imp 2534 2251
imp 796 2535
= 416 863
imp 2537 83
all 2538
imp 2539 83
+ 868 106
= 17 2541
imp 2542 83
all 2543
imp 2544 83
imp 2545 83
imp 2540 2546
imp 2547 83
imp 2548 83
imp 860 2549
imp 2550 83
imp 2551 83
imp 386 2552
imp 2553 83
imp 2554 83
all 2555
imp 2556 83
imp 2557 83
all 2558
imp 2559 83
imp 2560 98
imp 888 2561
all 2562
spec 552 17 993
spec 2563 5 2564
spec 2536 1 2565
mp 548 2566 993
spec 3 17 993
subst 1034 2490 17 2568 993
mp 479 2567 2569
spec 3 5 993
subst 2501 5 1 2570 2571
mp 2500 2510 2572
intro 2573
gen 2574
mp 2497 2498 2575
+ 445 797
= 163 2577
imp 2578 83
all 2579
imp 2580 83
imp 2581 412
all 2582
all 2583
+ 285 445
s 2585
* 2586 5
s 2587
= 416 2588
imp 2589 83
all 2590
imp 2591 83
* 1 2588
+ 2593 106
= 17 2594
imp 2595 83
all 2596
imp 2597 83
imp 2598 83
imp 2592 2599
imp 2600 83
imp 2601 83
imp 2584 2602
imp 2603 83
imp 2604 83
imp 386 2605
imp 2606 83
imp 2607 83
all 2608
imp 2609 83
imp 2610 83
all 2611
imp 2612 83
* 1416 1
= 5 2614
imp 2615 83
imp 2613 2616
imp 2617 83
imp 2618 83
all 2619
s 628
= 163 2621
imp 2622 83
all 2623
imp 2624 83
imp 2625 412
all 2626
all 2627
* 1546 5
s 2629
= 416 2630
imp 2631 83
all 2632
imp 2633 83
* 1 2630
+ 2635 106
= 17 2636
imp 2637 83
all 2638
imp 2639 83
imp 2640 83
imp 2634 2641
imp 2642 83
imp 2643 83
imp 2628 2644
imp 2645 83
imp 2646 83
imp 386 2647
imp 2648 83
imp 2649 83
all 2650
imp 2651 83
imp 2652 83
all 2653
imp 2654 83
s 2577
= 163 2656
imp 2657 83
all 2658
imp 2659 83
imp 2660 412
all 2661
all 2662
s 2586
* 2664 5
s 2665
= 416 2666
imp 2667 83
all 2668
imp 2669 83
* 1 2666
+ 2671 106
= 17 2672
imp 2673 83
all 2674
imp 2675 83
imp 2676 83
imp 2670 2677
imp 2678 83
imp 2679 83
imp 2663 2680
imp 2681 83
imp 2682 83
imp 386 2683
imp 2684 83
imp 2685 83
all 2686
imp 2687 83
imp 2688 83
all 2689
imp 2690 83
+ 627 889
= 163 2692
imp 2693 83
all 2694
imp 2695 83
imp 2696 412
all 2697
all 2698
* 2621 5
s 2700
= 416 2701
imp 2702 83
all 2703
imp 2704 83
* 1 2701
+ 2706 106
= 17 2707
imp 2708 83
all 2709
imp 2710 83
imp 2711 83
imp 2705 2712
imp 2713 83
imp 2714 83
imp 2699 2715
imp 2716 83
imp 2717 83
imp 386 2718
imp 2719 83
imp 2720 83
all 2721
imp 2722 83
imp 2723 83
all 2724
imp 2725 83
* 1513 1
= 5 2727
imp 2728 83
imp 2726 2729
imp 2730 83
imp 2731 83
all 2732
imp 2733 83
imp 2691 2734
spec 489 1413 993
spec 2735 1 2736
= 1 1416
refl 1414
law 2739
subst 2738 1414 1428 1509 2740
subst 1430 1428 1414 2741 1461
subst 1034 1418 1414 2742 993
mp 2655 2737 2743
+ 222 121
+ 2745 1
= 2746 17
imp 2747 83
all 2748
imp 2749 83
+ 106 121
s 2751
+ 2752 1
= 2753 17
imp 2754 83
all 2755
imp 2756 83
= 2746 2752
imp 2758 83
all 2759
imp 2760 83
+ 283 285
+ 2762 1
+ 121 285
s 2764
= 2763 2765
imp 2766 83
all 2767
imp 2768 83
+ 2765 1
= 2770 5
imp 2771 83
all 2772
imp 2773 83
= 2763 5
imp 2775 83
all 2776
imp 2777 83
imp 2774 2778
imp 2769 2779
+ 286 387
+ 2781 1
= 2782 17
imp 2783 83
all 2784
imp 2785 83
= 2782 5
imp 2787 83
all 2788
imp 2789 83
imp 102 2790
imp 2786 2791
all 2792
s 665
spec 119 2443 993
spec 2793 2794 2795
spec 2780 5 2796
= 2443 2794
= 2745 1
imp 2799 2778
spec 104 2443 993
spec 2800 2794 2801
+ 51 665
= 1 2752
= 2752 1
+ 665 51
+ 2751 51
= 2807 1
+ 17 1308
+ 106 210
+ 51 107
= 2810 2811
+ 121 8
= 2813 1329
all 2814
spec 34 17 993
spec 2815 51 2816
spec 2812 106 2817
+ 17 1316
+ 106 1318
= 2820 107
refl 2819
law 2822
subst 2821 1316 1308 1324 2823
+ 2751 1
+ 106 122
= 2825 2826
= 1933 2813
all 2828
spec 23 17 993
spec 2829 106 2830
spec 2827 51 2831
subst 2808 2819 2809 2824 2832
subst 2808 2809 2803 2818 2833
= 1 2807
+ 665 0
s 2836
+ 2751 0
s 2838
= 2839 187
add0 665
law 2841
refl 2837
law 2843
subst 2840 2836 665 2842 2844
addS 665 0
law 2846
subst 2808 2837 2794 2845 2847
refl 2806
law 2849
subst 2835 2806 2794 2848 2850
subst 2805 2806 2803 2834 2851
refl 2794
law 2853
subst 2804 2794 2803 2852 2854
+ 1432 106
+ 1308 1
= 2857 2811
spec 1361 17 1362
spec 2858 106 2859
= 2745 1321
= 222 1
= 107 1268
spec 15 17 993
spec 2863 51 2864
= 1 1316
= 1316 1
+ 106 0
s 2868
= 2869 187
add0 17
law 2871
refl 1446
law 2873
subst 2870 1445 17 2872 2874
addS 17 0
law 2876
subst 2867 1446 162 2875 2877
refl 1442
law 2879
subst 2866 1442 162 2878 2880
subst 2862 1442 1432 2865 2881
refl 2443
law 2883
subst 2861 162 1432 2882 2884
subst 2799 2856 2803 2860 2885
subst 2799 2803 2794 2855 2886
mp 2798 2802 2887
mp 2761 2797 2888
* 1513 5
+ 2890 1
= 2891 17
imp 2892 83
all 2893
imp 2894 83
= 2753 2890
imp 2896 83
all 2897
imp 2898 83
* 637 17
= 2770 2900
imp 2901 83
all 2902
imp 2903 83
+ 2900 1
= 2905 5
imp 2906 83
all 2907
imp 2908 83
imp 2909 2774
imp 2904 2910
+ 285 387
s 2912
+ 2913 1
= 2914 17
imp 2915 83
all 2916
imp 2917 83
= 2914 5
imp 2919 83
all 2920
imp 2921 83
imp 102 2922
imp 2918 2923
all 2924
spec 119 2794 993
spec 2925 2614 2926
spec 2911 5 2927
= 7 2890
imp 2929 83
all 2930
imp 2931 83
= 2753 6
imp 2933 83
all 2934
imp 2935 83
= 2770 162
imp 2937 83
all 2938
imp 2939 83
imp 180 2774
imp 2940 2941
spec 2925 187 2926
spec 2942 2614 2943
= 2825 5
imp 2945 83
all 2946
imp 2947 83
+ 2764 1
= 2949 5
imp 2950 83
all 2951
imp 2952 83
= 2770 6
imp 2954 83
all 2955
imp 2956 83
imp 2953 2957
spec 169 665 993
spec 2958 1 2959
imp 2726 2953
spec 2961 1 993
mp 2613 2962 993
mp 2948 2960 2963
mp 2936 2944 2964
= 210 1512
imp 2966 83
all 2967
imp 2968 83
= 210 636
imp 2970 83
all 2971
imp 2972 83
= 7 638
imp 2974 83
all 2975
imp 2976 83
imp 2726 2977
imp 2973 2978
spec 625 1415 993
spec 2979 1 2980
= 2312 1512
imp 2982 83
all 2983
imp 2984 83
+ 387 1
= 2986 5
imp 2987 83
all 2988
imp 2989 83
imp 2990 214
imp 1671 2991
spec 1065 121 1066
spec 2992 1415 2993
mp 853 2994 993
= 127 1415
spec 2983 17 993
+ 1 285
= 2312 2998
spec 15 121 993
spec 2999 17 3000
mp 2996 2997 3001
intro 3002
mp 2985 2995 3003
mp 2969 2981 3004
mp 2613 3005 993
mp 2932 2965 3006
mp 2899 2928 3007
= 2614 5
= 2890 1
imp 3010 2909
spec 104 2614 993
spec 3011 5 3012
= 1 17
refl 5
law 3015
subst 3014 5 2614 993 3016
mp 3009 3013 3017
mp 2895 3008 3018
mp 2757 2889 3019
intro 3020
mp 2615 993 993
intro 3022
intro 3023
mp 2617 993 3024
intro 3025
dne 3026
mp 2615 3021 3027
intro 3028
mp 2613 993 993
intro 3030
intro 3031
mp 2617 993 3032
intro 3033
dne 3034
mp 2613 3029 3035
intro 3036
mp 2618 3037 993
mp 2750 993 3038
intro 3039
gen 3040
mp 2620 2744 3041
intro 3042
dne 3043
intro 3044
gen 3045
intro 3046
gen 3047
mp 2452 2576 3048
intro 3049
intro 3050
gen 3051
gen 3052
mp 677 2405 3053
intro 3054
* 222 17
= 7 3056
imp 3057 83
all 3058
imp 3059 83
= 371 222
imp 3061 83
all 3062
imp 3063 83
* 51 17
s 3065
+ 3066 1
= 3067 1008
imp 3068 83
all 3069
imp 3070 83
imp 102 3071
imp 561 3072
imp 3064 3073
= 371 283
imp 3075 83
all 3076
imp 3077 83
= 3067 291
imp 3079 83
all 3080
imp 3081 83
imp 102 3082
imp 561 3083
imp 3078 3084
all 3085
= 3067 142
imp 3087 83
all 3088
imp 3089 83
imp 102 3090
imp 561 3091
imp 2211 3092
all 3093
all 3094
spec 573 51 993
spec 3095 6 3096
spec 3086 1 3097
spec 3074 1 3098
imp 214 1864
spec 169 51 993
spec 3100 5 3101
mp 561 3102 993
mp 1860 3099 3103
mp 214 3104 2336
mp 86 3105 2202
subst 3060 55 1 2376 3106
intro 3107
intro 3108
gen 3109
gen 3110
mp 626 3055 3111
intro 3112
imp 444 214
all 3114
imp 617 3115
all 3116
imp 521 214
all 3118
ind 617
= 1 5
spec 523 1 993
mp 521 3122 993
refl 1
law 3124
subst 3121 1 51 3123 3125
spec 220 0 993
subst 214 51 1 3126 3127
intro 3128
gen 3129
mp 3119 3120 3130
= 163 861
imp 3132 83
all 3133
imp 3134 83
imp 3135 412
all 3136
all 3137
s 286
* 3139 5
s 3140
= 416 3141
imp 3142 83
all 3143
imp 3144 83
* 1 3141
+ 3146 106
= 17 3147
imp 3148 83
all 3149
imp 3150 83
imp 3151 83
imp 3145 3152
imp 3153 83
imp 3154 83
imp 3138 3155
imp 3156 83
imp 3157 83
imp 386 3158
imp 3159 83
imp 3160 83
all 3161
imp 3162 83
imp 3163 83
all 3164
imp 3165 83
= 5 227
imp 3167 83
imp 2534 3168
imp 3169 83
imp 3170 83
all 3171
imp 3172 83
imp 3166 3173
spec 489 5 993
spec 3174 1 3175
mp 444 3176 993
subst 3014 5 480 993 3016
= 210 222
imp 3179 83
all 3180
imp 3181 83
= 210 283
imp 3183 83
all 3184
imp 3185 83
= 210 291
imp 3187 83
all 3188
imp 3189 83
imp 214 3190
imp 3186 3191
spec 581 162 993
spec 3192 1 3193
spec 220 17 993
mp 3182 3194 3195
imp 2534 214
spec 3197 1 993
mp 479 3198 993
mp 214 3196 3199
subst 214 480 5 3178 3200
intro 3201
mp 481 993 993
intro 3203
intro 3204
mp 483 993 3205
intro 3206
dne 3207
mp 481 3202 3208
intro 3209
mp 479 993 993
intro 3211
intro 3212
mp 483 993 3213
intro 3214
dne 3215
mp 479 3210 3216
intro 3217
mp 484 3218 993
mp 561 993 3219
intro 3220
gen 3221
mp 486 3177 3222
intro 3223
dne 3224
intro 3225
gen 3226
intro 3227
gen 3228
mp 3117 3131 3229
mp 618 3113 3230
intro 3231
* 51 51
+ 3233 1
= 3234 69
imp 3235 83
all 3236
imp 3237 83
= 210 3233
imp 3239 83
all 3240
imp 3241 83
= 3234 5
imp 3243 83
all 3244
imp 3245 83
imp 3246 214
imp 3242 3247
spec 1065 3233 1066
spec 3248 59 3249
= 51 3233
= 51 1
imp 3252 214
spec 104 51 993
spec 3253 3233 3254
= 1 3233
spec 56 51 993
refl 3233
law 3258
subst 3256 3233 51 3257 3259
mp 3251 3255 3260
mp 3242 3250 3261
= 3234 142
imp 3263 83
all 3264
imp 3265 83
imp 214 3266
imp 702 3267
+ 3065 1
= 3269 2304
imp 3270 83
all 3271
imp 3272 83
imp 102 3273
imp 761 3274
all 3275
= 3269 142
imp 3277 83
all 3278
imp 3279 83
imp 102 3280
imp 702 3281
all 3282
all 3283
spec 151 51 993
spec 3284 5 3285
spec 3276 51 3286
spec 3268 1 3287
mp 561 3288 993
mp 214 3289 993
mp 3238 3262 3290
intro 3291
intro 3292
gen 3293
gen 3294
mp 582 3232 3295
intro 3296
* 283 17
+ 3298 1
= 3299 142
imp 3300 83
all 3301
imp 3302 83
= 563 3298
imp 3304 83
all 3305
imp 3306 83
* 285 106
s 3308
+ 3309 1
* 286 106
= 3310 3311
imp 3312 83
all 3313
imp 3314 83
+ 3311 1
= 3316 5
imp 3317 83
all 3318
imp 3319 83
= 3310 5
imp 3321 83
all 3322
imp 3323 83
imp 3320 3324
imp 3315 3325
* 387 121
s 3327
+ 3328 1
= 3329 17
imp 3330 83
all 3331
imp 3332 83
= 3329 5
imp 3334 83
all 3335
imp 3336 83
imp 102 3337
imp 3333 3338
all 3339
s 142
spec 119 3341 993
spec 3340 1008 3342
spec 3326 70 3343
+ 140 51
+ 3345 1
= 3346 3298
imp 3347 83
all 3348
imp 3349 83
= 563 3345
imp 3351 83
all 3352
imp 3353 83
+ 3308 51
= 3310 3355
imp 3356 83
all 3357
imp 3358 83
+ 3355 1
= 3360 5
imp 3361 83
all 3362
imp 3363 83
imp 3364 3324
imp 3359 3365
+ 142 51
spec 3340 3367 3342
spec 3366 1008 3368
= 3341 3367
= 562 1
imp 3371 3324
spec 104 3341 993
spec 3372 3367 3373
* 5 106
+ 51 3375
= 1 3345
= 3345 1
+ 3375 51
* 17 121
+ 3380 1
+ 1 3380
= 3381 3382
spec 15 3375 993
spec 3383 51 3384
= 3345 1367
* 121 1
* 1 121
= 3387 3388
spec 66 106 993
spec 3389 5 3390
refl 3367
law 3392
subst 3386 142 3375 3391 3393
subst 3378 3379 3376 3385 3394
subst 3377 3367 3376 3395 3393
s 3375
+ 3380 51
= 1 3398
= 3398 1
+ 3375 0
s 3401
+ 3380 0
s 3403
= 3404 187
add0 3375
law 3406
refl 3402
law 3408
subst 3405 3401 3375 3407 3409
addS 3375 0
law 3411
subst 3400 3402 3397 3410 3412
refl 3379
law 3414
subst 3399 3379 3397 3413 3415
= 562 187
refl 3341
law 3418
subst 3417 142 3375 3391 3419
subst 3371 3397 3379 3416 3420
subst 3371 3379 3376 3385 3421
subst 3371 3376 3367 3396 3422
mp 3370 3374 3423
mp 3354 3369 3424
+ 140 17
+ 3426 1
= 3427 3298
imp 3428 83
all 3429
imp 3430 83
= 3346 3426
imp 3432 83
all 3433
imp 3434 83
+ 3308 106
= 3360 3436
imp 3437 83
all 3438
imp 3439 83
+ 3436 1
= 3441 5
imp 3442 83
all 3443
imp 3444 83
imp 3445 3364
imp 3440 3446
+ 3327 51
+ 3448 1
= 3449 17
imp 3450 83
all 3451
imp 3452 83
= 3449 5
imp 3454 83
all 3455
imp 3456 83
imp 102 3457
imp 3453 3458
all 3459
+ 142 5
spec 119 3367 993
spec 3460 3461 3462
spec 3447 1008 3463
= 141 140
imp 3465 83
all 3466
imp 3467 83
+ 3308 1
= 3469 3308
imp 3470 83
all 3471
imp 3472 83
+ 3308 5
= 3360 3474
imp 3475 83
all 3476
imp 3477 83
imp 214 3478
imp 3473 3479
+ 3327 1
= 3481 3327
imp 3482 83
all 3483
imp 3484 83
+ 3327 17
+ 3486 1
+ 3327 5
= 3487 3488
imp 3489 83
all 3490
imp 3491 83
imp 102 3492
imp 3485 3493
all 3494
* 445 285
+ 3496 1
= 3497 106
imp 3498 83
all 3499
imp 3500 83
+ 3496 17
+ 3502 1
= 3503 129
imp 3504 83
all 3505
imp 3506 83
imp 102 3507
imp 3501 3508
all 3509
all 3510
spec 138 142 993
spec 3511 142 3512
spec 3495 51 3513
spec 3480 5 3514
spec 86 142 993
mp 3468 3515 3516
mp 561 3517 993
mp 3435 3464 3518
= 3461 1008
= 3426 1
imp 3521 3445
spec 104 3461 993
spec 3522 1008 3523
+ 5 3375
= 1 3298
= 3298 1
* 1308 5
+ 51 121
* 3529 17
= 3530 1
+ 372 142
+ 3065 140
= 3533 1
+ 5 142
+ 17 140
= 3536 25
refl 3535
law 3538
subst 3537 142 3375 3391 3539
+ 1 140
= 3533 3541
spec 56 5 993
refl 3532
law 3544
subst 3542 372 5 3543 3545
subst 3534 3535 3525 3540 3546
* 3529 1
+ 55 3387
= 3548 3549
spec 2385 106 2386
spec 3550 5 3551
subst 3531 3532 3525 3547 3552
= 3298 2367
= 283 1
= 1 1318
= 1318 1
+ 121 0
s 3558
= 3559 187
add0 106
law 3561
refl 2869
law 3563
subst 3560 2868 106 3562 3564
addS 106 0
law 3566
subst 3557 2869 222 3565 3567
refl 1316
law 3569
subst 3556 1316 222 3568 3570
subst 3555 1316 1308 1324 3571
refl 1008
law 3573
subst 3554 222 1308 3572 3574
subst 3527 3528 3525 3553 3575
subst 3526 1008 3525 3576 3574
+ 3375 5
spec 3383 5 3384
= 3426 42
refl 3461
law 3581
subst 3580 142 3375 3391 3582
subst 3521 3578 3525 3579 3583
subst 3521 3525 1008 3577 3584
mp 3520 3524 3585
mp 3431 3519 3586
mp 3350 3425 3587
mp 3307 3344 3588
= 769 121
imp 3590 83
all 3591
imp 3592 83
= 3316 2304
imp 3594 83
all 3595
imp 3596 83
imp 115 3597
imp 3593 3598
= 1643 285
imp 3600 83
all 3601
imp 3602 83
* 388 17
+ 3604 1
* 285 5
= 3605 3606
imp 3607 83
all 3608
imp 3609 83
imp 102 3610
imp 3603 3611
all 3612
+ 861 1
= 3614 106
imp 3615 83
all 3616
imp 3617 83
* 861 17
+ 3619 1
= 3620 142
imp 3621 83
all 3622
imp 3623 83
imp 102 3624
imp 3618 3625
all 3626
all 3627
spec 151 222 993
spec 3628 17 3629
spec 3613 5 3630
spec 3599 1 3631
mp 557 3632 993
mp 102 3633 993
mp 3303 3589 3634
intro 3635
intro 3636
intro 3637
gen 3638
gen 3639
gen 3640
gen 3641
mp 574 3297 3642
intro 3643
= 284 3141
imp 3645 83
all 3646
imp 3647 83
+ 3146 121
= 17 3649
imp 3650 83
all 3651
imp 3652 83
imp 3653 83
imp 3648 3654
imp 3655 83
imp 3656 83
imp 3138 3657
imp 3658 83
imp 3659 83
imp 386 3660
imp 3661 83
imp 3662 83
all 3663
imp 3664 83
imp 3665 83
all 3666
imp 3667 83
imp 3166 98
imp 3668 3669
all 3670
all 3671
imp 552 3672
all 3673
= 284 373
imp 3675 83
all 3676
imp 3677 83
+ 378 121
= 17 3679
imp 3680 83
all 3681
imp 3682 83
imp 3683 83
imp 3678 3684
imp 3685 83
imp 3686 83
imp 497 3687
imp 3688 83
imp 3689 83
imp 386 3690
imp 3691 83
imp 3692 83
all 3693
imp 3694 83
imp 3695 83
all 3696
imp 3697 83
imp 521 98
imp 3698 3699
all 3700
all 3701
ind 552
spec 523 5 993
mp 3698 3704 993
subst 2251 51 1 3126 3705
intro 3706
intro 3707
gen 3708
gen 3709
mp 3702 3703 3710
= 17 227
imp 3712 83
imp 2534 3713
imp 3714 83
imp 3715 83
all 3716
= 163 1679
imp 3718 83
all 3719
imp 3720 83
imp 3721 412
all 3722
all 3723
s 388
* 3725 5
s 3726
= 416 3727
imp 3728 83
all 3729
imp 3730 83
* 1 3727
+ 3732 106
= 17 3733
imp 3734 83
all 3735
imp 3736 83
imp 3737 83
imp 3731 3738
imp 3739 83
imp 3740 83
imp 3724 3741
imp 3742 83
imp 3743 83
imp 386 3744
imp 3745 83
imp 3746 83
all 3747
imp 3748 83
imp 3749 83
all 3750
imp 3751 83
= 5 294
imp 3753 83
imp 2560 3754
imp 3755 83
imp 3756 83
all 3757
imp 3758 83
imp 3752 3759
spec 489 17 993
spec 3760 5 3761
mp 3668 3762 993
= 17 294
imp 3764 83
imp 2560 3765
imp 3766 83
imp 3767 83
all 3768
= 284 3727
imp 3770 83
all 3771
imp 3772 83
+ 3732 121
= 17 3774
imp 3775 83
all 3776
imp 3777 83
imp 3778 83
imp 3773 3779
imp 3780 83
imp 3781 83
imp 3724 3782
imp 3783 83
imp 3784 83
imp 386 3785
imp 3786 83
imp 3787 83
all 3788
imp 3789 83
imp 3790 83
all 3791
imp 3792 83
s 797
= 163 3794
imp 3795 83
all 3796
imp 3797 83
imp 3798 412
all 3799
all 3800
s 861
* 3802 5
s 3803
= 416 3804
imp 3805 83
all 3806
imp 3807 83
* 1 3804
+ 3809 106
= 17 3810
imp 3811 83
all 3812
imp 3813 83
imp 3814 83
imp 3808 3815
imp 3816 83
imp 3817 83
imp 3801 3818
imp 3819 83
imp 3820 83
imp 386 3821
imp 3822 83
imp 3823 83
all 3824
imp 3825 83
imp 3826 83
all 3827
imp 3828 83
* 286 1
= 5 3830
imp 3831 83
imp 1706 3832
imp 3833 83
imp 3834 83
all 3835
imp 3836 83
imp 3829 3837
spec 489 106 993
spec 3838 5 3839
mp 3793 3840 993
= 106 17
= 121 1
* 286 17
= 3844 1
mp 3764 993 993
intro 3846
intro 3847
mp 3766 993 3848
intro 3849
dne 3850
subst 1520 17 294 3851 1522
= 3844 3830
= 769 1681
imp 3854 83
all 3855
imp 3856 83
+ 1686 285
= 17 3858
imp 3859 83
all 3860
imp 3861 83
imp 3862 83
imp 3857 3863
imp 3864 83
imp 3865 83
imp 1678 3866
imp 3867 83
imp 3868 83
imp 386 3869
imp 3870 83
imp 3871 83
all 3872
imp 3873 83
imp 3874 83
all 3875
imp 3876 83
imp 1706 2251
imp 3877 3878
= 163 942
imp 3880 83
all 3881
imp 3882 83
imp 3883 412
all 3884
all 3885
* 3794 5
s 3887
= 284 3888
imp 3889 83
all 3890
imp 3891 83
* 1 3888
+ 3893 121
= 17 3894
imp 3895 83
all 3896
imp 3897 83
imp 3898 83
imp 3892 3899
imp 3900 83
imp 3901 83
imp 3886 3902
imp 3903 83
imp 3904 83
imp 386 3905
imp 3906 83
imp 3907 83
all 3908
imp 3909 83
imp 3910 83
all 3911
imp 3912 83
= 416 3888
imp 3914 83
all 3915
imp 3916 83
+ 3893 106
= 17 3918
imp 3919 83
all 3920
imp 3921 83
imp 3922 83
imp 3917 3923
imp 3924 83
imp 3925 83
imp 3886 3926
imp 3927 83
imp 3928 83
imp 386 3929
imp 3930 83
imp 3931 83
all 3932
imp 3933 83
imp 3934 83
all 3935
imp 3936 83
imp 3937 98
imp 3913 3938
all 3939
spec 3940 5 993
spec 3879 1 3941
= 106 291
imp 3943 83
imp 888 3944
mp 888 993 993
intro 3946
intro 3947
mp 3945 993 3948
intro 3949
dne 3950
mp 888 3942 3951
mp 2560 993 993
intro 3953
intro 3954
mp 3766 993 3955
intro 3956
dne 3957
mp 2560 3952 3958
refl 291
law 3960
subst 3853 5 1 3959 3961
subst 3845 294 17 3852 3962
mp 3943 993 993
intro 3964
intro 3965
mp 3945 993 3966
intro 3967
dne 3968
subst 3843 291 17 3963 3969
mp 3842 993 3970
intro 3971
gen 3972
mp 3769 3841 3973
intro 3974
dne 3975
mp 37 993 3976
intro 3977
gen 3978
mp 3717 3763 3979
intro 3980
dne 3981
intro 3982
intro 3983
gen 3984
gen 3985
intro 3986
gen 3987
mp 3674 3711 3988
mp 553 3644 3989
intro 3990
= 5 51
= 17 51
= 284 3066
imp 3994 83
all 3995
imp 3996 83
* 1 3066
+ 3998 121
= 106 3999
imp 4000 83
all 4001
imp 4002 83
imp 4003 83
imp 3997 4004
imp 4005 83
= 7 3066
imp 4007 83
all 4008
imp 4009 83
+ 3998 5
= 106 4011
imp 4012 83
all 4013
imp 4014 83
imp 4015 83
imp 4010 4016
imp 4017 83
= 106 1
imp 4018 4019
imp 4006 4020
* 51 106
s 4022
= 163 4023
imp 4024 83
all 4025
imp 4026 83
* 1 4023
+ 4028 17
= 121 4029
imp 4030 83
all 4031
imp 4032 83
imp 4033 83
imp 4027 4034
imp 4035 83
= 7 4023
imp 4037 83
all 4038
imp 4039 83
+ 4028 5
= 121 4041
imp 4042 83
all 4043
imp 4044 83
imp 4045 83
imp 4040 4046
imp 4047 83
imp 4048 98
imp 4036 4049
all 4050
= 387 343
imp 4052 83
all 4053
imp 4054 83
imp 4055 83
imp 341 4056
imp 4057 83
= 387 355
imp 4059 83
all 4060
imp 4061 83
imp 4062 83
imp 354 4063
imp 4064 83
imp 4065 98
imp 4058 4066
all 4067
all 4068
all 4069
spec 368 5 993
spec 4070 1 4071
spec 366 0 4072
spec 4051 17 4073
spec 4021 51 4074
mp 509 4075 993
mp 386 4076 993
intro 4077
mp 509 993 993
intro 4079
intro 4080
mp 511 993 4081
intro 4082
dne 4083
mp 509 4078 4084
intro 4085
mp 497 993 993
intro 4087
intro 4088
mp 511 993 4089
intro 4090
dne 4091
mp 497 4086 4092
intro 4093
mp 512 993 993
intro 4095
intro 4096
mp 514 993 4097
intro 4098
dne 4099
mp 512 4094 4100
intro 4101
mp 386 993 993
intro 4103
intro 4104
mp 514 993 4105
intro 4106
dne 4107
mp 386 4102 4108
intro 4109
mp 515 4110 993
mp 3993 993 4111
intro 4112
gen 4113
mp 517 993 4114
intro 4115
dne 4116
mp 3992 993 4117
intro 4118
gen 4119
mp 520 993 4120
intro 4121
dne 4122
intro 4123
gen 4124
mp 524 3991 4125
intro 4126
imp 3717 83
= 106 294
imp 4129 83
imp 2560 4130
imp 4131 83
imp 4132 83
all 4133
imp 4134 83
s 3844
= 7 4136
imp 4137 83
all 4138
imp 4139 83
* 1 4136
+ 4141 5
= 106 4142
imp 4143 83
all 4144
imp 4145 83
imp 4146 83
imp 4140 4147
imp 4148 83
imp 4149 83
all 4150
= 285 257
imp 4152 83
all 4153
imp 4154 83
imp 4155 83
imp 246 4156
imp 4157 83
imp 4158 83
all 4159
imp 4160 83
all 4161
spec 274 5 993
spec 4162 1 4163
spec 272 106 4164
= 121 3830
imp 4166 83
imp 1706 4167
imp 4168 83
imp 4169 83
all 4170
imp 4171 83
spec 4170 1 993
= 121 379
imp 4174 83
all 4175
imp 4176 83
imp 4177 83
imp 377 4178
imp 4179 83
= 387 257
imp 4181 83
all 4182
imp 4183 83
imp 4184 83
imp 246 4185
imp 4186 83
= 387 404
imp 4188 83
all 4189
imp 4190 83
imp 4191 83
imp 402 4192
imp 4193 83
imp 4187 4194
imp 765 4195
all 4196
all 4197
= 163 771
imp 4199 83
all 4200
imp 4201 83
+ 776 17
= 121 4203
imp 4204 83
all 4205
imp 4206 83
imp 4207 83
imp 4202 4208
imp 4209 83
imp 4210 83
imp 4198 4211
imp 4212 83
imp 4213 83
imp 4180 4214
imp 4215 83
imp 4216 83
all 4217
imp 4218 83
spec 2558 17 993
= 371 3066
imp 4221 83
all 4222
imp 4223 83
+ 3998 51
= 106 4225
imp 4226 83
all 4227
imp 4228 83
imp 4229 83
imp 4224 4230
imp 4231 83
* 162 121
s 4233
= 7 4234
imp 4235 83
all 4236
imp 4237 83
* 1 4234
+ 4239 5
= 285 4240
imp 4241 83
all 4242
imp 4243 83
imp 4244 83
imp 4238 4245
imp 4246 83
* 396 121
s 4248
= 395 4249
imp 4250 83
all 4251
imp 4252 83
* 1 4249
+ 4254 393
= 285 4255
imp 4256 83
all 4257
imp 4258 83
imp 4259 83
imp 4253 4260
imp 4261 83
imp 4247 4262
imp 449 4263
all 4264
all 4265
imp 4266 4150
imp 4267 83
imp 4268 83
imp 4232 4269
imp 4270 83
spec 4217 5 993
mp 4232 993 993
= 416 1679
imp 4274 83
all 4275
imp 4276 83
* 222 285
s 4278
= 7 4279
imp 4280 83
all 4281
imp 4282 83
* 1 4279
+ 4284 5
= 387 4285
imp 4286 83
all 4287
imp 4288 83
imp 4289 83
imp 4283 4290
imp 4291 83
+ 1009 1
* 2058 285
s 4294
= 4293 4295
imp 4296 83
all 4297
imp 4298 83
* 1 4295
+ 4300 1008
= 387 4301
imp 4302 83
all 4303
imp 4304 83
imp 4305 83
imp 4299 4306
imp 4307 83
imp 4292 4308
imp 4277 4309
* 162 387
s 4311
= 7 4312
imp 4313 83
all 4314
imp 4315 83
* 1 4312
+ 4317 5
= 445 4318
imp 4319 83
all 4320
imp 4321 83
imp 4322 83
imp 4316 4323
imp 4324 83
* 396 387
s 4326
= 395 4327
imp 4328 83
all 4329
imp 4330 83
* 1 4327
+ 4332 393
= 445 4333
imp 4334 83
all 4335
imp 4336 83
imp 4337 83
imp 4331 4338
imp 4339 83
imp 4325 4340
imp 3798 4341
all 4342
spec 4343 5 993
spec 4310 1 4344
+ 445 1
= 4346 861
imp 4347 83
all 4348
imp 4349 83
= 416 627
imp 4351 83
all 4352
imp 4353 83
+ 627 1
= 4355 5
imp 4356 83
all 4357
imp 4358 83
imp 4359 1963
imp 4354 4360
spec 2016 387 2017
spec 4361 388 4362
mp 449 4363 993
spec 96 387 993
mp 4350 4364 4365
mp 3135 4345 4366
mp 4247 4367 993
intro 4368
intro 4369
gen 4370
gen 4371
mp 4266 993 4372
mp 4149 4373 993
intro 4374
mp 4268 4273 4375
intro 4376
mp 4271 4272 4377
intro 4378
mp 4219 4220 4379
intro 4380
mp 2560 993 4381
+ 454 1
* 3139 17
s 4384
= 4383 4385
imp 4386 83
all 4387
imp 4388 83
* 1 4385
+ 4390 453
= 106 4391
imp 4392 83
all 4393
imp 4394 83
imp 4395 83
imp 4389 4396
imp 4397 83
= 284 4385
imp 4399 83
all 4400
imp 4401 83
+ 4390 121
= 106 4403
imp 4404 83
all 4405
imp 4406 83
imp 4407 83
imp 4402 4408
imp 4409 83
* 3725 106
s 4411
= 769 4412
imp 4413 83
all 4414
imp 4415 83
* 1 4412
+ 4417 285
= 121 4418
imp 4419 83
all 4420
imp 4421 83
imp 4422 83
imp 4416 4423
imp 4424 83
= 7 4412
imp 4426 83
all 4427
imp 4428 83
+ 4417 5
= 121 4430
imp 4431 83
all 4432
imp 4433 83
imp 4434 83
imp 4429 4435
imp 4436 83
imp 4437 3843
imp 4425 4438
* 3802 121
s 4440
= 163 4441
imp 4442 83
all 4443
imp 4444 83
* 1 4441
+ 4446 17
= 285 4447
imp 4448 83
all 4449
imp 4450 83
imp 4451 83
imp 4445 4452
imp 4453 83
= 7 4441
imp 4455 83
all 4456
imp 4457 83
+ 4446 5
= 285 4459
imp 4460 83
all 4461
imp 4462 83
imp 4463 83
imp 4458 4464
imp 4465 83
imp 4466 98
imp 4454 4467
all 4468
= 163 4279
imp 4470 83
all 4471
imp 4472 83
+ 4284 17
= 387 4474
imp 4475 83
all 4476
imp 4477 83
imp 4478 83
imp 4473 4479
imp 4480 83
imp 4292 98
imp 4481 4482
all 4483
all 4484
= 445 343
imp 4486 83
all 4487
imp 4488 83
imp 4489 83
imp 341 4490
imp 4491 83
= 445 355
imp 4493 83
all 4494
imp 4495 83
imp 4496 83
imp 354 4497
imp 4498 83
imp 4499 98
imp 4492 4500
all 4501
all 4502
all 4503
spec 368 17 993
spec 4504 5 4505
spec 4485 283 4506
spec 4469 106 4507
spec 4439 294 4508
mp 4410 4509 993
= 769 286
imp 4511 83
all 4512
imp 4513 83
= 1643 388
imp 4515 83
all 4516
imp 4517 83
* 388 106
s 4519
= 7 4520
imp 4521 83
all 4522
imp 4523 83
* 1 4520
+ 4525 5
= 121 4526
imp 4527 83
all 4528
imp 4529 83
imp 4530 83
imp 4524 4531
imp 4532 83
+ 771 1
= 4534 4412
imp 4535 83
all 4536
imp 4537 83
+ 4417 770
= 121 4539
imp 4540 83
all 4541
imp 4542 83
imp 4543 83
imp 4538 4544
imp 4545 83
imp 4533 4546
imp 4518 4547
imp 3135 4263
all 4549
spec 4550 121 993
spec 4548 1 4551
spec 86 283 993
mp 4514 4552 4553
mp 4149 4554 993
mp 4398 4510 4555
mp 4129 4382 4556
intro 4557
mp 4132 4173 4558
intro 4559
mp 4172 993 4560
intro 4561
gen 4562
mp 4151 4165 4563
intro 4564
dne 4565
intro 4566
mp 432 993 993
intro 4568
intro 4569
mp 434 993 4570
intro 4571
dne 4572
mp 432 4567 4573
intro 4574
mp 415 993 993
intro 4576
intro 4577
mp 434 993 4578
intro 4579
dne 4580
mp 415 4575 4581
intro 4582
mp 435 993 993
intro 4584
intro 4585
mp 437 993 4586
intro 4587
dne 4588
mp 435 4583 4589
intro 4590
mp 437 993 4105
intro 4592
dne 4593
mp 386 4591 4594
intro 4595
mp 438 4596 993
mp 4135 993 4597
intro 4598
gen 4599
mp 440 993 4600
intro 4601
dne 4602
mp 4128 993 4603
intro 4604
gen 4605
mp 443 993 4606
intro 4607
dne 4608
intro 4609
gen 4610
gen 4611
mp 490 4127 4612
intro 4613
* 337 1
+ 4615 5
= 4616 285
imp 4617 83
all 4618
imp 4619 83
imp 4620 83
imp 354 4621
imp 4622 83
+ 4615 17
= 4624 285
imp 4625 83
all 4626
imp 4627 83
imp 4628 83
imp 341 4629
imp 4630 83
* 283 285
s 4632
= 416 4633
imp 4634 83
all 4635
imp 4636 83
* 4633 1
+ 4638 106
= 4639 387
imp 4640 83
all 4641
imp 4642 83
imp 4643 83
imp 4637 4644
imp 4645 83
= 7 4633
imp 4647 83
all 4648
imp 4649 83
+ 4638 5
= 4651 387
imp 4652 83
all 4653
imp 4654 83
imp 4655 83
imp 4650 4656
imp 4657 83
imp 4658 2251
imp 4646 4659
* 286 387
s 4661
= 163 4662
imp 4663 83
all 4664
imp 4665 83
* 4662 1
+ 4667 17
= 4668 445
imp 4669 83
all 4670
imp 4671 83
imp 4672 83
imp 4666 4673
imp 4674 83
= 7 4662
imp 4676 83
all 4677
imp 4678 83
+ 4667 5
= 4680 445
imp 4681 83
all 4682
imp 4683 83
imp 4684 83
imp 4679 4685
imp 4686 83
imp 4687 98
imp 4675 4688
all 4689
= 310 627
imp 4691 83
all 4692
imp 4693 83
imp 4694 83
imp 309 4695
imp 4696 83
= 228 627
imp 4698 83
all 4699
imp 4700 83
imp 4701 83
imp 226 4702
imp 4703 83
imp 4704 98
imp 4697 4705
all 4706
all 4707
spec 329 121 993
spec 4708 241 4709
spec 4690 5 4710
spec 4660 1 4711
* 1 4633
+ 4713 5
= 387 4714
imp 4715 83
all 4716
imp 4717 83
imp 4718 83
imp 4650 4719
imp 4720 83
imp 4721 4658
* 4312 1
+ 4723 5
= 4724 445
imp 4725 83
all 4726
imp 4727 83
imp 4728 83
imp 4316 4729
imp 4730 83
imp 4325 4731
all 4732
= 627 257
imp 4734 83
all 4735
imp 4736 83
imp 4737 83
imp 246 4738
imp 4739 83
= 248 627
imp 4741 83
all 4742
imp 4743 83
imp 4744 83
imp 246 4745
imp 4746 83
imp 4740 4747
all 4748
all 4749
spec 334 121 993
spec 4750 106 4751
spec 4733 17 4752
spec 4722 5 4753
mp 350 4754 993
mp 4631 4712 4755
spec 4722 1 4753
mp 362 4757 993
mp 4623 4756 4758
intro 4759
intro 4760
gen 4761
gen 4762
gen 4763
gen 4764
gen 4765
mp 369 4614 4766
intro 4767
mp 246 993 993
intro 4769
intro 4770
mp 263 993 4771
intro 4772
dne 4773
mp 246 993 4774
mp 261 993 993
intro 4776
intro 4777
mp 263 993 4778
intro 4779
dne 4780
spec 4626 1 993
* 337 5
+ 4783 17
= 4784 1
= 1 285
refl 121
law 4787
subst 4786 121 257 993 4788
= 4784 42
= 4615 342
spec 66 242 993
spec 4791 1 4792
refl 248
law 4794
subst 4790 247 256 4793 4795
subst 4785 257 121 4789 4796
mp 249 4782 4797
intro 4798
mp 4628 993 4799
intro 4800
gen 4801
mp 260 4781 4802
intro 4803
dne 4804
mp 252 4775 4805
intro 4806
intro 4807
gen 4808
gen 4809
gen 4810
gen 4811
mp 335 4768 4812
intro 4813
imp 296 83
all 4815
+ 291 17
= 292 4817
= 1321 1268
= 121 106
imp 4819 4820
= 2998 13
= 285 5
imp 4822 4823
all 4824
spec 46 106 993
spec 4825 17 4826
spec 4821 291 4827
+ 3844 121
= 4829 1
= 387 1
+ 3830 106
+ 3844 106
= 4832 4833
= 8 106
imp 4835 83
all 4836
imp 4837 83
imp 4838 2251
imp 115 4839
spec 208 5 993
spec 4840 1 4841
= 416 286
imp 4843 83
all 4844
imp 4845 83
= 284 388
imp 4847 83
all 4848
imp 4849 83
+ 453 106
= 4851 387
+ 3830 121
= 4853 387
imp 4854 198
imp 4852 4855
imp 4850 4856
= 769 861
imp 4858 83
all 4859
imp 4860 83
+ 770 121
= 4862 445
* 388 1
+ 4864 285
= 4865 445
imp 4866 198
imp 4863 4867
imp 4861 4868
all 4869
= 1643 1679
imp 4871 83
all 4872
imp 4873 83
+ 862 285
= 4875 627
* 861 1
+ 4877 17
= 4878 627
imp 4879 198
imp 4876 4880
imp 4874 4881
all 4882
all 4883
= 284 3794
imp 4885 83
all 4886
imp 4887 83
+ 1680 106
= 4889 797
* 1679 1
+ 4891 17
= 4892 797
imp 4893 198
imp 4890 4894
imp 4888 4895
all 4896
all 4897
all 4898
= 292 889
= 295 889
imp 4901 198
imp 4900 4902
imp 290 4903
all 4904
all 4905
all 4906
all 4907
spec 304 285 993
spec 4908 121 4909
spec 4899 17 4910
spec 4884 106 4911
spec 4870 1 4912
spec 4857 5 4913
mp 4846 4914 993
mp 296 4915 993
mp 293 4916 993
mp 102 4842 4917
= 769 388
imp 4919 83
all 4920
imp 4921 83
= 4829 387
= 4832 387
imp 4924 4838
imp 4923 4925
imp 4922 4926
= 1643 861
imp 4928 83
all 4929
imp 4930 83
+ 770 285
= 4932 445
+ 4864 121
= 4934 445
imp 4935 198
imp 4933 4936
imp 4931 4937
all 4938
= 3614 1679
imp 4940 83
all 4941
imp 4942 83
+ 862 387
= 4944 627
imp 4945 4880
imp 4943 4946
all 4947
all 4948
spec 4899 106 4910
spec 4949 17 4950
spec 4939 5 4951
spec 4927 1 4952
mp 290 4953 993
mp 293 4954 993
mp 296 4955 993
mp 198 4918 4956
subst 3014 5 1 4957 3016
subst 3121 1 5 4958 3125
refl 4817
law 4960
subst 4834 5 1 4959 4961
= 1 4851
refl 295
law 4964
subst 4963 295 285 993 4965
subst 4831 295 4817 4962 4966
subst 4830 285 4817 4967 993
mp 4818 4828 4968
mp 3842 993 4969
intro 4970
gen 4971
mp 4816 993 4972
intro 4973
dne 4974
mp 37 993 4975
intro 4976
gen 4977
mp 313 993 4978
intro 4979
dne 4980
intro 4981
mp 321 993 993
intro 4983
intro 4984
mp 323 993 4985
intro 4986
dne 4987
mp 321 4982 4988
intro 4989
mp 226 993 993
intro 4991
intro 4992
mp 323 993 4993
intro 4994
dne 4995
mp 226 4990 4996
intro 4997
mp 324 4998 993
intro 4999
mp 314 993 993
intro 5001
intro 5002
mp 316 993 5003
intro 5004
dne 5005
mp 314 5000 5006
intro 5007
mp 309 993 993
intro 5009
intro 5010
mp 316 993 5011
intro 5012
dne 5013
mp 309 5008 5014
intro 5015
mp 317 5016 993
intro 5017
intro 5018
gen 5019
gen 5020
gen 5021
gen 5022
mp 330 4814 5023
intro 5024
s 4829
+ 5026 1
= 5027 4829
imp 5028 83
all 5029
imp 5030 83
spec 175 292 993
+ 4851 1
= 5033 4829
imp 5034 83
all 5035
imp 5036 83
= 5027 4851
imp 5038 83
all 5039
imp 5040 83
+ 4519 285
s 5042
+ 5043 1
+ 3604 121
= 5044 5045
imp 5046 83
all 5047
imp 5048 83
+ 5045 1
= 5050 5
imp 5051 83
all 5052
imp 5053 83
= 5044 5
imp 5055 83
all 5056
imp 5057 83
imp 5054 5058
imp 5049 5059
* 861 121
+ 5061 387
s 5062
+ 5063 1
= 5064 17
imp 5065 83
all 5066
imp 5067 83
= 5064 5
imp 5069 83
all 5070
imp 5071 83
imp 102 5072
imp 5068 5073
all 5074
s 292
spec 119 5076 993
spec 5075 295 5077
spec 5060 292 5078
+ 3844 286
+ 5080 1
= 5081 4851
imp 5082 83
all 5083
imp 5084 83
= 5027 5080
imp 5086 83
all 5087
imp 5088 83
+ 4519 388
= 5044 5090
imp 5091 83
all 5092
imp 5093 83
+ 5090 1
= 5095 5
imp 5096 83
all 5097
imp 5098 83
imp 5099 5058
imp 5094 5100
+ 291 283
spec 5075 5102 5077
spec 5101 295 5103
+ 3844 283
+ 5105 1
= 5106 5080
imp 5107 83
all 5108
imp 5109 83
= 5027 5105
imp 5111 83
all 5112
imp 5113 83
+ 4519 286
= 5044 5115
imp 5116 83
all 5117
imp 5118 83
+ 5115 1
= 5120 5
imp 5121 83
all 5122
imp 5123 83
imp 5124 5058
imp 5119 5125
+ 291 222
spec 5075 5127 5077
spec 5126 5102 5128
= 5076 5127
= 5026 1
imp 5131 5058
spec 104 5076 993
spec 5132 5127 5133
= 1 5105
addS 291 106
law 5136
refl 5127
law 5138
subst 5135 5127 5076 5137 5139
mp 5130 5134 5140
mp 5114 5129 5141
+ 3844 1
= 5143 3844
imp 5144 83
all 5145
imp 5146 83
+ 4519 1
= 5148 4519
imp 5149 83
all 5150
imp 5151 83
= 769 5
imp 5153 83
all 5154
imp 5155 83
+ 4519 5
= 5120 5157
imp 5158 83
all 5159
imp 5160 83
imp 5156 5161
imp 5152 5162
+ 5061 1
= 5164 5061
imp 5165 83
all 5166
imp 5167 83
+ 5061 17
+ 5169 1
+ 5061 5
= 5170 5171
imp 5172 83
all 5173
imp 5174 83
imp 102 5175
imp 5168 5176
all 5177
* 1679 285
+ 5179 1
= 5180 106
imp 5181 83
all 5182
imp 5183 83
+ 5179 17
+ 5185 1
= 5186 129
imp 5187 83
all 5188
imp 5189 83
imp 102 5190
imp 5184 5191
all 5192
all 5193
spec 138 291 993
spec 5194 291 5195
spec 5178 222 5196
spec 5163 283 5197
spec 86 291 993
mp 5147 5198 5199
mp 290 5200 993
mp 5110 5142 5201
mp 5089 5104 5202
+ 453 1
= 5204 4851
imp 5205 83
all 5206
imp 5207 83
= 5081 453
imp 5209 83
all 5210
imp 5211 83
= 5095 3604
imp 5213 83
all 5214
imp 5215 83
= 3605 5
imp 5217 83
all 5218
imp 5219 83
imp 5220 5099
imp 5216 5221
+ 5061 861
+ 5223 1
= 5224 17
imp 5225 83
all 5226
imp 5227 83
= 5224 5
imp 5229 83
all 5230
imp 5231 83
imp 102 5232
imp 5228 5233
all 5234
spec 119 5102 993
spec 5235 294 5236
spec 5222 295 5237
* 286 162
+ 5239 1
= 5240 453
imp 5241 83
all 5242
imp 5243 83
= 5081 5239
imp 5245 83
all 5246
imp 5247 83
* 388 222
= 5095 5249
imp 5250 83
all 5251
imp 5252 83
+ 5249 1
= 5254 5
imp 5255 83
all 5256
imp 5257 83
imp 5258 5099
imp 5253 5259
* 283 6
spec 5235 5261 5236
spec 5260 294 5262
= 5102 5261
= 5080 1
imp 5265 5099
spec 104 5102 993
spec 5266 5261 5267
= 1 5239
mulS 283 5
law 5270
refl 5261
law 5272
subst 5269 5261 5102 5271 5273
mp 5264 5268 5274
mp 5248 5263 5275
= 5254 770
imp 5277 83
all 5278
imp 5279 83
imp 1963 5280
imp 4518 5281
= 3614 861
imp 5283 83
all 5284
imp 5285 83
= 3620 862
imp 5287 83
all 5288
imp 5289 83
imp 102 5290
imp 5286 5291
all 5292
+ 1679 1
= 5294 106
imp 5295 83
all 5296
imp 5297 83
* 1679 17
+ 5299 1
= 5300 142
imp 5301 83
all 5302
imp 5303 83
imp 102 5304
imp 5298 5305
all 5306
all 5307
spec 151 283 993
spec 5308 283 5309
spec 5293 6 5310
spec 5282 1 5311
mp 4514 5312 4553
mp 180 5313 993
mp 5244 5276 5314
mp 5212 5238 5315
= 295 295
spec 5206 17 993
mp 5317 5318 4965
intro 5319
mp 5208 5316 5320
mp 5085 5203 5321
mp 5041 5079 5322
= 295 292
= 4851 1
imp 5325 5054
spec 104 295 993
spec 5326 292 5327
= 1 4829
refl 292
law 5330
subst 5329 292 285 993 5331
subst 5325 285 292 5332 993
mp 5324 5328 5333
mp 5037 5323 5334
mp 5031 5032 5335
intro 5336
imp 198 83
spec 281 1 993
spec 280 5 5339
mp 5338 5340 993
mp 180 5337 5341
intro 5342
dne 5343
intro 5344
intro 5345
intro 5346
gen 5347
gen 5348
gen 5349
gen 5350
gen 5351
gen 5352
mp 305 5025 5353
intro 5354
imp 3121 83
spec 204 1 993
spec 203 5 5357
imp 115 83
imp 5359 4838
spec 200 5 993
spec 5360 1 5361
mp 194 5362 993
mp 198 5358 5363
spec 2252 1 2253
subst 3121 1 5 993 3125
mp 98 5365 5366
mp 102 993 5367
intro 5368
mp 5356 5364 5369
intro 5370
gen 5371
gen 5372
mp 282 5355 5373
intro 5374
imp 255 83
all 5376
= 4616 17
imp 5378 83
all 5379
imp 5380 83
imp 5381 83
imp 354 5382
imp 5383 83
imp 5384 83
all 5385
imp 5386 83
* 187 5
spec 239 5388 993
spec 5387 17 5389
imp 362 83
all 5391
imp 5392 83
spec 5391 1 993
imp 4623 362
* 162 285
s 5396
= 7 5397
imp 5398 83
all 5399
imp 5400 83
* 5397 1
+ 5402 5
= 5403 387
imp 5404 83
all 5405
imp 5406 83
imp 5407 83
imp 5401 5408
imp 5409 83
* 1 5397
+ 5411 5
= 387 5412
imp 5413 83
all 5414
imp 5415 83
imp 5416 83
imp 5401 5417
imp 5418 83
imp 5410 5419
all 5420
= 248 445
imp 5422 83
all 5423
imp 5424 83
imp 5425 83
imp 246 5426
imp 5427 83
= 445 257
imp 5429 83
all 5430
imp 5431 83
imp 5432 83
imp 246 5433
imp 5434 83
imp 5428 5435
all 5436
all 5437
spec 268 106 993
spec 5438 17 5439
spec 5421 5 5440
spec 5395 1 5441
mp 255 5442 993
mp 264 5394 5443
intro 5444
mp 5393 993 5445
intro 5446
gen 5447
mp 5377 5390 5448
intro 5449
dne 5450
gen 5451
gen 5452
gen 5453
mp 275 5375 5454
intro 5455
mp 254 993 4771
intro 5457
dne 5458
mp 246 993 5459
mp 252 993 993
intro 5461
intro 5462
mp 254 993 5463
intro 5464
dne 5465
spec 345 1 993
= 285 1
= 1 4784
subst 5469 248 121 993 4795
subst 5468 248 257 4796 5470
mp 258 5467 5471
intro 5472
mp 347 993 5473
intro 5474
gen 5475
mp 251 5466 5476
intro 5477
dne 5478
mp 261 5460 5479
intro 5480
intro 5481
gen 5482
gen 5483
gen 5484
gen 5485
mp 269 5456 5486
intro 5487
= 228 162
imp 5489 83
all 5490
imp 5491 83
imp 5492 83
imp 226 5493
imp 5494 83
imp 5495 83
all 5496
imp 5497 83
imp 238 5498
all 5499
= 7 162
imp 5501 83
all 5502
imp 5503 83
+ 480 5
= 5505 0
imp 5506 83
all 5507
imp 5508 83
imp 5509 83
imp 5504 5510
imp 5511 83
imp 5512 83
all 5513
imp 5514 83
ind 238
+ 58 0
= 5517 0
imp 5518 83
all 5519
imp 5520 83
imp 5521 83
imp 220 5522
imp 5523 83
spec 5513 0 993
spec 220 1 993
mp 220 993 5526
* 187 0
+ 5528 0
= 5529 0
spec 5519 0 993
* 6 0
+ 5532 0
= 5533 1
mul0 187
law 5535
add0 5528
law 5537
subst 5534 5528 0 5536 5538
mp 5530 5531 5539
intro 5540
mp 5521 5527 5541
intro 5542
mp 5524 5525 5543
intro 5544
mp 5515 5516 5545
= 7 283
imp 5547 83
all 5548
imp 5549 83
+ 294 5
= 5551 222
imp 5552 83
all 5553
imp 5554 83
imp 5555 83
imp 5550 5556
imp 5557 83
imp 5558 83
all 5559
imp 5560 83
mp 232 993 993
intro 5562
intro 5563
mp 234 993 5564
intro 5565
dne 5566
= 7 286
imp 5568 83
all 5569
imp 5570 83
+ 3830 5
= 5572 283
imp 5573 83
all 5574
imp 5575 83
imp 5576 83
imp 5571 5577
imp 5578 83
imp 5579 83
all 5580
imp 5581 83
= 6 222
imp 5583 83
= 1539 283
imp 5585 83
all 5586
imp 5587 83
+ 294 162
= 5589 222
imp 5590 83
all 5591
imp 5592 83
imp 5593 83
imp 5588 5594
imp 5595 83
spec 5580 6 993
= 163 283
imp 5598 83
all 5599
imp 5600 83
imp 1438 83
imp 5602 2067
imp 1963 5603
spec 204 6 993
spec 5604 222 5605
mp 5601 5606 993
mp 5584 5607 993
mp 5588 993 5608
+ 227 6
= 5610 162
spec 5591 1 993
+ 291 162
= 5613 1
s 228
s 4817
= 5616 187
refl 5615
law 5618
subst 5617 228 17 993 5619
addS 227 5
law 5621
subst 5614 5615 162 5620 5622
mp 5611 5612 5623
intro 5624
mp 5593 5609 5625
intro 5626
mp 5596 5597 5627
intro 5628
mp 5582 993 5629
intro 5630
+ 294 0
= 5632 222
imp 5633 83
all 5634
imp 5635 83
imp 5636 83
imp 3186 5637
imp 5638 83
spec 5580 0 993
spec 220 106 993
mp 3186 993 5641
* 222 187
+ 5643 0
= 5644 162
spec 5634 187 993
+ 5261 0
= 5647 1
+ 227 222
= 5102 1
+ 64 1
+ 64 162
= 5651 5652
= 1 283
subst 1989 6 222 993 1991
refl 222
law 5656
subst 5654 222 6 5655 5657
+ 58 6
refl 5659
law 5660
subst 5653 6 222 5658 5661
subst 5650 5610 162 5623 5662
mulS 222 1
law 5664
add0 5643
law 5666
subst 5648 5643 5649 5665 5667
subst 5648 5649 162 5663 5668
mp 5645 5646 5669
intro 5670
mp 5636 5642 5671
intro 5672
mp 5639 5640 5673
intro 5674
mp 5582 993 5675
intro 5676
mp 5584 5631 5677
intro 5678
dne 5679
mp 5582 993 5680
intro 5681
gen 5682
mp 231 5567 5683
intro 5684
dne 5685
intro 5686
mp 234 993 4993
intro 5688
dne 5689
mp 226 5687 5690
mp 5561 993 5691
intro 5692
gen 5693
mp 237 993 5694
intro 5695
dne 5696
intro 5697
gen 5698
mp 5500 5546 5699
gen 5700
mp 240 5488 5701
intro 5702
imp 91 220
spec 169 0 993
spec 5704 1 5705
spec 91 1 993
mp 91 5706 5707
gen 5708
mp 221 5703 5709
intro 5710
spec 192 1 993
= 0 1
imp 5713 83
imp 214 5714
spec 183 0 993
spec 5715 1 5716
mp 214 5717 993
subst 3121 1 0 993 3125
mp 5713 5718 5719
intro 5720
mp 186 5712 5721
intro 5722
gen 5723
mp 216 5711 5724
intro 5725
= 163 17
imp 5727 83
all 5728
imp 5729 83
spec 175 5 993
= 416 17
imp 5732 83
all 5733
imp 5734 83
imp 102 1963
imp 5735 5736
spec 2016 1 2017
spec 5737 5 5738
imp 2251 83
imp 5740 1963
imp 115 5741
spec 204 5 993
spec 5742 1 5743
mp 102 5744 993
mp 181 5745 993
mp 180 5739 5746
mp 198 5747 993
mp 5730 5731 5748
intro 5749
dne 5750
intro 5751
intro 5752
gen 5753
gen 5754
mp 209 5726 5755
intro 5756
mp 186 5712 993
spec 555 1 993
+ 283 5
= 5760 1
= 1 127
refl 129
law 5763
subst 5762 129 17 993 5764
subst 1520 17 129 5765 1522
= 5760 122
subst 3014 5 187 993 3016
+ 106 187
+ 121 6
= 1 5770
= 5770 1
+ 121 1358
= 5773 1
+ 51 1837
= 5775 210
spec 1322 1 1323
refl 2811
law 5778
subst 5776 107 1268 5777 5779
+ 121 210
+ 51 122
= 5781 5782
+ 285 8
+ 5 2312
= 5784 5785
all 5786
spec 34 106 993
spec 5787 51 5788
spec 5783 1 5789
subst 5774 2811 1302 5780 5790
= 5770 122
refl 5769
law 5793
subst 5792 187 210 1389 5794
subst 5772 2810 1302 5791 5795
subst 5771 5769 1302 5796 5794
+ 3529 5
= 5798 1
+ 3529 1
= 5800 5782
spec 1361 106 1362
spec 5801 1 5802
subst 5799 2811 1302 5780 5803
= 5760 13
refl 416
law 5806
subst 5805 222 1308 3572 5807
subst 5761 2857 1302 5804 5808
subst 5761 1302 5769 5797 5809
subst 5767 187 5 5768 5810
subst 5761 129 17 5766 5811
mp 5732 5759 5812
intro 5813
mp 557 993 5814
intro 5815
gen 5816
mp 190 5758 5817
intro 5818
dne 5819
mp 5735 993 5820
intro 5821
= 106 107
= 1 2868
refl 1445
law 5825
subst 5824 1445 17 2872 5826
subst 5823 0 1 5719 5827
subst 4019 25 5 993 5828
mp 37 993 5829
intro 5830
dne 5831
mp 5735 993 5832
intro 5833
mp 186 5822 5834
intro 5835
dne 5836
mp 5735 993 5837
intro 5838
gen 5839
mp 101 993 5840
intro 5841
dne 5842
intro 5843
intro 5844
gen 5845
gen 5846
mp 205 5757 5847
intro 5848
imp 180 83
= 8 162
imp 5851 83
all 5852
imp 5853 83
imp 5850 5854
all 5855
imp 200 5856
all 5857
imp 91 83
= 8 0
imp 5860 83
all 5861
imp 5862 83
imp 5859 5863
all 5864
ind 200
mp 91 993 5707
intro 5867
dne 5868
intro 5869
gen 5870
mp 5865 5866 5871
= 25 222
imp 5873 83
all 5874
imp 5875 83
= 8 283
imp 5877 83
all 5878
imp 5879 83
spec 169 1 993
spec 168 17 5881
imp 2242 83
= 8 121
imp 5884 83
all 5885
imp 5886 83
imp 5883 5887
spec 5888 1 993
= 284 6
imp 5890 83
all 5891
imp 5892 83
imp 2242 5893
spec 169 17 993
spec 5894 1 5895
mp 115 5896 993
subst 2013 187 5 5768 5897
mp 5735 993 5898
intro 5899
mp 5359 5889 5900
mp 4838 5882 5901
subst 5880 187 5 5768 5902
mp 5876 993 5903
intro 5904
gen 5905
mp 190 5758 5906
intro 5907
dne 5908
mp 5854 993 5909
intro 5910
= 8 222
imp 5912 83
all 5913
imp 5914 83
spec 91 6 993
subst 5915 0 1 5719 5916
mp 5854 993 5917
intro 5918
mp 186 5911 5919
intro 5920
dne 5921
intro 5922
gen 5923
intro 5924
gen 5925
mp 5858 5872 5926
mp 201 5849 5927
intro 5928
= 187 0
imp 5930 83
= 6 187
imp 5932 83
all 5933
imp 5934 83
imp 5931 5935
imp 192 5936
all 5937
= 0 0
imp 5939 83
= 0 187
imp 5941 83
all 5942
imp 5943 83
imp 5940 5944
ind 192
refl 0
law 5947
mp 5939 993 5948
intro 5949
dne 5950
intro 5951
mp 5945 5946 5952
= 187 187
spec 5933 1 993
refl 187
law 5956
mp 5954 5955 5957
intro 5958
intro 5959
intro 5960
gen 5961
mp 5938 5953 5962
mp 193 5929 5963
intro 5964
mp 180 5739 993
spec 104 1 993
spec 103 5 5967
subst 3014 5 1 993 3016
mp 3121 5968 5969
mp 198 5966 5970
mp 5730 5731 5971
intro 5972
intro 5973
gen 5974
gen 5975
mp 184 5965 5976
intro 5977
nz 1
law 5979
+ 5 187
= 5981 1375
+ 1 6
= 5983 1373
= 6 0
imp 5984 5985
+ 1 162
= 5987 13
= 162 5
imp 5988 5989
all 5990
spec 46 187 993
spec 5991 0 5992
spec 5986 5 5993
+ 17 6
= 5995 1
+ 162 5
= 5997 1
= 1 1445
refl 1375
law 6000
subst 5999 1375 5 1449 6001
subst 5998 5 1375 6002 993
+ 51 13
= 1 5997
+ 1432 5
= 6006 1
+ 51 18
= 6008 210
spec 1439 1 1440
refl 1311
law 6011
subst 6009 8 13 6010 6012
spec 1435 1 1436
subst 6007 1311 6004 6013 6014
= 5997 13
refl 7
law 6017
subst 6016 6 1358 1459 6018
subst 5998 1359 6004 6015 6019
subst 6005 7 6004 6020 6018
+ 17 1358
= 6022 1
spec 1468 1 1474
subst 6023 1311 6004 6013 6024
= 5995 25
refl 5981
law 6027
subst 6026 187 210 1389 6028
subst 5996 1310 6004 6025 6029
subst 5996 6004 7 6021 6030
subst 5996 7 1375 6003 6031
mp 5982 5994 6032
mp 5930 5980 6033
mp 83 993 6034
intro 6035
gen 6036
mp 173 993 6037
intro 6038
dne 6039
intro 6040
gen 6041
mp 176 5978 6042
intro 6043
spec 2001 1 993
+ 222 5
= 6046 187
= 1 129
refl 25
law 6049
subst 6048 25 5 993 6050
subst 3014 5 25 6051 3016
= 6046 1
+ 51 42
s 25
s 129
= 1 6056
= 6056 1
+ 42 51
= 1463 1
+ 1 1432
spec 1312 17 1314
+ 1 1442
= 1476 8
refl 6063
law 6065
subst 6064 1442 1432 2865 6066
+ 1413 1
= 6068 1470
spec 22 17 1331
spec 6069 51 6070
subst 6060 6063 6061 6067 6071
subst 6060 6061 6054 6062 6072
s 42
= 1 1463
+ 42 0
s 6076
= 1494 187
add0 42
law 6079
refl 6077
law 6081
subst 6078 6076 42 6080 6082
addS 42 0
law 6084
subst 6060 6077 6074 6083 6085
refl 6059
law 6087
subst 6075 6059 6074 6086 6088
= 6056 187
spec 2863 1 2864
refl 6055
law 6092
subst 6090 25 42 6091 6093
subst 6058 6074 6059 6089 6094
subst 6058 6059 6054 6073 6095
subst 6057 6055 6054 6096 6093
+ 1308 5
= 6098 1
+ 51 129
= 6100 210
refl 1434
law 6102
subst 6101 25 42 6091 6103
spec 2858 1 2859
subst 6099 1434 6054 6104 6105
= 6046 13
refl 163
law 6108
subst 6107 162 1432 2882 6109
subst 6053 1433 6054 6106 6110
subst 6053 6054 6055 6097 6111
subst 6047 25 5 6052 6112
mp 164 6045 6113
intro 6114
mp 2003 993 6115
intro 6116
gen 6117
mp 101 993 6118
intro 6119
dne 6120
intro 6121
gen 6122
gen 6123
mp 170 6044 6124
intro 6125
spec 124 1 993
+ 107 5
= 6128 18
= 1933 107
= 1837 106
imp 6130 6131
+ 285 17
+ 6133 1
= 6134 8
= 6133 5
imp 6135 6136
all 6137
spec 40 107 993
spec 6138 17 6139
spec 6132 5 6140
+ 1837 17
= 6142 1
+ 1 1413
+ 127 5
= 1 6145
= 6145 1
+ 1415 5
= 6148 1
+ 5 1268
spec 1472 1 1473
spec 32 106 6151
+ 17 1837
= 6153 25
refl 1470
law 6155
subst 6154 107 1268 5777 6156
spec 1484 1 1488
subst 6149 1470 6150 6157 6158
subst 6149 6150 6144 6152 6159
= 6145 13
spec 1322 5 1323
refl 153
law 6163
subst 6161 129 1413 6162 6164
subst 6147 6068 6144 6160 6165
subst 6146 153 6144 6166 6164
+ 1268 5
+ 1138 17
= 6169 1
+ 1 129
+ 5 127
= 6172 8
refl 6171
law 6174
subst 6173 129 1413 6162 6175
spec 1330 5 1332
subst 6170 6171 6144 6176 6177
= 6142 42
refl 6128
law 6180
subst 6179 107 1268 5777 6181
subst 6143 6168 6144 6178 6182
subst 6143 6144 153 6167 6183
subst 6143 153 18 993 6184
mp 6129 6141 6185
mp 108 6127 6186
intro 6187
mp 126 993 6188
intro 6189
gen 6190
mp 156 993 6191
intro 6192
dne 6193
intro 6194
gen 6195
gen 6196
gen 6197
mp 161 6126 6198
intro 6199
= 3469 140
imp 6201 83
all 6202
imp 6203 83
= 3481 3308
imp 6205 83
all 6206
imp 6207 83
+ 3375 3387
+ 3308 6209
= 6210 140
spec 6206 6209 993
+ 3380 64
+ 3327 6213
* 1 106
= 6214 6215
+ 285 5
= 1 926
refl 6217
law 6219
subst 6218 6217 121 993 6220
subst 4786 121 6217 6221 4788
* 926 5
+ 3380 6223
+ 3327 6224
* 926 1
= 6225 6226
= 1 1837
refl 107
law 6229
subst 6228 107 17 993 6230
subst 1520 17 107 6231 1522
= 6225 1
* 1 285
* 106 285
+ 3375 6235
+ 6234 6236
+ 64 6237
* 6217 107
* 926 1837
= 1 6240
= 6240 1
+ 5 285
* 6243 1268
* 1635 1138
= 6245 1
+ 64 3375
+ 6234 6235
+ 6247 6248
* 5 17
+ 6250 3380
* 5 387
* 121 387
+ 6252 6253
+ 6251 6254
= 6255 1
+ 3375 6248
+ 64 6257
+ 3380 6254
+ 6250 6259
+ 6250 1
= 6260 6261
+ 6252 1
+ 3380 6263
+ 6252 3381
= 6264 6265
+ 6235 8
+ 6235 1
+ 5 6268
= 6267 6269
all 6270
spec 34 3375 993
spec 6271 6234 6272
spec 6266 6235 6273
refl 6258
law 6275
subst 6262 6257 6237 6274 6276
+ 6251 1
+ 6250 3381
= 6278 6279
* 17 106
+ 6281 5
+ 6282 1
+ 6281 8
= 6283 6284
all 6285
spec 23 64 993
spec 6286 3375 6287
spec 6280 6248 6288
subst 6256 6258 6238 6277 6289
* 5 1268
* 285 1268
+ 6291 6292
* 17 1138
* 387 1138
+ 6294 6295
= 6296 1
+ 6247 6292
+ 6251 6295
= 6299 6278
= 6295 1
* 285 1
+ 6302 3308
* 387 5
+ 6304 3327
= 6305 1
+ 6234 3308
+ 6252 3327
= 6308 6263
* 387 1
* 1 387
= 6310 6311
spec 66 285 993
spec 6312 106 6313
refl 6307
law 6315
subst 6309 3308 6235 6314 6316
+ 1 3327
= 6305 6318
spec 6312 1 6313
refl 6303
law 6321
subst 6319 6302 6234 6320 6322
subst 6306 6307 6248 6317 6323
* 387 8
+ 6304 6310
= 6325 6326
* 445 8
* 445 5
* 445 1
+ 6329 6330
= 6328 6331
all 6332
spec 74 285 993
spec 6333 1 6334
spec 6327 106 6335
subst 6301 6303 6248 6324 6336
refl 6298
law 6338
subst 6300 6292 6248 6337 6339
+ 1 6295
= 6296 6341
= 6294 1
+ 59 3375
+ 69 3380
= 6345 3382
refl 6344
law 6347
subst 6346 59 64 2370 6348
* 106 8
* 106 1
+ 142 6351
= 6350 6352
all 6353
spec 74 5 993
spec 6354 1 6355
spec 72 106 6356
subst 6343 6344 6247 6349 6357
refl 6293
law 6359
subst 6342 6291 6247 6358 6360
subst 6297 6298 6249 6340 6361
* 1635 1
+ 70 6310
= 6363 6364
* 129 1
+ 6351 59
= 6366 6367
all 6368
spec 80 5 993
spec 6369 285 6370
spec 6365 1268 6371
subst 6246 6293 6249 6362 6372
subst 6246 6249 6238 6290 6373
* 6243 107
* 1635 1837
= 6376 6363
refl 6375
law 6378
subst 6377 107 1268 5777 6379
* 1 1837
= 6240 6381
+ 1 387
= 2986 6383
spec 15 285 993
spec 6384 5 6385
refl 6239
law 6387
subst 6382 6217 6243 6386 6388
subst 6242 6375 6244 6380 6389
subst 6242 6244 6238 6374 6390
subst 6241 6239 6238 6391 6388
+ 6234 3375
+ 64 6393
+ 6235 6394
+ 6252 3380
+ 6250 6396
+ 6253 6397
= 6398 1
+ 6235 6393
+ 64 6400
+ 6253 6396
+ 6250 6402
= 6403 6261
= 6402 1
+ 6235 3375
+ 6234 6406
+ 6253 3380
+ 6252 6408
= 6409 6263
+ 6253 1
+ 1 6253
= 6411 6412
spec 15 6235 993
spec 6413 3375 6414
refl 6407
law 6416
subst 6410 6406 6236 6415 6417
+ 6253 6263
+ 6252 6411
= 6419 6420
* 285 445
+ 6422 8
+ 6422 1
+ 5 6424
= 6423 6425
all 6426
spec 34 6235 993
spec 6427 6234 6428
spec 6421 3375 6429
subst 6405 6407 6237 6418 6430
refl 6401
law 6432
subst 6404 6400 6237 6431 6433
+ 6253 6261
+ 6250 6411
= 6435 6436
spec 6427 64 6428
spec 6437 6393 6438
subst 6399 6401 6238 6434 6439
* 6217 1
+ 3375 6441
+ 6235 6442
+ 6253 6224
= 6444 6411
= 6224 1
+ 64 6234
+ 3375 6447
+ 6250 6252
+ 3380 6449
= 6450 1
+ 3375 6234
+ 64 6452
+ 3380 6252
+ 6250 6454
= 6455 6261
spec 3383 6234 3384
refl 6453
law 6458
subst 6456 6452 6393 6457 6459
+ 3380 6261
= 6461 6279
spec 6271 64 6272
spec 6462 6234 6463
subst 6451 6453 6394 6460 6464
= 6224 3381
= 6223 1
* 6243 1
* 1635 5
= 6469 1
+ 59 6302
+ 69 6304
= 6472 1
+ 64 6302
+ 6250 6304
= 6475 6261
refl 6474
law 6477
subst 6476 6302 6234 6320 6478
+ 1 6304
= 6472 6480
refl 6471
law 6482
subst 6481 59 64 2370 6483
subst 6473 6474 6447 6479 6484
spec 6365 1 6371
subst 6470 6471 6447 6485 6486
= 6223 64
refl 6441
law 6489
subst 6488 6217 6243 6386 6490
subst 6467 6468 6447 6487 6491
refl 6442
law 6493
subst 6466 6441 6447 6492 6494
subst 6446 6448 6394 6465 6495
refl 6443
law 6497
subst 6445 6442 6394 6496 6498
+ 1 6224
= 6225 6500
+ 3308 6442
refl 6502
law 6503
subst 6501 3308 6235 6314 6504
subst 6233 6443 6395 6499 6505
subst 6233 6395 6238 6440 6506
subst 6233 6238 6239 6392 6507
subst 6227 107 17 6232 6508
subst 6216 6217 121 6222 6509
mp 6211 6212 6510
intro 6511
mp 6208 993 6512
intro 6513
gen 6514
mp 110 993 6515
intro 6516
dne 6517
mp 6204 993 6518
intro 6519
gen 6520
mp 125 993 6521
intro 6522
dne 6523
intro 6524
intro 6525
gen 6526
gen 6527
gen 6528
gen 6529
mp 152 6200 6530
intro 6531
+ 835 1
= 6533 127
imp 6534 83
all 6535
imp 6536 83
+ 1402 1
= 6538 835
imp 6539 83
all 6540
imp 6541 83
+ 835 8
= 6543 127
spec 6540 8 993
+ 1402 18
= 6546 1268
+ 926 1
= 6546 6548
= 6546 1
+ 5 1512
+ 1 6551
+ 6217 107
+ 926 1837
= 1 6554
= 6554 1
+ 6243 1268
+ 1635 1138
= 6558 1
+ 1 1512
+ 5 6560
spec 32 1512 6151
+ 285 1268
+ 5 6563
+ 387 1138
+ 17 6565
= 6566 25
= 6565 1
+ 1 835
+ 5 1402
= 6570 8
spec 6384 106 6385
refl 6569
law 6573
subst 6571 835 1512 6572 6574
+ 387 8
+ 5 2986
= 6576 6577
+ 445 8
+ 5 4346
= 6579 6580
all 6581
spec 34 285 993
spec 6582 1 6583
spec 6578 106 6584
subst 6568 6569 6560 6575 6585
refl 6564
law 6587
subst 6567 6563 6560 6586 6588
+ 17 2986
= 1636 6590
spec 1486 285 1487
spec 6591 1268 6592
subst 6559 6564 6561 6589 6593
subst 6559 6561 6552 6562 6594
+ 6243 107
+ 1635 1837
= 6597 1636
refl 6596
law 6599
subst 6598 107 1268 5777 6600
+ 1 1837
= 6554 6602
refl 6553
law 6604
subst 6603 6217 6243 6386 6605
subst 6556 6596 6557 6601 6606
subst 6556 6557 6552 6595 6607
subst 6555 6553 6552 6608 6605
+ 1512 13
+ 5 17
+ 636 6611
= 6612 1
+ 1 6243
+ 106 6614
+ 5 1635
+ 121 6616
= 6617 1
+ 106 6243
+ 1 6619
+ 121 1635
+ 5 6621
= 6622 8
+ 121 25
= 6624 1483
spec 5787 5 5788
spec 6625 285 6626
refl 6620
law 6628
subst 6623 6619 6551 6627 6629
spec 5787 1 5788
spec 2814 6243 6631
subst 6618 6620 6552 6630 6632
+ 285 13
+ 106 6634
+ 387 6611
+ 121 6636
= 6637 122
= 6636 1
+ 1 6217
+ 5 926
= 6641 8
refl 6640
law 6643
subst 6642 6217 6243 6386 6644
spec 6578 5 6584
subst 6639 6640 6614 6645 6646
refl 6635
law 6648
subst 6638 6634 6614 6647 6649
+ 636 1
+ 121 2986
= 6651 6652
+ 6217 1
= 6654 5784
all 6655
spec 23 106 993
spec 6656 285 6657
spec 6653 13 6658
subst 6613 6635 6615 6650 6659
subst 6613 6615 6552 6633 6660
+ 1512 8
+ 636 18
= 6663 6651
refl 6662
law 6665
subst 6664 8 13 6010 6666
+ 1 18
= 6546 6668
refl 6543
law 6670
subst 6669 835 1512 6572 6671
subst 6550 6662 6610 6667 6672
subst 6550 6610 6552 6661 6673
subst 6550 6552 6553 6609 6674
subst 6549 107 17 6232 6675
subst 6547 6217 121 6222 6676
mp 6544 6545 6677
intro 6678
mp 6542 993 6679
intro 6680
gen 6681
mp 110 993 6682
intro 6683
dne 6684
mp 6537 993 6685
intro 6686
gen 6687
mp 125 993 6688
intro 6689
dne 6690
intro 6691
intro 6692
gen 6693
gen 6694
gen 6695
gen 6696
mp 139 6532 6697
intro 6698
= 2813 17
spec 2314 8 993
+ 285 18
= 6702 1
= 6702 13
= 1 121
= 1 6133
refl 1837
law 6707
subst 6706 1837 106 993 6708
refl 106
law 6710
subst 6705 106 1837 6709 6711
+ 1 1138
+ 6133 5
= 1 6714
= 6714 1
+ 1257 5
= 6717 1
+ 5 1321
spec 32 121 6151
+ 17 6217
= 6721 25
spec 2999 1 3000
refl 1329
law 6724
subst 6722 122 1321 6723 6725
+ 17 2312
= 1805 6727
spec 1486 121 1487
spec 6728 1 6729
subst 6718 1329 6719 6726 6730
subst 6718 6719 6713 6720 6731
= 6714 13
spec 2999 5 3000
refl 1933
law 6735
subst 6733 1837 1138 6734 6736
subst 6716 1328 6713 6732 6737
subst 6715 1933 6713 6738 6736
+ 121 13
+ 285 6611
= 6741 1
+ 5 6133
= 6743 8
refl 6602
law 6745
subst 6744 1837 1138 6734 6746
all 6578
spec 34 121 993
spec 6748 1 6749
spec 5786 5 6750
subst 6742 6602 6713 6747 6751
= 6702 2312
refl 2813
law 6754
subst 6753 8 13 6010 6755
subst 6703 6740 6713 6752 6756
subst 6703 6713 1933 6739 6757
subst 6704 1837 106 6712 6758
subst 6703 107 17 6232 6759
mp 6700 6701 6760
intro 6761
mp 2316 993 6762
intro 6763
gen 6764
mp 110 993 6765
intro 6766
dne 6767
mp 1941 993 6768
intro 6769
gen 6770
mp 110 993 6771
intro 6772
dne 6773
intro 6774
intro 6775
gen 6776
gen 6777
gen 6778
mp 120 6699 6779
intro 6780
= 1375 1
spec 100 0 993
= 1445 1
subst 6784 5 1 993 1449
mp 6782 6783 6785
intro 6786
intro 6787
gen 6788
gen 6789
mp 105 6781 6790
intro 6791
= 1367 187
spec 94 51 993
= 1 6
subst 6795 187 210 1389 5957
subst 1372 210 187 6796 1369
mp 6793 6794 6797
intro 6798
gen 6799
mp 97 6792 6800
intro 6801
spec 89 1 993
spec 3 1 993
mp 3 6803 6804
intro 6805
gen 6806
mp 92 6802 6807
intro 6808
= 1373 1
spec 84 0 993
mp 6810 6811 1379
intro 6812
gen 6813
mp 87 6809 6814
intro 6815
* 1035 5
= 6817 1
* 1 18
* 5 1035
= 6820 1
+ 2367 64
+ 3375 6250
= 6823 1
+ 70 64
+ 142 6250
+ 142 1
= 6826 6827
spec 66 1 993
spec 65 5 6829
refl 6825
law 6831
subst 6828 64 59 6830 6832
+ 1 6250
= 6823 6834
spec 65 17 6829
refl 6822
law 6837
subst 6835 2367 70 6836 6838
subst 6824 6825 77 6833 6839
* 5 107
+ 3375 59
= 6841 6842
spec 74 1 993
spec 73 17 6844
spec 6843 5 6845
subst 6821 6822 77 6840 6846
* 1035 1
* 1 1035
= 6848 6849
spec 66 18 993
spec 6850 1 6851
subst 6818 6819 77 6847 6852
gen 6853
gen 6854
gen 6855
mp 81 6816 6856
intro 6857
* 17 5981
* 17 187
+ 69 6860
= 6859 6861
imp 72 6862
all 6863
* 5 1373
* 5 0
+ 59 6866
= 6865 6867
ind 72
* 17 1375
= 6870 1
+ 59 0
+ 69 0
= 6873 2262
* 17 0
= 1 6875
mul0 5
law 6877
refl 6866
law 6879
subst 6876 6866 0 6878 6880
refl 6872
law 6882
subst 6874 0 6866 6881 6883
= 1 6873
add0 59
law 6886
subst 6885 6872 59 6887 6883
subst 2340 6872 6867 6884 6888
= 6870 70
refl 6865
law 6891
subst 6890 1373 1 1379 6892
subst 6871 59 6867 6889 6893
mp 6868 6869 6894
* 106 5995
= 6896 1
* 17 9
s 18
* 106 6899
= 6900 1
+ 68 17
* 106 18
+ 6903 106
= 6904 1
+ 71 17
+ 2142 142
+ 6907 106
= 6908 1
+ 70 17
+ 69 6910
+ 142 106
+ 2142 6912
= 6913 2271
* 106 6
= 1 6915
mulS 17 1
law 6917
refl 6860
law 6919
subst 6916 6860 6910 6918 6920
refl 6911
law 6922
subst 6914 6910 6860 6921 6923
+ 6907 1
+ 2142 6827
= 6925 6926
* 121 106
+ 6928 5
+ 6929 1
+ 6928 8
= 6930 6931
all 6932
spec 23 69 993
spec 6933 70 6934
spec 6927 17 6935
subst 6909 6911 6861 6924 6936
= 6904 1268
refl 6902
law 6939
subst 6938 68 71 993 6940
subst 6905 6906 6861 6937 6941
mulS 17 8
law 6943
subst 6901 6902 6861 6942 6944
= 6896 6351
addS 5 1
law 6947
refl 6859
law 6949
subst 6946 5981 9 6948 6950
subst 6897 6898 6861 6945 6951
intro 6952
gen 6953
mp 6864 6895 6954
gen 6955
gen 6956
mp 75 6858 6957
intro 6958
* 5 187
= 6960 5388
imp 65 6961
all 6962
* 1 0
= 6964 48
ind 65
= 6866 1
* 0 5
= 1 6968
spec 49 1 993
refl 48
law 6971
subst 6969 48 0 6970 6972
mul0 1
law 6974
subst 6967 0 48 6973 6975
mp 6965 6966 6976
* 17 6
= 6978 1
+ 59 5
+ 69 17
= 6981 1
+ 64 5
* 6 17
= 1 6984
spec 62 1 993
spec 61 5 6986
refl 5388
law 6988
subst 6985 5388 6983 6987 6989
= 6981 42
refl 6980
law 6992
subst 6991 59 64 993 6993
subst 6982 6983 5388 6990 6994
mulS 5 1
law 6996
subst 6979 6980 5388 6995 6997
intro 6998
gen 6999
mp 6963 6977 7000
gen 7001
mp 67 6959 7002
intro 7003
* 6 187
+ 6960 187
= 7005 7006
imp 61 7007
all 7008
+ 6964 0
= 5528 7010
ind 61
= 5532 1
+ 6866 0
= 1 7014
add0 6964
law 7016
refl 7010
law 7018
subst 7015 7010 6964 7017 7019
= 1 6866
refl 6964
law 7022
subst 7021 6964 0 6975 7023
subst 5713 6964 7010 7020 7024
subst 7013 0 7010 7025 5536
mp 7011 7012 7026
* 162 6
= 7028 1
+ 393 162
= 7030 1
+ 60 6
+ 69 5
+ 7033 162
= 7034 1
+ 60 5
s 7036
+ 7033 17
s 7038
= 7039 1
+ 6980 1
s 7041
+ 6981 5
s 7043
= 7044 1
+ 6980 187
+ 6981 6
= 7047 5983
= 1 6978
refl 6960
law 7050
subst 7049 6960 6980 6997 7051
refl 7046
law 7053
subst 7048 6980 6960 7052 7054
= 1 7047
addS 6980 1
law 7057
subst 7056 7046 7042 7058 7054
subst 7045 7046 7006 7055 7059
= 7039 187
+ 7033 1
+ 2262 5
= 7062 7063
+ 2142 5
+ 7065 1
+ 2271 5
= 7066 7067
all 7068
spec 29 59 993
spec 7069 1 7070
spec 7064 5 7071
refl 7037
law 7073
subst 7061 7036 7041 7072 7074
subst 7040 7042 7006 7060 7075
addS 60 5
law 7077
subst 7035 7037 7006 7076 7078
= 7030 5987
subst 7080 58 60 993 5661
subst 7031 7032 7006 7079 7081
mulS 6 1
law 7083
subst 7029 5659 7006 7082 7084
intro 7085
gen 7086
mp 7009 7027 7087
gen 7088
mp 63 7004 7089
intro 7090
* 51 187
= 7092 187
imp 56 7093
all 7094
* 51 0
= 7096 0
ind 56
mul0 51
law 7099
mp 7097 7098 7100
* 51 6
= 7102 1
+ 55 51
+ 372 51
= 7105 1
+ 55 0
s 7107
+ 372 0
s 7109
= 7110 1
s 55
= 373 187
refl 7112
law 7114
subst 7113 55 1 993 7115
= 7110 187
add0 55
law 7118
refl 7108
law 7120
subst 7117 7107 55 7119 7121
subst 7111 7112 187 7116 7122
addS 55 0
law 7124
subst 7106 7108 187 7123 7125
mulS 51 1
law 7127
subst 7103 7104 187 7126 7128
intro 7129
gen 7130
mp 7095 7101 7131
mp 57 7091 7132
intro 7133
= 2246 1
+ 6964 1
+ 6866 5
= 7137 1
= 7137 13
refl 7136
law 7140
subst 7139 6964 0 6975 7141
subst 7138 2 1 6804 7142
mulS 1 0
law 7144
subst 7135 7136 1 7143 7145
gen 7146
mp 54 7134 7147
intro 7148
* 0 187
= 7150 0
imp 49 7151
all 7152
* 0 0
= 7154 0
ind 49
mul0 0
law 7157
mp 7155 7156 7158
* 0 6
= 7160 1
+ 48 0
+ 6968 0
= 7163 1
add0 48
law 7165
subst 7164 48 0 993 7166
mulS 0 1
law 7168
subst 7161 7162 0 7167 7169
intro 7170
gen 7171
mp 7153 7159 7172
mp 50 7149 7173
intro 7174
= 107 25
imp 7176 3842
= 122 8
= 121 5
imp 7178 7179
all 7180
spec 40 17 993
spec 7181 5 7182
spec 7177 1 7183
= 129 1
= 1413 1
spec 14 5 1368
subst 7186 13 8 7187 993
subst 7185 42 8 7188 6091
mp 36 7184 7189
intro 7190
gen 7191
gen 7192
gen 7193
mp 47 7175 7194
intro 7195
+ 17 187
= 7197 5981
imp 7198 37
imp 38 7199
all 7200
= 1375 1373
imp 7202 98
ind 38
subst 6784 1373 1 1379 993
subst 2251 1375 1 7205 6002
intro 7206
mp 7203 7204 7207
= 6055 9
inj 25 8
law 7210
+ 106 6
= 7212 1
subst 7213 5981 9 6948 993
= 1 7212
addS 17 1
law 7216
refl 7197
law 7218
subst 7215 7197 6055 7217 7219
subst 6058 7197 9 7214 7220
mp 7209 7211 7221
mp 36 993 7222
intro 7223
intro 7224
gen 7225
mp 7201 7208 7226
gen 7227
gen 7228
mp 41 7196 7229
intro 7230
+ 106 18
= 7232 1
+ 1035 5
= 7234 1
+ 6611 1
+ 17 107
= 666 7237
spec 1486 17 1487
spec 7238 1 7239
= 7234 13
spec 2863 5 2864
refl 19
law 7243
subst 7241 18 6611 7242 7244
subst 7235 7236 31 7240 7245
= 1 7234
+ 106 25
= 2190 7248
spec 2829 5 2830
spec 7249 1 7250
subst 7247 19 20 7251 7244
subst 7233 19 31 7246 7252
gen 7253
gen 7254
gen 7255
mp 35 7231 7256
intro 7257
+ 17 13
+ 129 17
= 1 7260
spec 2829 1 2830
spec 1485 5 7262
refl 26
law 7264
subst 7261 26 7259 7263 7265
= 7232 107
refl 20
law 7268
subst 7267 8 13 6010 7269
subst 7233 7259 26 7266 7270
subst 7235 20 26 7271 7251
gen 7272
gen 7273
gen 7274
mp 30 7258 7275
intro 7276
+ 18 187
+ 17 5981
= 7278 7279
imp 21 7280
all 7281
+ 8 0
+ 5 1373
= 7283 7284
ind 21
+ 18 0
= 7287 1
= 18 25
= 1 1375
refl 1373
law 7291
subst 7290 1373 1 1379 7292
refl 8
law 7294
subst 7289 1 1373 7293 7295
add0 8
law 7297
subst 7288 8 7284 7296 7298
mp 7285 7286 7299
+ 1035 6
= 7301 1
s 19
s 7234
= 7304 1
s 20
s 7232
= 7307 1
+ 17 9
+ 106 6899
= 7310 107
= 1 5995
subst 7312 5981 9 6948 6028
refl 7309
law 7314
subst 7311 9 5981 7313 7315
= 1 7310
addS 17 8
law 7318
subst 7317 7309 7306 7319 7315
subst 7308 7309 7279 7316 7320
= 7304 187
refl 7303
law 7323
subst 7322 19 20 993 7324
subst 7305 7306 7279 7321 7325
addS 18 1
law 7327
subst 7302 7303 7279 7326 7328
intro 7329
gen 7330
mp 7282 7300 7331
gen 7332
gen 7333
mp 24 7277 7334
intro 7335
+ 187 5
= 5981 7337
imp 14 7338
all 7339
= 1373 2
ind 14
= 1 2499
refl 2
law 7344
subst 7343 2 1 6804 7345
subst 6782 1 2 7346 1379
mp 7341 7342 7347
= 6899 1
s 13
+ 6 17
= 1 7351
spec 11 1 993
spec 10 5 7353
refl 7337
law 7355
subst 7352 7337 7350 7354 7356
= 6899 187
refl 9
law 7359
subst 7358 8 13 993 7360
subst 7349 7350 7337 7357 7361
subst 5996 9 7337 7362 6948
intro 7363
gen 7364
mp 7340 7348 7365
gen 7366
mp 16 7336 7367
intro 7368
+ 6 187
s 5981
= 7370 7371
imp 10 7372
all 7373
+ 187 0
= 7375 1374
ind 10
+ 6 0
= 7378 1
subst 5932 1 1373 7293 5957
add0 187
law 7381
subst 7379 187 1374 7380 7382
mp 7376 7377 7383
+ 162 6
= 7385 1
s 7
s 5997
= 7388 1
s 9
s 6899
= 7391 187
refl 7390
law 7393
subst 7392 9 5981 7313 7394
= 7388 187
refl 7387
law 7397
subst 7396 7 9 993 7398
subst 7389 7390 7371 7395 7399
addS 6 1
law 7401
subst 7386 7387 7371 7400 7402
intro 7403
gen 7404
mp 7374 7384 7405
gen 7406
mp 12 7369 7407
intro 7408
+ 0 187
= 7410 187
imp 3 7411
all 7412
+ 0 0
= 7414 0
ind 3
add0 0
law 7417
mp 7415 7416 7418
+ 0 6
= 7420 1
s 2
s 2499
= 7423 187
refl 7422
law 7425
subst 7424 2 1 993 7426
addS 0 1
law 7428
subst 7421 7422 187 7427 7429
intro 7430
gen 7431
mp 7413 7419 7432
mp 4 7409 7433"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 4
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 4 result3 bodyOk))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (n0 + n1)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (n0 + n1)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (n0 + n1)) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ (n0 + n2)) + n4) = n3) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) → (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (n0 + n1))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (n0 + n1)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (n0 + n1)) * n5))) + n3)))))))) → (∃ n4 : Nat, (((Nat.succ (n0 + n2)) + n4) = n3)))))))))) :=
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
