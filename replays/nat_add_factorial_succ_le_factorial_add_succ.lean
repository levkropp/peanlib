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
v n7
+ 25 1
= 24 26
imp 27 9
all 28
imp 29 9
s 5
+ 31 3
v n3
* 23 33
s 34
= 32 35
imp 36 9
all 37
imp 38 9
v n4
* 3 35
+ 41 5
= 40 42
imp 43 9
all 44
imp 45 9
imp 46 9
imp 39 47
imp 48 9
* 23 5
s 50
+ 51 3
s 23
* 53 33
s 54
= 52 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 50
= 40 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
imp 49 68
imp 30 69
all 70
all 71
s 40
+ 73 3
v n5
+ 75 1
s 76
* 77 5
s 78
= 74 79
imp 80 9
all 81
imp 82 9
* 3 79
+ 84 40
= 13 85
imp 86 9
all 87
imp 88 9
imp 89 9
imp 83 90
imp 91 9
imp 92 9
imp 72 93
imp 94 9
imp 95 9
imp 22 96
imp 97 9
imp 98 9
all 99
imp 100 9
imp 101 9
all 102
imp 103 9
v n8
+ 105 26
= 24 106
imp 107 9
all 108
imp 109 9
imp 110 69
all 111
all 112
s 33
+ 114 3
v n6
+ 116 76
s 117
* 118 5
s 119
= 115 120
imp 121 9
all 122
imp 123 9
* 3 120
+ 125 33
= 13 126
imp 127 9
all 128
imp 129 9
imp 130 9
imp 124 131
imp 132 9
imp 133 9
imp 113 134
imp 135 9
imp 136 9
imp 22 137
imp 138 9
imp 139 9
all 140
imp 141 9
imp 142 9
all 143
imp 144 9
+ 40 13
+ 146 3
= 147 5
imp 148 9
all 149
imp 150 9
imp 145 151
imp 104 152
all 153
all 154
all 155
all 156"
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
+ 458 51
+ 610 661
= 151 662
imp 663 80
all 664
imp 665 80
imp 666 360
all 667
all 668
+ 204 51
+ 421 670
s 671
* 672 5
s 673
= 364 674
imp 675 80
all 676
imp 677 80
* 1 674
+ 679 103
= 17 680
imp 681 80
all 682
imp 683 80
imp 684 80
imp 678 685
imp 686 80
imp 687 80
imp 669 688
imp 689 80
imp 690 80
imp 336 691
imp 692 80
imp 693 80
all 694
imp 695 80
imp 696 80
all 697
imp 698 80
v n9
+ 610 51
+ 700 701
= 151 702
imp 703 80
all 704
imp 705 80
imp 706 360
all 707
all 708
+ 421 51
+ 458 710
s 711
* 712 5
s 713
= 364 714
imp 715 80
all 716
imp 717 80
* 1 714
+ 719 103
= 17 720
imp 721 80
all 722
imp 723 80
imp 724 80
imp 718 725
imp 726 80
imp 727 80
imp 709 728
imp 729 80
imp 730 80
imp 336 731
imp 732 80
imp 733 80
all 734
imp 735 80
imp 736 80
all 737
imp 738 80
+ 204 103
+ 740 1
= 741 5
imp 742 80
all 743
imp 744 80
imp 739 745
+ 700 51
+ 421 747
= 151 748
imp 749 80
all 750
imp 751 80
imp 752 360
all 753
all 754
+ 118 661
s 756
* 757 5
s 758
= 364 759
imp 760 80
all 761
imp 762 80
* 1 759
+ 764 103
= 17 765
imp 766 80
all 767
imp 768 80
imp 769 80
imp 763 770
imp 771 80
imp 772 80
imp 755 773
imp 774 80
imp 775 80
imp 336 776
imp 777 80
imp 778 80
all 779
imp 780 80
imp 781 80
all 782
imp 783 80
+ 17 118
+ 785 1
= 786 5
imp 787 80
all 788
imp 789 80
imp 784 790
all 791
= 151 661
imp 793 80
all 794
imp 795 80
imp 796 360
all 797
all 798
s 670
* 800 5
s 801
= 203 802
imp 803 80
all 804
imp 805 80
* 1 802
+ 807 118
= 17 808
imp 809 80
all 810
imp 811 80
imp 812 80
imp 806 813
imp 814 80
imp 815 80
imp 799 816
imp 817 80
imp 818 80
imp 336 819
imp 820 80
imp 821 80
all 822
imp 823 80
imp 824 80
all 825
imp 826 80
+ 103 51
= 392 828
imp 829 80
all 830
imp 831 80
+ 118 51
= 392 833
imp 834 80
all 835
imp 836 80
= 151 701
imp 838 80
all 839
imp 840 80
imp 841 360
all 842
all 843
s 710
* 845 5
s 846
= 364 847
imp 848 80
all 849
imp 850 80
* 1 847
+ 852 103
= 17 853
imp 854 80
all 855
imp 856 80
imp 857 80
imp 851 858
imp 859 80
imp 860 80
imp 844 861
imp 862 80
imp 863 80
imp 336 864
imp 865 80
imp 866 80
all 867
imp 868 80
imp 869 80
all 870
imp 871 80
v n10
+ 873 51
+ 421 874
= 151 875
imp 876 80
all 877
imp 878 80
imp 879 360
all 880
all 881
+ 118 701
s 883
* 884 5
s 885
= 364 886
imp 887 80
all 888
imp 889 80
* 1 886
+ 891 103
= 17 892
imp 893 80
all 894
imp 895 80
imp 896 80
imp 890 897
imp 898 80
imp 899 80
imp 882 900
imp 901 80
imp 902 80
imp 336 903
imp 904 80
imp 905 80
all 906
imp 907 80
imp 908 80
all 909
imp 910 80
imp 911 653
all 912
all 913
imp 872 914
imp 837 915
+ 17 51
hyp
spec 659 917 918
spec 916 5 919
= 225 1
+ 51 17
= 1 828
+ 1 103
= 104 924
spec 15 17 918
spec 925 51 926
refl 917
law 928
subst 923 917 922 927 929
= 828 1
+ 17 0
s 932
+ 103 0
s 934
= 935 167
add0 17
law 937
refl 933
law 939
subst 936 932 17 938 940
addS 17 0
law 942
subst 931 933 150 941 943
subst 923 917 150 944 929
subst 921 917 922 927 945
subst 921 922 917 930 946
spec 396 17 918
subst 557 150 917 947 948
mp 832 920 949
mp 827 950 918
spec 792 103 951
spec 746 1 952
= 151 204
imp 954 80
all 955
imp 956 80
imp 957 360
all 958
all 959
* 225 5
s 961
= 203 962
imp 963 80
all 964
imp 965 80
* 1 962
+ 967 118
= 17 968
imp 969 80
all 970
imp 971 80
imp 972 80
imp 966 973
imp 974 80
imp 975 80
imp 960 976
imp 977 80
imp 978 80
imp 336 979
imp 980 80
imp 981 80
all 982
imp 983 80
imp 984 80
all 985
imp 986 80
+ 103 917
refl 988
law 989
subst 987 988 988 990 918
mp 699 953 991
intro 992
intro 993
gen 994
gen 995
gen 996
gen 997
intro 998
+ 422 610
= 151 1000
imp 1001 80
all 1002
imp 1003 80
imp 1004 360
all 1005
all 1006
+ 202 421
s 1008
* 1009 5
s 1010
= 364 1011
imp 1012 80
all 1013
imp 1014 80
* 1 1011
+ 1016 103
= 17 1017
imp 1018 80
all 1019
imp 1020 80
imp 1021 80
imp 1015 1022
imp 1023 80
imp 1024 80
imp 1007 1025
imp 1026 80
imp 1027 80
imp 336 1028
imp 1029 80
imp 1030 80
all 1031
imp 1032 80
imp 1033 80
all 1034
imp 1035 80
+ 150 103
+ 1037 1
= 1038 5
imp 1039 80
all 1040
imp 1041 80
imp 1036 1042
all 1043
imp 655 1044
all 1045
+ 0 458
= 151 1047
imp 1048 80
all 1049
imp 1050 80
imp 1051 360
all 1052
all 1053
+ 0 204
s 1055
* 1056 5
s 1057
= 364 1058
imp 1059 80
all 1060
imp 1061 80
* 1 1058
+ 1063 103
= 17 1064
imp 1065 80
all 1066
imp 1067 80
imp 1068 80
imp 1062 1069
imp 1070 80
imp 1071 80
imp 1054 1072
imp 1073 80
imp 1074 80
imp 336 1075
imp 1076 80
imp 1077 80
all 1078
imp 1079 80
imp 1080 80
all 1081
imp 1082 80
+ 0 17
+ 1084 1
= 1085 5
imp 1086 80
all 1087
imp 1088 80
imp 1083 1089
all 1090
ind 655
+ 0 5
= 1093 1
= 1084 1
+ 0 103
+ 1096 1
= 1097 5
imp 1098 80
all 1099
imp 1100 80
imp 1095 1101
spec 101 1093 918
spec 1102 1 1103
= 151 610
imp 1105 80
all 1106
imp 1107 80
imp 1108 360
all 1109
all 1110
+ 205 1
* 422 5
s 1113
= 1112 1114
imp 1115 80
all 1116
imp 1117 80
* 1 1114
+ 1119 204
= 17 1120
imp 1121 80
all 1122
imp 1123 80
imp 1124 80
imp 1118 1125
imp 1126 80
imp 1127 80
imp 1111 1128
imp 1129 80
imp 1130 80
imp 336 1131
imp 1132 80
imp 1133 80
all 1134
imp 1135 80
imp 1136 80
all 1137
imp 1138 80
= 364 1114
imp 1140 80
all 1141
imp 1142 80
+ 1119 103
= 17 1144
imp 1145 80
all 1146
imp 1147 80
imp 1148 80
imp 1143 1149
imp 1150 80
imp 1151 80
imp 1111 1152
imp 1153 80
imp 1154 80
imp 336 1155
imp 1156 80
imp 1157 80
all 1158
imp 1159 80
imp 1160 80
all 1161
imp 1162 80
= 17 1
imp 1163 1164
imp 1139 1165
= 151 700
imp 1167 80
all 1168
imp 1169 80
imp 1170 360
all 1171
all 1172
s 458
* 1174 5
s 1175
= 203 1176
imp 1177 80
all 1178
imp 1179 80
* 1 1176
+ 1181 118
= 17 1182
imp 1183 80
all 1184
imp 1185 80
imp 1186 80
imp 1180 1187
imp 1188 80
imp 1189 80
imp 1173 1190
imp 1191 80
imp 1192 80
imp 336 1193
imp 1194 80
imp 1195 80
all 1196
imp 1197 80
imp 1198 80
all 1199
imp 1200 80
= 364 1176
imp 1202 80
all 1203
imp 1204 80
+ 1181 103
= 17 1206
imp 1207 80
all 1208
imp 1209 80
imp 1210 80
imp 1205 1211
imp 1212 80
imp 1213 80
imp 1173 1214
imp 1215 80
imp 1216 80
imp 336 1217
imp 1218 80
imp 1219 80
all 1220
imp 1221 80
imp 1222 80
all 1223
imp 1224 80
imp 1225 95
imp 1201 1226
all 1227
spec 531 17 918
spec 1228 5 1229
spec 1166 1 1230
mp 527 1231 918
spec 3 17 918
subst 987 1084 17 1233 918
mp 492 1232 1234
spec 3 5 918
subst 1095 5 1 1235 1236
mp 1094 1104 1237
intro 1238
gen 1239
mp 1091 1092 1240
+ 458 700
= 151 1242
imp 1243 80
all 1244
imp 1245 80
imp 1246 360
all 1247
all 1248
+ 204 458
s 1250
* 1251 5
s 1252
= 364 1253
imp 1254 80
all 1255
imp 1256 80
* 1 1253
+ 1258 103
= 17 1259
imp 1260 80
all 1261
imp 1262 80
imp 1263 80
imp 1257 1264
imp 1265 80
imp 1266 80
imp 1249 1267
imp 1268 80
imp 1269 80
imp 336 1270
imp 1271 80
imp 1272 80
all 1273
imp 1274 80
imp 1275 80
all 1276
imp 1277 80
s 785
* 1279 1
= 5 1280
imp 1281 80
imp 1278 1282
imp 1283 80
imp 1284 80
all 1285
s 611
= 151 1287
imp 1288 80
all 1289
imp 1290 80
imp 1291 360
all 1292
all 1293
s 620
* 1295 5
s 1296
= 364 1297
imp 1298 80
all 1299
imp 1300 80
* 1 1297
+ 1302 103
= 17 1303
imp 1304 80
all 1305
imp 1306 80
imp 1307 80
imp 1301 1308
imp 1309 80
imp 1310 80
imp 1294 1311
imp 1312 80
imp 1313 80
imp 336 1314
imp 1315 80
imp 1316 80
all 1317
imp 1318 80
imp 1319 80
all 1320
imp 1321 80
s 1242
= 151 1323
imp 1324 80
all 1325
imp 1326 80
imp 1327 360
all 1328
all 1329
s 1251
* 1331 5
s 1332
= 364 1333
imp 1334 80
all 1335
imp 1336 80
* 1 1333
+ 1338 103
= 17 1339
imp 1340 80
all 1341
imp 1342 80
imp 1343 80
imp 1337 1344
imp 1345 80
imp 1346 80
imp 1330 1347
imp 1348 80
imp 1349 80
imp 336 1350
imp 1351 80
imp 1352 80
all 1353
imp 1354 80
imp 1355 80
all 1356
imp 1357 80
+ 610 873
= 151 1359
imp 1360 80
all 1361
imp 1362 80
imp 1363 360
all 1364
all 1365
* 1287 5
s 1367
= 364 1368
imp 1369 80
all 1370
imp 1371 80
* 1 1368
+ 1373 103
= 17 1374
imp 1375 80
all 1376
imp 1377 80
imp 1378 80
imp 1372 1379
imp 1380 80
imp 1381 80
imp 1366 1382
imp 1383 80
imp 1384 80
imp 336 1385
imp 1386 80
imp 1387 80
all 1388
imp 1389 80
imp 1390 80
all 1391
imp 1392 80
+ 103 204
s 1394
* 1395 1
= 5 1396
imp 1397 80
imp 1393 1398
imp 1399 80
imp 1400 80
all 1401
imp 1402 80
imp 1358 1403
+ 5 103
spec 502 1405 918
spec 1404 1 1406
+ 6 103
s 1405
+ 150 118
= 1410 1
+ 51 1405
= 1 1279
= 1279 1
+ 1405 51
+ 785 51
= 1416 1
+ 51 103
+ 5 1418
+ 17 392
+ 51 25
= 1420 1421
+ 103 8
+ 5 104
= 1423 1424
all 1425
spec 34 5 918
spec 1426 51 1427
spec 1422 103 1428
+ 5 828
+ 17 833
= 1431 25
+ 1 118
= 119 1433
spec 15 103 918
spec 1434 51 1435
refl 1430
law 1437
subst 1432 828 1418 1436 1438
+ 17 119
= 786 1440
+ 126 1
= 1442 1423
all 1443
spec 23 5 918
spec 1444 103 1445
spec 1441 51 1446
subst 1417 1430 1419 1439 1447
subst 1417 1419 1412 1429 1448
= 1 1416
+ 1405 0
s 1451
+ 785 0
s 1453
= 1454 167
add0 1405
law 1456
refl 1452
law 1458
subst 1455 1451 1405 1457 1459
addS 1405 0
law 1461
subst 1417 1452 1409 1460 1462
refl 1415
law 1464
subst 1450 1415 1409 1463 1465
subst 1414 1415 1412 1449 1466
refl 1409
law 1468
subst 1413 1409 1412 1467 1469
+ 51 5
+ 1471 103
+ 922 1
= 1473 1421
+ 1471 1
+ 51 8
= 1475 1476
all 1477
spec 23 51 918
spec 1478 5 1479
spec 1474 103 1480
= 1410 1433
= 150 1
+ 5 51
= 25 42
spec 15 5 918
spec 1485 51 1486
= 1 917
= 917 1
+ 5 0
s 1490
= 933 167
add0 5
law 1493
refl 1491
law 1495
subst 1492 1490 5 1494 1496
addS 5 0
law 1498
subst 1489 1491 6 1497 1499
refl 1484
law 1501
subst 1488 1484 6 1500 1502
subst 1483 1484 1471 1487 1503
refl 1408
law 1505
subst 1482 6 1471 1504 1506
subst 1411 1472 1412 1481 1507
subst 1411 1412 1409 1470 1508
subst 987 1408 1409 1509 918
mp 1322 1407 1510
+ 225 118
+ 1512 1
= 1513 17
imp 1514 80
all 1515
imp 1516 80
+ 103 118
s 1518
+ 1519 1
= 1520 17
imp 1521 80
all 1522
imp 1523 80
= 1513 1519
imp 1525 80
all 1526
imp 1527 80
+ 202 204
+ 1529 1
+ 118 204
s 1531
= 1530 1532
imp 1533 80
all 1534
imp 1535 80
+ 1532 1
= 1537 5
imp 1538 80
all 1539
imp 1540 80
= 1530 5
imp 1542 80
all 1543
imp 1544 80
imp 1541 1545
imp 1536 1546
+ 205 421
+ 1548 1
= 1549 17
imp 1550 80
all 1551
imp 1552 80
= 1549 5
imp 1554 80
all 1555
imp 1556 80
imp 99 1557
imp 1553 1558
all 1559
s 648
spec 116 1037 918
spec 1560 1561 1562
spec 1547 5 1563
= 1037 1561
= 1512 1
imp 1566 1545
spec 101 1037 918
spec 1567 1561 1568
+ 51 648
= 1 1519
= 1519 1
+ 648 51
+ 1518 51
= 1574 1
+ 17 1418
+ 103 392
+ 51 104
= 1577 1578
+ 118 8
+ 5 119
= 1580 1581
all 1582
spec 34 17 918
spec 1583 51 1584
spec 1579 103 1585
+ 17 828
+ 103 833
= 1588 104
refl 1587
law 1590
subst 1589 828 1418 1436 1591
+ 1518 1
+ 103 119
= 1593 1594
+ 118 5
+ 1596 1
= 1597 1580
all 1598
spec 23 17 918
spec 1599 103 1600
spec 1595 51 1601
subst 1575 1587 1576 1592 1602
subst 1575 1576 1570 1586 1603
= 1 1574
+ 648 0
s 1606
+ 1518 0
s 1608
= 1609 167
add0 648
law 1611
refl 1607
law 1613
subst 1610 1606 648 1612 1614
addS 648 0
law 1616
subst 1575 1607 1561 1615 1617
refl 1573
law 1619
subst 1605 1573 1561 1618 1620
subst 1572 1573 1570 1604 1621
refl 1561
law 1623
subst 1571 1561 1570 1622 1624
+ 922 103
+ 1418 1
= 1627 1578
spec 1478 17 1479
spec 1628 103 1629
= 1512 1433
refl 1037
law 1632
subst 1631 150 922 946 1633
subst 1566 1626 1570 1630 1634
subst 1566 1570 1561 1625 1635
mp 1565 1569 1636
mp 1528 1564 1637
* 1395 5
+ 1639 1
= 1640 17
imp 1641 80
all 1642
imp 1643 80
= 1520 1639
imp 1645 80
all 1646
imp 1647 80
* 620 17
= 1537 1649
imp 1650 80
all 1651
imp 1652 80
+ 1649 1
= 1654 5
imp 1655 80
all 1656
imp 1657 80
imp 1658 1541
imp 1653 1659
+ 204 421
s 1661
+ 1662 1
= 1663 17
imp 1664 80
all 1665
imp 1666 80
= 1663 5
imp 1668 80
all 1669
imp 1670 80
imp 99 1671
imp 1667 1672
all 1673
spec 116 1561 918
spec 1674 1280 1675
spec 1660 5 1676
= 7 1639
imp 1678 80
all 1679
imp 1680 80
= 1520 6
imp 1682 80
all 1683
imp 1684 80
= 1537 150
imp 1686 80
all 1687
imp 1688 80
imp 186 1541
imp 1689 1690
spec 1674 167 1675
spec 1691 1280 1692
= 1593 5
imp 1694 80
all 1695
imp 1696 80
+ 1531 1
= 1698 5
imp 1699 80
all 1700
imp 1701 80
= 1537 6
imp 1703 80
all 1704
imp 1705 80
imp 1702 1706
spec 157 648 918
spec 1707 1 1708
imp 1393 1702
spec 1710 1 918
mp 1278 1711 918
mp 1697 1709 1712
mp 1685 1693 1713
= 392 1394
imp 1715 80
all 1716
imp 1717 80
= 392 619
imp 1719 80
all 1720
imp 1721 80
= 7 621
imp 1723 80
all 1724
imp 1725 80
imp 1393 1726
imp 1722 1727
spec 608 785 918
spec 1728 1 1729
+ 204 1
= 1731 1394
imp 1732 80
all 1733
imp 1734 80
= 392 204
imp 1736 80
all 1737
imp 1738 80
= 392 421
imp 1740 80
all 1741
imp 1742 80
+ 421 1
= 1744 5
imp 1745 80
all 1746
imp 1747 80
imp 1748 557
imp 1743 1749
imp 99 557
imp 540 1751
all 1752
spec 116 51 918
spec 1753 118 1754
spec 1750 785 1755
mp 1739 1756 918
= 124 785
spec 1733 17 918
+ 1 204
= 1731 1760
spec 15 118 918
spec 1761 17 1762
mp 1758 1759 1763
intro 1764
mp 1735 1757 1765
mp 1718 1730 1766
mp 1278 1767 918
mp 1681 1714 1768
mp 1648 1677 1769
= 1280 5
= 1639 1
imp 1772 1658
spec 101 1280 918
spec 1773 5 1774
= 1 17
refl 5
law 1777
subst 1776 5 1280 918 1778
mp 1771 1775 1779
mp 1644 1770 1780
mp 1524 1638 1781
intro 1782
mp 1281 918 918
intro 1784
intro 1785
mp 1283 918 1786
intro 1787
dne 1788
mp 1281 1783 1789
intro 1790
mp 1278 918 918
intro 1792
intro 1793
mp 1283 918 1794
intro 1795
dne 1796
mp 1278 1791 1797
intro 1798
mp 1284 1799 918
mp 1517 918 1800
intro 1801
gen 1802
mp 1286 1511 1803
intro 1804
dne 1805
intro 1806
gen 1807
intro 1808
gen 1809
mp 1046 1241 1810
intro 1811
intro 1812
gen 1813
gen 1814
mp 660 999 1815
intro 1816
* 225 17
= 7 1818
imp 1819 80
all 1820
imp 1821 80
spec 53 1 918
= 321 150
imp 1824 80
all 1825
imp 1826 80
= 321 225
imp 1828 80
all 1829
imp 1830 80
* 51 17
s 1832
+ 1833 1
= 1834 961
imp 1835 80
all 1836
imp 1837 80
imp 99 1838
imp 540 1839
imp 1831 1840
= 321 202
imp 1842 80
all 1843
imp 1844 80
= 1834 210
imp 1846 80
all 1847
imp 1848 80
imp 99 1849
imp 540 1850
imp 1845 1851
all 1852
= 321 103
imp 1854 80
all 1855
imp 1856 80
= 1834 139
imp 1858 80
all 1859
imp 1860 80
imp 99 1861
imp 540 1862
imp 1857 1863
all 1864
all 1865
spec 552 51 918
spec 1866 6 1867
spec 1853 1 1868
spec 1841 1 1869
= 321 6
imp 1871 80
all 1872
imp 1873 80
imp 557 1874
spec 157 51 918
spec 1875 5 1876
mp 540 1877 918
mp 1827 1870 1878
imp 492 557
spec 600 5 918
spec 1880 1 1881
mp 598 1882 918
mp 557 1879 1883
spec 83 1 918
mp 83 1884 1885
subst 1822 52 1 1823 1886
intro 1887
intro 1888
gen 1889
gen 1890
mp 609 1817 1891
intro 1892
imp 457 557
all 1894
imp 600 1895
all 1896
imp 388 557
all 1898
ind 600
= 1 5
spec 390 1 918
mp 388 1902 918
refl 1
law 1904
subst 1901 1 51 1903 1905
spec 396 0 918
subst 557 51 1 1906 1907
intro 1908
gen 1909
mp 1899 1900 1910
= 151 1174
imp 1912 80
all 1913
imp 1914 80
imp 1915 360
all 1916
all 1917
s 205
* 1919 5
s 1920
= 364 1921
imp 1922 80
all 1923
imp 1924 80
* 1 1921
+ 1926 103
= 17 1927
imp 1928 80
all 1929
imp 1930 80
imp 1931 80
imp 1925 1932
imp 1933 80
imp 1934 80
imp 1918 1935
imp 1936 80
imp 1937 80
imp 336 1938
imp 1939 80
imp 1940 80
all 1941
imp 1942 80
imp 1943 80
all 1944
imp 1945 80
= 5 230
imp 1947 80
imp 1163 1948
imp 1949 80
imp 1950 80
all 1951
imp 1952 80
imp 1946 1953
spec 502 5 918
spec 1954 1 1955
mp 457 1956 918
subst 1776 5 493 918 1778
= 392 225
imp 1959 80
all 1960
imp 1961 80
= 392 202
imp 1963 80
all 1964
imp 1965 80
= 392 210
imp 1967 80
all 1968
imp 1969 80
imp 557 1970
imp 1966 1971
spec 564 150 918
spec 1972 1 1973
mp 1962 1974 948
imp 1163 557
spec 1976 1 918
mp 492 1977 918
mp 557 1975 1978
subst 557 493 5 1958 1979
intro 1980
mp 494 918 918
intro 1982
intro 1983
mp 496 918 1984
intro 1985
dne 1986
mp 494 1981 1987
intro 1988
mp 492 918 918
intro 1990
intro 1991
mp 496 918 1992
intro 1993
dne 1994
mp 492 1989 1995
intro 1996
mp 497 1997 918
mp 540 918 1998
intro 1999
gen 2000
mp 499 1957 2001
intro 2002
dne 2003
intro 2004
gen 2005
intro 2006
gen 2007
mp 1897 1911 2008
mp 601 1893 2009
intro 2010
* 51 51
+ 2012 1
= 2013 66
imp 2014 80
all 2015
imp 2016 80
= 392 2012
imp 2018 80
all 2019
imp 2020 80
= 2013 5
imp 2022 80
all 2023
imp 2024 80
imp 2025 557
imp 2021 2026
spec 1753 2012 1754
spec 2027 56 2028
= 51 2012
= 51 1
imp 2031 557
spec 101 51 918
spec 2032 2012 2033
= 1 2012
spec 53 51 918
refl 2012
law 2037
subst 2035 2012 51 2036 2038
mp 2030 2034 2039
mp 2021 2029 2040
= 392 103
imp 2042 80
all 2043
imp 2044 80
= 2013 139
imp 2046 80
all 2047
imp 2048 80
imp 557 2049
imp 2045 2050
= 392 118
imp 2052 80
all 2053
imp 2054 80
+ 1832 1
* 118 5
= 2056 2057
imp 2058 80
all 2059
imp 2060 80
imp 99 2061
imp 2055 2062
all 2063
= 2056 139
imp 2065 80
all 2066
imp 2067 80
imp 99 2068
imp 2045 2069
all 2070
all 2071
spec 148 51 918
spec 2072 5 2073
spec 2064 51 2074
spec 2051 1 2075
mp 540 2076 918
mp 557 2077 918
mp 2017 2041 2078
intro 2079
intro 2080
gen 2081
gen 2082
mp 565 2011 2083
intro 2084
* 202 17
+ 2086 1
= 2087 139
imp 2088 80
all 2089
imp 2090 80
= 542 2086
imp 2092 80
all 2093
imp 2094 80
* 204 103
s 2096
+ 2097 1
* 205 103
= 2098 2099
imp 2100 80
all 2101
imp 2102 80
+ 2099 1
= 2104 5
imp 2105 80
all 2106
imp 2107 80
= 2098 5
imp 2109 80
all 2110
imp 2111 80
imp 2108 2112
imp 2103 2113
* 421 118
s 2115
+ 2116 1
= 2117 17
imp 2118 80
all 2119
imp 2120 80
= 2117 5
imp 2122 80
all 2123
imp 2124 80
imp 99 2125
imp 2121 2126
all 2127
s 139
spec 116 2129 918
spec 2128 961 2130
spec 2114 67 2131
+ 137 51
+ 2133 1
= 2134 2086
imp 2135 80
all 2136
imp 2137 80
= 542 2133
imp 2139 80
all 2140
imp 2141 80
+ 2096 51
= 2098 2143
imp 2144 80
all 2145
imp 2146 80
+ 2143 1
= 2148 5
imp 2149 80
all 2150
imp 2151 80
imp 2152 2112
imp 2147 2153
+ 139 51
spec 2128 2155 2130
spec 2154 961 2156
= 2129 2155
= 541 1
imp 2159 2112
spec 101 2129 918
spec 2160 2155 2161
* 5 103
+ 51 2163
= 1 2133
= 2133 1
+ 2163 51
* 17 118
+ 2168 1
+ 1 2168
= 2169 2170
spec 15 2163 918
spec 2171 51 2172
+ 1 51
= 2133 2174
* 118 1
* 1 118
= 2176 2177
spec 63 103 918
spec 2178 5 2179
refl 2155
law 2181
subst 2175 139 2163 2180 2182
subst 2166 2167 2164 2173 2183
subst 2165 2155 2164 2184 2182
s 2163
+ 2168 51
= 1 2187
= 2187 1
+ 2163 0
s 2190
+ 2168 0
s 2192
= 2193 167
add0 2163
law 2195
refl 2191
law 2197
subst 2194 2190 2163 2196 2198
addS 2163 0
law 2200
subst 2189 2191 2186 2199 2201
refl 2167
law 2203
subst 2188 2167 2186 2202 2204
= 541 167
refl 2129
law 2207
subst 2206 139 2163 2180 2208
subst 2159 2186 2167 2205 2209
subst 2159 2167 2164 2173 2210
subst 2159 2164 2155 2185 2211
mp 2158 2162 2212
mp 2142 2157 2213
+ 137 17
+ 2215 1
= 2216 2086
imp 2217 80
all 2218
imp 2219 80
= 2134 2215
imp 2221 80
all 2222
imp 2223 80
+ 2096 103
= 2148 2225
imp 2226 80
all 2227
imp 2228 80
+ 2225 1
= 2230 5
imp 2231 80
all 2232
imp 2233 80
imp 2234 2152
imp 2229 2235
+ 2115 51
+ 2237 1
= 2238 17
imp 2239 80
all 2240
imp 2241 80
= 2238 5
imp 2243 80
all 2244
imp 2245 80
imp 99 2246
imp 2242 2247
all 2248
+ 139 5
spec 116 2155 918
spec 2249 2250 2251
spec 2236 961 2252
= 138 137
imp 2254 80
all 2255
imp 2256 80
+ 2096 1
= 2258 2096
imp 2259 80
all 2260
imp 2261 80
+ 2096 5
= 2148 2263
imp 2264 80
all 2265
imp 2266 80
imp 557 2267
imp 2262 2268
+ 2115 1
= 2270 2115
imp 2271 80
all 2272
imp 2273 80
+ 2115 17
+ 2275 1
+ 2115 5
= 2276 2277
imp 2278 80
all 2279
imp 2280 80
imp 99 2281
imp 2274 2282
all 2283
* 458 204
+ 2285 1
= 2286 103
imp 2287 80
all 2288
imp 2289 80
+ 2285 17
+ 2291 1
= 2292 126
imp 2293 80
all 2294
imp 2295 80
imp 99 2296
imp 2290 2297
all 2298
all 2299
spec 135 139 918
spec 2300 139 2301
spec 2284 51 2302
spec 2269 5 2303
spec 83 139 918
mp 2257 2304 2305
mp 540 2306 918
mp 2224 2253 2307
= 2250 961
= 2215 1
imp 2310 2234
spec 101 2250 918
spec 2311 961 2312
+ 5 2163
= 1 2086
= 2086 1
* 1418 5
+ 51 118
* 2318 17
= 2319 1
+ 322 139
+ 1832 137
= 2322 1
+ 5 139
+ 17 137
= 2325 25
refl 2324
law 2327
subst 2326 139 2163 2180 2328
+ 1 137
= 2322 2330
spec 53 5 918
refl 2321
law 2333
subst 2331 322 5 2332 2334
subst 2323 2324 2314 2329 2335
* 2318 1
+ 52 2176
= 2337 2338
* 1471 1
+ 52 56
= 2340 2341
all 2342
spec 77 51 918
spec 2343 103 2344
spec 2339 5 2345
subst 2320 2321 2314 2336 2346
* 1 17
= 2086 2348
= 202 1
= 1 833
= 833 1
+ 118 0
s 2353
= 2354 167
add0 103
law 2356
refl 935
law 2358
subst 2355 934 103 2357 2359
addS 103 0
law 2361
subst 2352 935 225 2360 2362
refl 828
law 2364
subst 2351 828 225 2363 2365
subst 2350 828 1418 1436 2366
refl 961
law 2368
subst 2349 225 1418 2367 2369
subst 2316 2317 2314 2347 2370
subst 2315 961 2314 2371 2369
+ 2163 5
spec 2171 5 2172
= 2215 42
refl 2250
law 2376
subst 2375 139 2163 2180 2377
subst 2310 2373 2314 2374 2378
subst 2310 2314 961 2372 2379
mp 2309 2313 2380
mp 2220 2308 2381
mp 2138 2214 2382
mp 2095 2132 2383
= 1112 118
imp 2385 80
all 2386
imp 2387 80
= 2104 2057
imp 2389 80
all 2390
imp 2391 80
imp 112 2392
imp 2388 2393
+ 422 1
= 2395 204
imp 2396 80
all 2397
imp 2398 80
* 422 17
+ 2400 1
* 204 5
= 2401 2402
imp 2403 80
all 2404
imp 2405 80
imp 99 2406
imp 2399 2407
all 2408
+ 1174 1
= 2410 103
imp 2411 80
all 2412
imp 2413 80
* 1174 17
+ 2415 1
= 2416 139
imp 2417 80
all 2418
imp 2419 80
imp 99 2420
imp 2414 2421
all 2422
all 2423
spec 148 225 918
spec 2424 17 2425
spec 2409 5 2426
spec 2394 1 2427
mp 536 2428 918
mp 99 2429 918
mp 2091 2384 2430
intro 2431
intro 2432
intro 2433
gen 2434
gen 2435
gen 2436
gen 2437
mp 553 2085 2438
intro 2439
= 203 1921
imp 2441 80
all 2442
imp 2443 80
+ 1926 118
= 17 2445
imp 2446 80
all 2447
imp 2448 80
imp 2449 80
imp 2444 2450
imp 2451 80
imp 2452 80
imp 1918 2453
imp 2454 80
imp 2455 80
imp 336 2456
imp 2457 80
imp 2458 80
all 2459
imp 2460 80
imp 2461 80
all 2462
imp 2463 80
imp 1946 95
imp 2464 2465
all 2466
all 2467
imp 531 2468
all 2469
= 203 323
imp 2471 80
all 2472
imp 2473 80
+ 328 118
= 17 2475
imp 2476 80
all 2477
imp 2478 80
imp 2479 80
imp 2474 2480
imp 2481 80
imp 2482 80
imp 363 2483
imp 2484 80
imp 2485 80
imp 336 2486
imp 2487 80
imp 2488 80
all 2489
imp 2490 80
imp 2491 80
all 2492
imp 2493 80
imp 388 95
imp 2494 2495
all 2496
all 2497
ind 531
spec 390 5 918
mp 2494 2500 918
subst 1164 51 1 1906 2501
intro 2502
intro 2503
gen 2504
gen 2505
mp 2498 2499 2506
= 17 230
imp 2508 80
imp 1163 2509
imp 2510 80
imp 2511 80
all 2512
s 610
= 151 2514
imp 2515 80
all 2516
imp 2517 80
imp 2518 360
all 2519
all 2520
s 422
* 2522 5
s 2523
= 364 2524
imp 2525 80
all 2526
imp 2527 80
* 1 2524
+ 2529 103
= 17 2530
imp 2531 80
all 2532
imp 2533 80
imp 2534 80
imp 2528 2535
imp 2536 80
imp 2537 80
imp 2521 2538
imp 2539 80
imp 2540 80
imp 336 2541
imp 2542 80
imp 2543 80
all 2544
imp 2545 80
imp 2546 80
all 2547
imp 2548 80
= 5 213
imp 2550 80
imp 1225 2551
imp 2552 80
imp 2553 80
all 2554
imp 2555 80
imp 2549 2556
spec 502 17 918
spec 2557 5 2558
mp 2464 2559 918
= 17 213
imp 2561 80
imp 1225 2562
imp 2563 80
imp 2564 80
all 2565
= 203 2524
imp 2567 80
all 2568
imp 2569 80
+ 2529 118
= 17 2571
imp 2572 80
all 2573
imp 2574 80
imp 2575 80
imp 2570 2576
imp 2577 80
imp 2578 80
imp 2521 2579
imp 2580 80
imp 2581 80
imp 336 2582
imp 2583 80
imp 2584 80
all 2585
imp 2586 80
imp 2587 80
all 2588
imp 2589 80
s 700
= 151 2591
imp 2592 80
all 2593
imp 2594 80
imp 2595 360
all 2596
all 2597
s 1174
* 2599 5
s 2600
= 364 2601
imp 2602 80
all 2603
imp 2604 80
* 1 2601
+ 2606 103
= 17 2607
imp 2608 80
all 2609
imp 2610 80
imp 2611 80
imp 2605 2612
imp 2613 80
imp 2614 80
imp 2598 2615
imp 2616 80
imp 2617 80
imp 336 2618
imp 2619 80
imp 2620 80
all 2621
imp 2622 80
imp 2623 80
all 2624
imp 2625 80
= 151 873
imp 2627 80
all 2628
imp 2629 80
imp 2630 360
all 2631
all 2632
* 2514 5
s 2634
= 364 2635
imp 2636 80
all 2637
imp 2638 80
* 1 2635
+ 2640 103
= 17 2641
imp 2642 80
all 2643
imp 2644 80
imp 2645 80
imp 2639 2646
imp 2647 80
imp 2648 80
imp 2633 2649
imp 2650 80
imp 2651 80
imp 336 2652
imp 2653 80
imp 2654 80
all 2655
imp 2656 80
imp 2657 80
all 2658
imp 2659 80
* 205 1
= 5 2661
imp 2662 80
imp 2660 2663
imp 2664 80
imp 2665 80
all 2666
imp 2667 80
imp 2626 2668
spec 502 103 918
spec 2669 5 2670
mp 2590 2671 918
= 103 17
= 118 1
* 205 17
= 2675 1
= 1 103
mp 2561 918 918
intro 2678
intro 2679
mp 2563 918 2680
intro 2681
dne 2682
refl 17
law 2684
subst 2677 17 213 2683 2685
= 2675 2661
= 1112 2635
imp 2688 80
all 2689
imp 2690 80
+ 2640 204
= 17 2692
imp 2693 80
all 2694
imp 2695 80
imp 2696 80
imp 2691 2697
imp 2698 80
imp 2699 80
imp 2633 2700
imp 2701 80
imp 2702 80
imp 336 2703
imp 2704 80
imp 2705 80
all 2706
imp 2707 80
imp 2708 80
all 2709
imp 2710 80
imp 2660 1164
imp 2711 2712
v n11
= 151 2714
imp 2715 80
all 2716
imp 2717 80
imp 2718 360
all 2719
all 2720
* 2591 5
s 2722
= 203 2723
imp 2724 80
all 2725
imp 2726 80
* 1 2723
+ 2728 118
= 17 2729
imp 2730 80
all 2731
imp 2732 80
imp 2733 80
imp 2727 2734
imp 2735 80
imp 2736 80
imp 2721 2737
imp 2738 80
imp 2739 80
imp 336 2740
imp 2741 80
imp 2742 80
all 2743
imp 2744 80
imp 2745 80
all 2746
imp 2747 80
= 364 2723
imp 2749 80
all 2750
imp 2751 80
+ 2728 103
= 17 2753
imp 2754 80
all 2755
imp 2756 80
imp 2757 80
imp 2752 2758
imp 2759 80
imp 2760 80
imp 2721 2761
imp 2762 80
imp 2763 80
imp 336 2764
imp 2765 80
imp 2766 80
all 2767
imp 2768 80
imp 2769 80
all 2770
imp 2771 80
imp 2772 95
imp 2748 2773
all 2774
spec 2775 5 918
spec 2713 1 2776
= 103 210
imp 2778 80
imp 1201 2779
mp 1201 918 918
intro 2781
intro 2782
mp 2780 918 2783
intro 2784
dne 2785
mp 1201 2777 2786
mp 1225 918 918
intro 2788
intro 2789
mp 2563 918 2790
intro 2791
dne 2792
mp 1225 2787 2793
refl 210
law 2795
subst 2687 5 1 2794 2796
subst 2676 213 17 2686 2797
mp 2778 918 918
intro 2799
intro 2800
mp 2780 918 2801
intro 2802
dne 2803
subst 2674 210 17 2798 2804
mp 2673 918 2805
intro 2806
gen 2807
mp 2566 2672 2808
intro 2809
dne 2810
mp 37 918 2811
intro 2812
gen 2813
mp 2513 2560 2814
intro 2815
dne 2816
intro 2817
intro 2818
gen 2819
gen 2820
intro 2821
gen 2822
mp 2470 2507 2823
mp 532 2440 2824
intro 2825
imp 2513 80
= 103 213
imp 2828 80
imp 1225 2829
imp 2830 80
imp 2831 80
all 2832
imp 2833 80
s 2675
= 7 2835
imp 2836 80
all 2837
imp 2838 80
* 1 2835
+ 2840 5
= 103 2841
imp 2842 80
all 2843
imp 2844 80
imp 2845 80
imp 2839 2846
imp 2847 80
imp 2848 80
all 2849
= 204 264
imp 2851 80
all 2852
imp 2853 80
imp 2854 80
imp 262 2855
imp 2856 80
imp 2857 80
all 2858
imp 2859 80
all 2860
spec 419 5 918
spec 2861 1 2862
spec 417 103 2863
= 118 2661
imp 2865 80
imp 2660 2866
imp 2867 80
imp 2868 80
all 2869
imp 2870 80
spec 2869 1 918
= 118 329
imp 2873 80
all 2874
imp 2875 80
imp 2876 80
imp 327 2877
imp 2878 80
= 421 264
imp 2880 80
all 2881
imp 2882 80
imp 2883 80
imp 262 2884
imp 2885 80
= 421 352
imp 2887 80
all 2888
imp 2889 80
imp 2890 80
imp 350 2891
imp 2892 80
imp 2886 2893
imp 1108 2894
all 2895
all 2896
= 151 1114
imp 2898 80
all 2899
imp 2900 80
+ 1119 17
= 118 2902
imp 2903 80
all 2904
imp 2905 80
imp 2906 80
imp 2901 2907
imp 2908 80
imp 2909 80
imp 2897 2910
imp 2911 80
imp 2912 80
imp 2879 2913
imp 2914 80
imp 2915 80
all 2916
imp 2917 80
spec 1223 17 918
= 321 1833
imp 2920 80
all 2921
imp 2922 80
* 1 1833
+ 2924 51
= 103 2925
imp 2926 80
all 2927
imp 2928 80
imp 2929 80
imp 2923 2930
imp 2931 80
* 150 118
s 2933
= 7 2934
imp 2935 80
all 2936
imp 2937 80
* 1 2934
+ 2939 5
= 204 2940
imp 2941 80
all 2942
imp 2943 80
imp 2944 80
imp 2938 2945
imp 2946 80
* 344 118
s 2948
= 343 2949
imp 2950 80
all 2951
imp 2952 80
* 1 2949
+ 2954 341
= 204 2955
imp 2956 80
all 2957
imp 2958 80
imp 2959 80
imp 2953 2960
imp 2961 80
imp 2947 2962
imp 462 2963
all 2964
all 2965
imp 2966 2849
imp 2967 80
imp 2968 80
imp 2932 2969
imp 2970 80
spec 2916 5 918
mp 2932 918 918
= 364 2514
imp 2974 80
all 2975
imp 2976 80
* 225 204
s 2978
= 7 2979
imp 2980 80
all 2981
imp 2982 80
* 1 2979
+ 2984 5
= 421 2985
imp 2986 80
all 2987
imp 2988 80
imp 2989 80
imp 2983 2990
imp 2991 80
+ 962 1
s 225
* 2994 204
s 2995
= 2993 2996
imp 2997 80
all 2998
imp 2999 80
* 1 2996
+ 3001 961
= 421 3002
imp 3003 80
all 3004
imp 3005 80
imp 3006 80
imp 3000 3007
imp 3008 80
imp 2992 3009
imp 2977 3010
* 150 421
s 3012
= 7 3013
imp 3014 80
all 3015
imp 3016 80
* 1 3013
+ 3018 5
= 458 3019
imp 3020 80
all 3021
imp 3022 80
imp 3023 80
imp 3017 3024
imp 3025 80
* 344 421
s 3027
= 343 3028
imp 3029 80
all 3030
imp 3031 80
* 1 3028
+ 3033 341
= 458 3034
imp 3035 80
all 3036
imp 3037 80
imp 3038 80
imp 3032 3039
imp 3040 80
imp 3026 3041
imp 2595 3042
all 3043
spec 3044 5 918
spec 3011 1 3045
+ 458 1
= 3047 1174
imp 3048 80
all 3049
imp 3050 80
= 364 610
imp 3052 80
all 3053
imp 3054 80
+ 610 1
= 3056 5
imp 3057 80
all 3058
imp 3059 80
= 364 5
imp 3061 80
all 3062
imp 3063 80
imp 3060 3064
imp 3055 3065
= 203 17
imp 3067 80
all 3068
imp 3069 80
= 203 5
imp 3071 80
all 3072
imp 3073 80
imp 99 3074
imp 3070 3075
all 3076
spec 116 6 918
spec 3077 421 3078
spec 3066 422 3079
mp 462 3080 918
spec 93 421 918
mp 3051 3081 3082
mp 1915 3046 3083
mp 2947 3084 918
intro 3085
intro 3086
gen 3087
gen 3088
mp 2966 918 3089
mp 2848 3090 918
intro 3091
mp 2968 2973 3092
intro 3093
mp 2971 2972 3094
intro 3095
mp 2918 2919 3096
intro 3097
mp 1225 918 3098
+ 467 1
* 1919 17
s 3101
= 3100 3102
imp 3103 80
all 3104
imp 3105 80
* 1 3102
+ 3107 466
= 103 3108
imp 3109 80
all 3110
imp 3111 80
imp 3112 80
imp 3106 3113
imp 3114 80
= 203 3102
imp 3116 80
all 3117
imp 3118 80
+ 3107 118
= 103 3120
imp 3121 80
all 3122
imp 3123 80
imp 3124 80
imp 3119 3125
imp 3126 80
* 2522 103
s 3128
= 1112 3129
imp 3130 80
all 3131
imp 3132 80
* 1 3129
+ 3134 204
= 118 3135
imp 3136 80
all 3137
imp 3138 80
imp 3139 80
imp 3133 3140
imp 3141 80
= 7 3129
imp 3143 80
all 3144
imp 3145 80
+ 3134 5
= 118 3147
imp 3148 80
all 3149
imp 3150 80
imp 3151 80
imp 3146 3152
imp 3153 80
imp 3154 2674
imp 3142 3155
* 2599 118
s 3157
= 151 3158
imp 3159 80
all 3160
imp 3161 80
* 1 3158
+ 3163 17
= 204 3164
imp 3165 80
all 3166
imp 3167 80
imp 3168 80
imp 3162 3169
imp 3170 80
= 7 3158
imp 3172 80
all 3173
imp 3174 80
+ 3163 5
= 204 3176
imp 3177 80
all 3178
imp 3179 80
imp 3180 80
imp 3175 3181
imp 3182 80
imp 3183 95
imp 3171 3184
all 3185
= 151 2979
imp 3187 80
all 3188
imp 3189 80
+ 2984 17
= 421 3191
imp 3192 80
all 3193
imp 3194 80
imp 3195 80
imp 3190 3196
imp 3197 80
imp 2992 95
imp 3198 3199
all 3200
all 3201
= 458 293
imp 3203 80
all 3204
imp 3205 80
imp 3206 80
imp 291 3207
imp 3208 80
= 458 305
imp 3210 80
all 3211
imp 3212 80
imp 3213 80
imp 304 3214
imp 3215 80
imp 3216 95
imp 3209 3217
all 3218
all 3219
all 3220
spec 318 17 918
spec 3221 5 3222
spec 3202 202 3223
spec 3186 103 3224
spec 3156 213 3225
mp 3127 3226 918
= 1112 205
imp 3228 80
all 3229
imp 3230 80
= 2395 422
imp 3232 80
all 3233
imp 3234 80
* 422 103
s 3236
= 7 3237
imp 3238 80
all 3239
imp 3240 80
* 1 3237
+ 3242 5
= 118 3243
imp 3244 80
all 3245
imp 3246 80
imp 3247 80
imp 3241 3248
imp 3249 80
+ 1114 1
= 3251 3129
imp 3252 80
all 3253
imp 3254 80
+ 3134 1113
= 118 3256
imp 3257 80
all 3258
imp 3259 80
imp 3260 80
imp 3255 3261
imp 3262 80
imp 3250 3263
imp 3235 3264
imp 1915 2963
all 3266
spec 3267 118 918
spec 3265 1 3268
spec 83 202 918
mp 3231 3269 3270
mp 2848 3271 918
mp 3115 3227 3272
mp 2828 3099 3273
intro 3274
mp 2831 2872 3275
intro 3276
mp 2871 918 3277
intro 3278
gen 3279
mp 2850 2864 3280
intro 3281
dne 3282
intro 3283
mp 445 918 918
intro 3285
intro 3286
mp 447 918 3287
intro 3288
dne 3289
mp 445 3284 3290
intro 3291
mp 429 918 918
intro 3293
intro 3294
mp 447 918 3295
intro 3296
dne 3297
mp 429 3292 3298
intro 3299
mp 448 918 918
intro 3301
intro 3302
mp 450 918 3303
intro 3304
dne 3305
mp 448 3300 3306
intro 3307
mp 336 918 918
intro 3309
intro 3310
mp 450 918 3311
intro 3312
dne 3313
mp 336 3308 3314
intro 3315
mp 451 3316 918
mp 2834 918 3317
intro 3318
gen 3319
mp 453 918 3320
intro 3321
dne 3322
mp 2827 918 3323
intro 3324
gen 3325
mp 456 918 3326
intro 3327
dne 3328
intro 3329
gen 3330
gen 3331
mp 503 2826 3332
intro 3333
imp 280 80
all 3335
* 287 1
+ 3337 5
= 3338 17
imp 3339 80
all 3340
imp 3341 80
imp 3342 80
imp 304 3343
imp 3344 80
imp 3345 80
all 3346
imp 3347 80
* 167 5
spec 408 3349 918
spec 3348 17 3350
imp 312 80
all 3352
imp 3353 80
spec 3352 1 918
= 3338 204
imp 3356 80
all 3357
imp 3358 80
imp 3359 80
imp 304 3360
imp 3361 80
imp 3362 312
* 150 204
s 3364
= 7 3365
imp 3366 80
all 3367
imp 3368 80
* 3365 1
+ 3370 5
= 3371 421
imp 3372 80
all 3373
imp 3374 80
imp 3375 80
imp 3369 3376
imp 3377 80
* 1 3365
+ 3379 5
= 421 3380
imp 3381 80
all 3382
imp 3383 80
imp 3384 80
imp 3369 3385
imp 3386 80
imp 3378 3387
all 3388
= 273 458
imp 3390 80
all 3391
imp 3392 80
imp 3393 80
imp 262 3394
imp 3395 80
= 458 264
imp 3397 80
all 3398
imp 3399 80
imp 3400 80
imp 262 3401
imp 3402 80
imp 3396 3403
all 3404
all 3405
spec 413 103 918
spec 3406 17 3407
spec 3389 5 3408
spec 3363 1 3409
mp 280 3410 918
mp 271 3355 3411
intro 3412
mp 3354 918 3413
intro 3414
gen 3415
mp 3336 3351 3416
intro 3417
dne 3418
gen 3419
gen 3420
gen 3421
mp 420 3334 3422
intro 3423
mp 262 918 918
intro 3425
intro 3426
mp 279 918 3427
intro 3428
dne 3429
mp 262 918 3430
mp 277 918 918
intro 3432
intro 3433
mp 279 918 3434
intro 3435
dne 3436
spec 295 1 918
= 204 1
* 287 5
+ 3440 17
= 3441 42
= 3337 292
spec 63 258 918
spec 3443 1 3444
refl 273
law 3446
subst 3442 272 263 3445 3447
= 1 3441
subst 3449 273 118 918 3447
subst 3439 273 264 3448 3450
mp 265 3438 3451
intro 3452
mp 297 918 3453
intro 3454
gen 3455
mp 276 3437 3456
intro 3457
dne 3458
mp 268 3431 3459
intro 3460
intro 3461
gen 3462
gen 3463
gen 3464
gen 3465
mp 414 3424 3466
intro 3467
= 243 150
imp 3469 80
all 3470
imp 3471 80
imp 3472 80
imp 242 3473
imp 3474 80
imp 3475 80
all 3476
imp 3477 80
imp 407 3478
all 3479
= 7 150
imp 3481 80
all 3482
imp 3483 80
+ 493 5
= 3485 0
imp 3486 80
all 3487
imp 3488 80
imp 3489 80
imp 3484 3490
imp 3491 80
imp 3492 80
all 3493
imp 3494 80
ind 407
+ 55 0
= 3497 0
imp 3498 80
all 3499
imp 3500 80
imp 3501 80
imp 396 3502
imp 3503 80
spec 3493 0 918
spec 396 1 918
mp 396 918 3506
* 167 0
+ 3508 0
= 3509 0
spec 3499 0 918
* 6 0
+ 3512 0
= 3513 1
mul0 167
law 3515
add0 3508
law 3517
subst 3514 3508 0 3516 3518
mp 3510 3511 3519
intro 3520
mp 3501 3507 3521
intro 3522
mp 3504 3505 3523
intro 3524
mp 3495 3496 3525
= 7 202
imp 3527 80
all 3528
imp 3529 80
+ 213 5
= 3531 225
imp 3532 80
all 3533
imp 3534 80
imp 3535 80
imp 3530 3536
imp 3537 80
imp 3538 80
all 3539
imp 3540 80
mp 401 918 918
intro 3542
intro 3543
mp 403 918 3544
intro 3545
dne 3546
= 7 205
imp 3548 80
all 3549
imp 3550 80
+ 2661 5
= 3552 202
imp 3553 80
all 3554
imp 3555 80
imp 3556 80
imp 3551 3557
imp 3558 80
imp 3559 80
all 3560
imp 3561 80
= 6 225
imp 3563 80
+ 344 1
= 3565 202
imp 3566 80
all 3567
imp 3568 80
+ 213 150
= 3570 225
imp 3571 80
all 3572
imp 3573 80
imp 3574 80
imp 3569 3575
imp 3576 80
spec 3560 6 918
= 151 202
imp 3579 80
all 3580
imp 3581 80
imp 1483 80
+ 2994 1
= 3584 5
imp 3585 80
all 3586
imp 3587 80
imp 3583 3588
imp 3064 3589
spec 189 6 918
spec 3590 225 3591
mp 3582 3592 918
mp 3564 3593 918
mp 3569 918 3594
+ 230 6
= 3596 150
spec 3572 1 918
+ 210 150
= 3599 1
s 243
+ 210 17
s 3602
= 3603 167
refl 3601
law 3605
subst 3604 243 17 918 3606
addS 230 5
law 3608
subst 3600 3601 150 3607 3609
mp 3597 3598 3610
intro 3611
mp 3574 3595 3612
intro 3613
mp 3577 3578 3614
intro 3615
mp 3562 918 3616
intro 3617
+ 213 0
= 3619 225
imp 3620 80
all 3621
imp 3622 80
imp 3623 80
imp 1966 3624
imp 3625 80
spec 3560 0 918
spec 396 103 918
mp 1966 918 3628
* 225 167
+ 3630 0
= 3631 150
spec 3621 167 918
* 202 6
+ 3634 0
= 3635 1
+ 230 225
+ 210 202
= 3638 1
+ 61 1
+ 61 150
= 3640 3641
= 1 202
= 1 150
refl 6
law 3645
subst 3644 6 225 918 3646
refl 225
law 3648
subst 3643 225 6 3647 3649
+ 55 6
refl 3651
law 3652
subst 3642 6 225 3650 3653
subst 3639 3596 150 3610 3654
mulS 225 1
law 3656
add0 3630
law 3658
subst 3636 3630 3637 3657 3659
subst 3636 3637 150 3655 3660
mp 3632 3633 3661
intro 3662
mp 3623 3629 3663
intro 3664
mp 3626 3627 3665
intro 3666
mp 3562 918 3667
intro 3668
mp 3564 3618 3669
intro 3670
dne 3671
mp 3562 918 3672
intro 3673
gen 3674
mp 400 3547 3675
intro 3676
dne 3677
intro 3678
mp 242 918 918
intro 3680
intro 3681
mp 403 918 3682
intro 3683
dne 3684
mp 242 3679 3685
mp 3541 918 3686
intro 3687
gen 3688
mp 406 918 3689
intro 3690
dne 3691
intro 3692
gen 3693
mp 3480 3526 3694
gen 3695
mp 409 3468 3696
intro 3697
imp 88 396
spec 157 0 918
spec 3699 1 3700
spec 88 1 918
mp 88 3701 3702
gen 3703
mp 397 3698 3704
intro 3705
= 5 51
= 17 51
= 203 1833
imp 3709 80
all 3710
imp 3711 80
+ 2924 118
= 103 3713
imp 3714 80
all 3715
imp 3716 80
imp 3717 80
imp 3712 3718
imp 3719 80
= 7 1833
imp 3721 80
all 3722
imp 3723 80
+ 2924 5
= 103 3725
imp 3726 80
all 3727
imp 3728 80
imp 3729 80
imp 3724 3730
imp 3731 80
= 103 1
imp 3732 3733
imp 3720 3734
* 51 103
s 3736
= 151 3737
imp 3738 80
all 3739
imp 3740 80
* 1 3737
+ 3742 17
= 118 3743
imp 3744 80
all 3745
imp 3746 80
imp 3747 80
imp 3741 3748
imp 3749 80
= 7 3737
imp 3751 80
all 3752
imp 3753 80
+ 3742 5
= 118 3755
imp 3756 80
all 3757
imp 3758 80
imp 3759 80
imp 3754 3760
imp 3761 80
imp 3762 95
imp 3750 3763
all 3764
= 421 293
imp 3766 80
all 3767
imp 3768 80
imp 3769 80
imp 291 3770
imp 3771 80
= 421 305
imp 3773 80
all 3774
imp 3775 80
imp 3776 80
imp 304 3777
imp 3778 80
imp 3779 95
imp 3772 3780
all 3781
all 3782
all 3783
spec 318 5 918
spec 3784 1 3785
spec 316 0 3786
spec 3765 17 3787
spec 3735 51 3788
mp 376 3789 918
mp 336 3790 918
intro 3791
mp 376 918 918
intro 3793
intro 3794
mp 378 918 3795
intro 3796
dne 3797
mp 376 3792 3798
intro 3799
mp 363 918 918
intro 3801
intro 3802
mp 378 918 3803
intro 3804
dne 3805
mp 363 3800 3806
intro 3807
mp 379 918 918
intro 3809
intro 3810
mp 381 918 3811
intro 3812
dne 3813
mp 379 3808 3814
intro 3815
mp 381 918 3311
intro 3817
dne 3818
mp 336 3816 3819
intro 3820
mp 382 3821 918
mp 3708 918 3822
intro 3823
gen 3824
mp 384 918 3825
intro 3826
dne 3827
mp 3707 918 3828
intro 3829
gen 3830
mp 387 918 3831
intro 3832
dne 3833
intro 3834
gen 3835
mp 391 3706 3836
intro 3837
+ 3337 17
= 3839 204
imp 3840 80
all 3841
imp 3842 80
imp 3843 80
imp 291 3844
imp 3845 80
* 202 204
s 3847
= 364 3848
imp 3849 80
all 3850
imp 3851 80
* 3848 1
+ 3853 103
= 3854 421
imp 3855 80
all 3856
imp 3857 80
imp 3858 80
imp 3852 3859
imp 3860 80
= 7 3848
imp 3862 80
all 3863
imp 3864 80
+ 3853 5
= 3866 421
imp 3867 80
all 3868
imp 3869 80
imp 3870 80
imp 3865 3871
imp 3872 80
imp 3873 1164
imp 3861 3874
* 205 421
s 3876
= 151 3877
imp 3878 80
all 3879
imp 3880 80
* 3877 1
+ 3882 17
= 3883 458
imp 3884 80
all 3885
imp 3886 80
imp 3887 80
imp 3881 3888
imp 3889 80
= 7 3877
imp 3891 80
all 3892
imp 3893 80
+ 3882 5
= 3895 458
imp 3896 80
all 3897
imp 3898 80
imp 3899 80
imp 3894 3900
imp 3901 80
imp 3902 95
imp 3890 3903
all 3904
= 231 610
imp 3906 80
all 3907
imp 3908 80
imp 3909 80
imp 229 3910
imp 3911 80
= 243 610
imp 3913 80
all 3914
imp 3915 80
imp 3916 80
imp 242 3917
imp 3918 80
imp 3919 95
imp 3912 3920
all 3921
all 3922
spec 255 118 918
spec 3923 257 3924
spec 3905 5 3925
spec 3875 1 3926
* 1 3848
+ 3928 5
= 421 3929
imp 3930 80
all 3931
imp 3932 80
imp 3933 80
imp 3865 3934
imp 3935 80
imp 3936 3873
* 3013 1
+ 3938 5
= 3939 458
imp 3940 80
all 3941
imp 3942 80
imp 3943 80
imp 3017 3944
imp 3945 80
imp 3026 3946
all 3947
= 610 264
imp 3949 80
all 3950
imp 3951 80
imp 3952 80
imp 262 3953
imp 3954 80
= 273 610
imp 3956 80
all 3957
imp 3958 80
imp 3959 80
imp 262 3960
imp 3961 80
imp 3955 3962
all 3963
all 3964
spec 284 118 918
spec 3965 103 3966
spec 3948 17 3967
spec 3937 5 3968
mp 300 3969 918
mp 3846 3927 3970
spec 3937 1 3968
mp 312 3972 918
mp 3362 3971 3973
intro 3974
intro 3975
gen 3976
gen 3977
gen 3978
gen 3979
gen 3980
mp 319 3838 3981
intro 3982
mp 270 918 3427
intro 3984
dne 3985
mp 262 918 3986
mp 268 918 918
intro 3988
intro 3989
mp 270 918 3990
intro 3991
dne 3992
spec 3841 1 918
= 3441 1
= 1 204
refl 118
law 3997
subst 3996 118 264 918 3998
subst 3995 264 118 3999 3448
mp 274 3994 4000
intro 4001
mp 3843 918 4002
intro 4003
gen 4004
mp 267 3993 4005
intro 4006
dne 4007
mp 277 3987 4008
intro 4009
intro 4010
gen 4011
gen 4012
gen 4013
gen 4014
mp 285 3983 4015
intro 4016
imp 215 80
all 4018
= 211 3602
= 1433 924
= 118 103
imp 4021 4022
= 1760 13
= 204 5
imp 4024 4025
all 4026
spec 46 103 918
spec 4027 17 4028
spec 4023 210 4029
+ 2675 118
= 4031 1
= 421 1
+ 2661 103
+ 2675 103
= 4034 4035
= 8 103
imp 4037 80
all 4038
imp 4039 80
imp 4040 1164
imp 112 4041
spec 193 5 918
spec 4042 1 4043
= 364 205
imp 4045 80
all 4046
imp 4047 80
= 203 422
imp 4049 80
all 4050
imp 4051 80
+ 466 103
= 4053 421
+ 2661 118
= 4055 421
imp 4056 178
imp 4054 4057
imp 4052 4058
= 1112 1174
imp 4060 80
all 4061
imp 4062 80
+ 1113 118
= 4064 458
* 422 1
+ 4066 204
= 4067 458
imp 4068 178
imp 4065 4069
imp 4063 4070
all 4071
= 2395 2514
imp 4073 80
all 4074
imp 4075 80
+ 1175 204
= 4077 610
* 1174 1
+ 4079 17
= 4080 610
imp 4081 178
imp 4078 4082
imp 4076 4083
all 4084
all 4085
= 203 2591
imp 4087 80
all 4088
imp 4089 80
+ 2634 103
= 4091 700
* 2514 1
+ 4093 17
= 4094 700
imp 4095 178
imp 4092 4096
imp 4090 4097
all 4098
all 4099
all 4100
= 211 873
= 214 873
imp 4103 178
imp 4102 4104
imp 209 4105
all 4106
all 4107
all 4108
all 4109
spec 223 204 918
spec 4110 118 4111
spec 4101 17 4112
spec 4086 103 4113
spec 4072 1 4114
spec 4059 5 4115
mp 4048 4116 918
mp 215 4117 918
mp 212 4118 918
mp 99 4044 4119
= 1112 422
imp 4121 80
all 4122
imp 4123 80
= 4031 421
= 4034 421
imp 4126 4040
imp 4125 4127
imp 4124 4128
= 2395 1174
imp 4130 80
all 4131
imp 4132 80
+ 1113 204
= 4134 458
+ 4066 118
= 4136 458
imp 4137 178
imp 4135 4138
imp 4133 4139
all 4140
= 2410 2514
imp 4142 80
all 4143
imp 4144 80
+ 1175 421
= 4146 610
imp 4147 4082
imp 4145 4148
all 4149
all 4150
spec 4101 103 4112
spec 4151 17 4152
spec 4141 5 4153
spec 4129 1 4154
mp 209 4155 918
mp 212 4156 918
mp 215 4157 918
mp 178 4120 4158
subst 1776 5 1 4159 1778
subst 1901 1 5 4160 1905
refl 3602
law 4162
subst 4036 5 1 4161 4163
= 1 4053
refl 214
law 4166
subst 4165 214 204 918 4167
subst 4033 214 3602 4164 4168
subst 4032 204 3602 4169 918
mp 4020 4030 4170
mp 2673 918 4171
intro 4172
gen 4173
mp 4019 918 4174
intro 4175
dne 4176
mp 37 918 4177
intro 4178
gen 4179
mp 234 918 4180
intro 4181
dne 4182
intro 4183
mp 247 918 918
intro 4185
intro 4186
mp 249 918 4187
intro 4188
dne 4189
mp 247 4184 4190
intro 4191
mp 249 918 3682
intro 4193
dne 4194
mp 242 4192 4195
intro 4196
mp 250 4197 918
intro 4198
mp 235 918 918
intro 4200
intro 4201
mp 237 918 4202
intro 4203
dne 4204
mp 235 4199 4205
intro 4206
mp 229 918 918
intro 4208
intro 4209
mp 237 918 4210
intro 4211
dne 4212
mp 229 4207 4213
intro 4214
mp 238 4215 918
intro 4216
intro 4217
gen 4218
gen 4219
gen 4220
gen 4221
mp 256 4017 4222
intro 4223
s 4031
+ 4225 1
= 4226 4031
imp 4227 80
all 4228
imp 4229 80
spec 163 211 918
+ 4053 1
= 4232 4031
imp 4233 80
all 4234
imp 4235 80
= 4226 4053
imp 4237 80
all 4238
imp 4239 80
+ 3236 204
s 4241
+ 4242 1
+ 2400 118
= 4243 4244
imp 4245 80
all 4246
imp 4247 80
+ 4244 1
= 4249 5
imp 4250 80
all 4251
imp 4252 80
= 4243 5
imp 4254 80
all 4255
imp 4256 80
imp 4253 4257
imp 4248 4258
* 1174 118
+ 4260 421
s 4261
+ 4262 1
= 4263 17
imp 4264 80
all 4265
imp 4266 80
= 4263 5
imp 4268 80
all 4269
imp 4270 80
imp 99 4271
imp 4267 4272
all 4273
s 211
spec 116 4275 918
spec 4274 214 4276
spec 4259 211 4277
+ 2675 205
+ 4279 1
= 4280 4053
imp 4281 80
all 4282
imp 4283 80
= 4226 4279
imp 4285 80
all 4286
imp 4287 80
+ 3236 422
= 4243 4289
imp 4290 80
all 4291
imp 4292 80
+ 4289 1
= 4294 5
imp 4295 80
all 4296
imp 4297 80
imp 4298 4257
imp 4293 4299
spec 4274 3638 4276
spec 4300 214 4301
+ 2675 202
+ 4303 1
= 4304 4279
imp 4305 80
all 4306
imp 4307 80
= 4226 4303
imp 4309 80
all 4310
imp 4311 80
+ 3236 205
= 4243 4313
imp 4314 80
all 4315
imp 4316 80
+ 4313 1
= 4318 5
imp 4319 80
all 4320
imp 4321 80
imp 4322 4257
imp 4317 4323
+ 210 225
spec 4274 4325 4276
spec 4324 3638 4326
= 4275 4325
= 4225 1
imp 4329 4257
spec 101 4275 918
spec 4330 4325 4331
= 1 4303
addS 210 103
law 4334
refl 4325
law 4336
subst 4333 4325 4275 4335 4337
mp 4328 4332 4338
mp 4312 4327 4339
+ 2675 1
= 4341 2675
imp 4342 80
all 4343
imp 4344 80
+ 3236 1
= 4346 3236
imp 4347 80
all 4348
imp 4349 80
= 1112 5
imp 4351 80
all 4352
imp 4353 80
+ 3236 5
= 4318 4355
imp 4356 80
all 4357
imp 4358 80
imp 4354 4359
imp 4350 4360
+ 4260 1
= 4362 4260
imp 4363 80
all 4364
imp 4365 80
+ 4260 17
+ 4367 1
+ 4260 5
= 4368 4369
imp 4370 80
all 4371
imp 4372 80
imp 99 4373
imp 4366 4374
all 4375
* 2514 204
+ 4377 1
= 4378 103
imp 4379 80
all 4380
imp 4381 80
+ 4377 17
+ 4383 1
= 4384 126
imp 4385 80
all 4386
imp 4387 80
imp 99 4388
imp 4382 4389
all 4390
all 4391
spec 135 210 918
spec 4392 210 4393
spec 4376 225 4394
spec 4361 202 4395
spec 83 210 918
mp 4345 4396 4397
mp 209 4398 918
mp 4308 4340 4399
mp 4288 4302 4400
+ 466 1
= 4402 4053
imp 4403 80
all 4404
imp 4405 80
= 4280 466
imp 4407 80
all 4408
imp 4409 80
= 4294 2400
imp 4411 80
all 4412
imp 4413 80
= 2401 5
imp 4415 80
all 4416
imp 4417 80
imp 4418 4298
imp 4414 4419
+ 4260 1174
+ 4421 1
= 4422 17
imp 4423 80
all 4424
imp 4425 80
= 4422 5
imp 4427 80
all 4428
imp 4429 80
imp 99 4430
imp 4426 4431
all 4432
spec 116 3638 918
spec 4433 213 4434
spec 4420 214 4435
* 205 150
+ 4437 1
= 4438 466
imp 4439 80
all 4440
imp 4441 80
= 4280 4437
imp 4443 80
all 4444
imp 4445 80
* 422 225
= 4294 4447
imp 4448 80
all 4449
imp 4450 80
+ 4447 1
= 4452 5
imp 4453 80
all 4454
imp 4455 80
imp 4456 4298
imp 4451 4457
spec 4433 3634 4434
spec 4458 213 4459
= 3638 3634
= 4279 1
imp 4462 4298
spec 101 3638 918
spec 4463 3634 4464
= 1 4437
mulS 202 5
law 4467
refl 3634
law 4469
subst 4466 3634 3638 4468 4470
mp 4461 4465 4471
mp 4446 4460 4472
= 4452 1113
imp 4474 80
all 4475
imp 4476 80
imp 3064 4477
imp 3235 4478
= 2410 1174
imp 4480 80
all 4481
imp 4482 80
= 2416 1175
imp 4484 80
all 4485
imp 4486 80
imp 99 4487
imp 4483 4488
all 4489
+ 2514 1
= 4491 103
imp 4492 80
all 4493
imp 4494 80
* 2514 17
+ 4496 1
= 4497 139
imp 4498 80
all 4499
imp 4500 80
imp 99 4501
imp 4495 4502
all 4503
all 4504
spec 148 202 918
spec 4505 202 4506
spec 4490 6 4507
spec 4479 1 4508
mp 3231 4509 3270
mp 186 4510 918
mp 4442 4473 4511
mp 4410 4436 4512
= 214 214
spec 4404 17 918
mp 4514 4515 4167
intro 4516
mp 4406 4513 4517
mp 4284 4401 4518
mp 4240 4278 4519
= 214 211
= 4053 1
imp 4522 4253
spec 101 214 918
spec 4523 211 4524
= 1 4031
refl 211
law 4527
subst 4526 211 204 918 4528
subst 4522 204 211 4529 918
mp 4521 4525 4530
mp 4236 4520 4531
mp 4230 4231 4532
intro 4533
imp 178 80
spec 200 1 918
spec 199 5 4536
mp 4535 4537 918
mp 186 4534 4538
intro 4539
dne 4540
intro 4541
intro 4542
intro 4543
gen 4544
gen 4545
gen 4546
gen 4547
gen 4548
gen 4549
mp 224 4224 4550
intro 4551
imp 1901 80
spec 189 1 918
spec 188 5 4554
imp 112 80
imp 4556 4040
spec 180 5 918
spec 4557 1 4558
mp 174 4559 918
mp 178 4555 4560
imp 1164 112
spec 101 5 918
spec 4562 1 4563
subst 1901 1 5 918 1905
mp 95 4564 4565
mp 99 918 4566
intro 4567
mp 4553 4561 4568
intro 4569
gen 4570
gen 4571
mp 201 4552 4572
intro 4573
= 151 17
imp 4575 80
all 4576
imp 4577 80
spec 163 5 918
= 364 17
imp 4580 80
all 4581
imp 4582 80
imp 99 3064
imp 4583 4584
spec 3077 1 3078
spec 4585 5 4586
imp 1164 80
imp 4588 3064
imp 112 4589
spec 189 5 918
spec 4590 1 4591
mp 99 4592 918
mp 182 4593 918
mp 186 4587 4594
mp 178 4595 918
mp 4578 4579 4596
intro 4597
dne 4598
intro 4599
intro 4600
gen 4601
gen 4602
mp 194 4574 4603
intro 4604
spec 172 1 918
mp 166 4606 918
spec 534 1 918
+ 202 5
= 4609 1
= 1 124
refl 126
law 4612
subst 4611 126 17 918 4613
subst 2677 17 126 4614 2685
= 4609 119
subst 1776 5 167 918 1778
+ 51 924
+ 103 167
+ 118 6
= 1 4620
= 4620 1
+ 118 1471
= 4623 1
+ 51 1596
= 4625 392
spec 1434 1 1435
refl 1578
law 4628
subst 4626 104 924 4627 4629
+ 118 392
+ 51 119
= 4631 4632
+ 204 8
+ 5 1731
= 4634 4635
all 4636
spec 34 103 918
spec 4637 51 4638
spec 4633 1 4639
subst 4624 1578 4618 4630 4640
= 4620 119
= 6 1
spec 15 1 918
spec 14 51 4644
= 1 1484
= 1484 1
+ 1 0
s 4648
= 1491 167
add0 1
law 4651
refl 4649
law 4653
subst 4650 4648 1 4652 4654
addS 1 0
law 4656
subst 4647 4649 167 4655 4657
refl 2174
law 4659
subst 4646 2174 167 4658 4660
subst 4643 2174 392 4645 4661
refl 4619
law 4663
subst 4642 167 392 4662 4664
subst 4622 1577 4618 4641 4665
subst 4621 4619 4618 4666 4664
+ 2318 5
= 4668 1
+ 2318 1
= 4670 4632
spec 1478 103 1479
spec 4671 1 4672
subst 4669 1578 4618 4630 4673
= 4609 13
refl 364
law 4676
subst 4675 225 1418 2367 4677
subst 4610 1627 4618 4674 4678
subst 4610 4618 4619 4667 4679
subst 4616 167 5 4617 4680
subst 4610 126 17 4615 4681
mp 4580 4608 4682
intro 4683
mp 536 918 4684
intro 4685
gen 4686
mp 170 4607 4687
intro 4688
dne 4689
mp 4583 918 4690
intro 4691
= 103 104
subst 1901 1 0 918 1905
= 1 934
refl 932
law 4696
subst 4695 932 17 938 4697
subst 4693 0 1 4694 4698
subst 3733 25 5 918 4699
mp 37 918 4700
intro 4701
dne 4702
mp 4583 918 4703
intro 4704
mp 166 4692 4705
intro 4706
dne 4707
mp 4583 918 4708
intro 4709
gen 4710
mp 98 918 4711
intro 4712
dne 4713
intro 4714
intro 4715
gen 4716
gen 4717
mp 190 4605 4718
intro 4719
imp 186 80
= 8 150
imp 4722 80
all 4723
imp 4724 80
imp 4721 4725
all 4726
imp 180 4727
all 4728
imp 88 80
= 8 0
imp 4731 80
all 4732
imp 4733 80
imp 4730 4734
all 4735
ind 180
mp 88 918 3702
intro 4738
dne 4739
intro 4740
gen 4741
mp 4736 4737 4742
= 25 225
imp 4744 80
all 4745
imp 4746 80
= 8 202
imp 4748 80
all 4749
imp 4750 80
spec 157 1 918
spec 156 17 4752
= 119 5
imp 4754 80
all 4755
imp 4756 80
imp 4757 80
= 8 118
imp 4759 80
all 4760
imp 4761 80
imp 4758 4762
spec 4763 1 918
= 203 6
imp 4765 80
all 4766
imp 4767 80
imp 4757 4768
spec 157 17 918
spec 4769 1 4770
mp 112 4771 918
subst 3074 167 5 4617 4772
mp 4583 918 4773
intro 4774
mp 4556 4764 4775
mp 4040 4753 4776
subst 4751 167 5 4617 4777
mp 4747 918 4778
intro 4779
gen 4780
mp 170 4607 4781
intro 4782
dne 4783
mp 4725 918 4784
intro 4785
= 8 225
imp 4787 80
all 4788
imp 4789 80
spec 88 6 918
subst 4790 0 1 4694 4791
mp 4725 918 4792
intro 4793
mp 166 4786 4794
intro 4795
dne 4796
intro 4797
gen 4798
intro 4799
gen 4800
mp 4729 4743 4801
mp 181 4720 4802
intro 4803
= 167 0
imp 4805 80
= 6 167
imp 4807 80
all 4808
imp 4809 80
imp 4806 4810
imp 172 4811
all 4812
= 0 0
imp 4814 80
= 0 167
imp 4816 80
all 4817
imp 4818 80
imp 4815 4819
ind 172
refl 0
law 4822
mp 4814 918 4823
intro 4824
dne 4825
intro 4826
mp 4820 4821 4827
= 167 167
spec 4808 1 918
refl 167
law 4831
mp 4829 4830 4832
intro 4833
intro 4834
intro 4835
gen 4836
mp 4813 4828 4837
mp 173 4804 4838
intro 4839
nz 1
law 4841
+ 5 167
= 4843 1490
+ 1 6
= 4845 4648
= 6 0
imp 4846 4847
+ 1 150
= 4849 13
= 150 5
imp 4850 4851
all 4852
spec 46 167 918
spec 4853 0 4854
spec 4848 5 4855
+ 17 6
= 4857 1
+ 150 5
= 4859 1
= 1 932
refl 1490
law 4862
subst 4861 1490 5 1494 4863
subst 4860 5 1490 4864 918
+ 51 13
= 1 4859
+ 922 5
= 4868 1
+ 51 18
= 4870 392
spec 1485 1 1486
refl 1476
law 4873
subst 4871 8 13 4872 4874
spec 1474 1 1480
subst 4869 1476 4866 4875 4876
= 4859 13
refl 7
law 4879
subst 4878 6 1471 1504 4880
subst 4860 1475 4866 4877 4881
subst 4867 7 4866 4882 4880
+ 5 392
+ 17 1471
= 4885 1
spec 1422 1 1428
subst 4886 1476 4866 4875 4887
= 4857 25
refl 4843
law 4890
subst 4889 167 392 4662 4891
subst 4858 4884 4866 4888 4892
subst 4858 4866 7 4883 4893
subst 4858 7 1490 4865 4894
mp 4844 4856 4895
mp 4805 4842 4896
mp 80 918 4897
intro 4898
gen 4899
mp 161 918 4900
intro 4901
dne 4902
intro 4903
gen 4904
mp 164 4840 4905
intro 4906
= 364 150
imp 4908 80
all 4909
imp 4910 80
spec 4909 1 918
+ 225 5
= 4913 167
= 1 126
refl 25
law 4916
subst 4915 25 5 918 4917
subst 1776 5 25 4918 1778
= 4913 1
+ 51 42
s 25
s 126
= 1 4923
= 4923 1
+ 42 51
= 1415 1
+ 1 922
= 4884 1476
spec 34 1 918
spec 33 51 4930
spec 4929 17 4931
+ 1 917
= 1430 8
refl 4933
law 4935
subst 4934 917 922 927 4936
+ 1405 1
= 4938 1424
spec 23 1 918
spec 22 17 4940
spec 4939 51 4941
subst 4927 4933 4928 4937 4942
subst 4927 4928 4921 4932 4943
s 42
= 1 1415
+ 42 0
s 4947
= 1452 167
add0 42
law 4950
refl 4948
law 4952
subst 4949 4947 42 4951 4953
addS 42 0
law 4955
subst 4927 4948 4945 4954 4956
refl 4926
law 4958
subst 4946 4926 4945 4957 4959
= 4923 167
spec 925 1 926
refl 4922
law 4963
subst 4961 25 42 4962 4964
subst 4925 4945 4926 4960 4965
subst 4925 4926 4921 4944 4966
subst 4924 4922 4921 4967 4964
+ 1418 5
= 4969 1
+ 51 126
= 4971 392
refl 1421
law 4973
subst 4972 25 42 4962 4974
spec 1628 1 1629
subst 4970 1421 4921 4975 4976
= 4913 13
refl 151
law 4979
subst 4978 150 922 946 4980
subst 4920 1473 4921 4977 4981
subst 4920 4921 4922 4968 4982
subst 4914 25 5 4919 4983
mp 152 4912 4984
intro 4985
mp 4911 918 4986
intro 4987
gen 4988
mp 98 918 4989
intro 4990
dne 4991
intro 4992
gen 4993
gen 4994
mp 158 4907 4995
intro 4996
= 2258 137
imp 4998 80
all 4999
imp 5000 80
= 2270 2096
imp 5002 80
all 5003
imp 5004 80
+ 2163 2176
+ 2096 5006
= 5007 137
spec 5003 5006 918
+ 2168 61
+ 2115 5010
* 1 103
= 5011 5012
+ 204 5
+ 421 17
= 1 5015
refl 5014
law 5017
subst 5016 5014 118 918 5018
subst 3996 118 5014 5019 3998
* 5015 5
+ 2168 5021
+ 2115 5022
* 5015 1
= 5023 5024
= 1 1596
refl 104
law 5027
subst 5026 104 17 918 5028
subst 2677 17 104 5029 2685
= 5023 1
* 1 204
* 103 204
+ 2163 5033
+ 5032 5034
+ 61 5035
* 5014 104
* 5015 1596
= 1 5038
= 5038 1
+ 5 204
* 5041 924
+ 17 421
+ 5 118
* 5043 5044
= 5045 1
+ 61 2163
+ 5032 5033
+ 5047 5048
* 5 17
+ 5050 2168
* 5 421
* 118 421
+ 5052 5053
+ 5051 5054
= 5055 1
+ 2163 5048
+ 61 5057
+ 2168 5054
+ 5050 5059
+ 5050 1
= 5060 5061
+ 5052 1
+ 2168 5063
+ 5052 2169
= 5064 5065
+ 5033 8
+ 5033 1
+ 5 5068
= 5067 5069
all 5070
spec 34 2163 918
spec 5071 5032 5072
spec 5066 5033 5073
refl 5058
law 5075
subst 5062 5057 5035 5074 5076
+ 5051 1
+ 5050 2169
= 5078 5079
* 17 103
+ 5081 5
+ 5082 1
+ 5081 8
= 5083 5084
all 5085
spec 23 61 918
spec 5086 2163 5087
spec 5080 5048 5088
subst 5056 5058 5036 5077 5089
* 5 924
* 204 924
+ 5091 5092
* 17 5044
* 421 5044
+ 5094 5095
= 5096 1
+ 5047 5092
+ 5051 5095
= 5099 5078
= 5095 1
* 204 1
+ 5102 2096
* 421 5
+ 5104 2115
= 5105 1
+ 5032 2096
+ 5052 2115
= 5108 5063
* 421 1
* 1 421
= 5110 5111
spec 63 204 918
spec 5112 103 5113
refl 5107
law 5115
subst 5109 2096 5033 5114 5116
+ 1 2115
= 5105 5118
spec 5112 1 5113
refl 5103
law 5121
subst 5119 5102 5032 5120 5122
subst 5106 5107 5048 5117 5123
* 421 8
+ 5104 5110
= 5125 5126
* 458 8
* 458 5
* 458 1
+ 5129 5130
= 5128 5131
all 5132
spec 71 204 918
spec 5133 1 5134
spec 5127 103 5135
subst 5101 5103 5048 5124 5136
refl 5098
law 5138
subst 5100 5092 5048 5137 5139
+ 1 5095
= 5096 5141
= 5094 1
+ 56 2163
+ 66 2168
= 5145 2170
= 67 2348
spec 63 5 918
spec 5147 1 5148
refl 5144
law 5150
subst 5146 56 61 5149 5151
* 103 8
* 103 1
+ 139 5154
= 5153 5155
all 5156
spec 71 5 918
spec 5157 1 5158
spec 69 103 5159
subst 5143 5144 5047 5152 5160
refl 5093
law 5162
subst 5142 5091 5047 5161 5163
subst 5097 5098 5049 5140 5164
* 5043 1
+ 67 5110
= 5166 5167
* 126 1
+ 5154 56
= 5169 5170
all 5171
spec 77 5 918
spec 5172 204 5173
spec 5168 924 5174
subst 5046 5093 5049 5165 5175
subst 5046 5049 5036 5090 5176
* 5041 104
* 5043 1596
= 5179 5166
refl 5178
law 5181
subst 5180 104 924 4627 5182
* 1 1596
= 5038 5184
+ 1 421
= 1744 5186
spec 15 204 918
spec 5187 5 5188
refl 5037
law 5190
subst 5185 5014 5041 5189 5191
subst 5040 5178 5042 5183 5192
subst 5040 5042 5036 5177 5193
subst 5039 5037 5036 5194 5191
+ 5032 2163
+ 61 5196
+ 5033 5197
+ 5052 2168
+ 5050 5199
+ 5053 5200
= 5201 1
+ 5033 5196
+ 61 5203
+ 5053 5199
+ 5050 5205
= 5206 5061
= 5205 1
+ 5033 2163
+ 5032 5209
+ 5053 2168
+ 5052 5211
= 5212 5063
+ 5053 1
+ 1 5053
= 5214 5215
spec 15 5033 918
spec 5216 2163 5217
refl 5210
law 5219
subst 5213 5209 5034 5218 5220
+ 5053 5063
+ 5052 5214
= 5222 5223
* 204 458
+ 5225 8
+ 5225 1
+ 5 5227
= 5226 5228
all 5229
spec 34 5033 918
spec 5230 5032 5231
spec 5224 2163 5232
subst 5208 5210 5035 5221 5233
refl 5204
law 5235
subst 5207 5203 5035 5234 5236
+ 5053 5061
+ 5050 5214
= 5238 5239
spec 5230 61 5231
spec 5240 5196 5241
subst 5202 5204 5036 5237 5242
* 5014 1
+ 2163 5244
+ 5033 5245
+ 5053 5022
= 5247 5214
= 5022 1
+ 61 5032
+ 2163 5250
+ 5050 5052
+ 2168 5252
= 5253 1
+ 2163 5032
+ 61 5255
+ 2168 5052
+ 5050 5257
= 5258 5061
spec 2171 5032 2172
refl 5256
law 5261
subst 5259 5255 5196 5260 5262
+ 2168 5061
= 5264 5079
spec 5071 61 5072
spec 5265 5032 5266
subst 5254 5256 5197 5263 5267
= 5022 2169
= 5021 1
* 5041 1
* 5043 5
= 5272 1
+ 56 5102
+ 66 5104
= 5275 1
+ 61 5102
+ 5050 5104
= 5278 5061
refl 5277
law 5280
subst 5279 5102 5032 5120 5281
+ 1 5104
= 5275 5283
refl 5274
law 5285
subst 5284 56 61 5149 5286
subst 5276 5277 5250 5282 5287
spec 5168 1 5174
subst 5273 5274 5250 5288 5289
= 5021 61
refl 5244
law 5292
subst 5291 5014 5041 5189 5293
subst 5270 5271 5250 5290 5294
refl 5245
law 5296
subst 5269 5244 5250 5295 5297
subst 5249 5251 5197 5268 5298
refl 5246
law 5300
subst 5248 5245 5197 5299 5301
+ 1 5022
= 5023 5303
+ 2096 5245
refl 5305
law 5306
subst 5304 2096 5033 5114 5307
subst 5031 5246 5198 5302 5308
subst 5031 5198 5036 5243 5309
subst 5031 5036 5037 5195 5310
subst 5025 104 17 5030 5311
subst 5013 5014 118 5020 5312
mp 5008 5009 5313
intro 5314
mp 5005 918 5315
intro 5316
gen 5317
mp 107 918 5318
intro 5319
dne 5320
mp 5001 918 5321
intro 5322
gen 5323
mp 122 918 5324
intro 5325
dne 5326
intro 5327
intro 5328
gen 5329
gen 5330
gen 5331
gen 5332
mp 149 4997 5333
intro 5334
= 741 124
imp 5336 80
all 5337
imp 5338 80
+ 421 118
+ 5340 1
= 5341 740
imp 5342 80
all 5343
imp 5344 80
+ 740 8
= 5346 124
spec 5343 8 918
+ 5340 18
= 5349 924
+ 5015 1
= 5349 5351
= 5349 1
+ 5 1394
+ 1 5354
+ 5014 104
+ 5015 1596
= 1 5357
= 5357 1
+ 5041 924
+ 5043 5044
= 5361 1
+ 1 1394
+ 5 5363
spec 1426 1 1427
spec 32 1394 5365
+ 204 924
+ 5 5367
+ 421 5044
+ 17 5369
= 5370 25
= 5369 1
+ 1 740
+ 5 5340
= 5374 8
spec 5187 103 5188
refl 5373
law 5377
subst 5375 740 1394 5376 5378
+ 421 8
+ 5 1744
= 5380 5381
+ 458 8
+ 5 3047
= 5383 5384
all 5385
spec 34 204 918
spec 5386 1 5387
spec 5382 103 5388
subst 5372 5373 5363 5379 5389
refl 5368
law 5391
subst 5371 5367 5363 5390 5392
+ 5043 1
+ 17 1744
= 5394 5395
spec 1444 204 1445
spec 5396 924 5397
subst 5362 5368 5364 5393 5398
subst 5362 5364 5355 5366 5399
+ 5041 104
+ 5043 1596
= 5402 5394
refl 5401
law 5404
subst 5403 104 924 4627 5405
+ 1 1596
= 5357 5407
refl 5356
law 5409
subst 5408 5014 5041 5189 5410
subst 5359 5401 5360 5406 5411
subst 5359 5360 5355 5400 5412
subst 5358 5356 5355 5413 5410
+ 1394 13
+ 5 17
+ 619 5416
= 5417 1
+ 1 5041
+ 103 5419
+ 5 5043
+ 118 5421
= 5422 1
+ 103 5041
+ 1 5424
+ 118 5043
+ 5 5426
= 5427 8
+ 118 25
= 5429 1440
spec 4637 5 4638
spec 5430 204 5431
refl 5425
law 5433
subst 5428 5424 5354 5432 5434
spec 4637 1 4638
spec 1582 5041 5436
subst 5423 5425 5355 5435 5437
+ 204 13
+ 103 5439
+ 421 5416
+ 118 5441
= 5442 119
= 5441 1
+ 1 5014
+ 5 5015
= 5446 8
refl 5445
law 5448
subst 5447 5014 5041 5189 5449
spec 5382 5 5388
subst 5444 5445 5419 5450 5451
refl 5440
law 5453
subst 5443 5439 5419 5452 5454
+ 619 1
+ 118 1744
= 5456 5457
+ 5014 1
= 5459 4634
all 5460
spec 23 103 918
spec 5461 204 5462
spec 5458 13 5463
subst 5418 5440 5420 5455 5464
subst 5418 5420 5355 5438 5465
+ 1394 8
+ 619 18
= 5468 5456
refl 5467
law 5470
subst 5469 8 13 4872 5471
+ 1 18
= 5349 5473
refl 5346
law 5475
subst 5474 740 1394 5376 5476
subst 5353 5467 5415 5472 5477
subst 5353 5415 5355 5466 5478
subst 5353 5355 5356 5414 5479
subst 5352 104 17 5030 5480
subst 5350 5014 118 5020 5481
mp 5347 5348 5482
intro 5483
mp 5345 918 5484
intro 5485
gen 5486
mp 107 918 5487
intro 5488
dne 5489
mp 5339 918 5490
intro 5491
gen 5492
mp 122 918 5493
intro 5494
dne 5495
intro 5496
intro 5497
gen 5498
gen 5499
gen 5500
gen 5501
mp 136 5335 5502
intro 5503
= 119 17
imp 5505 80
all 5506
imp 5507 80
= 1731 103
imp 5509 80
all 5510
imp 5511 80
= 1580 17
spec 5510 8 918
+ 204 18
= 5515 1
= 5515 13
= 1 118
+ 204 17
= 1 5519
refl 1596
law 5521
subst 5520 1596 103 918 5522
refl 103
law 5524
subst 5518 103 1596 5523 5525
+ 1 5044
+ 5519 5
= 1 5528
= 5528 1
+ 5044 1
+ 17 204
+ 5532 5
= 5533 1
+ 5 1433
spec 32 118 5365
+ 17 5014
= 5537 25
spec 1761 1 1762
refl 1581
law 5540
subst 5538 119 1433 5539 5541
+ 5532 1
+ 17 1731
= 5543 5544
spec 1444 118 1445
spec 5545 1 5546
subst 5534 1581 5535 5542 5547
subst 5534 5535 5527 5536 5548
= 5528 13
spec 1761 5 1762
refl 1597
law 5552
subst 5550 1596 5044 5551 5553
subst 5530 5531 5527 5549 5554
subst 5529 1597 5527 5555 5553
+ 118 13
+ 204 5416
= 5558 1
+ 5 5519
= 5560 8
refl 5407
law 5562
subst 5561 1596 5044 5551 5563
all 5382
spec 34 118 918
spec 5565 1 5566
spec 4636 5 5567
subst 5559 5407 5527 5564 5568
= 5515 1731
refl 1580
law 5571
subst 5570 8 13 4872 5572
subst 5516 5557 5527 5569 5573
subst 5516 5527 1597 5556 5574
subst 5517 1596 103 5526 5575
subst 5516 104 17 5030 5576
mp 5513 5514 5577
intro 5578
mp 5512 918 5579
intro 5580
gen 5581
mp 107 918 5582
intro 5583
dne 5584
mp 5508 918 5585
intro 5586
gen 5587
mp 107 918 5588
intro 5589
dne 5590
intro 5591
intro 5592
gen 5593
gen 5594
gen 5595
mp 117 5504 5596
intro 5597
= 1490 1
spec 97 0 918
= 932 1
subst 5601 5 1 918 1494
mp 5599 5600 5602
intro 5603
intro 5604
gen 5605
gen 5606
mp 102 5598 5607
intro 5608
= 2174 167
spec 91 51 918
= 1 6
subst 5612 167 392 4662 4832
subst 4647 392 167 5613 4645
mp 5610 5611 5614
intro 5615
gen 5616
mp 94 5609 5617
intro 5618
spec 86 1 918
spec 3 1 918
mp 3 5620 5621
intro 5622
gen 5623
mp 89 5619 5624
intro 5625
= 4648 1
spec 81 0 918
mp 5627 5628 4652
intro 5629
gen 5630
mp 84 5626 5631
intro 5632
+ 103 17
* 5634 5
= 5635 1
* 1 18
* 5 5634
= 5638 1
+ 2348 61
+ 2163 5050
= 5641 1
+ 67 61
+ 139 5050
+ 139 1
= 5644 5645
spec 63 1 918
spec 62 5 5647
refl 5643
law 5649
subst 5646 61 56 5648 5650
+ 1 5050
= 5641 5652
spec 62 17 5647
refl 5640
law 5655
subst 5653 2348 67 5654 5656
subst 5642 5643 74 5651 5657
* 5 104
+ 2163 56
= 5659 5660
spec 71 1 918
spec 70 17 5662
spec 5661 5 5663
subst 5639 5640 74 5658 5664
* 5634 1
* 1 5634
= 5666 5667
spec 63 18 918
spec 5668 1 5669
subst 5636 5637 74 5665 5670
gen 5671
gen 5672
gen 5673
mp 78 5633 5674
intro 5675
* 17 4843
* 17 167
+ 66 5678
= 5677 5679
imp 69 5680
all 5681
* 5 4648
* 5 0
+ 56 5684
= 5683 5685
ind 69
* 17 1490
= 5688 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 5692 5693
* 17 0
= 1 5695
mul0 5
law 5697
refl 5684
law 5699
subst 5696 5684 0 5698 5700
refl 5691
law 5702
subst 5694 0 5684 5701 5703
= 1 5692
add0 56
law 5706
subst 5705 5691 56 5707 5703
subst 5690 5691 5685 5704 5708
= 5688 67
refl 5683
law 5711
subst 5710 4648 1 4652 5712
subst 5689 56 5685 5709 5713
mp 5686 5687 5714
* 103 4857
= 5716 1
* 17 9
s 18
* 103 5719
= 5720 1
+ 65 17
* 103 18
+ 5723 103
= 5724 1
+ 68 17
* 103 17
+ 5727 139
+ 5728 103
= 5729 1
+ 67 17
+ 66 5731
+ 139 103
+ 5727 5733
+ 5727 1
= 5734 5735
* 103 6
= 1 5737
mulS 17 1
law 5739
refl 5678
law 5741
subst 5738 5678 5731 5740 5742
refl 5732
law 5744
subst 5736 5731 5678 5743 5745
+ 5728 1
+ 5727 5645
= 5747 5748
* 118 103
+ 5750 5
+ 5751 1
+ 5750 8
= 5752 5753
all 5754
spec 23 66 918
spec 5755 67 5756
spec 5749 17 5757
subst 5730 5732 5679 5746 5758
= 5724 924
refl 5722
law 5761
subst 5760 65 68 918 5762
subst 5725 5726 5679 5759 5763
mulS 17 8
law 5765
subst 5721 5722 5679 5764 5766
= 5716 5154
addS 5 1
law 5769
refl 5677
law 5771
subst 5768 4843 9 5770 5772
subst 5717 5718 5679 5767 5773
intro 5774
gen 5775
mp 5682 5715 5776
gen 5777
gen 5778
mp 72 5676 5779
intro 5780
* 5 167
= 5782 3349
imp 62 5783
all 5784
* 1 0
= 5786 48
ind 62
= 5684 1
* 0 5
= 1 5790
spec 49 1 918
refl 48
law 5793
subst 5791 48 0 5792 5794
mul0 1
law 5796
subst 5789 0 48 5795 5797
mp 5787 5788 5798
* 17 6
= 5800 1
+ 56 5
+ 66 17
= 5803 1
+ 61 5
* 6 17
= 1 5806
spec 59 1 918
spec 58 5 5808
refl 3349
law 5810
subst 5807 3349 5805 5809 5811
= 5803 42
refl 5802
law 5814
subst 5813 56 61 918 5815
subst 5804 5805 3349 5812 5816
mulS 5 1
law 5818
subst 5801 5802 3349 5817 5819
intro 5820
gen 5821
mp 5785 5799 5822
gen 5823
mp 64 5781 5824
intro 5825
* 6 167
+ 5782 167
= 5827 5828
imp 58 5829
all 5830
+ 5786 0
= 3508 5832
ind 58
= 3512 1
= 0 1
+ 5684 0
= 1 5837
add0 5786
law 5839
refl 5832
law 5841
subst 5838 5832 5786 5840 5842
= 1 5684
refl 5786
law 5845
subst 5844 5786 0 5797 5846
subst 5836 5786 5832 5843 5847
subst 5835 0 5832 5848 3516
mp 5833 5834 5849
* 150 6
= 5851 1
+ 341 150
= 5853 1
+ 57 6
+ 66 5
+ 5856 150
= 5857 1
+ 57 5
s 5859
+ 5856 17
s 5861
= 5862 1
+ 5802 1
s 5864
+ 5803 5
s 5866
= 5867 1
+ 5802 167
+ 5803 6
= 5870 4845
= 1 5800
refl 5782
law 5873
subst 5872 5782 5802 5819 5874
refl 5869
law 5876
subst 5871 5802 5782 5875 5877
= 1 5870
addS 5802 1
law 5880
subst 5879 5869 5865 5881 5877
subst 5868 5869 5828 5878 5882
= 5862 167
+ 5856 1
+ 5693 5
= 5885 5886
+ 5727 5
+ 5888 1
+ 5735 5
= 5889 5890
all 5891
spec 29 56 918
spec 5892 1 5893
spec 5887 5 5894
refl 5860
law 5896
subst 5884 5859 5864 5895 5897
subst 5863 5865 5828 5883 5898
addS 57 5
law 5900
subst 5858 5860 5828 5899 5901
= 5853 4849
subst 5903 55 57 918 3653
subst 5854 5855 5828 5902 5904
mulS 6 1
law 5906
subst 5852 3651 5828 5905 5907
intro 5908
gen 5909
mp 5831 5850 5910
gen 5911
mp 60 5826 5912
intro 5913
* 51 167
= 5915 167
imp 53 5916
all 5917
* 51 0
= 5919 0
ind 53
mul0 51
law 5922
mp 5920 5921 5923
* 51 6
= 5925 1
+ 52 51
+ 322 51
= 5928 1
+ 52 0
s 5930
+ 322 0
s 5932
= 5933 1
s 52
= 323 167
refl 5935
law 5937
subst 5936 52 1 918 5938
= 5933 167
add0 52
law 5941
refl 5931
law 5943
subst 5940 5930 52 5942 5944
subst 5934 5935 167 5939 5945
addS 52 0
law 5947
subst 5929 5931 167 5946 5948
mulS 51 1
law 5950
subst 5926 5927 167 5949 5951
intro 5952
gen 5953
mp 5918 5924 5954
mp 54 5914 5955
intro 5956
* 0 167
= 5958 0
imp 49 5959
all 5960
* 0 0
= 5962 0
ind 49
mul0 0
law 5965
mp 5963 5964 5966
* 0 6
= 5968 1
+ 48 0
+ 5790 0
= 5971 1
add0 48
law 5973
subst 5972 48 0 918 5974
mulS 0 1
law 5976
subst 5969 5970 0 5975 5977
intro 5978
gen 5979
mp 5961 5967 5980
mp 50 5957 5981
intro 5982
= 104 25
imp 5984 2673
= 119 8
= 118 5
imp 5986 5987
all 5988
spec 40 17 918
spec 5989 5 5990
spec 5985 1 5991
= 126 1
= 1405 1
spec 14 5 4644
subst 5994 13 8 5995 918
subst 5993 42 8 5996 4962
mp 36 5992 5997
intro 5998
gen 5999
gen 6000
gen 6001
mp 47 5983 6002
intro 6003
+ 17 167
= 6005 4843
imp 6006 37
imp 38 6007
all 6008
= 1490 4648
imp 6010 95
ind 38
subst 5601 4648 1 4652 918
subst 1164 1490 1 6013 4864
intro 6014
mp 6011 6012 6015
= 4922 9
inj 25 8
law 6018
+ 103 6
= 6020 1
subst 6021 4843 9 5770 918
= 1 6020
addS 17 1
law 6024
refl 6005
law 6026
subst 6023 6005 4922 6025 6027
subst 4925 6005 9 6022 6028
mp 6017 6019 6029
mp 36 918 6030
intro 6031
intro 6032
gen 6033
mp 6009 6016 6034
gen 6035
gen 6036
mp 41 6004 6037
intro 6038
+ 103 18
= 6040 1
+ 5634 5
= 6042 1
+ 5416 1
+ 17 104
= 649 6045
spec 1444 17 1445
spec 6046 1 6047
= 6042 13
spec 925 5 926
refl 19
law 6051
subst 6049 18 5416 6050 6052
subst 6043 6044 31 6048 6053
= 1 6042
+ 5634 1
+ 103 25
= 6056 6057
spec 1599 5 1600
spec 6058 1 6059
subst 6055 19 20 6060 6052
subst 6041 19 31 6054 6061
gen 6062
gen 6063
gen 6064
mp 35 6039 6065
intro 6066
+ 17 13
+ 126 17
= 1 6069
spec 1599 1 1600
spec 1443 5 6071
refl 26
law 6073
subst 6070 26 6068 6072 6074
= 6040 104
refl 20
law 6077
subst 6076 8 13 4872 6078
subst 6041 6068 26 6075 6079
subst 6043 20 26 6080 6060
gen 6081
gen 6082
gen 6083
mp 30 6067 6084
intro 6085
+ 18 167
+ 17 4843
= 6087 6088
imp 21 6089
all 6090
+ 8 0
+ 5 4648
= 6092 6093
ind 21
+ 18 0
= 6096 1
= 18 25
= 1 1490
refl 4648
law 6100
subst 6099 4648 1 4652 6101
refl 8
law 6103
subst 6098 1 4648 6102 6104
add0 8
law 6106
subst 6097 8 6093 6105 6107
mp 6094 6095 6108
+ 5634 6
= 6110 1
s 19
s 6042
= 6113 1
s 20
s 6040
= 6116 1
+ 17 9
+ 103 5719
= 6119 104
= 1 4857
subst 6121 4843 9 5770 4891
refl 6118
law 6123
subst 6120 9 4843 6122 6124
= 1 6119
addS 17 8
law 6127
subst 6126 6118 6115 6128 6124
subst 6117 6118 6088 6125 6129
= 6113 167
refl 6112
law 6132
subst 6131 19 20 918 6133
subst 6114 6115 6088 6130 6134
addS 18 1
law 6136
subst 6111 6112 6088 6135 6137
intro 6138
gen 6139
mp 6091 6109 6140
gen 6141
gen 6142
mp 24 6086 6143
intro 6144
+ 167 5
= 4843 6146
imp 14 6147
all 6148
= 4648 2
ind 14
= 1 1093
refl 2
law 6153
subst 6152 2 1 5621 6154
subst 5599 1 2 6155 4652
mp 6150 6151 6156
= 5719 1
s 13
+ 6 17
= 1 6160
spec 11 1 918
spec 10 5 6162
refl 6146
law 6164
subst 6161 6146 6159 6163 6165
= 5719 167
refl 9
law 6168
subst 6167 8 13 918 6169
subst 6158 6159 6146 6166 6170
subst 4858 9 6146 6171 5770
intro 6172
gen 6173
mp 6149 6157 6174
gen 6175
mp 16 6145 6176
intro 6177
+ 6 167
s 4843
= 6179 6180
imp 10 6181
all 6182
+ 167 0
= 6184 4649
ind 10
+ 6 0
= 6187 1
subst 4807 1 4648 6102 4832
add0 167
law 6190
subst 6188 167 4649 6189 6191
mp 6185 6186 6192
+ 150 6
= 6194 1
s 7
s 4859
= 6197 1
s 9
s 5719
= 6200 167
refl 6199
law 6202
subst 6201 9 4843 6122 6203
= 6197 167
refl 6196
law 6206
subst 6205 7 9 918 6207
subst 6198 6199 6180 6204 6208
addS 6 1
law 6210
subst 6195 6196 6180 6209 6211
intro 6212
gen 6213
mp 6183 6193 6214
gen 6215
mp 12 6178 6216
intro 6217
+ 0 167
= 6219 167
imp 3 6220
all 6221
+ 0 0
= 6223 0
ind 3
add0 0
law 6226
mp 6224 6225 6227
+ 0 6
= 6229 1
s 2
s 1093
= 6232 167
refl 6231
law 6234
subst 6233 2 1 918 6235
addS 0 1
law 6237
subst 6230 6231 167 6236 6238
intro 6239
gen 6240
mp 6222 6228 6241
mp 4 6218 6242"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (n1 + (Nat.succ 0))) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (n0 + (n1 + (Nat.succ 0)))) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (n0 + (n1 + (Nat.succ 0)))) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (n0 + (n1 + (Nat.succ 0)))) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((n0 + n2) + n4) = n3) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (n1 + (Nat.succ 0)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (n0 + (n1 + (Nat.succ 0))))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (n0 + (n1 + (Nat.succ 0)))) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (n0 + (n1 + (Nat.succ 0)))) * n5))) + n3)))))))) → (∃ n4 : Nat, (((n0 + n2) + n4) = n3)))))))) :=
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
