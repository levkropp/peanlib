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
v n1
* 1 11
s 12
= 4 13
imp 14 7
all 15
imp 16 7
* 3 13
+ 18 1
= 5 19
imp 20 7
all 21
imp 22 7
imp 23 7
imp 17 24
imp 25 7
s 5
+ 27 3
v n7
+ 29 1
= 28 30
imp 31 7
all 32
imp 33 7
s 11
+ 35 3
v n3
* 27 37
s 38
= 36 39
imp 40 7
all 41
imp 42 7
v n4
* 3 39
+ 45 11
= 44 46
imp 47 7
all 48
imp 49 7
imp 50 7
imp 43 51
imp 52 7
* 27 11
s 54
+ 55 3
s 27
* 57 37
s 58
= 56 59
imp 60 7
all 61
imp 62 7
* 3 59
+ 64 54
= 44 65
imp 66 7
all 67
imp 68 7
imp 69 7
imp 63 70
imp 71 7
imp 53 72
imp 34 73
all 74
all 75
s 44
+ 77 3
v n5
+ 79 1
s 80
* 81 11
s 82
= 78 83
imp 84 7
all 85
imp 86 7
* 3 83
+ 88 44
= 5 89
imp 90 7
all 91
imp 92 7
imp 93 7
imp 87 94
imp 95 7
imp 96 7
imp 76 97
imp 98 7
imp 99 7
imp 26 100
imp 101 7
imp 102 7
all 103
imp 104 7
imp 105 7
all 106
imp 107 7
v n8
+ 109 29
+ 110 1
= 28 111
imp 112 7
all 113
imp 114 7
imp 115 73
all 116
all 117
s 37
+ 119 3
v n6
+ 121 79
+ 122 1
s 123
* 124 11
s 125
= 120 126
imp 127 7
all 128
imp 129 7
* 3 126
+ 131 37
= 5 132
imp 133 7
all 134
imp 135 7
imp 136 7
imp 130 137
imp 138 7
imp 139 7
imp 118 140
imp 141 7
imp 142 7
imp 26 143
imp 144 7
imp 145 7
all 146
imp 147 7
imp 148 7
all 149
imp 150 7
+ 44 5
s 152
+ 153 3
= 154 11
imp 155 7
all 156
imp 157 7
imp 151 158
imp 108 159
all 160
all 161
imp 10 162
all 163
all 164"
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
+ 445 51
+ 627 754
= 163 755
imp 756 83
all 757
imp 758 83
imp 759 412
all 760
all 761
+ 285 51
+ 387 763
s 764
* 765 5
s 766
= 416 767
imp 768 83
all 769
imp 770 83
* 1 767
+ 772 106
= 17 773
imp 774 83
all 775
imp 776 83
imp 777 83
imp 771 778
imp 779 83
imp 780 83
imp 762 781
imp 782 83
imp 783 83
imp 386 784
imp 785 83
imp 786 83
all 787
imp 788 83
imp 789 83
all 790
imp 791 83
= 163 754
imp 793 83
all 794
imp 795 83
imp 796 412
all 797
all 798
s 763
* 800 5
s 801
= 284 802
imp 803 83
all 804
imp 805 83
* 1 802
+ 807 121
= 17 808
imp 809 83
all 810
imp 811 83
imp 812 83
imp 806 813
imp 814 83
imp 815 83
imp 799 816
imp 817 83
imp 818 83
imp 386 819
imp 820 83
imp 821 83
all 822
imp 823 83
imp 824 83
all 825
imp 826 83
+ 106 51
= 210 828
imp 829 83
all 830
imp 831 83
= 371 285
imp 833 83
all 834
imp 835 83
+ 121 51
= 210 837
imp 838 83
all 839
imp 840 83
+ 627 51
= 163 842
imp 843 83
all 844
imp 845 83
imp 846 412
all 847
all 848
+ 286 1
+ 387 51
s 851
* 852 5
s 853
= 850 854
imp 855 83
all 856
imp 857 83
* 1 854
+ 859 285
= 17 860
imp 861 83
all 862
imp 863 83
imp 864 83
imp 858 865
imp 866 83
imp 867 83
imp 849 868
imp 869 83
imp 870 83
imp 386 871
imp 872 83
imp 873 83
all 874
imp 875 83
imp 876 83
all 877
imp 878 83
v n9
+ 880 842
= 163 881
imp 882 83
all 883
imp 884 83
imp 885 412
all 886
all 887
+ 445 851
s 889
* 890 5
s 891
= 416 892
imp 893 83
all 894
imp 895 83
* 1 892
+ 897 106
= 17 898
imp 899 83
all 900
imp 901 83
imp 902 83
imp 896 903
imp 904 83
imp 905 83
imp 888 906
imp 907 83
imp 908 83
imp 386 909
imp 910 83
imp 911 83
all 912
imp 913 83
imp 914 83
all 915
imp 916 83
+ 285 106
s 918
+ 919 1
= 920 5
imp 921 83
all 922
imp 923 83
imp 917 924
imp 879 925
imp 841 926
imp 836 927
= 371 387
imp 929 83
all 930
imp 931 83
= 210 763
imp 933 83
all 934
imp 935 83
+ 880 51
= 163 937
imp 938 83
all 939
imp 940 83
imp 941 412
all 942
all 943
s 754
* 945 5
s 946
= 284 947
imp 948 83
all 949
imp 950 83
* 1 947
+ 952 121
= 17 953
imp 954 83
all 955
imp 956 83
imp 957 83
imp 951 958
imp 959 83
imp 960 83
imp 944 961
imp 962 83
imp 963 83
imp 386 964
imp 965 83
imp 966 83
all 967
imp 968 83
imp 969 83
all 970
imp 971 83
v n10
+ 973 937
= 163 974
imp 975 83
all 976
imp 977 83
imp 978 412
all 979
all 980
s 755
* 982 5
s 983
= 416 984
imp 985 83
all 986
imp 987 83
* 1 984
+ 989 106
= 17 990
imp 991 83
all 992
imp 993 83
imp 994 83
imp 988 995
imp 996 83
imp 997 83
imp 981 998
imp 999 83
imp 1000 83
imp 386 1001
imp 1002 83
imp 1003 83
all 1004
imp 1005 83
imp 1006 83
all 1007
imp 1008 83
+ 387 17
s 1010
+ 1011 1
= 1012 5
imp 1013 83
all 1014
imp 1015 83
imp 1009 1016
imp 972 1017
imp 936 1018
imp 932 1019
all 1020
= 371 445
imp 1022 83
all 1023
imp 1024 83
v n11
+ 1026 445
= 163 1027
imp 1028 83
all 1029
imp 1030 83
imp 1031 412
all 1032
all 1033
+ 880 285
s 1035
* 1036 5
s 1037
= 416 1038
imp 1039 83
all 1040
imp 1041 83
* 1 1038
+ 1043 106
= 17 1044
imp 1045 83
all 1046
imp 1047 83
imp 1048 83
imp 1042 1049
imp 1050 83
imp 1051 83
imp 1034 1052
imp 1053 83
imp 1054 83
imp 386 1055
imp 1056 83
imp 1057 83
all 1058
imp 1059 83
imp 1060 83
all 1061
imp 1062 83
+ 445 17
s 1064
+ 1065 1
= 1066 5
imp 1067 83
all 1068
imp 1069 83
imp 1063 1070
imp 548 1071
imp 702 1072
imp 1025 1073
all 1074
all 1075
+ 17 51
hyp
spec 752 106 1078
spec 1076 1077 1079
spec 1021 5 1080
spec 928 1 1081
mp 698 1082 1078
= 222 1
+ 51 17
= 1 828
+ 1 106
= 107 1087
spec 15 17 1078
spec 1088 51 1089
refl 1077
law 1091
subst 1086 1077 1085 1090 1092
= 828 1
+ 17 0
s 1095
+ 106 0
s 1097
= 1098 187
add0 17
law 1100
refl 1096
law 1102
subst 1099 1095 17 1101 1103
addS 17 0
law 1105
subst 1094 1096 162 1104 1106
subst 1086 1077 162 1107 1092
subst 1084 1077 1085 1090 1108
subst 1084 1085 1077 1093 1109
spec 220 17 1078
subst 214 162 1077 1110 1111
mp 832 1083 1112
mp 827 1113 1078
= 163 285
imp 1115 83
all 1116
imp 1117 83
imp 1118 412
all 1119
all 1120
* 222 5
s 1122
= 284 1123
imp 1124 83
all 1125
imp 1126 83
* 1 1123
+ 1128 121
= 17 1129
imp 1130 83
all 1131
imp 1132 83
imp 1133 83
imp 1127 1134
imp 1135 83
imp 1136 83
imp 1121 1137
imp 1138 83
imp 1139 83
imp 386 1140
imp 1141 83
imp 1142 83
all 1143
imp 1144 83
imp 1145 83
all 1146
imp 1147 83
+ 106 17
+ 1149 51
+ 106 1077
+ 121 106
+ 1152 51
= 1153 1
+ 51 665
+ 121 828
= 1 1156
= 1156 1
+ 106 1085
+ 51 106
+ 121 1160
= 1161 1
+ 51 1149
+ 51 1152
= 1164 210
+ 1 121
= 122 1166
spec 15 106 1078
spec 1167 17 1168
refl 1163
law 1170
subst 1165 1149 665 1169 1171
+ 121 210
+ 51 122
= 1173 1174
+ 285 8
+ 285 1
+ 5 1177
= 1176 1178
all 1179
spec 34 106 1078
spec 1180 51 1181
spec 1175 17 1182
subst 1162 1163 1155 1172 1183
= 1156 122
refl 1151
law 1186
subst 1185 1077 1085 1090 1187
subst 1158 1159 1155 1184 1188
subst 1157 1151 1155 1189 1187
+ 665 51
+ 106 121
+ 1192 51
= 1193 1
+ 17 1160
+ 106 210
+ 51 107
= 1196 1197
+ 121 8
+ 5 122
= 1199 1200
all 1201
spec 34 17 1078
spec 1202 51 1203
spec 1198 106 1204
+ 17 828
+ 106 837
= 1207 107
spec 1167 51 1168
refl 1206
law 1210
subst 1208 828 1160 1209 1211
+ 1192 1
+ 106 122
= 1213 1214
+ 121 5
+ 1216 1
= 1217 1199
all 1218
spec 23 17 1078
spec 1219 106 1220
spec 1215 51 1221
subst 1194 1206 1195 1212 1222
subst 1194 1195 1155 1205 1223
+ 1 51
= 1153 1225
refl 1150
law 1227
subst 1226 1149 665 1169 1228
subst 1154 1191 1155 1224 1229
subst 1154 1155 1151 1190 1230
subst 1148 1150 1151 1231 1078
mp 792 1114 1232
intro 1233
intro 1234
gen 1235
gen 1236
intro 1237
gen 1238
gen 1239
intro 1240
= 121 187
imp 1242 83
all 1243
= 210 121
imp 1245 83
all 1246
imp 1247 83
spec 215 106 1078
= 210 370
imp 1250 83
all 1251
imp 1252 83
= 371 5
imp 1254 83
all 1255
imp 1256 83
imp 1257 214
imp 1253 1258
imp 102 214
imp 561 1260
all 1261
spec 119 51 1078
spec 1262 370 1263
spec 1259 106 1264
+ 51 51
= 1266 370
spec 1251 51 1078
= 1 370
= 1 1266
= 1266 1
+ 51 0
s 1272
= 1273 187
add0 51
law 1275
refl 1273
law 1277
subst 1274 1272 51 1276 1278
addS 51 0
law 1280
subst 1271 1273 370 1279 1281
refl 1266
law 1283
subst 1270 1266 370 1282 1284
refl 370
law 1286
subst 1269 370 1266 1285 1287
mp 1267 1268 1288
intro 1289
mp 1253 1265 1290
mp 698 1291 1078
mp 1248 1249 1292
= 920 17
imp 1294 83
all 1295
imp 1296 83
+ 387 880
= 163 1298
imp 1299 83
all 1300
imp 1301 83
imp 1302 412
all 1303
all 1304
+ 121 445
s 1306
* 1307 5
s 1308
= 416 1309
imp 1310 83
all 1311
imp 1312 83
* 1 1309
+ 1314 106
= 17 1315
imp 1316 83
all 1317
imp 1318 83
imp 1319 83
imp 1313 1320
imp 1321 83
imp 1322 83
imp 1305 1323
imp 1324 83
imp 1325 83
imp 386 1326
imp 1327 83
imp 1328 83
all 1329
imp 1330 83
imp 1331 83
all 1332
imp 1333 83
+ 5 121
s 1335
* 1336 1
= 17 1337
imp 1338 83
imp 1334 1339
imp 1340 83
imp 1341 83
all 1342
+ 285 627
s 1344
= 163 1345
imp 1346 83
all 1347
imp 1348 83
imp 1349 412
all 1350
all 1351
+ 106 387
s 1353
s 1354
* 1355 5
s 1356
= 284 1357
imp 1358 83
all 1359
imp 1360 83
* 1 1357
+ 1362 121
= 17 1363
imp 1364 83
all 1365
imp 1366 83
imp 1367 83
imp 1361 1368
imp 1369 83
imp 1370 83
imp 1352 1371
imp 1372 83
imp 1373 83
imp 386 1374
imp 1375 83
imp 1376 83
all 1377
imp 1378 83
imp 1379 83
all 1380
imp 1381 83
s 1298
= 163 1383
imp 1384 83
all 1385
imp 1386 83
imp 1387 412
all 1388
all 1389
s 1307
* 1391 5
s 1392
= 416 1393
imp 1394 83
all 1395
imp 1396 83
* 1 1393
+ 1398 106
= 17 1399
imp 1400 83
all 1401
imp 1402 83
imp 1403 83
imp 1397 1404
imp 1405 83
imp 1406 83
imp 1390 1407
imp 1408 83
imp 1409 83
imp 386 1410
imp 1411 83
imp 1412 83
all 1413
imp 1414 83
imp 1415 83
all 1416
imp 1417 83
+ 445 973
= 163 1419
imp 1420 83
all 1421
imp 1422 83
imp 1423 412
all 1424
all 1425
* 1345 5
s 1427
= 416 1428
imp 1429 83
all 1430
imp 1431 83
* 1 1428
+ 1433 106
= 17 1434
imp 1435 83
all 1436
imp 1437 83
imp 1438 83
imp 1432 1439
imp 1440 83
imp 1441 83
imp 1426 1442
imp 1443 83
imp 1444 83
imp 386 1445
imp 1446 83
imp 1447 83
all 1448
imp 1449 83
imp 1450 83
all 1451
imp 1452 83
+ 17 285
s 1454
* 1455 1
= 5 1456
imp 1457 83
imp 1453 1458
imp 1459 83
imp 1460 83
all 1461
imp 1462 83
imp 1418 1463
spec 489 1087 1078
spec 1464 5 1465
= 850 1123
imp 1467 83
all 1468
imp 1469 83
+ 1128 285
= 17 1471
imp 1472 83
all 1473
imp 1474 83
imp 1475 83
imp 1470 1476
imp 1477 83
imp 1478 83
imp 1121 1479
imp 1480 83
imp 1481 83
imp 386 1482
imp 1483 83
imp 1484 83
all 1485
imp 1486 83
imp 1487 83
all 1488
imp 1489 83
s 1087
+ 285 121
= 1492 1
+ 187 106
+ 6 121
= 1495 1
+ 51 1087
= 1 1336
= 1336 1
+ 1087 51
+ 1335 51
= 1501 1
+ 1 1160
+ 5 210
+ 51 8
= 1504 1505
spec 34 1 1078
spec 33 51 1507
spec 1506 106 1508
+ 1 828
+ 5 837
= 1511 8
refl 1510
law 1513
subst 1512 828 1160 1209 1514
+ 1335 1
= 1516 1200
spec 23 1 1078
spec 22 106 1518
spec 1517 51 1519
subst 1502 1510 1503 1515 1520
subst 1502 1503 1497 1509 1521
= 1 1501
+ 1087 0
s 1524
+ 1335 0
s 1526
= 1527 187
add0 1087
law 1529
refl 1525
law 1531
subst 1528 1524 1087 1530 1532
addS 1087 0
law 1534
subst 1502 1525 1491 1533 1535
refl 1500
law 1537
subst 1523 1500 1491 1536 1538
subst 1499 1500 1497 1522 1539
refl 1491
law 1541
subst 1498 1491 1497 1540 1542
+ 210 106
+ 51 5
+ 1545 1
= 1546 1505
all 1547
spec 23 51 1078
spec 1548 1 1549
spec 1547 106 1550
= 1495 1166
= 6 1
spec 15 1 1078
spec 14 51 1554
+ 5 51
= 1 1556
= 1556 1
+ 1 0
s 1559
+ 5 0
s 1561
= 1562 187
add0 1
law 1564
refl 1560
law 1566
subst 1563 1559 1 1565 1567
addS 1 0
law 1569
subst 1558 1560 187 1568 1570
refl 1225
law 1572
subst 1557 1225 187 1571 1573
subst 1553 1225 210 1555 1574
refl 1494
law 1576
subst 1552 187 210 1575 1577
subst 1496 1544 1497 1551 1578
subst 1496 1497 1491 1543 1579
= 1492 1166
refl 1152
law 1582
subst 1581 121 187 1078 1583
subst 1493 1494 1491 1580 1584
subst 1490 1152 1491 1585 1078
mp 1382 1466 1586
+ 387 121
s 1588
+ 1589 1
= 1590 106
imp 1591 83
all 1592
imp 1593 83
= 7 121
imp 1595 83
all 1596
imp 1597 83
+ 5 106
s 1599
+ 17 121
s 1601
= 1602 1
+ 6 106
+ 162 121
= 1605 1166
= 1 387
refl 285
law 1608
subst 1607 285 6 1078 1609
refl 1604
law 1611
subst 1606 6 285 1610 1612
+ 51 1599
= 1 1605
= 1605 1
+ 1545 106
+ 1085 1
+ 51 25
= 1618 1619
spec 1548 5 1549
spec 1620 106 1621
= 162 1
= 25 42
spec 15 5 1078
spec 1624 51 1625
= 1 1077
= 1077 1
= 1096 187
add0 5
law 1630
refl 1562
law 1632
subst 1629 1561 5 1631 1633
addS 5 0
law 1635
subst 1628 1562 6 1634 1636
refl 1556
law 1638
subst 1627 1556 6 1637 1639
subst 1623 1556 1545 1626 1640
subst 1606 6 1545 1641 1612
subst 1616 1617 1614 1622 1642
subst 1615 1604 1614 1643 1612
+ 1599 51
+ 1601 51
= 1646 1
+ 5 1160
+ 17 210
= 1649 1619
+ 106 8
+ 5 107
= 1651 1652
all 1653
spec 34 5 1078
spec 1654 51 1655
spec 1650 106 1656
+ 5 828
+ 17 837
= 1659 25
refl 1658
law 1661
subst 1660 828 1160 1209 1662
+ 1601 1
+ 17 122
= 1664 1665
= 153 1651
all 1667
spec 23 5 1078
spec 1668 106 1669
spec 1666 51 1670
subst 1647 1658 1648 1663 1671
subst 1647 1648 1614 1657 1672
= 1 1646
+ 1599 0
s 1675
+ 1601 0
s 1677
= 1678 187
add0 1599
law 1680
refl 1676
law 1682
subst 1679 1675 1599 1681 1683
addS 1599 0
law 1685
subst 1647 1676 1600 1684 1686
refl 1645
law 1688
subst 1674 1645 1600 1687 1689
subst 1603 1645 1614 1673 1690
subst 1603 1614 1604 1644 1691
subst 1603 1604 918 1613 1692
+ 106 285
s 1694
s 1695
+ 1696 1
= 1697 5
imp 1698 83
all 1699
imp 1700 83
= 1 106
refl 17
law 1703
subst 1702 17 1337 1078 1704
* 1455 5
= 683 1706
imp 1707 83
all 1708
imp 1709 83
s 1602
+ 1711 1
= 1712 682
imp 1713 83
all 1714
imp 1715 83
= 1697 396
imp 1717 83
all 1718
imp 1719 83
+ 396 1
= 1721 5
imp 1722 83
all 1723
imp 1724 83
imp 1725 1701
imp 1720 1726
s 637
+ 1728 1
= 1729 17
imp 1730 83
all 1731
imp 1732 83
= 1729 5
imp 1734 83
all 1735
imp 1736 83
imp 102 1737
imp 1733 1738
all 1739
s 187
s 1600
spec 119 1742 1078
spec 1740 1741 1743
spec 1727 1337 1744
+ 1602 1
= 1746 6
imp 1747 83
all 1748
imp 1749 83
+ 1695 1
= 1751 5
imp 1752 83
all 1753
imp 1754 83
= 1697 6
imp 1756 83
all 1757
imp 1758 83
imp 1755 1759
spec 169 1600 1078
spec 1760 187 1761
= 1664 5
imp 1763 83
all 1764
imp 1765 83
+ 1694 1
= 1767 5
imp 1768 83
all 1769
imp 1770 83
= 1751 6
imp 1772 83
all 1773
imp 1774 83
imp 1771 1775
spec 169 1599 1078
spec 1776 1 1777
imp 1453 1771
+ 387 1026
= 163 1780
imp 1781 83
all 1782
imp 1783 83
imp 1784 412
all 1785
all 1786
+ 121 880
s 1788
* 1789 5
s 1790
= 416 1791
imp 1792 83
all 1793
imp 1794 83
* 1 1791
+ 1796 106
= 17 1797
imp 1798 83
all 1799
imp 1800 83
imp 1801 83
imp 1795 1802
imp 1803 83
imp 1804 83
imp 1787 1805
imp 1806 83
imp 1807 83
imp 386 1808
imp 1809 83
imp 1810 83
all 1811
imp 1812 83
imp 1813 83
all 1814
imp 1815 83
+ 17 387
+ 1817 1
= 1818 5
imp 1819 83
all 1820
imp 1821 83
imp 1816 1822
all 1823
= 163 880
imp 1825 83
all 1826
imp 1827 83
imp 1828 412
all 1829
all 1830
+ 388 1
s 445
* 1833 5
s 1834
= 1832 1835
imp 1836 83
all 1837
imp 1838 83
* 1 1835
+ 1840 387
= 17 1841
imp 1842 83
all 1843
imp 1844 83
imp 1845 83
imp 1839 1846
imp 1847 83
imp 1848 83
imp 1831 1849
imp 1850 83
imp 1851 83
imp 386 1852
imp 1853 83
imp 1854 83
all 1855
imp 1856 83
imp 1857 83
all 1858
imp 1859 83
= 210 285
imp 1861 83
all 1862
imp 1863 83
= 210 387
imp 1865 83
all 1866
imp 1867 83
= 163 973
imp 1869 83
all 1870
imp 1871 83
imp 1872 412
all 1873
all 1874
s 627
* 1876 5
s 1877
= 416 1878
imp 1879 83
all 1880
imp 1881 83
* 1 1878
+ 1883 106
= 17 1884
imp 1885 83
all 1886
imp 1887 83
imp 1888 83
imp 1882 1889
imp 1890 83
imp 1891 83
imp 1875 1892
imp 1893 83
imp 1894 83
imp 386 1895
imp 1896 83
imp 1897 83
all 1898
imp 1899 83
imp 1900 83
all 1901
imp 1902 83
v n12
+ 387 1904
= 163 1905
imp 1906 83
all 1907
imp 1908 83
imp 1909 412
all 1910
all 1911
+ 121 973
s 1913
* 1914 5
s 1915
= 416 1916
imp 1917 83
all 1918
imp 1919 83
* 1 1916
+ 1921 106
= 17 1922
imp 1923 83
all 1924
imp 1925 83
imp 1926 83
imp 1920 1927
imp 1928 83
imp 1929 83
imp 1912 1930
imp 1931 83
imp 1932 83
imp 386 1933
imp 1934 83
imp 1935 83
all 1936
imp 1937 83
imp 1938 83
all 1939
imp 1940 83
imp 1941 670
all 1942
all 1943
imp 1903 1944
imp 1868 1945
spec 676 121 1078
spec 1946 106 1947
mp 1864 1948 1078
mp 1860 1949 1078
spec 1824 5 1950
spec 1779 1 1951
mp 1334 1952 1078
mp 1766 1778 1953
mp 1750 1762 1954
mp 1716 1745 1955
= 371 1454
imp 1957 83
all 1958
imp 1959 83
= 371 1353
imp 1961 83
all 1962
imp 1963 83
* 1354 5
= 683 1965
imp 1966 83
all 1967
imp 1968 83
imp 1453 1969
imp 1964 1970
spec 690 1335 1078
spec 1971 1 1972
+ 1266 1
= 1974 1454
imp 1975 83
all 1976
imp 1977 83
= 371 1266
imp 1979 83
all 1980
imp 1981 83
= 1974 5
imp 1983 83
all 1984
imp 1985 83
imp 1986 1257
imp 1982 1987
imp 102 1257
imp 681 1989
all 1990
spec 119 370 1078
spec 1991 1266 1992
spec 1988 1335 1993
= 370 1266
= 370 1
imp 1996 1257
spec 104 370 1078
spec 1997 1266 1998
mp 1995 1999 1285
mp 1982 1994 2000
+ 1454 1
= 2002 1454
imp 2003 83
all 2004
imp 2005 83
= 1974 1353
imp 2007 83
all 2008
imp 2009 83
+ 1353 1
= 2011 5
imp 2012 83
all 2013
imp 2014 83
imp 2015 1986
imp 2010 2016
= 1974 17
imp 2018 83
all 2019
imp 2020 83
imp 102 1986
imp 2021 2022
all 2023
spec 119 1266 1078
spec 2024 1335 2025
spec 2017 1335 2026
= 1974 129
imp 2028 83
all 2029
imp 2030 83
imp 214 2031
imp 702 2032
= 1618 1216
imp 2034 83
all 2035
imp 2036 83
imp 102 2037
imp 1248 2038
all 2039
= 1618 129
imp 2041 83
all 2042
imp 2043 83
imp 102 2044
imp 702 2045
all 2046
all 2047
spec 138 51 1078
spec 2048 5 2049
spec 2040 51 2050
spec 2033 121 2051
= 371 162
imp 2053 83
all 2054
imp 2055 83
= 371 6
imp 2057 83
all 2058
imp 2059 83
imp 2060 214
spec 693 51 1078
spec 2061 5 2062
subst 1257 285 6 1078 1078
mp 2056 2063 2064
mp 561 2052 2065
mp 1864 2066 1078
mp 1978 2027 2067
= 1335 1335
= 1454 1
imp 2070 2015
spec 104 1335 1078
spec 2071 1335 2072
refl 1335
law 2074
mp 2069 2073 2075
mp 2006 2068 2076
mp 1978 2001 2077
mp 1960 1973 2078
mp 1334 2079 1078
mp 1710 1956 2080
subst 1701 1337 17 1705 2081
subst 1598 1600 918 1693 2082
intro 2083
mp 1338 1078 1078
intro 2085
intro 2086
mp 1340 1078 2087
intro 2088
dne 2089
mp 1338 2084 2090
intro 2091
mp 1334 1078 1078
intro 2093
intro 2094
mp 1340 1078 2095
intro 2096
dne 2097
mp 1334 2092 2098
intro 2099
mp 1341 2100 1078
mp 1594 1078 2101
intro 2102
gen 2103
mp 1343 1587 2104
intro 2105
dne 2106
mp 1297 1078 2107
intro 2108
gen 2109
mp 1244 1293 2110
intro 2111
dne 2112
intro 2113
intro 2114
intro 2115
intro 2116
gen 2117
gen 2118
gen 2119
gen 2120
mp 753 1241 2121
intro 2122
+ 1077 1
= 2124 1556
imp 2125 83
all 2126
imp 2127 83
= 1217 18
imp 2129 83
all 2130
imp 2131 83
= 122 17
imp 2133 83
all 2134
imp 2135 83
imp 2132 2136
all 2137
spec 160 5 1078
spec 2138 1 2139
spec 158 51 2140
= 163 1556
imp 2142 83
all 2143
imp 2144 83
= 2124 162
imp 2146 83
all 2147
imp 2148 83
+ 828 1
= 2150 222
imp 2151 83
all 2152
imp 2153 83
= 416 5
imp 2155 83
all 2156
imp 2157 83
= 2150 5
imp 2159 83
all 2160
imp 2161 83
imp 2158 2162
imp 2154 2163
+ 837 1
= 2165 17
imp 2166 83
all 2167
imp 2168 83
= 2165 5
imp 2170 83
all 2171
imp 2172 83
imp 102 2173
imp 2169 2174
all 2175
spec 119 1556 1078
spec 2176 6 2177
spec 2164 1225 2178
= 1556 6
imp 1628 2162
spec 104 1556 1078
spec 2181 6 2182
= 1 162
refl 6
law 2185
subst 2184 6 1545 1641 2186
subst 1628 1545 6 2187 1626
mp 2180 2183 2188
mp 2149 2179 2189
= 7 1556
imp 2191 83
all 2192
imp 2193 83
= 416 162
imp 2195 83
all 2196
imp 2197 83
imp 180 2158
imp 2198 2199
= 284 17
imp 2201 83
all 2202
imp 2203 83
= 284 5
imp 2205 83
all 2206
imp 2207 83
imp 102 2208
imp 2204 2209
all 2210
spec 119 6 1078
spec 2211 187 2212
spec 2200 1225 2213
mp 167 2214 1078
= 187 1225
imp 1553 180
spec 104 187 1078
spec 2217 1225 2218
subst 1557 1225 210 1555 1573
subst 1553 210 1225 2220 1575
mp 2216 2219 2221
mp 2194 2215 2222
mp 2145 2190 2223
mp 2128 2141 2224
intro 2225
gen 2226
gen 2227
mp 694 2123 2228
intro 2229
+ 5 370
+ 2231 1
= 2232 393
imp 2233 83
all 2234
imp 2235 83
= 683 2231
imp 2237 83
all 2238
imp 2239 83
+ 17 370
= 1721 2241
imp 2242 83
all 2243
imp 2244 83
+ 2241 1
= 2246 5
imp 2247 83
all 2248
imp 2249 83
imp 2250 1725
imp 2245 2251
s 222
+ 2253 1
= 2254 17
imp 2255 83
all 2256
imp 2257 83
= 2254 5
imp 2259 83
all 2260
imp 2261 83
imp 102 2262
imp 2258 2263
all 2264
+ 1 370
spec 119 1741 1078
spec 2265 2266 2267
spec 2252 58 2268
= 1741 2266
= 682 1
imp 2271 1725
spec 104 1741 1078
spec 2272 2266 2273
+ 51 210
= 1 2231
= 2231 1
+ 1 1266
+ 5 1266
= 2279 1
+ 51 1225
+ 51 1556
= 2282 210
refl 2281
law 2284
subst 2283 1225 210 1555 2285
spec 1506 51 1508
subst 2280 2281 2275 2286 2287
= 2231 8
refl 2266
law 2290
subst 2289 370 1266 1285 2291
subst 2277 2278 2275 2288 2292
subst 2276 2266 2275 2293 2291
+ 210 51
+ 1545 51
= 2296 1
spec 1547 51 1550
subst 2297 2281 2275 2286 2298
s 210
= 1 2296
+ 210 0
s 2302
+ 1545 0
s 2304
= 2305 187
add0 210
law 2307
refl 2303
law 2309
subst 2306 2302 210 2308 2310
addS 210 0
law 2312
subst 2297 2303 2300 2311 2313
refl 2295
law 2315
subst 2301 2295 2300 2314 2316
= 682 187
refl 1741
law 2319
subst 2318 187 210 1575 2320
subst 2271 2300 2295 2317 2321
subst 2271 2295 2275 2299 2322
subst 2271 2275 2266 2294 2323
mp 2270 2274 2324
mp 2240 2269 2325
+ 5 69
+ 2327 1
= 2328 393
imp 2329 83
all 2330
imp 2331 83
= 2232 2327
imp 2333 83
all 2334
imp 2335 83
* 106 17
+ 17 2337
= 2246 2338
imp 2339 83
all 2340
imp 2341 83
+ 2338 1
= 2343 5
imp 2344 83
all 2345
imp 2346 83
imp 2347 2250
imp 2342 2348
+ 106 370
+ 2350 1
= 2351 17
imp 2352 83
all 2353
imp 2354 83
= 2351 5
imp 2356 83
all 2357
imp 2358 83
imp 102 2359
imp 2355 2360
all 2361
+ 1 59
spec 119 2266 1078
spec 2362 2363 2364
spec 2349 58 2365
= 371 69
imp 2367 83
all 2368
imp 2369 83
= 25 17
imp 2371 83
all 2372
imp 2373 83
= 2246 18
imp 2375 83
all 2376
imp 2377 83
imp 1257 2378
imp 2374 2379
= 107 106
imp 2381 83
all 2382
imp 2383 83
+ 1149 1
= 2385 129
imp 2386 83
all 2387
imp 2388 83
imp 102 2389
imp 2384 2390
all 2391
spec 138 1 1078
spec 137 1 2393
spec 2392 370 2394
spec 2380 59 2395
spec 86 1 1078
mp 86 2396 2397
= 25 69
imp 2399 83
all 2400
imp 2401 83
= 371 106
imp 2403 83
all 2404
imp 2405 83
imp 115 1257
imp 2406 2407
spec 1991 5 1992
spec 2408 59 2409
mp 681 2410 1078
* 17 51
+ 2412 1
= 2413 69
imp 2414 83
all 2415
imp 2416 83
= 25 2412
imp 2418 83
all 2419
imp 2420 83
* 106 51
= 107 2422
imp 2423 83
all 2424
imp 2425 83
+ 2422 1
= 2427 5
imp 2428 83
all 2429
imp 2430 83
imp 2431 115
imp 2426 2432
= 122 5
imp 2434 83
all 2435
imp 2436 83
imp 102 2437
imp 2136 2438
all 2439
* 5 51
spec 119 5 1078
spec 2440 2441 2442
spec 2433 59 2443
= 5 2441
= 17 1
imp 2446 115
spec 104 5 1078
spec 2447 2441 2448
= 1 2412
spec 53 5 1078
refl 2441
law 2452
subst 2450 2441 5 2451 2453
mp 2445 2449 2454
mp 2421 2444 2455
+ 69 1
= 2457 69
imp 2458 83
all 2459
imp 2460 83
= 2427 2337
imp 2462 83
all 2463
imp 2464 83
+ 2337 1
= 2466 5
imp 2467 83
all 2468
imp 2469 83
imp 2470 2431
imp 2465 2471
* 121 51
+ 2473 1
= 2474 17
imp 2475 83
all 2476
imp 2477 83
= 2474 5
imp 2479 83
all 2480
imp 2481 83
imp 102 2482
imp 2478 2483
all 2484
spec 119 2441 1078
spec 2485 59 2486
spec 2472 59 2487
= 2427 142
imp 2489 83
all 2490
imp 2491 83
imp 214 2492
imp 2384 2493
= 122 121
imp 2495 83
all 2496
imp 2497 83
* 121 5
= 141 2499
imp 2500 83
all 2501
imp 2502 83
imp 102 2503
imp 2498 2504
all 2505
= 1177 106
imp 2507 83
all 2508
imp 2509 83
* 285 17
+ 2511 1
= 2512 142
imp 2513 83
all 2514
imp 2515 83
imp 102 2516
imp 2510 2517
all 2518
all 2519
spec 151 5 1078
spec 2520 5 2521
spec 2506 51 2522
spec 2494 1 2523
spec 86 5 1078
mp 2374 2524 2525
imp 479 214
spec 617 5 1078
spec 2527 1 2528
mp 615 2529 1078
mp 214 2526 2530
mp 2417 2488 2531
= 59 59
= 69 1
imp 2534 2470
spec 104 59 1078
spec 2535 59 2536
refl 59
law 2538
mp 2533 2537 2539
mp 2461 2532 2540
mp 2417 2456 2541
mp 2402 2411 2542
mp 2370 2398 2543
mp 2336 2366 2544
= 2363 58
= 2327 1
imp 2547 2347
spec 104 2363 1078
spec 2548 58 2549
+ 1 64
= 1 393
= 393 1
* 1545 1
* 1085 5
= 2555 1
+ 55 59
+ 372 69
= 2558 1
= 2327 8
* 1 17
= 70 2561
spec 66 5 1078
spec 2562 1 2563
refl 2363
law 2565
subst 2560 59 64 2564 2566
+ 1 69
= 2558 2568
spec 56 1 1078
refl 2557
law 2571
subst 2569 55 1 2570 2572
subst 2559 2363 2551 2567 2573
* 1085 1
+ 55 70
= 2575 2576
= 2554 2557
all 2578
spec 80 51 1078
spec 2579 5 2580
spec 2577 1 2581
subst 2556 2557 2551 2574 2582
= 393 64
refl 58
law 2585
subst 2584 6 1545 1641 2586
subst 2553 2554 2551 2583 2587
subst 2552 58 2551 2588 2586
subst 2547 2551 58 2589 2567
mp 2546 2550 2590
mp 2332 2545 2591
mp 2236 2326 2592
intro 2593
intro 2594
gen 2595
gen 2596
mp 691 2230 2597
intro 2598
+ 388 627
= 163 2600
imp 2601 83
all 2602
imp 2603 83
imp 2604 412
all 2605
all 2606
+ 283 387
s 2608
* 2609 5
s 2610
= 416 2611
imp 2612 83
all 2613
imp 2614 83
* 1 2611
+ 2616 106
= 17 2617
imp 2618 83
all 2619
imp 2620 83
imp 2621 83
imp 2615 2622
imp 2623 83
imp 2624 83
imp 2607 2625
imp 2626 83
imp 2627 83
imp 386 2628
imp 2629 83
imp 2630 83
all 2631
imp 2632 83
imp 2633 83
all 2634
imp 2635 83
+ 162 106
+ 2637 1
= 2638 5
imp 2639 83
all 2640
imp 2641 83
imp 2636 2642
all 2643
imp 672 2644
all 2645
+ 0 445
= 163 2647
imp 2648 83
all 2649
imp 2650 83
imp 2651 412
all 2652
all 2653
+ 0 285
s 2655
* 2656 5
s 2657
= 416 2658
imp 2659 83
all 2660
imp 2661 83
* 1 2658
+ 2663 106
= 17 2664
imp 2665 83
all 2666
imp 2667 83
imp 2668 83
imp 2662 2669
imp 2670 83
imp 2671 83
imp 2654 2672
imp 2673 83
imp 2674 83
imp 386 2675
imp 2676 83
imp 2677 83
all 2678
imp 2679 83
imp 2680 83
all 2681
imp 2682 83
+ 0 17
+ 2684 1
= 2685 5
imp 2686 83
all 2687
imp 2688 83
imp 2683 2689
all 2690
ind 672
+ 0 5
= 2693 1
= 2684 1
+ 0 106
+ 2696 1
= 2697 5
imp 2698 83
all 2699
imp 2700 83
imp 2695 2701
spec 104 2693 1078
spec 2702 1 2703
= 163 627
imp 2705 83
all 2706
imp 2707 83
imp 2708 412
all 2709
all 2710
* 388 5
s 2712
= 850 2713
imp 2714 83
all 2715
imp 2716 83
* 1 2713
+ 2718 285
= 17 2719
imp 2720 83
all 2721
imp 2722 83
imp 2723 83
imp 2717 2724
imp 2725 83
imp 2726 83
imp 2711 2727
imp 2728 83
imp 2729 83
imp 386 2730
imp 2731 83
imp 2732 83
all 2733
imp 2734 83
imp 2735 83
all 2736
imp 2737 83
= 416 2713
imp 2739 83
all 2740
imp 2741 83
+ 2718 106
= 17 2743
imp 2744 83
all 2745
imp 2746 83
imp 2747 83
imp 2742 2748
imp 2749 83
imp 2750 83
imp 2711 2751
imp 2752 83
imp 2753 83
imp 386 2754
imp 2755 83
imp 2756 83
all 2757
imp 2758 83
imp 2759 83
all 2760
imp 2761 83
imp 2762 2446
imp 2738 2763
= 284 1835
imp 2765 83
all 2766
imp 2767 83
+ 1840 121
= 17 2769
imp 2770 83
all 2771
imp 2772 83
imp 2773 83
imp 2768 2774
imp 2775 83
imp 2776 83
imp 1831 2777
imp 2778 83
imp 2779 83
imp 386 2780
imp 2781 83
imp 2782 83
all 2783
imp 2784 83
imp 2785 83
all 2786
imp 2787 83
= 416 1835
imp 2789 83
all 2790
imp 2791 83
+ 1840 106
= 17 2793
imp 2794 83
all 2795
imp 2796 83
imp 2797 83
imp 2792 2798
imp 2799 83
imp 2800 83
imp 1831 2801
imp 2802 83
imp 2803 83
imp 386 2804
imp 2805 83
imp 2806 83
all 2807
imp 2808 83
imp 2809 83
all 2810
imp 2811 83
imp 2812 98
imp 2788 2813
all 2814
spec 552 17 1078
spec 2815 5 2816
spec 2764 1 2817
mp 548 2818 1078
spec 3 17 1078
subst 1148 2684 17 2820 1078
mp 479 2819 2821
spec 3 5 1078
subst 2695 5 1 2822 2823
mp 2694 2704 2824
intro 2825
gen 2826
mp 2691 2692 2827
+ 445 880
= 163 2829
imp 2830 83
all 2831
imp 2832 83
imp 2833 412
all 2834
all 2835
+ 285 445
s 2837
* 2838 5
s 2839
= 416 2840
imp 2841 83
all 2842
imp 2843 83
* 1 2840
+ 2845 106
= 17 2846
imp 2847 83
all 2848
imp 2849 83
imp 2850 83
imp 2844 2851
imp 2852 83
imp 2853 83
imp 2836 2854
imp 2855 83
imp 2856 83
imp 386 2857
imp 2858 83
imp 2859 83
all 2860
imp 2861 83
imp 2862 83
all 2863
imp 2864 83
* 1602 1
= 5 2866
imp 2867 83
imp 2865 2868
imp 2869 83
imp 2870 83
all 2871
s 628
= 163 2873
imp 2874 83
all 2875
imp 2876 83
imp 2877 412
all 2878
all 2879
* 1728 5
s 2881
= 416 2882
imp 2883 83
all 2884
imp 2885 83
* 1 2882
+ 2887 106
= 17 2888
imp 2889 83
all 2890
imp 2891 83
imp 2892 83
imp 2886 2893
imp 2894 83
imp 2895 83
imp 2880 2896
imp 2897 83
imp 2898 83
imp 386 2899
imp 2900 83
imp 2901 83
all 2902
imp 2903 83
imp 2904 83
all 2905
imp 2906 83
s 2829
= 163 2908
imp 2909 83
all 2910
imp 2911 83
imp 2912 412
all 2913
all 2914
s 2838
* 2916 5
s 2917
= 416 2918
imp 2919 83
all 2920
imp 2921 83
* 1 2918
+ 2923 106
= 17 2924
imp 2925 83
all 2926
imp 2927 83
imp 2928 83
imp 2922 2929
imp 2930 83
imp 2931 83
imp 2915 2932
imp 2933 83
imp 2934 83
imp 386 2935
imp 2936 83
imp 2937 83
all 2938
imp 2939 83
imp 2940 83
all 2941
imp 2942 83
+ 627 973
= 163 2944
imp 2945 83
all 2946
imp 2947 83
imp 2948 412
all 2949
all 2950
* 2873 5
s 2952
= 416 2953
imp 2954 83
all 2955
imp 2956 83
* 1 2953
+ 2958 106
= 17 2959
imp 2960 83
all 2961
imp 2962 83
imp 2963 83
imp 2957 2964
imp 2965 83
imp 2966 83
imp 2951 2967
imp 2968 83
imp 2969 83
imp 386 2970
imp 2971 83
imp 2972 83
all 2973
imp 2974 83
imp 2975 83
all 2976
imp 2977 83
* 1695 1
= 5 2979
imp 2980 83
imp 2978 2981
imp 2982 83
imp 2983 83
all 2984
imp 2985 83
imp 2943 2986
spec 489 1599 1078
spec 2987 1 2988
= 1 1602
refl 1600
law 2991
subst 2990 1600 1614 1691 2992
subst 1616 1614 1600 2993 1643
subst 1148 1604 1600 2994 1078
mp 2907 2989 2995
+ 222 121
+ 2997 1
= 2998 17
imp 2999 83
all 3000
imp 3001 83
s 1192
+ 3003 1
= 3004 17
imp 3005 83
all 3006
imp 3007 83
= 2998 3003
imp 3009 83
all 3010
imp 3011 83
+ 283 285
+ 3013 1
+ 121 285
s 3015
= 3014 3016
imp 3017 83
all 3018
imp 3019 83
+ 3016 1
= 3021 5
imp 3022 83
all 3023
imp 3024 83
= 3014 5
imp 3026 83
all 3027
imp 3028 83
imp 3025 3029
imp 3020 3030
+ 286 387
+ 3032 1
= 3033 17
imp 3034 83
all 3035
imp 3036 83
= 3033 5
imp 3038 83
all 3039
imp 3040 83
imp 102 3041
imp 3037 3042
all 3043
s 665
spec 119 2637 1078
spec 3044 3045 3046
spec 3031 5 3047
= 2637 3045
= 2997 1
imp 3050 3029
spec 104 2637 1078
spec 3051 3045 3052
= 1 3003
= 3003 1
= 1 1193
+ 665 0
s 3057
+ 1192 0
s 3059
= 3060 187
add0 665
law 3062
refl 3058
law 3064
subst 3061 3057 665 3063 3065
addS 665 0
law 3067
subst 1194 3058 3045 3066 3068
refl 1191
law 3070
subst 3056 1191 3045 3069 3071
subst 3055 1191 1155 1224 3072
refl 3045
law 3074
subst 3054 3045 1155 3073 3075
+ 1085 106
+ 1160 1
= 3078 1197
spec 1548 17 1549
spec 3079 106 3080
= 2997 1166
refl 2637
law 3083
subst 3082 162 1085 1109 3084
subst 3050 3077 1155 3081 3085
subst 3050 1155 3045 3076 3086
mp 3049 3053 3087
mp 3012 3048 3088
* 1695 5
+ 3090 1
= 3091 17
imp 3092 83
all 3093
imp 3094 83
= 3004 3090
imp 3096 83
all 3097
imp 3098 83
* 637 17
= 3021 3100
imp 3101 83
all 3102
imp 3103 83
+ 3100 1
= 3105 5
imp 3106 83
all 3107
imp 3108 83
imp 3109 3025
imp 3104 3110
+ 285 387
s 3112
+ 3113 1
= 3114 17
imp 3115 83
all 3116
imp 3117 83
= 3114 5
imp 3119 83
all 3120
imp 3121 83
imp 102 3122
imp 3118 3123
all 3124
spec 119 3045 1078
spec 3125 2866 3126
spec 3111 5 3127
= 7 3090
imp 3129 83
all 3130
imp 3131 83
= 3004 6
imp 3133 83
all 3134
imp 3135 83
= 3021 162
imp 3137 83
all 3138
imp 3139 83
imp 180 3025
imp 3140 3141
spec 3125 187 3126
spec 3142 2866 3143
= 1213 5
imp 3145 83
all 3146
imp 3147 83
+ 3015 1
= 3149 5
imp 3150 83
all 3151
imp 3152 83
= 3021 6
imp 3154 83
all 3155
imp 3156 83
imp 3153 3157
spec 169 665 1078
spec 3158 1 3159
imp 2978 3153
spec 3161 1 1078
mp 2865 3162 1078
mp 3148 3160 3163
mp 3136 3144 3164
= 210 1694
imp 3166 83
all 3167
imp 3168 83
= 210 636
imp 3170 83
all 3171
imp 3172 83
= 7 638
imp 3174 83
all 3175
imp 3176 83
imp 2978 3177
imp 3173 3178
spec 625 1601 1078
spec 3179 1 3180
= 1177 1694
imp 3182 83
all 3183
imp 3184 83
+ 387 1
= 3186 5
imp 3187 83
all 3188
imp 3189 83
imp 3190 214
imp 1868 3191
spec 1262 121 1263
spec 3192 1601 3193
mp 1864 3194 1078
= 127 1601
spec 3183 17 1078
+ 1 285
= 1177 3198
spec 15 121 1078
spec 3199 17 3200
mp 3196 3197 3201
intro 3202
mp 3185 3195 3203
mp 3169 3181 3204
mp 2865 3205 1078
mp 3132 3165 3206
mp 3099 3128 3207
= 2866 5
= 3090 1
imp 3210 3109
spec 104 2866 1078
spec 3211 5 3212
= 1 17
refl 5
law 3215
subst 3214 5 2866 1078 3216
mp 3209 3213 3217
mp 3095 3208 3218
mp 3008 3089 3219
intro 3220
mp 2867 1078 1078
intro 3222
intro 3223
mp 2869 1078 3224
intro 3225
dne 3226
mp 2867 3221 3227
intro 3228
mp 2865 1078 1078
intro 3230
intro 3231
mp 2869 1078 3232
intro 3233
dne 3234
mp 2865 3229 3235
intro 3236
mp 2870 3237 1078
mp 3002 1078 3238
intro 3239
gen 3240
mp 2872 2996 3241
intro 3242
dne 3243
intro 3244
gen 3245
intro 3246
gen 3247
mp 2646 2828 3248
intro 3249
intro 3250
gen 3251
gen 3252
mp 677 2599 3253
intro 3254
* 222 17
= 7 3256
imp 3257 83
all 3258
imp 3259 83
= 371 222
imp 3261 83
all 3262
imp 3263 83
* 51 17
s 3265
+ 3266 1
= 3267 1122
imp 3268 83
all 3269
imp 3270 83
imp 102 3271
imp 561 3272
imp 3264 3273
= 371 283
imp 3275 83
all 3276
imp 3277 83
= 3267 291
imp 3279 83
all 3280
imp 3281 83
imp 102 3282
imp 561 3283
imp 3278 3284
all 3285
= 3267 142
imp 3287 83
all 3288
imp 3289 83
imp 102 3290
imp 561 3291
imp 2406 3292
all 3293
all 3294
spec 573 51 1078
spec 3295 6 3296
spec 3286 1 3297
spec 3274 1 3298
imp 214 2060
spec 169 51 1078
spec 3300 5 3301
mp 561 3302 1078
mp 2056 3299 3303
mp 214 3304 2530
mp 86 3305 2397
subst 3260 55 1 2570 3306
intro 3307
intro 3308
gen 3309
gen 3310
mp 626 3255 3311
intro 3312
imp 444 214
all 3314
imp 617 3315
all 3316
imp 521 214
all 3318
ind 617
= 1 5
spec 523 1 1078
mp 521 3322 1078
refl 1
law 3324
subst 3321 1 51 3323 3325
spec 220 0 1078
subst 214 51 1 3326 3327
intro 3328
gen 3329
mp 3319 3320 3330
= 163 1833
imp 3332 83
all 3333
imp 3334 83
imp 3335 412
all 3336
all 3337
s 286
* 3339 5
s 3340
= 416 3341
imp 3342 83
all 3343
imp 3344 83
* 1 3341
+ 3346 106
= 17 3347
imp 3348 83
all 3349
imp 3350 83
imp 3351 83
imp 3345 3352
imp 3353 83
imp 3354 83
imp 3338 3355
imp 3356 83
imp 3357 83
imp 386 3358
imp 3359 83
imp 3360 83
all 3361
imp 3362 83
imp 3363 83
all 3364
imp 3365 83
= 5 227
imp 3367 83
imp 2762 3368
imp 3369 83
imp 3370 83
all 3371
imp 3372 83
imp 3366 3373
spec 489 5 1078
spec 3374 1 3375
mp 444 3376 1078
subst 3214 5 480 1078 3216
= 210 222
imp 3379 83
all 3380
imp 3381 83
= 210 283
imp 3383 83
all 3384
imp 3385 83
= 210 291
imp 3387 83
all 3388
imp 3389 83
imp 214 3390
imp 3386 3391
spec 581 162 1078
spec 3392 1 3393
mp 3382 3394 1111
imp 2762 214
spec 3396 1 1078
mp 479 3397 1078
mp 214 3395 3398
subst 214 480 5 3378 3399
intro 3400
mp 481 1078 1078
intro 3402
intro 3403
mp 483 1078 3404
intro 3405
dne 3406
mp 481 3401 3407
intro 3408
mp 479 1078 1078
intro 3410
intro 3411
mp 483 1078 3412
intro 3413
dne 3414
mp 479 3409 3415
intro 3416
mp 484 3417 1078
mp 561 1078 3418
intro 3419
gen 3420
mp 486 3377 3421
intro 3422
dne 3423
intro 3424
gen 3425
intro 3426
gen 3427
mp 3317 3331 3428
mp 618 3313 3429
intro 3430
* 51 51
+ 3432 1
= 3433 69
imp 3434 83
all 3435
imp 3436 83
= 210 3432
imp 3438 83
all 3439
imp 3440 83
= 3433 5
imp 3442 83
all 3443
imp 3444 83
imp 3445 214
imp 3441 3446
spec 1262 3432 1263
spec 3447 59 3448
= 51 3432
= 51 1
imp 3451 214
spec 104 51 1078
spec 3452 3432 3453
= 1 3432
spec 56 51 1078
refl 3432
law 3457
subst 3455 3432 51 3456 3458
mp 3450 3454 3459
mp 3441 3449 3460
= 3433 142
imp 3462 83
all 3463
imp 3464 83
imp 214 3465
imp 702 3466
+ 3265 1
= 3468 2499
imp 3469 83
all 3470
imp 3471 83
imp 102 3472
imp 1248 3473
all 3474
= 3468 142
imp 3476 83
all 3477
imp 3478 83
imp 102 3479
imp 702 3480
all 3481
all 3482
spec 151 51 1078
spec 3483 5 3484
spec 3475 51 3485
spec 3467 1 3486
mp 561 3487 1078
mp 214 3488 1078
mp 3437 3461 3489
intro 3490
intro 3491
gen 3492
gen 3493
mp 582 3431 3494
intro 3495
* 283 17
+ 3497 1
= 3498 142
imp 3499 83
all 3500
imp 3501 83
= 563 3497
imp 3503 83
all 3504
imp 3505 83
* 285 106
s 3507
+ 3508 1
* 286 106
= 3509 3510
imp 3511 83
all 3512
imp 3513 83
+ 3510 1
= 3515 5
imp 3516 83
all 3517
imp 3518 83
= 3509 5
imp 3520 83
all 3521
imp 3522 83
imp 3519 3523
imp 3514 3524
* 387 121
s 3526
+ 3527 1
= 3528 17
imp 3529 83
all 3530
imp 3531 83
= 3528 5
imp 3533 83
all 3534
imp 3535 83
imp 102 3536
imp 3532 3537
all 3538
s 142
spec 119 3540 1078
spec 3539 1122 3541
spec 3525 70 3542
+ 140 51
+ 3544 1
= 3545 3497
imp 3546 83
all 3547
imp 3548 83
= 563 3544
imp 3550 83
all 3551
imp 3552 83
+ 3507 51
= 3509 3554
imp 3555 83
all 3556
imp 3557 83
+ 3554 1
= 3559 5
imp 3560 83
all 3561
imp 3562 83
imp 3563 3523
imp 3558 3564
+ 142 51
spec 3539 3566 3541
spec 3565 1122 3567
= 3540 3566
= 562 1
imp 3570 3523
spec 104 3540 1078
spec 3571 3566 3572
* 5 106
+ 51 3574
= 1 3544
= 3544 1
+ 3574 51
* 17 121
+ 3579 1
+ 1 3579
= 3580 3581
spec 15 3574 1078
spec 3582 51 3583
= 3544 1225
* 121 1
* 1 121
= 3586 3587
spec 66 106 1078
spec 3588 5 3589
refl 3566
law 3591
subst 3585 142 3574 3590 3592
subst 3577 3578 3575 3584 3593
subst 3576 3566 3575 3594 3592
s 3574
+ 3579 51
= 1 3597
= 3597 1
+ 3574 0
s 3600
+ 3579 0
s 3602
= 3603 187
add0 3574
law 3605
refl 3601
law 3607
subst 3604 3600 3574 3606 3608
addS 3574 0
law 3610
subst 3599 3601 3596 3609 3611
refl 3578
law 3613
subst 3598 3578 3596 3612 3614
= 562 187
refl 3540
law 3617
subst 3616 142 3574 3590 3618
subst 3570 3596 3578 3615 3619
subst 3570 3578 3575 3584 3620
subst 3570 3575 3566 3595 3621
mp 3569 3573 3622
mp 3553 3568 3623
+ 140 17
+ 3625 1
= 3626 3497
imp 3627 83
all 3628
imp 3629 83
= 3545 3625
imp 3631 83
all 3632
imp 3633 83
+ 3507 106
= 3559 3635
imp 3636 83
all 3637
imp 3638 83
+ 3635 1
= 3640 5
imp 3641 83
all 3642
imp 3643 83
imp 3644 3563
imp 3639 3645
+ 3526 51
+ 3647 1
= 3648 17
imp 3649 83
all 3650
imp 3651 83
= 3648 5
imp 3653 83
all 3654
imp 3655 83
imp 102 3656
imp 3652 3657
all 3658
+ 142 5
spec 119 3566 1078
spec 3659 3660 3661
spec 3646 1122 3662
= 141 140
imp 3664 83
all 3665
imp 3666 83
+ 3507 1
= 3668 3507
imp 3669 83
all 3670
imp 3671 83
+ 3507 5
= 3559 3673
imp 3674 83
all 3675
imp 3676 83
imp 214 3677
imp 3672 3678
+ 3526 1
= 3680 3526
imp 3681 83
all 3682
imp 3683 83
+ 3526 17
+ 3685 1
+ 3526 5
= 3686 3687
imp 3688 83
all 3689
imp 3690 83
imp 102 3691
imp 3684 3692
all 3693
* 445 285
+ 3695 1
= 3696 106
imp 3697 83
all 3698
imp 3699 83
+ 3695 17
+ 3701 1
= 3702 129
imp 3703 83
all 3704
imp 3705 83
imp 102 3706
imp 3700 3707
all 3708
all 3709
spec 138 142 1078
spec 3710 142 3711
spec 3694 51 3712
spec 3679 5 3713
spec 86 142 1078
mp 3667 3714 3715
mp 561 3716 1078
mp 3634 3663 3717
= 3660 1122
= 3625 1
imp 3720 3644
spec 104 3660 1078
spec 3721 1122 3722
+ 5 3574
= 1 3497
= 3497 1
* 1160 5
+ 51 121
* 3728 17
= 3729 1
+ 372 142
+ 3265 140
= 3732 1
+ 5 142
+ 17 140
= 3735 25
refl 3734
law 3737
subst 3736 142 3574 3590 3738
+ 1 140
= 3732 3740
spec 56 5 1078
refl 3731
law 3743
subst 3741 372 5 3742 3744
subst 3733 3734 3724 3739 3745
* 3728 1
+ 55 3586
= 3747 3748
spec 2579 106 2580
spec 3749 5 3750
subst 3730 3731 3724 3746 3751
= 3497 2561
= 283 1
= 1 837
= 837 1
+ 121 0
s 3757
= 3758 187
add0 106
law 3760
refl 1098
law 3762
subst 3759 1097 106 3761 3763
addS 106 0
law 3765
subst 3756 1098 222 3764 3766
refl 828
law 3768
subst 3755 828 222 3767 3769
subst 3754 828 1160 1209 3770
refl 1122
law 3772
subst 3753 222 1160 3771 3773
subst 3726 3727 3724 3752 3774
subst 3725 1122 3724 3775 3773
+ 3574 5
spec 3582 5 3583
= 3625 42
refl 3660
law 3780
subst 3779 142 3574 3590 3781
subst 3720 3777 3724 3778 3782
subst 3720 3724 1122 3776 3783
mp 3719 3723 3784
mp 3630 3718 3785
mp 3549 3624 3786
mp 3506 3543 3787
= 850 121
imp 3789 83
all 3790
imp 3791 83
= 3515 2499
imp 3793 83
all 3794
imp 3795 83
imp 115 3796
imp 3792 3797
= 1832 285
imp 3799 83
all 3800
imp 3801 83
* 388 17
+ 3803 1
* 285 5
= 3804 3805
imp 3806 83
all 3807
imp 3808 83
imp 102 3809
imp 3802 3810
all 3811
+ 1833 1
= 3813 106
imp 3814 83
all 3815
imp 3816 83
* 1833 17
+ 3818 1
= 3819 142
imp 3820 83
all 3821
imp 3822 83
imp 102 3823
imp 3817 3824
all 3825
all 3826
spec 151 222 1078
spec 3827 17 3828
spec 3812 5 3829
spec 3798 1 3830
mp 557 3831 1078
mp 102 3832 1078
mp 3502 3788 3833
intro 3834
intro 3835
intro 3836
gen 3837
gen 3838
gen 3839
gen 3840
mp 574 3496 3841
intro 3842
= 284 3341
imp 3844 83
all 3845
imp 3846 83
+ 3346 121
= 17 3848
imp 3849 83
all 3850
imp 3851 83
imp 3852 83
imp 3847 3853
imp 3854 83
imp 3855 83
imp 3338 3856
imp 3857 83
imp 3858 83
imp 386 3859
imp 3860 83
imp 3861 83
all 3862
imp 3863 83
imp 3864 83
all 3865
imp 3866 83
imp 3366 98
imp 3867 3868
all 3869
all 3870
imp 552 3871
all 3872
= 284 373
imp 3874 83
all 3875
imp 3876 83
+ 378 121
= 17 3878
imp 3879 83
all 3880
imp 3881 83
imp 3882 83
imp 3877 3883
imp 3884 83
imp 3885 83
imp 497 3886
imp 3887 83
imp 3888 83
imp 386 3889
imp 3890 83
imp 3891 83
all 3892
imp 3893 83
imp 3894 83
all 3895
imp 3896 83
imp 521 98
imp 3897 3898
all 3899
all 3900
ind 552
spec 523 5 1078
mp 3897 3903 1078
subst 2446 51 1 3326 3904
intro 3905
intro 3906
gen 3907
gen 3908
mp 3901 3902 3909
= 17 227
imp 3911 83
imp 2762 3912
imp 3913 83
imp 3914 83
all 3915
= 163 1876
imp 3917 83
all 3918
imp 3919 83
imp 3920 412
all 3921
all 3922
s 388
* 3924 5
s 3925
= 416 3926
imp 3927 83
all 3928
imp 3929 83
* 1 3926
+ 3931 106
= 17 3932
imp 3933 83
all 3934
imp 3935 83
imp 3936 83
imp 3930 3937
imp 3938 83
imp 3939 83
imp 3923 3940
imp 3941 83
imp 3942 83
imp 386 3943
imp 3944 83
imp 3945 83
all 3946
imp 3947 83
imp 3948 83
all 3949
imp 3950 83
= 5 294
imp 3952 83
imp 2812 3953
imp 3954 83
imp 3955 83
all 3956
imp 3957 83
imp 3951 3958
spec 489 17 1078
spec 3959 5 3960
mp 3867 3961 1078
= 17 294
imp 3963 83
imp 2812 3964
imp 3965 83
imp 3966 83
all 3967
= 284 3926
imp 3969 83
all 3970
imp 3971 83
+ 3931 121
= 17 3973
imp 3974 83
all 3975
imp 3976 83
imp 3977 83
imp 3972 3978
imp 3979 83
imp 3980 83
imp 3923 3981
imp 3982 83
imp 3983 83
imp 386 3984
imp 3985 83
imp 3986 83
all 3987
imp 3988 83
imp 3989 83
all 3990
imp 3991 83
s 880
= 163 3993
imp 3994 83
all 3995
imp 3996 83
imp 3997 412
all 3998
all 3999
s 1833
* 4001 5
s 4002
= 416 4003
imp 4004 83
all 4005
imp 4006 83
* 1 4003
+ 4008 106
= 17 4009
imp 4010 83
all 4011
imp 4012 83
imp 4013 83
imp 4007 4014
imp 4015 83
imp 4016 83
imp 4000 4017
imp 4018 83
imp 4019 83
imp 386 4020
imp 4021 83
imp 4022 83
all 4023
imp 4024 83
imp 4025 83
all 4026
imp 4027 83
* 286 1
= 5 4029
imp 4030 83
imp 1903 4031
imp 4032 83
imp 4033 83
all 4034
imp 4035 83
imp 4028 4036
spec 489 106 1078
spec 4037 5 4038
mp 3992 4039 1078
= 106 17
= 121 1
* 286 17
= 4043 1
mp 3963 1078 1078
intro 4045
intro 4046
mp 3965 1078 4047
intro 4048
dne 4049
subst 1702 17 294 4050 1704
= 4043 4029
= 850 1878
imp 4053 83
all 4054
imp 4055 83
+ 1883 285
= 17 4057
imp 4058 83
all 4059
imp 4060 83
imp 4061 83
imp 4056 4062
imp 4063 83
imp 4064 83
imp 1875 4065
imp 4066 83
imp 4067 83
imp 386 4068
imp 4069 83
imp 4070 83
all 4071
imp 4072 83
imp 4073 83
all 4074
imp 4075 83
imp 1903 2446
imp 4076 4077
= 163 1026
imp 4079 83
all 4080
imp 4081 83
imp 4082 412
all 4083
all 4084
* 3993 5
s 4086
= 284 4087
imp 4088 83
all 4089
imp 4090 83
* 1 4087
+ 4092 121
= 17 4093
imp 4094 83
all 4095
imp 4096 83
imp 4097 83
imp 4091 4098
imp 4099 83
imp 4100 83
imp 4085 4101
imp 4102 83
imp 4103 83
imp 386 4104
imp 4105 83
imp 4106 83
all 4107
imp 4108 83
imp 4109 83
all 4110
imp 4111 83
= 416 4087
imp 4113 83
all 4114
imp 4115 83
+ 4092 106
= 17 4117
imp 4118 83
all 4119
imp 4120 83
imp 4121 83
imp 4116 4122
imp 4123 83
imp 4124 83
imp 4085 4125
imp 4126 83
imp 4127 83
imp 386 4128
imp 4129 83
imp 4130 83
all 4131
imp 4132 83
imp 4133 83
all 4134
imp 4135 83
imp 4136 98
imp 4112 4137
all 4138
spec 4139 5 1078
spec 4078 1 4140
= 106 291
imp 4142 83
imp 2788 4143
mp 2788 1078 1078
intro 4145
intro 4146
mp 4144 1078 4147
intro 4148
dne 4149
mp 2788 4141 4150
mp 2812 1078 1078
intro 4152
intro 4153
mp 3965 1078 4154
intro 4155
dne 4156
mp 2812 4151 4157
refl 291
law 4159
subst 4052 5 1 4158 4160
subst 4044 294 17 4051 4161
mp 4142 1078 1078
intro 4163
intro 4164
mp 4144 1078 4165
intro 4166
dne 4167
subst 4042 291 17 4162 4168
mp 4041 1078 4169
intro 4170
gen 4171
mp 3968 4040 4172
intro 4173
dne 4174
mp 37 1078 4175
intro 4176
gen 4177
mp 3916 3962 4178
intro 4179
dne 4180
intro 4181
intro 4182
gen 4183
gen 4184
intro 4185
gen 4186
mp 3873 3910 4187
mp 553 3843 4188
intro 4189
= 5 51
= 17 51
= 284 3266
imp 4193 83
all 4194
imp 4195 83
* 1 3266
+ 4197 121
= 106 4198
imp 4199 83
all 4200
imp 4201 83
imp 4202 83
imp 4196 4203
imp 4204 83
= 7 3266
imp 4206 83
all 4207
imp 4208 83
+ 4197 5
= 106 4210
imp 4211 83
all 4212
imp 4213 83
imp 4214 83
imp 4209 4215
imp 4216 83
= 106 1
imp 4217 4218
imp 4205 4219
* 51 106
s 4221
= 163 4222
imp 4223 83
all 4224
imp 4225 83
* 1 4222
+ 4227 17
= 121 4228
imp 4229 83
all 4230
imp 4231 83
imp 4232 83
imp 4226 4233
imp 4234 83
= 7 4222
imp 4236 83
all 4237
imp 4238 83
+ 4227 5
= 121 4240
imp 4241 83
all 4242
imp 4243 83
imp 4244 83
imp 4239 4245
imp 4246 83
imp 4247 98
imp 4235 4248
all 4249
= 387 343
imp 4251 83
all 4252
imp 4253 83
imp 4254 83
imp 341 4255
imp 4256 83
= 387 355
imp 4258 83
all 4259
imp 4260 83
imp 4261 83
imp 354 4262
imp 4263 83
imp 4264 98
imp 4257 4265
all 4266
all 4267
all 4268
spec 368 5 1078
spec 4269 1 4270
spec 366 0 4271
spec 4250 17 4272
spec 4220 51 4273
mp 509 4274 1078
mp 386 4275 1078
intro 4276
mp 509 1078 1078
intro 4278
intro 4279
mp 511 1078 4280
intro 4281
dne 4282
mp 509 4277 4283
intro 4284
mp 497 1078 1078
intro 4286
intro 4287
mp 511 1078 4288
intro 4289
dne 4290
mp 497 4285 4291
intro 4292
mp 512 1078 1078
intro 4294
intro 4295
mp 514 1078 4296
intro 4297
dne 4298
mp 512 4293 4299
intro 4300
mp 386 1078 1078
intro 4302
intro 4303
mp 514 1078 4304
intro 4305
dne 4306
mp 386 4301 4307
intro 4308
mp 515 4309 1078
mp 4192 1078 4310
intro 4311
gen 4312
mp 517 1078 4313
intro 4314
dne 4315
mp 4191 1078 4316
intro 4317
gen 4318
mp 520 1078 4319
intro 4320
dne 4321
intro 4322
gen 4323
mp 524 4190 4324
intro 4325
imp 3916 83
= 106 294
imp 4328 83
imp 2812 4329
imp 4330 83
imp 4331 83
all 4332
imp 4333 83
s 4043
= 7 4335
imp 4336 83
all 4337
imp 4338 83
* 1 4335
+ 4340 5
= 106 4341
imp 4342 83
all 4343
imp 4344 83
imp 4345 83
imp 4339 4346
imp 4347 83
imp 4348 83
all 4349
= 285 257
imp 4351 83
all 4352
imp 4353 83
imp 4354 83
imp 246 4355
imp 4356 83
imp 4357 83
all 4358
imp 4359 83
all 4360
spec 274 5 1078
spec 4361 1 4362
spec 272 106 4363
= 121 4029
imp 4365 83
imp 1903 4366
imp 4367 83
imp 4368 83
all 4369
imp 4370 83
spec 4369 1 1078
= 121 379
imp 4373 83
all 4374
imp 4375 83
imp 4376 83
imp 377 4377
imp 4378 83
= 387 257
imp 4380 83
all 4381
imp 4382 83
imp 4383 83
imp 246 4384
imp 4385 83
= 387 404
imp 4387 83
all 4388
imp 4389 83
imp 4390 83
imp 402 4391
imp 4392 83
imp 4386 4393
imp 2708 4394
all 4395
all 4396
= 163 2713
imp 4398 83
all 4399
imp 4400 83
+ 2718 17
= 121 4402
imp 4403 83
all 4404
imp 4405 83
imp 4406 83
imp 4401 4407
imp 4408 83
imp 4409 83
imp 4397 4410
imp 4411 83
imp 4412 83
imp 4379 4413
imp 4414 83
imp 4415 83
all 4416
imp 4417 83
spec 2810 17 1078
= 371 3266
imp 4420 83
all 4421
imp 4422 83
+ 4197 51
= 106 4424
imp 4425 83
all 4426
imp 4427 83
imp 4428 83
imp 4423 4429
imp 4430 83
* 162 121
s 4432
= 7 4433
imp 4434 83
all 4435
imp 4436 83
* 1 4433
+ 4438 5
= 285 4439
imp 4440 83
all 4441
imp 4442 83
imp 4443 83
imp 4437 4444
imp 4445 83
* 396 121
s 4447
= 395 4448
imp 4449 83
all 4450
imp 4451 83
* 1 4448
+ 4453 393
= 285 4454
imp 4455 83
all 4456
imp 4457 83
imp 4458 83
imp 4452 4459
imp 4460 83
imp 4446 4461
imp 449 4462
all 4463
all 4464
imp 4465 4349
imp 4466 83
imp 4467 83
imp 4431 4468
imp 4469 83
spec 4416 5 1078
mp 4431 1078 1078
= 416 1876
imp 4473 83
all 4474
imp 4475 83
* 222 285
s 4477
= 7 4478
imp 4479 83
all 4480
imp 4481 83
* 1 4478
+ 4483 5
= 387 4484
imp 4485 83
all 4486
imp 4487 83
imp 4488 83
imp 4482 4489
imp 4490 83
+ 1123 1
* 2253 285
s 4493
= 4492 4494
imp 4495 83
all 4496
imp 4497 83
* 1 4494
+ 4499 1122
= 387 4500
imp 4501 83
all 4502
imp 4503 83
imp 4504 83
imp 4498 4505
imp 4506 83
imp 4491 4507
imp 4476 4508
* 162 387
s 4510
= 7 4511
imp 4512 83
all 4513
imp 4514 83
* 1 4511
+ 4516 5
= 445 4517
imp 4518 83
all 4519
imp 4520 83
imp 4521 83
imp 4515 4522
imp 4523 83
* 396 387
s 4525
= 395 4526
imp 4527 83
all 4528
imp 4529 83
* 1 4526
+ 4531 393
= 445 4532
imp 4533 83
all 4534
imp 4535 83
imp 4536 83
imp 4530 4537
imp 4538 83
imp 4524 4539
imp 3997 4540
all 4541
spec 4542 5 1078
spec 4509 1 4543
+ 445 1
= 4545 1833
imp 4546 83
all 4547
imp 4548 83
= 416 627
imp 4550 83
all 4551
imp 4552 83
+ 627 1
= 4554 5
imp 4555 83
all 4556
imp 4557 83
imp 4558 2158
imp 4553 4559
spec 2211 387 2212
spec 4560 388 4561
mp 449 4562 1078
spec 96 387 1078
mp 4549 4563 4564
mp 3335 4544 4565
mp 4446 4566 1078
intro 4567
intro 4568
gen 4569
gen 4570
mp 4465 1078 4571
mp 4348 4572 1078
intro 4573
mp 4467 4472 4574
intro 4575
mp 4470 4471 4576
intro 4577
mp 4418 4419 4578
intro 4579
mp 2812 1078 4580
+ 454 1
* 3339 17
s 4583
= 4582 4584
imp 4585 83
all 4586
imp 4587 83
* 1 4584
+ 4589 453
= 106 4590
imp 4591 83
all 4592
imp 4593 83
imp 4594 83
imp 4588 4595
imp 4596 83
= 284 4584
imp 4598 83
all 4599
imp 4600 83
+ 4589 121
= 106 4602
imp 4603 83
all 4604
imp 4605 83
imp 4606 83
imp 4601 4607
imp 4608 83
* 3924 106
s 4610
= 850 4611
imp 4612 83
all 4613
imp 4614 83
* 1 4611
+ 4616 285
= 121 4617
imp 4618 83
all 4619
imp 4620 83
imp 4621 83
imp 4615 4622
imp 4623 83
= 7 4611
imp 4625 83
all 4626
imp 4627 83
+ 4616 5
= 121 4629
imp 4630 83
all 4631
imp 4632 83
imp 4633 83
imp 4628 4634
imp 4635 83
imp 4636 4042
imp 4624 4637
* 4001 121
s 4639
= 163 4640
imp 4641 83
all 4642
imp 4643 83
* 1 4640
+ 4645 17
= 285 4646
imp 4647 83
all 4648
imp 4649 83
imp 4650 83
imp 4644 4651
imp 4652 83
= 7 4640
imp 4654 83
all 4655
imp 4656 83
+ 4645 5
= 285 4658
imp 4659 83
all 4660
imp 4661 83
imp 4662 83
imp 4657 4663
imp 4664 83
imp 4665 98
imp 4653 4666
all 4667
= 163 4478
imp 4669 83
all 4670
imp 4671 83
+ 4483 17
= 387 4673
imp 4674 83
all 4675
imp 4676 83
imp 4677 83
imp 4672 4678
imp 4679 83
imp 4491 98
imp 4680 4681
all 4682
all 4683
= 445 343
imp 4685 83
all 4686
imp 4687 83
imp 4688 83
imp 341 4689
imp 4690 83
= 445 355
imp 4692 83
all 4693
imp 4694 83
imp 4695 83
imp 354 4696
imp 4697 83
imp 4698 98
imp 4691 4699
all 4700
all 4701
all 4702
spec 368 17 1078
spec 4703 5 4704
spec 4684 283 4705
spec 4668 106 4706
spec 4638 294 4707
mp 4609 4708 1078
= 850 286
imp 4710 83
all 4711
imp 4712 83
= 1832 388
imp 4714 83
all 4715
imp 4716 83
* 388 106
s 4718
= 7 4719
imp 4720 83
all 4721
imp 4722 83
* 1 4719
+ 4724 5
= 121 4725
imp 4726 83
all 4727
imp 4728 83
imp 4729 83
imp 4723 4730
imp 4731 83
+ 2713 1
= 4733 4611
imp 4734 83
all 4735
imp 4736 83
+ 4616 2712
= 121 4738
imp 4739 83
all 4740
imp 4741 83
imp 4742 83
imp 4737 4743
imp 4744 83
imp 4732 4745
imp 4717 4746
imp 3335 4462
all 4748
spec 4749 121 1078
spec 4747 1 4750
spec 86 283 1078
mp 4713 4751 4752
mp 4348 4753 1078
mp 4597 4709 4754
mp 4328 4581 4755
intro 4756
mp 4331 4372 4757
intro 4758
mp 4371 1078 4759
intro 4760
gen 4761
mp 4350 4364 4762
intro 4763
dne 4764
intro 4765
mp 432 1078 1078
intro 4767
intro 4768
mp 434 1078 4769
intro 4770
dne 4771
mp 432 4766 4772
intro 4773
mp 415 1078 1078
intro 4775
intro 4776
mp 434 1078 4777
intro 4778
dne 4779
mp 415 4774 4780
intro 4781
mp 435 1078 1078
intro 4783
intro 4784
mp 437 1078 4785
intro 4786
dne 4787
mp 435 4782 4788
intro 4789
mp 437 1078 4304
intro 4791
dne 4792
mp 386 4790 4793
intro 4794
mp 438 4795 1078
mp 4334 1078 4796
intro 4797
gen 4798
mp 440 1078 4799
intro 4800
dne 4801
mp 4327 1078 4802
intro 4803
gen 4804
mp 443 1078 4805
intro 4806
dne 4807
intro 4808
gen 4809
gen 4810
mp 490 4326 4811
intro 4812
* 337 1
+ 4814 5
= 4815 285
imp 4816 83
all 4817
imp 4818 83
imp 4819 83
imp 354 4820
imp 4821 83
+ 4814 17
= 4823 285
imp 4824 83
all 4825
imp 4826 83
imp 4827 83
imp 341 4828
imp 4829 83
* 283 285
s 4831
= 416 4832
imp 4833 83
all 4834
imp 4835 83
* 4832 1
+ 4837 106
= 4838 387
imp 4839 83
all 4840
imp 4841 83
imp 4842 83
imp 4836 4843
imp 4844 83
= 7 4832
imp 4846 83
all 4847
imp 4848 83
+ 4837 5
= 4850 387
imp 4851 83
all 4852
imp 4853 83
imp 4854 83
imp 4849 4855
imp 4856 83
imp 4857 2446
imp 4845 4858
* 286 387
s 4860
= 163 4861
imp 4862 83
all 4863
imp 4864 83
* 4861 1
+ 4866 17
= 4867 445
imp 4868 83
all 4869
imp 4870 83
imp 4871 83
imp 4865 4872
imp 4873 83
= 7 4861
imp 4875 83
all 4876
imp 4877 83
+ 4866 5
= 4879 445
imp 4880 83
all 4881
imp 4882 83
imp 4883 83
imp 4878 4884
imp 4885 83
imp 4886 98
imp 4874 4887
all 4888
= 310 627
imp 4890 83
all 4891
imp 4892 83
imp 4893 83
imp 309 4894
imp 4895 83
= 228 627
imp 4897 83
all 4898
imp 4899 83
imp 4900 83
imp 226 4901
imp 4902 83
imp 4903 98
imp 4896 4904
all 4905
all 4906
spec 329 121 1078
spec 4907 241 4908
spec 4889 5 4909
spec 4859 1 4910
* 1 4832
+ 4912 5
= 387 4913
imp 4914 83
all 4915
imp 4916 83
imp 4917 83
imp 4849 4918
imp 4919 83
imp 4920 4857
* 4511 1
+ 4922 5
= 4923 445
imp 4924 83
all 4925
imp 4926 83
imp 4927 83
imp 4515 4928
imp 4929 83
imp 4524 4930
all 4931
= 627 257
imp 4933 83
all 4934
imp 4935 83
imp 4936 83
imp 246 4937
imp 4938 83
= 248 627
imp 4940 83
all 4941
imp 4942 83
imp 4943 83
imp 246 4944
imp 4945 83
imp 4939 4946
all 4947
all 4948
spec 334 121 1078
spec 4949 106 4950
spec 4932 17 4951
spec 4921 5 4952
mp 350 4953 1078
mp 4830 4911 4954
spec 4921 1 4952
mp 362 4956 1078
mp 4822 4955 4957
intro 4958
intro 4959
gen 4960
gen 4961
gen 4962
gen 4963
gen 4964
mp 369 4813 4965
intro 4966
mp 246 1078 1078
intro 4968
intro 4969
mp 263 1078 4970
intro 4971
dne 4972
mp 246 1078 4973
mp 261 1078 1078
intro 4975
intro 4976
mp 263 1078 4977
intro 4978
dne 4979
spec 4825 1 1078
* 337 5
+ 4982 17
= 4983 1
= 1 285
refl 121
law 4986
subst 4985 121 257 1078 4987
= 4983 42
= 4814 342
spec 66 242 1078
spec 4990 1 4991
refl 248
law 4993
subst 4989 247 256 4992 4994
subst 4984 257 121 4988 4995
mp 249 4981 4996
intro 4997
mp 4827 1078 4998
intro 4999
gen 5000
mp 260 4980 5001
intro 5002
dne 5003
mp 252 4974 5004
intro 5005
intro 5006
gen 5007
gen 5008
gen 5009
gen 5010
mp 335 4967 5011
intro 5012
imp 296 83
all 5014
+ 291 17
= 292 5016
= 1166 1087
= 121 106
imp 5018 5019
= 3198 13
= 285 5
imp 5021 5022
all 5023
spec 46 106 1078
spec 5024 17 5025
spec 5020 291 5026
+ 4043 121
= 5028 1
= 387 1
+ 4029 106
+ 4043 106
= 5031 5032
= 8 106
imp 5034 83
all 5035
imp 5036 83
imp 5037 2446
imp 115 5038
spec 208 5 1078
spec 5039 1 5040
= 416 286
imp 5042 83
all 5043
imp 5044 83
= 284 388
imp 5046 83
all 5047
imp 5048 83
+ 453 106
= 5050 387
+ 4029 121
= 5052 387
imp 5053 198
imp 5051 5054
imp 5049 5055
= 850 1833
imp 5057 83
all 5058
imp 5059 83
+ 2712 121
= 5061 445
* 388 1
+ 5063 285
= 5064 445
imp 5065 198
imp 5062 5066
imp 5060 5067
all 5068
= 1832 1876
imp 5070 83
all 5071
imp 5072 83
+ 1834 285
= 5074 627
* 1833 1
+ 5076 17
= 5077 627
imp 5078 198
imp 5075 5079
imp 5073 5080
all 5081
all 5082
= 284 3993
imp 5084 83
all 5085
imp 5086 83
+ 1877 106
= 5088 880
* 1876 1
+ 5090 17
= 5091 880
imp 5092 198
imp 5089 5093
imp 5087 5094
all 5095
all 5096
all 5097
= 292 973
= 295 973
imp 5100 198
imp 5099 5101
imp 290 5102
all 5103
all 5104
all 5105
all 5106
spec 304 285 1078
spec 5107 121 5108
spec 5098 17 5109
spec 5083 106 5110
spec 5069 1 5111
spec 5056 5 5112
mp 5045 5113 1078
mp 296 5114 1078
mp 293 5115 1078
mp 102 5041 5116
= 850 388
imp 5118 83
all 5119
imp 5120 83
= 5028 387
= 5031 387
imp 5123 5037
imp 5122 5124
imp 5121 5125
= 1832 1833
imp 5127 83
all 5128
imp 5129 83
+ 2712 285
= 5131 445
+ 5063 121
= 5133 445
imp 5134 198
imp 5132 5135
imp 5130 5136
all 5137
= 3813 1876
imp 5139 83
all 5140
imp 5141 83
+ 1834 387
= 5143 627
imp 5144 5079
imp 5142 5145
all 5146
all 5147
spec 5098 106 5109
spec 5148 17 5149
spec 5138 5 5150
spec 5126 1 5151
mp 290 5152 1078
mp 293 5153 1078
mp 296 5154 1078
mp 198 5117 5155
subst 3214 5 1 5156 3216
subst 3321 1 5 5157 3325
refl 5016
law 5159
subst 5033 5 1 5158 5160
= 1 5050
refl 295
law 5163
subst 5162 295 285 1078 5164
subst 5030 295 5016 5161 5165
subst 5029 285 5016 5166 1078
mp 5017 5027 5167
mp 4041 1078 5168
intro 5169
gen 5170
mp 5015 1078 5171
intro 5172
dne 5173
mp 37 1078 5174
intro 5175
gen 5176
mp 313 1078 5177
intro 5178
dne 5179
intro 5180
mp 321 1078 1078
intro 5182
intro 5183
mp 323 1078 5184
intro 5185
dne 5186
mp 321 5181 5187
intro 5188
mp 226 1078 1078
intro 5190
intro 5191
mp 323 1078 5192
intro 5193
dne 5194
mp 226 5189 5195
intro 5196
mp 324 5197 1078
intro 5198
mp 314 1078 1078
intro 5200
intro 5201
mp 316 1078 5202
intro 5203
dne 5204
mp 314 5199 5205
intro 5206
mp 309 1078 1078
intro 5208
intro 5209
mp 316 1078 5210
intro 5211
dne 5212
mp 309 5207 5213
intro 5214
mp 317 5215 1078
intro 5216
intro 5217
gen 5218
gen 5219
gen 5220
gen 5221
mp 330 5013 5222
intro 5223
s 5028
+ 5225 1
= 5226 5028
imp 5227 83
all 5228
imp 5229 83
spec 175 292 1078
+ 5050 1
= 5232 5028
imp 5233 83
all 5234
imp 5235 83
= 5226 5050
imp 5237 83
all 5238
imp 5239 83
+ 4718 285
s 5241
+ 5242 1
+ 3803 121
= 5243 5244
imp 5245 83
all 5246
imp 5247 83
+ 5244 1
= 5249 5
imp 5250 83
all 5251
imp 5252 83
= 5243 5
imp 5254 83
all 5255
imp 5256 83
imp 5253 5257
imp 5248 5258
* 1833 121
+ 5260 387
s 5261
+ 5262 1
= 5263 17
imp 5264 83
all 5265
imp 5266 83
= 5263 5
imp 5268 83
all 5269
imp 5270 83
imp 102 5271
imp 5267 5272
all 5273
s 292
spec 119 5275 1078
spec 5274 295 5276
spec 5259 292 5277
+ 4043 286
+ 5279 1
= 5280 5050
imp 5281 83
all 5282
imp 5283 83
= 5226 5279
imp 5285 83
all 5286
imp 5287 83
+ 4718 388
= 5243 5289
imp 5290 83
all 5291
imp 5292 83
+ 5289 1
= 5294 5
imp 5295 83
all 5296
imp 5297 83
imp 5298 5257
imp 5293 5299
+ 291 283
spec 5274 5301 5276
spec 5300 295 5302
+ 4043 283
+ 5304 1
= 5305 5279
imp 5306 83
all 5307
imp 5308 83
= 5226 5304
imp 5310 83
all 5311
imp 5312 83
+ 4718 286
= 5243 5314
imp 5315 83
all 5316
imp 5317 83
+ 5314 1
= 5319 5
imp 5320 83
all 5321
imp 5322 83
imp 5323 5257
imp 5318 5324
+ 291 222
spec 5274 5326 5276
spec 5325 5301 5327
= 5275 5326
= 5225 1
imp 5330 5257
spec 104 5275 1078
spec 5331 5326 5332
= 1 5304
addS 291 106
law 5335
refl 5326
law 5337
subst 5334 5326 5275 5336 5338
mp 5329 5333 5339
mp 5313 5328 5340
+ 4043 1
= 5342 4043
imp 5343 83
all 5344
imp 5345 83
+ 4718 1
= 5347 4718
imp 5348 83
all 5349
imp 5350 83
= 850 5
imp 5352 83
all 5353
imp 5354 83
+ 4718 5
= 5319 5356
imp 5357 83
all 5358
imp 5359 83
imp 5355 5360
imp 5351 5361
+ 5260 1
= 5363 5260
imp 5364 83
all 5365
imp 5366 83
+ 5260 17
+ 5368 1
+ 5260 5
= 5369 5370
imp 5371 83
all 5372
imp 5373 83
imp 102 5374
imp 5367 5375
all 5376
* 1876 285
+ 5378 1
= 5379 106
imp 5380 83
all 5381
imp 5382 83
+ 5378 17
+ 5384 1
= 5385 129
imp 5386 83
all 5387
imp 5388 83
imp 102 5389
imp 5383 5390
all 5391
all 5392
spec 138 291 1078
spec 5393 291 5394
spec 5377 222 5395
spec 5362 283 5396
spec 86 291 1078
mp 5346 5397 5398
mp 290 5399 1078
mp 5309 5341 5400
mp 5288 5303 5401
+ 453 1
= 5403 5050
imp 5404 83
all 5405
imp 5406 83
= 5280 453
imp 5408 83
all 5409
imp 5410 83
= 5294 3803
imp 5412 83
all 5413
imp 5414 83
= 3804 5
imp 5416 83
all 5417
imp 5418 83
imp 5419 5298
imp 5415 5420
+ 5260 1833
+ 5422 1
= 5423 17
imp 5424 83
all 5425
imp 5426 83
= 5423 5
imp 5428 83
all 5429
imp 5430 83
imp 102 5431
imp 5427 5432
all 5433
spec 119 5301 1078
spec 5434 294 5435
spec 5421 295 5436
* 286 162
+ 5438 1
= 5439 453
imp 5440 83
all 5441
imp 5442 83
= 5280 5438
imp 5444 83
all 5445
imp 5446 83
* 388 222
= 5294 5448
imp 5449 83
all 5450
imp 5451 83
+ 5448 1
= 5453 5
imp 5454 83
all 5455
imp 5456 83
imp 5457 5298
imp 5452 5458
* 283 6
spec 5434 5460 5435
spec 5459 294 5461
= 5301 5460
= 5279 1
imp 5464 5298
spec 104 5301 1078
spec 5465 5460 5466
= 1 5438
mulS 283 5
law 5469
refl 5460
law 5471
subst 5468 5460 5301 5470 5472
mp 5463 5467 5473
mp 5447 5462 5474
= 5453 2712
imp 5476 83
all 5477
imp 5478 83
imp 2158 5479
imp 4717 5480
= 3813 1833
imp 5482 83
all 5483
imp 5484 83
= 3819 1834
imp 5486 83
all 5487
imp 5488 83
imp 102 5489
imp 5485 5490
all 5491
+ 1876 1
= 5493 106
imp 5494 83
all 5495
imp 5496 83
* 1876 17
+ 5498 1
= 5499 142
imp 5500 83
all 5501
imp 5502 83
imp 102 5503
imp 5497 5504
all 5505
all 5506
spec 151 283 1078
spec 5507 283 5508
spec 5492 6 5509
spec 5481 1 5510
mp 4713 5511 4752
mp 180 5512 1078
mp 5443 5475 5513
mp 5411 5437 5514
= 295 295
spec 5405 17 1078
mp 5516 5517 5164
intro 5518
mp 5407 5515 5519
mp 5284 5402 5520
mp 5240 5278 5521
= 295 292
= 5050 1
imp 5524 5253
spec 104 295 1078
spec 5525 292 5526
= 1 5028
refl 292
law 5529
subst 5528 292 285 1078 5530
subst 5524 285 292 5531 1078
mp 5523 5527 5532
mp 5236 5522 5533
mp 5230 5231 5534
intro 5535
imp 198 83
spec 281 1 1078
spec 280 5 5538
mp 5537 5539 1078
mp 180 5536 5540
intro 5541
dne 5542
intro 5543
intro 5544
intro 5545
gen 5546
gen 5547
gen 5548
gen 5549
gen 5550
gen 5551
mp 305 5224 5552
intro 5553
imp 3321 83
spec 204 1 1078
spec 203 5 5556
imp 115 83
imp 5558 5037
spec 200 5 1078
spec 5559 1 5560
mp 194 5561 1078
mp 198 5557 5562
spec 2447 1 2448
subst 3321 1 5 1078 3325
mp 98 5564 5565
mp 102 1078 5566
intro 5567
mp 5555 5563 5568
intro 5569
gen 5570
gen 5571
mp 282 5554 5572
intro 5573
imp 255 83
all 5575
= 4815 17
imp 5577 83
all 5578
imp 5579 83
imp 5580 83
imp 354 5581
imp 5582 83
imp 5583 83
all 5584
imp 5585 83
* 187 5
spec 239 5587 1078
spec 5586 17 5588
imp 362 83
all 5590
imp 5591 83
spec 5590 1 1078
imp 4822 362
* 162 285
s 5595
= 7 5596
imp 5597 83
all 5598
imp 5599 83
* 5596 1
+ 5601 5
= 5602 387
imp 5603 83
all 5604
imp 5605 83
imp 5606 83
imp 5600 5607
imp 5608 83
* 1 5596
+ 5610 5
= 387 5611
imp 5612 83
all 5613
imp 5614 83
imp 5615 83
imp 5600 5616
imp 5617 83
imp 5609 5618
all 5619
= 248 445
imp 5621 83
all 5622
imp 5623 83
imp 5624 83
imp 246 5625
imp 5626 83
= 445 257
imp 5628 83
all 5629
imp 5630 83
imp 5631 83
imp 246 5632
imp 5633 83
imp 5627 5634
all 5635
all 5636
spec 268 106 1078
spec 5637 17 5638
spec 5620 5 5639
spec 5594 1 5640
mp 255 5641 1078
mp 264 5593 5642
intro 5643
mp 5592 1078 5644
intro 5645
gen 5646
mp 5576 5589 5647
intro 5648
dne 5649
gen 5650
gen 5651
gen 5652
mp 275 5574 5653
intro 5654
mp 254 1078 4970
intro 5656
dne 5657
mp 246 1078 5658
mp 252 1078 1078
intro 5660
intro 5661
mp 254 1078 5662
intro 5663
dne 5664
spec 345 1 1078
= 285 1
= 1 4983
subst 5668 248 121 1078 4994
subst 5667 248 257 4995 5669
mp 258 5666 5670
intro 5671
mp 347 1078 5672
intro 5673
gen 5674
mp 251 5665 5675
intro 5676
dne 5677
mp 261 5659 5678
intro 5679
intro 5680
gen 5681
gen 5682
gen 5683
gen 5684
mp 269 5655 5685
intro 5686
= 228 162
imp 5688 83
all 5689
imp 5690 83
imp 5691 83
imp 226 5692
imp 5693 83
imp 5694 83
all 5695
imp 5696 83
imp 238 5697
all 5698
= 7 162
imp 5700 83
all 5701
imp 5702 83
+ 480 5
= 5704 0
imp 5705 83
all 5706
imp 5707 83
imp 5708 83
imp 5703 5709
imp 5710 83
imp 5711 83
all 5712
imp 5713 83
ind 238
+ 58 0
= 5716 0
imp 5717 83
all 5718
imp 5719 83
imp 5720 83
imp 220 5721
imp 5722 83
spec 5712 0 1078
spec 220 1 1078
mp 220 1078 5725
* 187 0
+ 5727 0
= 5728 0
spec 5718 0 1078
* 6 0
+ 5731 0
= 5732 1
mul0 187
law 5734
add0 5727
law 5736
subst 5733 5727 0 5735 5737
mp 5729 5730 5738
intro 5739
mp 5720 5726 5740
intro 5741
mp 5723 5724 5742
intro 5743
mp 5714 5715 5744
= 7 283
imp 5746 83
all 5747
imp 5748 83
+ 294 5
= 5750 222
imp 5751 83
all 5752
imp 5753 83
imp 5754 83
imp 5749 5755
imp 5756 83
imp 5757 83
all 5758
imp 5759 83
mp 232 1078 1078
intro 5761
intro 5762
mp 234 1078 5763
intro 5764
dne 5765
= 7 286
imp 5767 83
all 5768
imp 5769 83
+ 4029 5
= 5771 283
imp 5772 83
all 5773
imp 5774 83
imp 5775 83
imp 5770 5776
imp 5777 83
imp 5778 83
all 5779
imp 5780 83
= 6 222
imp 5782 83
= 1721 283
imp 5784 83
all 5785
imp 5786 83
+ 294 162
= 5788 222
imp 5789 83
all 5790
imp 5791 83
imp 5792 83
imp 5787 5793
imp 5794 83
spec 5779 6 1078
= 163 283
imp 5797 83
all 5798
imp 5799 83
imp 1623 83
imp 5801 2262
imp 2158 5802
spec 204 6 1078
spec 5803 222 5804
mp 5800 5805 1078
mp 5783 5806 1078
mp 5787 1078 5807
+ 227 6
= 5809 162
spec 5790 1 1078
+ 291 162
= 5812 1
s 228
s 5016
= 5815 187
refl 5814
law 5817
subst 5816 228 17 1078 5818
addS 227 5
law 5820
subst 5813 5814 162 5819 5821
mp 5810 5811 5822
intro 5823
mp 5792 5808 5824
intro 5825
mp 5795 5796 5826
intro 5827
mp 5781 1078 5828
intro 5829
+ 294 0
= 5831 222
imp 5832 83
all 5833
imp 5834 83
imp 5835 83
imp 3386 5836
imp 5837 83
spec 5779 0 1078
spec 220 106 1078
mp 3386 1078 5840
* 222 187
+ 5842 0
= 5843 162
spec 5833 187 1078
+ 5460 0
= 5846 1
+ 227 222
= 5301 1
+ 64 1
+ 64 162
= 5850 5851
= 1 283
subst 2184 6 222 1078 2186
refl 222
law 5855
subst 5853 222 6 5854 5856
+ 58 6
refl 5858
law 5859
subst 5852 6 222 5857 5860
subst 5849 5809 162 5822 5861
mulS 222 1
law 5863
add0 5842
law 5865
subst 5847 5842 5848 5864 5866
subst 5847 5848 162 5862 5867
mp 5844 5845 5868
intro 5869
mp 5835 5841 5870
intro 5871
mp 5838 5839 5872
intro 5873
mp 5781 1078 5874
intro 5875
mp 5783 5830 5876
intro 5877
dne 5878
mp 5781 1078 5879
intro 5880
gen 5881
mp 231 5766 5882
intro 5883
dne 5884
intro 5885
mp 234 1078 5192
intro 5887
dne 5888
mp 226 5886 5889
mp 5760 1078 5890
intro 5891
gen 5892
mp 237 1078 5893
intro 5894
dne 5895
intro 5896
gen 5897
mp 5699 5745 5898
gen 5899
mp 240 5687 5900
intro 5901
imp 91 220
spec 169 0 1078
spec 5903 1 5904
spec 91 1 1078
mp 91 5905 5906
gen 5907
mp 221 5902 5908
intro 5909
spec 192 1 1078
= 0 1
imp 5912 83
imp 214 5913
spec 183 0 1078
spec 5914 1 5915
mp 214 5916 1078
subst 3321 1 0 1078 3325
mp 5912 5917 5918
intro 5919
mp 186 5911 5920
intro 5921
gen 5922
mp 216 5910 5923
intro 5924
= 163 17
imp 5926 83
all 5927
imp 5928 83
spec 175 5 1078
= 416 17
imp 5931 83
all 5932
imp 5933 83
imp 102 2158
imp 5934 5935
spec 2211 1 2212
spec 5936 5 5937
imp 2446 83
imp 5939 2158
imp 115 5940
spec 204 5 1078
spec 5941 1 5942
mp 102 5943 1078
mp 181 5944 1078
mp 180 5938 5945
mp 198 5946 1078
mp 5929 5930 5947
intro 5948
dne 5949
intro 5950
intro 5951
gen 5952
gen 5953
mp 209 5925 5954
intro 5955
mp 186 5911 1078
spec 555 1 1078
+ 283 5
= 5959 1
= 1 127
refl 129
law 5962
subst 5961 129 17 1078 5963
subst 1702 17 129 5964 1704
= 5959 122
subst 3214 5 187 1078 3216
+ 106 187
+ 121 6
= 1 5969
= 5969 1
+ 121 1545
= 5972 1
+ 51 1216
= 5974 210
spec 1167 1 1168
refl 1197
law 5977
subst 5975 107 1087 5976 5978
spec 1175 1 1182
subst 5973 1197 1497 5979 5980
= 5969 122
refl 5968
law 5983
subst 5982 187 210 1575 5984
subst 5971 1196 1497 5981 5985
subst 5970 5968 1497 5986 5984
+ 3728 5
= 5988 1
+ 3728 1
= 5990 1174
spec 1548 106 1549
spec 5991 1 5992
subst 5989 1197 1497 5979 5993
= 5959 13
refl 416
law 5996
subst 5995 222 1160 3771 5997
subst 5960 3078 1497 5994 5998
subst 5960 1497 5968 5987 5999
subst 5966 187 5 5967 6000
subst 5960 129 17 5965 6001
mp 5931 5958 6002
intro 6003
mp 557 1078 6004
intro 6005
gen 6006
mp 190 5957 6007
intro 6008
dne 6009
mp 5934 1078 6010
intro 6011
= 106 107
= 1 1097
refl 1095
law 6015
subst 6014 1095 17 1101 6016
subst 6013 0 1 5918 6017
subst 4218 25 5 1078 6018
mp 37 1078 6019
intro 6020
dne 6021
mp 5934 1078 6022
intro 6023
mp 186 6012 6024
intro 6025
dne 6026
mp 5934 1078 6027
intro 6028
gen 6029
mp 101 1078 6030
intro 6031
dne 6032
intro 6033
intro 6034
gen 6035
gen 6036
mp 205 5956 6037
intro 6038
imp 180 83
= 8 162
imp 6041 83
all 6042
imp 6043 83
imp 6040 6044
all 6045
imp 200 6046
all 6047
imp 91 83
= 8 0
imp 6050 83
all 6051
imp 6052 83
imp 6049 6053
all 6054
ind 200
mp 91 1078 5906
intro 6057
dne 6058
intro 6059
gen 6060
mp 6055 6056 6061
= 25 222
imp 6063 83
all 6064
imp 6065 83
= 8 283
imp 6067 83
all 6068
imp 6069 83
spec 169 1 1078
spec 168 17 6071
imp 2437 83
= 8 121
imp 6074 83
all 6075
imp 6076 83
imp 6073 6077
spec 6078 1 1078
= 284 6
imp 6080 83
all 6081
imp 6082 83
imp 2437 6083
spec 169 17 1078
spec 6084 1 6085
mp 115 6086 1078
subst 2208 187 5 5967 6087
mp 5934 1078 6088
intro 6089
mp 5558 6079 6090
mp 5037 6072 6091
subst 6070 187 5 5967 6092
mp 6066 1078 6093
intro 6094
gen 6095
mp 190 5957 6096
intro 6097
dne 6098
mp 6044 1078 6099
intro 6100
= 8 222
imp 6102 83
all 6103
imp 6104 83
spec 91 6 1078
subst 6105 0 1 5918 6106
mp 6044 1078 6107
intro 6108
mp 186 6101 6109
intro 6110
dne 6111
intro 6112
gen 6113
intro 6114
gen 6115
mp 6048 6062 6116
mp 201 6039 6117
intro 6118
= 187 0
imp 6120 83
= 6 187
imp 6122 83
all 6123
imp 6124 83
imp 6121 6125
imp 192 6126
all 6127
= 0 0
imp 6129 83
= 0 187
imp 6131 83
all 6132
imp 6133 83
imp 6130 6134
ind 192
refl 0
law 6137
mp 6129 1078 6138
intro 6139
dne 6140
intro 6141
mp 6135 6136 6142
= 187 187
spec 6123 1 1078
refl 187
law 6146
mp 6144 6145 6147
intro 6148
intro 6149
intro 6150
gen 6151
mp 6128 6143 6152
mp 193 6119 6153
intro 6154
mp 180 5938 1078
spec 104 1 1078
spec 103 5 6157
subst 3214 5 1 1078 3216
mp 3321 6158 6159
mp 198 6156 6160
mp 5929 5930 6161
intro 6162
intro 6163
gen 6164
gen 6165
mp 184 6155 6166
intro 6167
nz 1
law 6169
+ 5 187
= 6171 1561
+ 1 6
= 6173 1559
= 6 0
imp 6174 6175
+ 1 162
= 6177 13
= 162 5
imp 6178 6179
all 6180
spec 46 187 1078
spec 6181 0 6182
spec 6176 5 6183
+ 17 6
= 6185 1
+ 162 5
= 6187 1
= 1 1095
refl 1561
law 6190
subst 6189 1561 5 1631 6191
subst 6188 5 1561 6192 1078
+ 51 13
= 1 6187
+ 1085 5
= 6196 1
+ 51 18
= 6198 210
spec 1624 1 1625
refl 1505
law 6201
subst 6199 8 13 6200 6202
spec 1620 1 1621
subst 6197 1505 6194 6203 6204
= 6187 13
refl 7
law 6207
subst 6206 6 1545 1641 6208
subst 6188 1546 6194 6205 6209
subst 6195 7 6194 6210 6208
+ 17 1545
= 6212 1
spec 1650 1 1656
subst 6213 1505 6194 6203 6214
= 6185 25
refl 6171
law 6217
subst 6216 187 210 1575 6218
subst 6186 1504 6194 6215 6219
subst 6186 6194 7 6211 6220
subst 6186 7 1561 6193 6221
mp 6172 6184 6222
mp 6120 6170 6223
mp 83 1078 6224
intro 6225
gen 6226
mp 173 1078 6227
intro 6228
dne 6229
intro 6230
gen 6231
mp 176 6168 6232
intro 6233
spec 2196 1 1078
+ 222 5
= 6236 187
= 1 129
refl 25
law 6239
subst 6238 25 5 1078 6240
subst 3214 5 25 6241 3216
= 6236 1
+ 51 42
s 25
s 129
= 1 6246
= 6246 1
+ 42 51
= 1645 1
+ 1 1085
spec 1506 17 1508
+ 1 1077
= 1658 8
refl 6253
law 6255
subst 6254 1077 1085 1090 6256
+ 1599 1
= 6258 1652
spec 22 17 1518
spec 6259 51 6260
subst 6250 6253 6251 6257 6261
subst 6250 6251 6244 6252 6262
s 42
= 1 1645
+ 42 0
s 6266
= 1676 187
add0 42
law 6269
refl 6267
law 6271
subst 6268 6266 42 6270 6272
addS 42 0
law 6274
subst 6250 6267 6264 6273 6275
refl 6249
law 6277
subst 6265 6249 6264 6276 6278
= 6246 187
spec 1088 1 1089
refl 6245
law 6282
subst 6280 25 42 6281 6283
subst 6248 6264 6249 6279 6284
subst 6248 6249 6244 6263 6285
subst 6247 6245 6244 6286 6283
+ 1160 5
= 6288 1
+ 51 129
= 6290 210
refl 1619
law 6292
subst 6291 25 42 6281 6293
spec 3079 1 3080
subst 6289 1619 6244 6294 6295
= 6236 13
refl 163
law 6298
subst 6297 162 1085 1109 6299
subst 6243 1618 6244 6296 6300
subst 6243 6244 6245 6287 6301
subst 6237 25 5 6242 6302
mp 164 6235 6303
intro 6304
mp 2198 1078 6305
intro 6306
gen 6307
mp 101 1078 6308
intro 6309
dne 6310
intro 6311
gen 6312
gen 6313
mp 170 6234 6314
intro 6315
spec 124 1 1078
+ 107 5
= 6318 18
= 1217 107
= 1216 106
imp 6320 6321
+ 285 17
+ 6323 1
= 6324 8
= 6323 5
imp 6325 6326
all 6327
spec 40 107 1078
spec 6328 17 6329
spec 6322 5 6330
+ 1216 17
= 6332 1
+ 1 1599
+ 127 5
= 1 6335
= 6335 1
+ 1601 5
= 6338 1
+ 5 1087
spec 1654 1 1655
spec 32 106 6341
+ 17 1216
= 6343 25
refl 1652
law 6345
subst 6344 107 1087 5976 6346
spec 1666 1 1670
subst 6339 1652 6340 6347 6348
subst 6339 6340 6334 6342 6349
= 6335 13
spec 1167 5 1168
refl 153
law 6353
subst 6351 129 1599 6352 6354
subst 6337 6258 6334 6350 6355
subst 6336 153 6334 6356 6354
+ 1087 5
+ 1335 17
= 6359 1
+ 1 129
+ 5 127
= 6362 8
refl 6361
law 6364
subst 6363 129 1599 6352 6365
spec 1517 5 1519
subst 6360 6361 6334 6366 6367
= 6332 42
refl 6318
law 6370
subst 6369 107 1087 5976 6371
subst 6333 6358 6334 6368 6372
subst 6333 6334 153 6357 6373
subst 6333 153 18 1078 6374
mp 6319 6331 6375
mp 108 6317 6376
intro 6377
mp 126 1078 6378
intro 6379
gen 6380
mp 156 1078 6381
intro 6382
dne 6383
intro 6384
gen 6385
gen 6386
gen 6387
mp 161 6316 6388
intro 6389
= 3668 140
imp 6391 83
all 6392
imp 6393 83
= 3680 3507
imp 6395 83
all 6396
imp 6397 83
+ 3574 3586
+ 3507 6399
= 6400 140
spec 6396 6399 1078
+ 3579 64
+ 3526 6403
* 1 106
= 6404 6405
+ 285 5
= 1 1010
refl 6407
law 6409
subst 6408 6407 121 1078 6410
subst 4985 121 6407 6411 4987
* 1010 5
+ 3579 6413
+ 3526 6414
* 1010 1
= 6415 6416
= 1 1216
refl 107
law 6419
subst 6418 107 17 1078 6420
subst 1702 17 107 6421 1704
= 6415 1
* 1 285
* 106 285
+ 3574 6425
+ 6424 6426
+ 64 6427
* 6407 107
* 1010 1216
= 1 6430
= 6430 1
+ 5 285
* 6433 1087
* 1817 1335
= 6435 1
+ 64 3574
+ 6424 6425
+ 6437 6438
* 5 17
+ 6440 3579
* 5 387
* 121 387
+ 6442 6443
+ 6441 6444
= 6445 1
+ 3574 6438
+ 64 6447
+ 3579 6444
+ 6440 6449
+ 6440 1
= 6450 6451
+ 6442 1
+ 3579 6453
+ 6442 3580
= 6454 6455
+ 6425 8
+ 6425 1
+ 5 6458
= 6457 6459
all 6460
spec 34 3574 1078
spec 6461 6424 6462
spec 6456 6425 6463
refl 6448
law 6465
subst 6452 6447 6427 6464 6466
+ 6441 1
+ 6440 3580
= 6468 6469
* 17 106
+ 6471 5
+ 6472 1
+ 6471 8
= 6473 6474
all 6475
spec 23 64 1078
spec 6476 3574 6477
spec 6470 6438 6478
subst 6446 6448 6428 6467 6479
* 5 1087
* 285 1087
+ 6481 6482
* 17 1335
* 387 1335
+ 6484 6485
= 6486 1
+ 6437 6482
+ 6441 6485
= 6489 6468
= 6485 1
* 285 1
+ 6492 3507
* 387 5
+ 6494 3526
= 6495 1
+ 6424 3507
+ 6442 3526
= 6498 6453
* 387 1
* 1 387
= 6500 6501
spec 66 285 1078
spec 6502 106 6503
refl 6497
law 6505
subst 6499 3507 6425 6504 6506
+ 1 3526
= 6495 6508
spec 6502 1 6503
refl 6493
law 6511
subst 6509 6492 6424 6510 6512
subst 6496 6497 6438 6507 6513
* 387 8
+ 6494 6500
= 6515 6516
* 445 8
* 445 5
* 445 1
+ 6519 6520
= 6518 6521
all 6522
spec 74 285 1078
spec 6523 1 6524
spec 6517 106 6525
subst 6491 6493 6438 6514 6526
refl 6488
law 6528
subst 6490 6482 6438 6527 6529
+ 1 6485
= 6486 6531
= 6484 1
+ 59 3574
+ 69 3579
= 6535 3581
refl 6534
law 6537
subst 6536 59 64 2564 6538
* 106 8
* 106 1
+ 142 6541
= 6540 6542
all 6543
spec 74 5 1078
spec 6544 1 6545
spec 72 106 6546
subst 6533 6534 6437 6539 6547
refl 6483
law 6549
subst 6532 6481 6437 6548 6550
subst 6487 6488 6439 6530 6551
* 1817 1
+ 70 6500
= 6553 6554
* 129 1
+ 6541 59
= 6556 6557
all 6558
spec 80 5 1078
spec 6559 285 6560
spec 6555 1087 6561
subst 6436 6483 6439 6552 6562
subst 6436 6439 6428 6480 6563
* 6433 107
* 1817 1216
= 6566 6553
refl 6565
law 6568
subst 6567 107 1087 5976 6569
* 1 1216
= 6430 6571
+ 1 387
= 3186 6573
spec 15 285 1078
spec 6574 5 6575
refl 6429
law 6577
subst 6572 6407 6433 6576 6578
subst 6432 6565 6434 6570 6579
subst 6432 6434 6428 6564 6580
subst 6431 6429 6428 6581 6578
+ 6424 3574
+ 64 6583
+ 6425 6584
+ 6442 3579
+ 6440 6586
+ 6443 6587
= 6588 1
+ 6425 6583
+ 64 6590
+ 6443 6586
+ 6440 6592
= 6593 6451
= 6592 1
+ 6425 3574
+ 6424 6596
+ 6443 3579
+ 6442 6598
= 6599 6453
+ 6443 1
+ 1 6443
= 6601 6602
spec 15 6425 1078
spec 6603 3574 6604
refl 6597
law 6606
subst 6600 6596 6426 6605 6607
+ 6443 6453
+ 6442 6601
= 6609 6610
* 285 445
+ 6612 8
+ 6612 1
+ 5 6614
= 6613 6615
all 6616
spec 34 6425 1078
spec 6617 6424 6618
spec 6611 3574 6619
subst 6595 6597 6427 6608 6620
refl 6591
law 6622
subst 6594 6590 6427 6621 6623
+ 6443 6451
+ 6440 6601
= 6625 6626
spec 6617 64 6618
spec 6627 6583 6628
subst 6589 6591 6428 6624 6629
* 6407 1
+ 3574 6631
+ 6425 6632
+ 6443 6414
= 6634 6601
= 6414 1
+ 64 6424
+ 3574 6637
+ 6440 6442
+ 3579 6639
= 6640 1
+ 3574 6424
+ 64 6642
+ 3579 6442
+ 6440 6644
= 6645 6451
spec 3582 6424 3583
refl 6643
law 6648
subst 6646 6642 6583 6647 6649
+ 3579 6451
= 6651 6469
spec 6461 64 6462
spec 6652 6424 6653
subst 6641 6643 6584 6650 6654
= 6414 3580
= 6413 1
* 6433 1
* 1817 5
= 6659 1
+ 59 6492
+ 69 6494
= 6662 1
+ 64 6492
+ 6440 6494
= 6665 6451
refl 6664
law 6667
subst 6666 6492 6424 6510 6668
+ 1 6494
= 6662 6670
refl 6661
law 6672
subst 6671 59 64 2564 6673
subst 6663 6664 6637 6669 6674
spec 6555 1 6561
subst 6660 6661 6637 6675 6676
= 6413 64
refl 6631
law 6679
subst 6678 6407 6433 6576 6680
subst 6657 6658 6637 6677 6681
refl 6632
law 6683
subst 6656 6631 6637 6682 6684
subst 6636 6638 6584 6655 6685
refl 6633
law 6687
subst 6635 6632 6584 6686 6688
+ 1 6414
= 6415 6690
+ 3507 6632
refl 6692
law 6693
subst 6691 3507 6425 6504 6694
subst 6423 6633 6585 6689 6695
subst 6423 6585 6428 6630 6696
subst 6423 6428 6429 6582 6697
subst 6417 107 17 6422 6698
subst 6406 6407 121 6412 6699
mp 6401 6402 6700
intro 6701
mp 6398 1078 6702
intro 6703
gen 6704
mp 110 1078 6705
intro 6706
dne 6707
mp 6394 1078 6708
intro 6709
gen 6710
mp 125 1078 6711
intro 6712
dne 6713
intro 6714
intro 6715
gen 6716
gen 6717
gen 6718
gen 6719
mp 152 6390 6720
intro 6721
+ 918 1
= 6723 127
imp 6724 83
all 6725
imp 6726 83
+ 1588 1
= 6728 918
imp 6729 83
all 6730
imp 6731 83
+ 918 8
= 6733 127
spec 6730 8 1078
+ 1588 18
= 6736 1087
+ 1010 1
= 6736 6738
= 6736 1
+ 5 1694
+ 1 6741
+ 6407 107
+ 1010 1216
= 1 6744
= 6744 1
+ 6433 1087
+ 1817 1335
= 6748 1
+ 1 1694
+ 5 6750
spec 32 1694 6341
+ 285 1087
+ 5 6753
+ 387 1335
+ 17 6755
= 6756 25
= 6755 1
+ 1 918
+ 5 1588
= 6760 8
spec 6574 106 6575
refl 6759
law 6763
subst 6761 918 1694 6762 6764
+ 387 8
+ 5 3186
= 6766 6767
+ 445 8
+ 5 4545
= 6769 6770
all 6771
spec 34 285 1078
spec 6772 1 6773
spec 6768 106 6774
subst 6758 6759 6750 6765 6775
refl 6754
law 6777
subst 6757 6753 6750 6776 6778
+ 17 3186
= 1818 6780
spec 1668 285 1669
spec 6781 1087 6782
subst 6749 6754 6751 6779 6783
subst 6749 6751 6742 6752 6784
+ 6433 107
+ 1817 1216
= 6787 1818
refl 6786
law 6789
subst 6788 107 1087 5976 6790
+ 1 1216
= 6744 6792
refl 6743
law 6794
subst 6793 6407 6433 6576 6795
subst 6746 6786 6747 6791 6796
subst 6746 6747 6742 6785 6797
subst 6745 6743 6742 6798 6795
+ 1694 13
+ 5 17
+ 636 6801
= 6802 1
+ 1 6433
+ 106 6804
+ 5 1817
+ 121 6806
= 6807 1
+ 106 6433
+ 1 6809
+ 121 1817
+ 5 6811
= 6812 8
+ 121 25
= 6814 1665
spec 1180 5 1181
spec 6815 285 6816
refl 6810
law 6818
subst 6813 6809 6741 6817 6819
spec 1180 1 1181
spec 1201 6433 6821
subst 6808 6810 6742 6820 6822
+ 285 13
+ 106 6824
+ 387 6801
+ 121 6826
= 6827 122
= 6826 1
+ 1 6407
+ 5 1010
= 6831 8
refl 6830
law 6833
subst 6832 6407 6433 6576 6834
spec 6768 5 6774
subst 6829 6830 6804 6835 6836
refl 6825
law 6838
subst 6828 6824 6804 6837 6839
+ 636 1
+ 121 3186
= 6841 6842
+ 6407 1
= 6844 1176
all 6845
spec 23 106 1078
spec 6846 285 6847
spec 6843 13 6848
subst 6803 6825 6805 6840 6849
subst 6803 6805 6742 6823 6850
+ 1694 8
+ 636 18
= 6853 6841
refl 6852
law 6855
subst 6854 8 13 6200 6856
+ 1 18
= 6736 6858
refl 6733
law 6860
subst 6859 918 1694 6762 6861
subst 6740 6852 6800 6857 6862
subst 6740 6800 6742 6851 6863
subst 6740 6742 6743 6799 6864
subst 6739 107 17 6422 6865
subst 6737 6407 121 6412 6866
mp 6734 6735 6867
intro 6868
mp 6732 1078 6869
intro 6870
gen 6871
mp 110 1078 6872
intro 6873
dne 6874
mp 6727 1078 6875
intro 6876
gen 6877
mp 125 1078 6878
intro 6879
dne 6880
intro 6881
intro 6882
gen 6883
gen 6884
gen 6885
gen 6886
mp 139 6722 6887
intro 6888
= 1199 17
spec 2508 8 1078
+ 285 18
= 6892 1
= 6892 13
= 1 121
= 1 6323
refl 1216
law 6897
subst 6896 1216 106 1078 6898
refl 106
law 6900
subst 6895 106 1216 6899 6901
+ 1 1335
+ 6323 5
= 1 6904
= 6904 1
+ 1454 5
= 6907 1
+ 5 1166
spec 32 121 6341
+ 17 6407
= 6911 25
spec 3199 1 3200
refl 1200
law 6914
subst 6912 122 1166 6913 6915
+ 17 1177
= 2002 6917
spec 1668 121 1669
spec 6918 1 6919
subst 6908 1200 6909 6916 6920
subst 6908 6909 6903 6910 6921
= 6904 13
spec 3199 5 3200
refl 1217
law 6925
subst 6923 1216 1335 6924 6926
subst 6906 1516 6903 6922 6927
subst 6905 1217 6903 6928 6926
+ 121 13
+ 285 6801
= 6931 1
+ 5 6323
= 6933 8
refl 6792
law 6935
subst 6934 1216 1335 6924 6936
all 6768
spec 34 121 1078
spec 6938 1 6939
spec 1179 5 6940
subst 6932 6792 6903 6937 6941
= 6892 1177
refl 1199
law 6944
subst 6943 8 13 6200 6945
subst 6893 6930 6903 6942 6946
subst 6893 6903 1217 6929 6947
subst 6894 1216 106 6902 6948
subst 6893 107 17 6422 6949
mp 6890 6891 6950
intro 6951
mp 2510 1078 6952
intro 6953
gen 6954
mp 110 1078 6955
intro 6956
dne 6957
mp 2136 1078 6958
intro 6959
gen 6960
mp 110 1078 6961
intro 6962
dne 6963
intro 6964
intro 6965
gen 6966
gen 6967
gen 6968
mp 120 6889 6969
intro 6970
= 1561 1
spec 100 0 1078
= 1095 1
subst 6974 5 1 1078 1631
mp 6972 6973 6975
intro 6976
intro 6977
gen 6978
gen 6979
mp 105 6971 6980
intro 6981
= 1225 187
spec 94 51 1078
= 1 6
subst 6985 187 210 1575 6147
subst 1558 210 187 6986 1555
mp 6983 6984 6987
intro 6988
gen 6989
mp 97 6982 6990
intro 6991
spec 89 1 1078
spec 3 1 1078
mp 3 6993 6994
intro 6995
gen 6996
mp 92 6992 6997
intro 6998
= 1559 1
spec 84 0 1078
mp 7000 7001 1565
intro 7002
gen 7003
mp 87 6999 7004
intro 7005
* 1149 5
= 7007 1
* 1 18
* 5 1149
= 7010 1
+ 2561 64
+ 3574 6440
= 7013 1
+ 70 64
+ 142 6440
+ 142 1
= 7016 7017
spec 66 1 1078
spec 65 5 7019
refl 7015
law 7021
subst 7018 64 59 7020 7022
+ 1 6440
= 7013 7024
spec 65 17 7019
refl 7012
law 7027
subst 7025 2561 70 7026 7028
subst 7014 7015 77 7023 7029
* 5 107
+ 3574 59
= 7031 7032
spec 74 1 1078
spec 73 17 7034
spec 7033 5 7035
subst 7011 7012 77 7030 7036
* 1149 1
* 1 1149
= 7038 7039
spec 66 18 1078
spec 7040 1 7041
subst 7008 7009 77 7037 7042
gen 7043
gen 7044
gen 7045
mp 81 7006 7046
intro 7047
* 17 6171
* 17 187
+ 69 7050
= 7049 7051
imp 72 7052
all 7053
* 5 1559
* 5 0
+ 59 7056
= 7055 7057
ind 72
* 17 1561
= 7060 1
+ 59 0
+ 69 0
= 7063 2457
* 17 0
= 1 7065
mul0 5
law 7067
refl 7056
law 7069
subst 7066 7056 0 7068 7070
refl 7062
law 7072
subst 7064 0 7056 7071 7073
= 1 7063
add0 59
law 7076
subst 7075 7062 59 7077 7073
subst 2534 7062 7057 7074 7078
= 7060 70
refl 7055
law 7081
subst 7080 1559 1 1565 7082
subst 7061 59 7057 7079 7083
mp 7058 7059 7084
* 106 6185
= 7086 1
* 17 9
s 18
* 106 7089
= 7090 1
+ 68 17
* 106 18
+ 7093 106
= 7094 1
+ 71 17
+ 2337 142
+ 7097 106
= 7098 1
+ 70 17
+ 69 7100
+ 142 106
+ 2337 7102
= 7103 2466
* 106 6
= 1 7105
mulS 17 1
law 7107
refl 7050
law 7109
subst 7106 7050 7100 7108 7110
refl 7101
law 7112
subst 7104 7100 7050 7111 7113
+ 7097 1
+ 2337 7017
= 7115 7116
* 121 106
+ 7118 5
+ 7119 1
+ 7118 8
= 7120 7121
all 7122
spec 23 69 1078
spec 7123 70 7124
spec 7117 17 7125
subst 7099 7101 7051 7114 7126
= 7094 1087
refl 7092
law 7129
subst 7128 68 71 1078 7130
subst 7095 7096 7051 7127 7131
mulS 17 8
law 7133
subst 7091 7092 7051 7132 7134
= 7086 6541
addS 5 1
law 7137
refl 7049
law 7139
subst 7136 6171 9 7138 7140
subst 7087 7088 7051 7135 7141
intro 7142
gen 7143
mp 7054 7085 7144
gen 7145
gen 7146
mp 75 7048 7147
intro 7148
* 5 187
= 7150 5587
imp 65 7151
all 7152
* 1 0
= 7154 48
ind 65
= 7056 1
* 0 5
= 1 7158
spec 49 1 1078
refl 48
law 7161
subst 7159 48 0 7160 7162
mul0 1
law 7164
subst 7157 0 48 7163 7165
mp 7155 7156 7166
* 17 6
= 7168 1
+ 59 5
+ 69 17
= 7171 1
+ 64 5
* 6 17
= 1 7174
spec 62 1 1078
spec 61 5 7176
refl 5587
law 7178
subst 7175 5587 7173 7177 7179
= 7171 42
refl 7170
law 7182
subst 7181 59 64 1078 7183
subst 7172 7173 5587 7180 7184
mulS 5 1
law 7186
subst 7169 7170 5587 7185 7187
intro 7188
gen 7189
mp 7153 7167 7190
gen 7191
mp 67 7149 7192
intro 7193
* 6 187
+ 7150 187
= 7195 7196
imp 61 7197
all 7198
+ 7154 0
= 5727 7200
ind 61
= 5731 1
+ 7056 0
= 1 7204
add0 7154
law 7206
refl 7200
law 7208
subst 7205 7200 7154 7207 7209
= 1 7056
refl 7154
law 7212
subst 7211 7154 0 7165 7213
subst 5912 7154 7200 7210 7214
subst 7203 0 7200 7215 5735
mp 7201 7202 7216
* 162 6
= 7218 1
+ 393 162
= 7220 1
+ 60 6
+ 69 5
+ 7223 162
= 7224 1
+ 60 5
s 7226
+ 7223 17
s 7228
= 7229 1
+ 7170 1
s 7231
+ 7171 5
s 7233
= 7234 1
+ 7170 187
+ 7171 6
= 7237 6173
= 1 7168
refl 7150
law 7240
subst 7239 7150 7170 7187 7241
refl 7236
law 7243
subst 7238 7170 7150 7242 7244
= 1 7237
addS 7170 1
law 7247
subst 7246 7236 7232 7248 7244
subst 7235 7236 7196 7245 7249
= 7229 187
+ 7223 1
+ 2457 5
= 7252 7253
+ 2337 5
+ 7255 1
+ 2466 5
= 7256 7257
all 7258
spec 29 59 1078
spec 7259 1 7260
spec 7254 5 7261
refl 7227
law 7263
subst 7251 7226 7231 7262 7264
subst 7230 7232 7196 7250 7265
addS 60 5
law 7267
subst 7225 7227 7196 7266 7268
= 7220 6177
subst 7270 58 60 1078 5860
subst 7221 7222 7196 7269 7271
mulS 6 1
law 7273
subst 7219 5858 7196 7272 7274
intro 7275
gen 7276
mp 7199 7217 7277
gen 7278
mp 63 7194 7279
intro 7280
* 51 187
= 7282 187
imp 56 7283
all 7284
* 51 0
= 7286 0
ind 56
mul0 51
law 7289
mp 7287 7288 7290
* 51 6
= 7292 1
+ 55 51
+ 372 51
= 7295 1
+ 55 0
s 7297
+ 372 0
s 7299
= 7300 1
s 55
= 373 187
refl 7302
law 7304
subst 7303 55 1 1078 7305
= 7300 187
add0 55
law 7308
refl 7298
law 7310
subst 7307 7297 55 7309 7311
subst 7301 7302 187 7306 7312
addS 55 0
law 7314
subst 7296 7298 187 7313 7315
mulS 51 1
law 7317
subst 7293 7294 187 7316 7318
intro 7319
gen 7320
mp 7285 7291 7321
mp 57 7281 7322
intro 7323
= 2441 1
+ 7154 1
+ 7056 5
= 7327 1
= 7327 13
refl 7326
law 7330
subst 7329 7154 0 7165 7331
subst 7328 2 1 6994 7332
mulS 1 0
law 7334
subst 7325 7326 1 7333 7335
gen 7336
mp 54 7324 7337
intro 7338
* 0 187
= 7340 0
imp 49 7341
all 7342
* 0 0
= 7344 0
ind 49
mul0 0
law 7347
mp 7345 7346 7348
* 0 6
= 7350 1
+ 48 0
+ 7158 0
= 7353 1
add0 48
law 7355
subst 7354 48 0 1078 7356
mulS 0 1
law 7358
subst 7351 7352 0 7357 7359
intro 7360
gen 7361
mp 7343 7349 7362
mp 50 7339 7363
intro 7364
= 107 25
imp 7366 4041
= 122 8
= 121 5
imp 7368 7369
all 7370
spec 40 17 1078
spec 7371 5 7372
spec 7367 1 7373
= 129 1
= 1599 1
spec 14 5 1554
subst 7376 13 8 7377 1078
subst 7375 42 8 7378 6281
mp 36 7374 7379
intro 7380
gen 7381
gen 7382
gen 7383
mp 47 7365 7384
intro 7385
+ 17 187
= 7387 6171
imp 7388 37
imp 38 7389
all 7390
= 1561 1559
imp 7392 98
ind 38
subst 6974 1559 1 1565 1078
subst 2446 1561 1 7395 6192
intro 7396
mp 7393 7394 7397
= 6245 9
inj 25 8
law 7400
+ 106 6
= 7402 1
subst 7403 6171 9 7138 1078
= 1 7402
addS 17 1
law 7406
refl 7387
law 7408
subst 7405 7387 6245 7407 7409
subst 6248 7387 9 7404 7410
mp 7399 7401 7411
mp 36 1078 7412
intro 7413
intro 7414
gen 7415
mp 7391 7398 7416
gen 7417
gen 7418
mp 41 7386 7419
intro 7420
+ 106 18
= 7422 1
+ 1149 5
= 7424 1
+ 6801 1
+ 17 107
= 666 7427
spec 1668 17 1669
spec 7428 1 7429
= 7424 13
spec 1088 5 1089
refl 19
law 7433
subst 7431 18 6801 7432 7434
subst 7425 7426 31 7430 7435
= 1 7424
+ 106 25
= 2385 7438
spec 1219 5 1220
spec 7439 1 7440
subst 7437 19 20 7441 7434
subst 7423 19 31 7436 7442
gen 7443
gen 7444
gen 7445
mp 35 7421 7446
intro 7447
+ 17 13
+ 129 17
= 1 7450
spec 1219 1 1220
spec 1667 5 7452
refl 26
law 7454
subst 7451 26 7449 7453 7455
= 7422 107
refl 20
law 7458
subst 7457 8 13 6200 7459
subst 7423 7449 26 7456 7460
subst 7425 20 26 7461 7441
gen 7462
gen 7463
gen 7464
mp 30 7448 7465
intro 7466
+ 18 187
+ 17 6171
= 7468 7469
imp 21 7470
all 7471
+ 8 0
+ 5 1559
= 7473 7474
ind 21
+ 18 0
= 7477 1
= 18 25
= 1 1561
refl 1559
law 7481
subst 7480 1559 1 1565 7482
refl 8
law 7484
subst 7479 1 1559 7483 7485
add0 8
law 7487
subst 7478 8 7474 7486 7488
mp 7475 7476 7489
+ 1149 6
= 7491 1
s 19
s 7424
= 7494 1
s 20
s 7422
= 7497 1
+ 17 9
+ 106 7089
= 7500 107
= 1 6185
subst 7502 6171 9 7138 6218
refl 7499
law 7504
subst 7501 9 6171 7503 7505
= 1 7500
addS 17 8
law 7508
subst 7507 7499 7496 7509 7505
subst 7498 7499 7469 7506 7510
= 7494 187
refl 7493
law 7513
subst 7512 19 20 1078 7514
subst 7495 7496 7469 7511 7515
addS 18 1
law 7517
subst 7492 7493 7469 7516 7518
intro 7519
gen 7520
mp 7472 7490 7521
gen 7522
gen 7523
mp 24 7467 7524
intro 7525
+ 187 5
= 6171 7527
imp 14 7528
all 7529
= 1559 2
ind 14
= 1 2693
refl 2
law 7534
subst 7533 2 1 6994 7535
subst 6972 1 2 7536 1565
mp 7531 7532 7537
= 7089 1
s 13
+ 6 17
= 1 7541
spec 11 1 1078
spec 10 5 7543
refl 7527
law 7545
subst 7542 7527 7540 7544 7546
= 7089 187
refl 9
law 7549
subst 7548 8 13 1078 7550
subst 7539 7540 7527 7547 7551
subst 6186 9 7527 7552 7138
intro 7553
gen 7554
mp 7530 7538 7555
gen 7556
mp 16 7526 7557
intro 7558
+ 6 187
s 6171
= 7560 7561
imp 10 7562
all 7563
+ 187 0
= 7565 1560
ind 10
+ 6 0
= 7568 1
subst 6122 1 1559 7483 6147
add0 187
law 7571
subst 7569 187 1560 7570 7572
mp 7566 7567 7573
+ 162 6
= 7575 1
s 7
s 6187
= 7578 1
s 9
s 7089
= 7581 187
refl 7580
law 7583
subst 7582 9 6171 7503 7584
= 7578 187
refl 7577
law 7587
subst 7586 7 9 1078 7588
subst 7579 7580 7561 7585 7589
addS 6 1
law 7591
subst 7576 7577 7561 7590 7592
intro 7593
gen 7594
mp 7564 7574 7595
gen 7596
mp 12 7559 7597
intro 7598
+ 0 187
= 7600 187
imp 3 7601
all 7602
+ 0 0
= 7604 0
ind 3
add0 0
law 7607
mp 7605 7606 7608
+ 0 6
= 7610 1
s 2
s 2693
= 7613 187
refl 7612
law 7615
subst 7614 2 1 1078 7616
addS 0 1
law 7618
subst 7611 7612 187 7617 7619
intro 7620
gen 7621
mp 7603 7609 7622
mp 4 7599 7623"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (n1 + (Nat.succ 0))) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = ((n0 + n1) + (Nat.succ 0))) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ ((n0 + n1) + (Nat.succ 0))) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ ((n0 + n1) + (Nat.succ 0))) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ (n0 + n2)) + n4) = n3) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (n1 + (Nat.succ 0)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = ((n0 + n1) + (Nat.succ 0)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ ((n0 + n1) + (Nat.succ 0))) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ ((n0 + n1) + (Nat.succ 0))) * n5))) + n3)))))))) → (∃ n4 : Nat, (((Nat.succ (n0 + n2)) + n4) = n3))))))))) :=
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
