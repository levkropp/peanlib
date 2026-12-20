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
= 10 1
+ 24 4
= 0 67
imp 66 68
= 9 4
imp 70 12
all 71
imp 72 12
s 10
+ 74 8
= 75 4
imp 76 12
all 77
imp 78 12
* 4 8
+ 80 10
v n6
+ 82 24
= 81 83
imp 84 12
all 85
imp 86 12
imp 87 12
imp 79 88
imp 89 12
imp 73 90
imp 91 12
imp 69 92
imp 93 12
= 3 24
imp 66 95
= 17 4
imp 97 12
all 98
imp 99 12
+ 80 0
= 101 82
imp 102 12
all 103
imp 104 12
imp 105 12
imp 100 106
imp 107 12
imp 73 108
imp 109 12
imp 96 110
imp 111 12
= 8 4
imp 66 113
= 39 4
imp 115 12
all 116
imp 117 12
+ 80 3
= 119 24
imp 120 12
all 121
imp 122 12
imp 123 12
imp 118 124
imp 125 12
imp 73 126
imp 127 12
imp 114 128
imp 129 12
+ 0 10
+ 3 8
= 131 132
imp 130 133
imp 112 134
imp 94 135
all 136
all 137
all 138
imp 65 139
all 140
all 141
all 142"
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
= 5 0
imp 256 257
= 207 103
imp 259 80
all 260
imp 261 80
= 7 118
imp 263 80
all 264
imp 265 80
* 103 17
+ 267 1
= 268 118
imp 269 80
imp 266 270
imp 271 80
imp 272 80
all 273
imp 274 80
imp 262 275
imp 276 80
imp 258 277
imp 278 80
imp 246 279
all 280
all 281
all 282
all 283
imp 257 182
= 207 17
imp 286 80
all 287
imp 288 80
imp 289 249
imp 290 80
imp 285 291
imp 292 80
imp 293 80
all 294
imp 295 80
all 296
all 297
= 7 17
imp 299 80
all 300
imp 301 80
imp 191 302
all 303
all 304
s 118
+ 306 1
v n5
s 308
= 307 309
imp 310 80
all 311
imp 312 80
* 306 5
+ 314 103
= 315 308
* 306 1
+ 317 17
= 318 308
imp 319 195
imp 316 320
imp 313 321
all 322
all 323
all 324
all 325
all 326
all 327
+ 219 1
= 329 308
imp 330 80
all 331
imp 332 80
* 118 103
+ 334 17
= 335 308
imp 336 80
imp 333 337
imp 338 80
= 7 308
imp 340 80
all 341
imp 342 80
* 118 5
+ 344 1
= 345 308
imp 346 80
imp 343 347
imp 348 80
= 103 5
= 17 1
imp 351 80
imp 350 352
imp 353 80
imp 349 354
imp 339 355
all 356
all 357
all 358
all 359
all 360
all 361
= 5 103
imp 256 363
= 160 103
imp 365 80
all 366
imp 367 80
* 103 1
+ 369 17
= 370 118
imp 371 80
all 372
imp 373 80
imp 374 80
imp 368 375
imp 376 80
imp 262 377
imp 378 80
imp 364 379
imp 380 80
= 1 103
imp 256 382
+ 369 5
= 384 118
imp 385 80
all 386
imp 387 80
imp 388 80
imp 241 389
imp 390 80
imp 262 391
imp 392 80
imp 383 393
imp 394 80
imp 395 95
imp 381 396
all 397
all 398
all 399
all 400
imp 246 395
all 402
all 403
all 404
all 405
s 126
+ 407 1
= 408 18
imp 409 80
all 410
imp 411 80
= 329 17
imp 413 80
all 414
imp 415 80
imp 412 416
all 417
all 418
all 419
= 307 103
imp 421 80
all 422
imp 423 80
s 124
+ 425 1
= 426 126
imp 427 80
all 428
imp 429 80
imp 99 430
imp 424 431
all 432
all 433
all 434
all 435
imp 395 246
imp 279 437
imp 262 438
all 439
all 440
all 441
all 442
imp 395 243
imp 279 444
all 445
all 446
all 447
all 448
= 308 0
v n7
= 118 451
imp 450 452
v n6
= 207 454
imp 455 80
all 456
imp 457 80
+ 309 1
= 459 454
imp 460 80
all 461
imp 462 80
* 454 1
+ 464 308
v n8
= 465 466
imp 467 80
all 468
imp 469 80
imp 470 80
imp 463 471
imp 472 80
imp 458 473
imp 474 80
imp 453 475
imp 476 80
= 103 454
imp 450 478
= 307 454
imp 480 80
all 481
imp 482 80
+ 464 118
= 484 451
imp 485 80
all 486
imp 487 80
imp 488 80
imp 483 489
imp 490 80
imp 458 491
imp 492 80
imp 479 493
imp 494 80
imp 450 256
= 7 451
imp 497 80
all 498
imp 499 80
* 454 103
+ 501 1
= 502 466
imp 503 80
imp 500 504
imp 505 80
imp 506 80
all 507
imp 508 80
imp 458 509
imp 510 80
imp 496 511
imp 512 80
imp 450 257
* 454 17
+ 515 1
= 516 451
imp 517 80
imp 500 518
imp 519 80
imp 520 80
all 521
imp 522 80
imp 458 523
imp 524 80
imp 514 525
imp 526 80
+ 308 1
+ 118 103
= 528 529
= 7 454
imp 531 80
all 532
imp 533 80
+ 18 51
* 308 535
+ 536 1
+ 451 454
= 537 538
imp 539 80
imp 534 540
imp 541 80
imp 530 542
imp 458 543
imp 527 544
imp 513 545
imp 495 546
imp 477 547
all 548
all 549
all 550
all 551
all 552
all 553
all 554
all 555
= 119 18
imp 557 80
all 558
imp 559 80
= 103 0
imp 561 80
+ 17 103
= 563 8
hyp
= 207 118
imp 566 80
all 567
imp 568 80
+ 103 118
= 570 18
imp 450 182
* 454 5
+ 573 1
= 574 466
imp 575 80
imp 500 576
imp 577 80
imp 578 80
all 579
imp 580 80
imp 458 581
imp 582 80
imp 572 583
imp 584 80
imp 585 80
all 586
v n9
= 242 588
imp 589 80
imp 241 590
imp 591 80
imp 592 80
all 593
imp 594 80
imp 289 595
imp 596 80
imp 285 597
imp 598 80
imp 599 80
all 600
imp 601 80
spec 297 454 565
spec 602 118 603
+ 118 308
+ 103 17
= 605 606
= 454 0
imp 608 182
= 207 451
imp 610 80
all 611
imp 612 80
= 7 466
imp 614 80
all 615
imp 616 80
* 451 5
+ 618 1
= 619 466
imp 620 80
imp 617 621
imp 622 80
imp 623 80
all 624
imp 625 80
imp 613 626
imp 627 80
imp 609 628
imp 629 80
imp 630 80
all 631
spec 602 308 603
+ 308 454
= 634 529
+ 454 451
= 636 1
+ 17 454
+ 103 451
= 639 1
+ 454 17
+ 451 103
= 1 642
+ 451 1
+ 1 451
= 644 645
spec 15 454 565
spec 646 17 647
refl 641
law 649
subst 643 641 638 648 650
subst 640 641 529 565 651
= 636 645
+ 466 451
= 17 654
imp 608 655
= 329 451
imp 657 80
all 658
imp 659 80
* 451 1
+ 661 103
+ 588 466
= 662 663
imp 664 80
all 665
imp 666 80
imp 667 80
imp 660 668
imp 669 80
imp 613 670
imp 671 80
imp 656 672
imp 673 80
= 308 654
imp 608 675
s 454
+ 677 1
= 678 451
imp 679 80
all 680
imp 681 80
+ 661 454
= 683 663
imp 684 80
all 685
imp 686 80
imp 687 80
imp 682 688
imp 689 80
imp 613 690
imp 691 80
imp 676 692
imp 693 80
= 451 0
= 454 663
imp 695 696
= 207 466
imp 698 80
all 699
imp 700 80
s 451
+ 702 1
= 703 466
imp 704 80
all 705
imp 706 80
* 466 1
+ 708 451
v n10
+ 710 588
= 709 711
imp 712 80
all 713
imp 714 80
imp 715 80
imp 707 716
imp 717 80
imp 701 718
imp 719 80
imp 697 720
imp 721 80
= 1 663
imp 695 723
+ 708 5
= 725 711
imp 726 80
all 727
imp 728 80
imp 729 80
imp 617 730
imp 731 80
imp 701 732
imp 733 80
imp 724 734
imp 735 80
= 454 1
imp 736 737
imp 722 738
= 466 0
= 5 711
imp 740 741
= 207 588
imp 743 80
all 744
imp 745 80
= 160 588
imp 747 80
all 748
imp 749 80
* 588 1
+ 751 17
v n11
+ 753 710
= 752 754
imp 755 80
all 756
imp 757 80
imp 758 80
imp 750 759
imp 760 80
imp 746 761
imp 762 80
imp 742 763
imp 764 80
= 1 711
imp 740 766
= 7 588
imp 768 80
all 769
imp 770 80
+ 751 5
= 772 754
imp 773 80
all 774
imp 775 80
imp 776 80
imp 771 777
imp 778 80
imp 746 779
imp 780 80
imp 767 781
imp 782 80
imp 783 95
imp 765 784
all 785
= 5 754
imp 256 787
v n12
+ 789 753
= 370 790
imp 791 80
all 792
imp 793 80
imp 794 80
imp 368 795
imp 796 80
imp 262 797
imp 798 80
imp 788 799
imp 800 80
= 1 754
imp 256 802
= 384 790
imp 804 80
all 805
imp 806 80
imp 807 80
imp 241 808
imp 809 80
imp 262 810
imp 811 80
imp 803 812
imp 813 80
imp 814 95
imp 801 815
all 816
all 817
spec 400 654 565
spec 818 454 819
spec 786 308 820
spec 739 17 821
mp 694 822 565
+ 8 51
* 454 824
+ 825 17
= 826 654
imp 827 80
imp 660 828
imp 829 80
* 451 535
+ 831 1
= 832 663
imp 833 80
imp 617 834
imp 835 80
imp 836 736
* 466 5
+ 838 1
= 839 711
imp 840 80
imp 771 841
imp 842 80
imp 843 783
all 844
= 242 754
imp 846 80
imp 241 847
imp 848 80
imp 849 814
all 850
all 851
spec 405 654 565
spec 852 454 853
spec 845 824 854
spec 837 17 855
= 641 529
imp 608 257
* 451 17
+ 859 1
= 860 588
imp 861 80
imp 617 862
imp 863 80
imp 864 80
all 865
imp 866 80
imp 613 867
imp 868 80
imp 858 869
imp 870 80
= 103 451
imp 608 872
= 307 451
imp 874 80
all 875
imp 876 80
+ 661 118
= 878 466
imp 879 80
all 880
imp 881 80
imp 882 80
imp 877 883
imp 884 80
imp 613 885
imp 886 80
imp 873 887
imp 888 80
= 118 466
imp 608 890
= 459 451
imp 892 80
all 893
imp 894 80
+ 661 308
= 896 588
imp 897 80
all 898
imp 899 80
imp 900 80
imp 895 901
imp 902 80
imp 613 903
imp 904 80
imp 891 905
imp 906 80
= 308 588
imp 695 908
= 678 466
imp 910 80
all 911
imp 912 80
+ 708 454
= 914 710
imp 915 80
all 916
imp 917 80
imp 918 80
imp 913 919
imp 920 80
imp 701 921
imp 922 80
imp 909 923
imp 924 80
imp 695 890
= 459 466
imp 927 80
all 928
imp 929 80
+ 708 308
= 931 588
imp 932 80
all 933
imp 934 80
imp 935 80
imp 930 936
imp 937 80
imp 701 938
imp 939 80
imp 926 940
imp 941 80
imp 695 256
* 466 103
+ 944 1
= 945 710
imp 946 80
imp 771 947
imp 948 80
imp 949 80
all 950
imp 951 80
imp 701 952
imp 953 80
imp 943 954
imp 955 80
imp 695 257
* 466 17
+ 958 1
= 959 588
imp 960 80
imp 771 961
imp 962 80
imp 963 80
all 964
imp 965 80
imp 701 966
imp 967 80
imp 957 968
imp 969 80
+ 308 118
= 644 971
imp 972 836
imp 701 973
imp 970 974
imp 956 975
imp 942 976
imp 925 977
= 454 710
imp 740 979
= 703 588
imp 981 80
all 982
imp 983 80
+ 751 451
= 985 753
imp 986 80
all 987
imp 988 80
imp 989 80
imp 984 990
imp 991 80
imp 746 992
imp 993 80
imp 980 994
imp 995 80
imp 740 908
= 678 588
imp 998 80
all 999
imp 1000 80
+ 751 454
= 1002 710
imp 1003 80
all 1004
imp 1005 80
imp 1006 80
imp 1001 1007
imp 1008 80
imp 746 1009
imp 1010 80
imp 997 1011
imp 1012 80
imp 740 561
= 7 710
imp 1015 80
all 1016
imp 1017 80
* 588 118
+ 1019 1
= 1020 753
imp 1021 80
imp 1018 1022
imp 1023 80
imp 1024 80
all 1025
imp 1026 80
imp 746 1027
imp 1028 80
imp 1014 1029
imp 1030 80
imp 740 257
* 588 17
+ 1033 1
= 1034 710
imp 1035 80
imp 1018 1036
imp 1037 80
imp 1038 80
all 1039
imp 1040 80
imp 746 1041
imp 1042 80
imp 1032 1043
imp 1044 80
+ 466 1
+ 454 308
= 1046 1047
+ 126 51
* 466 1049
+ 1050 1
= 1051 711
imp 1052 80
imp 771 1053
imp 1054 80
imp 1048 1055
imp 746 1056
imp 1045 1057
imp 1031 1058
imp 1013 1059
imp 996 1060
all 1061
= 588 0
= 451 753
imp 1063 1064
= 207 710
imp 1066 80
all 1067
imp 1068 80
s 466
+ 1070 1
= 1071 710
imp 1072 80
all 1073
imp 1074 80
* 710 1
+ 1076 466
= 1077 789
imp 1078 80
all 1079
imp 1080 80
imp 1081 80
imp 1075 1082
imp 1083 80
imp 1069 1084
imp 1085 80
imp 1065 1086
imp 1087 80
imp 1063 979
= 703 710
imp 1090 80
all 1091
imp 1092 80
+ 1076 451
= 1094 753
imp 1095 80
all 1096
imp 1097 80
imp 1098 80
imp 1093 1099
imp 1100 80
imp 1069 1101
imp 1102 80
imp 1089 1103
imp 1104 80
imp 1063 256
= 7 753
imp 1107 80
all 1108
imp 1109 80
* 710 103
+ 1111 1
= 1112 789
imp 1113 80
imp 1110 1114
imp 1115 80
imp 1116 80
all 1117
imp 1118 80
imp 1069 1119
imp 1120 80
imp 1106 1121
imp 1122 80
imp 1063 257
* 710 17
+ 1125 1
= 1126 753
imp 1127 80
imp 1110 1128
imp 1129 80
imp 1130 80
all 1131
imp 1132 80
imp 1069 1133
imp 1134 80
imp 1124 1135
imp 1136 80
+ 588 1
= 1138 538
* 588 535
+ 1140 1
= 1141 754
imp 1142 80
imp 1018 1143
imp 1144 80
imp 1139 1145
imp 1069 1146
imp 1137 1147
imp 1123 1148
imp 1105 1149
imp 1088 1150
all 1151
all 1152
= 710 0
= 466 789
imp 1154 1155
= 207 753
imp 1157 80
all 1158
imp 1159 80
s 588
+ 1161 1
= 1162 753
imp 1163 80
all 1164
imp 1165 80
* 753 1
+ 1167 588
v n13
= 1168 1169
imp 1170 80
all 1171
imp 1172 80
imp 1173 80
imp 1166 1174
imp 1175 80
imp 1160 1176
imp 1177 80
imp 1156 1178
imp 1179 80
= 103 753
imp 1154 1181
= 307 753
imp 1183 80
all 1184
imp 1185 80
+ 1167 118
= 1187 789
imp 1188 80
all 1189
imp 1190 80
imp 1191 80
imp 1186 1192
imp 1193 80
imp 1160 1194
imp 1195 80
imp 1182 1196
imp 1197 80
imp 1154 256
= 7 789
imp 1200 80
all 1201
imp 1202 80
* 753 103
+ 1204 1
= 1205 1169
imp 1206 80
imp 1203 1207
imp 1208 80
imp 1209 80
all 1210
imp 1211 80
imp 1160 1212
imp 1213 80
imp 1199 1214
imp 1215 80
imp 1154 257
* 753 17
+ 1218 1
= 1219 789
imp 1220 80
imp 1203 1221
imp 1222 80
imp 1223 80
all 1224
imp 1225 80
imp 1160 1226
imp 1227 80
imp 1217 1228
imp 1229 80
+ 710 1
+ 466 103
= 1231 1232
* 710 535
+ 1234 1
= 1235 790
imp 1236 80
imp 1110 1237
imp 1238 80
imp 1233 1239
imp 1160 1240
imp 1230 1241
imp 1216 1242
imp 1198 1243
imp 1180 1244
all 1245
all 1246
all 1247
= 753 0
= 118 1169
imp 1249 1250
= 207 789
imp 1252 80
all 1253
imp 1254 80
= 459 789
imp 1256 80
all 1257
imp 1258 80
* 789 1
+ 1260 308
v n14
= 1261 1262
imp 1263 80
all 1264
imp 1265 80
imp 1266 80
imp 1259 1267
imp 1268 80
imp 1255 1269
imp 1270 80
imp 1251 1271
imp 1272 80
= 103 789
imp 1249 1274
= 307 789
imp 1276 80
all 1277
imp 1278 80
+ 1260 118
= 1280 1169
imp 1281 80
all 1282
imp 1283 80
imp 1284 80
imp 1279 1285
imp 1286 80
imp 1255 1287
imp 1288 80
imp 1275 1289
imp 1290 80
imp 1249 256
= 7 1169
imp 1293 80
all 1294
imp 1295 80
* 789 103
+ 1297 1
= 1298 1262
imp 1299 80
imp 1296 1300
imp 1301 80
imp 1302 80
all 1303
imp 1304 80
imp 1255 1305
imp 1306 80
imp 1292 1307
imp 1308 80
imp 1249 257
* 789 17
+ 1311 1
= 1312 1169
imp 1313 80
imp 1296 1314
imp 1315 80
imp 1316 80
all 1317
imp 1318 80
imp 1255 1319
imp 1320 80
imp 1310 1321
imp 1322 80
+ 753 1
= 1324 529
* 753 535
+ 1326 1
+ 1169 789
= 1327 1328
imp 1329 80
imp 1203 1330
imp 1331 80
imp 1325 1332
imp 1255 1333
imp 1323 1334
imp 1309 1335
imp 1291 1336
imp 1273 1337
all 1338
all 1339
all 1340
all 1341
= 118 1262
imp 450 1343
v n15
= 465 1345
imp 1346 80
all 1347
imp 1348 80
imp 1349 80
imp 463 1350
imp 1351 80
imp 458 1352
imp 1353 80
imp 1344 1354
imp 1355 80
= 103 1169
imp 450 1357
= 484 1262
imp 1359 80
all 1360
imp 1361 80
imp 1362 80
imp 483 1363
imp 1364 80
imp 458 1365
imp 1366 80
imp 1358 1367
imp 1368 80
= 502 1345
imp 1370 80
imp 500 1371
imp 1372 80
imp 1373 80
all 1374
imp 1375 80
imp 458 1376
imp 1377 80
imp 496 1378
imp 1379 80
= 516 1262
imp 1381 80
imp 500 1382
imp 1383 80
imp 1384 80
all 1385
imp 1386 80
imp 458 1387
imp 1388 80
imp 514 1389
imp 1390 80
+ 1262 1169
= 537 1392
imp 1393 80
imp 534 1394
imp 1395 80
imp 530 1396
imp 458 1397
imp 1391 1398
imp 1380 1399
imp 1369 1400
imp 1356 1401
all 1402
all 1403
all 1404
all 1405
all 1406
= 118 1345
imp 450 1408
v n16
= 465 1410
imp 1411 80
all 1412
imp 1413 80
imp 1414 80
imp 463 1415
imp 1416 80
imp 458 1417
imp 1418 80
imp 1409 1419
imp 1420 80
= 502 1410
imp 1422 80
imp 500 1423
imp 1424 80
imp 1425 80
all 1426
imp 1427 80
imp 458 1428
imp 1429 80
imp 496 1430
imp 1431 80
+ 1345 454
= 537 1433
imp 1434 80
imp 534 1435
imp 1436 80
imp 530 1437
imp 458 1438
imp 527 1439
imp 1432 1440
imp 495 1441
imp 1421 1442
all 1443
all 1444
all 1445
all 1446
all 1447
all 1448
spec 555 466 565
spec 1449 451 1450
spec 1407 454 1451
spec 1342 118 1452
spec 1248 103 1453
spec 1153 5 1454
spec 1062 1 1455
spec 978 17 1456
mp 907 1457 565
mp 889 1458 565
mp 871 1459 565
mp 630 1460 565
mp 613 1461 565
mp 857 1462 565
mp 830 856 1463
mp 674 823 1464
refl 634
law 1466
subst 653 308 17 1465 1467
subst 637 638 529 652 1468
mp 635 565 1469
intro 1470
gen 1471
mp 632 633 1472
intro 1473
dne 1474
mp 607 565 1475
intro 1476
gen 1477
mp 587 604 1478
intro 1479
dne 1480
mp 571 565 1481
intro 1482
gen 1483
mp 559 565 1484
intro 1485
dne 1486
intro 1487
= 0 103
imp 1489 80
= 2 118
imp 1491 80
all 1492
imp 1493 80
= 0 1
imp 1495 80
imp 1496 211
imp 88 1497
spec 201 0 565
spec 1498 103 1499
spec 88 103 565
mp 1494 1500 1501
refl 0
law 1503
subst 182 0 103 565 1504
mp 561 565 1505
intro 1506
mp 1490 1502 1507
mp 569 1488 1508
mp 564 565 1509
intro 1510
= 570 1
+ 17 0
+ 103 0
= 1514 1
= 103 1
= 1047 1
+ 5 118
+ 17 308
= 1519 25
= 1 5
= 1 118
imp 561 1522
* 118 1
+ 1524 5
= 1525 308
imp 1526 80
all 1527
imp 1528 80
imp 1529 80
imp 266 1530
imp 1531 80
imp 569 1532
imp 1533 80
imp 1523 1534
mp 1523 565 565
intro 1536
intro 1537
mp 1535 565 1538
intro 1539
dne 1540
mp 561 1541 565
refl 1
law 1543
subst 1521 1 118 1542 1544
refl 1518
law 1546
subst 1520 118 1 1545 1547
+ 1 308
= 1047 1549
= 1 17
= 5 308
imp 561 1552
= 160 118
imp 1554 80
all 1555
imp 1556 80
+ 1524 17
= 1558 454
imp 1559 80
all 1560
imp 1561 80
imp 1562 80
imp 1557 1563
imp 1564 80
imp 569 1565
imp 1566 80
imp 1553 1567
mp 1553 565 565
intro 1569
intro 1570
mp 1568 565 1571
intro 1572
dne 1573
mp 561 1574 565
refl 5
law 1576
subst 1551 5 308 1575 1577
refl 971
law 1579
subst 1550 308 5 1578 1580
subst 1517 1518 8 1548 1581
= 17 971
imp 561 1583
= 329 118
imp 1585 80
all 1586
imp 1587 80
+ 1524 103
= 1589 1047
imp 1590 80
all 1591
imp 1592 80
imp 1593 80
imp 1588 1594
imp 1595 80
imp 569 1596
imp 1597 80
imp 1584 1598
mp 1584 565 565
intro 1600
intro 1601
mp 1599 565 1602
intro 1603
dne 1604
mp 561 1605 565
subst 1516 971 8 1582 1606
add0 17
law 1608
subst 1515 17 8 1607 1609
= 570 104
refl 563
law 1612
subst 1611 103 0 565 1613
subst 1512 1513 8 1610 1614
mp 564 565 1615
intro 1616
mp 562 1511 1617
intro 1618
dne 1619
intro 1620
imp 1535 80
imp 1568 80
= 118 0
= 17 454
imp 1624 1625
= 207 308
imp 1627 80
all 1628
imp 1629 80
* 308 1
+ 1631 103
= 1632 451
imp 1633 80
all 1634
imp 1635 80
imp 1636 80
imp 333 1637
imp 1638 80
imp 1630 1639
imp 1640 80
imp 1626 1641
imp 1642 80
= 1 308
imp 1624 1644
+ 1631 5
= 1646 454
imp 1647 80
all 1648
imp 1649 80
imp 1650 80
imp 343 1651
imp 1652 80
imp 1630 1653
imp 1654 80
imp 1645 1655
imp 1656 80
= 528 126
imp 1658 80
all 1659
imp 1660 80
imp 1657 1661
imp 1643 1662
= 5 451
imp 450 1664
= 160 454
imp 1666 80
all 1667
imp 1668 80
+ 464 17
= 1670 466
imp 1671 80
all 1672
imp 1673 80
imp 1674 80
imp 1669 1675
imp 1676 80
imp 458 1677
imp 1678 80
imp 1665 1679
imp 1680 80
= 1 454
imp 450 1682
+ 464 5
= 1684 451
imp 1685 80
all 1686
imp 1687 80
imp 1688 80
imp 534 1689
imp 1690 80
imp 458 1691
imp 1692 80
imp 1683 1693
imp 1694 80
+ 454 1
= 1696 18
imp 1697 80
all 1698
imp 1699 80
imp 1695 1700
imp 1681 1701
all 1702
spec 1703 5 565
spec 1663 1 1704
mp 1623 1705 565
mp 1622 1706 565
mp 560 1621 1707
intro 1708
intro 1709
intro 1710
gen 1711
gen 1712
gen 1713
intro 1714
gen 1715
gen 1716
gen 1717
intro 1718
+ 5 454
s 1720
+ 1721 1
+ 454 454
= 1722 1723
imp 1724 80
all 1725
imp 1726 80
s 18
+ 1728 1
+ 451 5
= 1729 1730
imp 1731 80
all 1732
imp 1733 80
= 160 451
imp 1735 80
all 1736
imp 1737 80
imp 1734 1738
spec 419 1 565
spec 418 308 1740
spec 1739 308 1741
+ 451 451
= 7 1743
imp 1744 80
all 1745
imp 1746 80
= 971 1
+ 1 454
= 1696 1749
spec 15 308 565
spec 1750 1 1751
+ 454 5
= 1 1753
refl 528
law 1755
subst 1754 528 529 565 1756
subst 1748 528 1549 1752 1757
= 119 454
imp 1759 80
all 1760
imp 1761 80
= 528 5
imp 1763 80
all 1764
imp 1765 80
s 1047
+ 1767 1
= 1768 1730
imp 1769 80
all 1770
imp 1771 80
imp 1766 1772
imp 682 1773
+ 451 17
s 1775
+ 1776 1
+ 466 5
= 1777 1778
imp 1779 80
all 1780
imp 1781 80
imp 99 1782
imp 707 1783
all 1784
= 1071 103
imp 1786 80
all 1787
imp 1788 80
+ 466 17
s 1790
+ 1791 1
= 1792 126
imp 1793 80
all 1794
imp 1795 80
imp 99 1796
imp 1789 1797
all 1798
all 1799
spec 435 118 565
spec 1800 308 1801
spec 1785 103 1802
spec 1774 308 1803
mp 474 565 565
intro 1805
intro 1806
mp 476 565 1807
intro 1808
dne 1809
mp 458 1810 565
mp 463 565 565
intro 1812
intro 1813
mp 472 1811 1814
intro 1815
dne 1816
mp 463 1804 1817
= 119 306
imp 1819 80
all 1820
imp 1821 80
= 528 309
imp 1823 80
all 1824
imp 1825 80
= 459 5
imp 1827 80
all 1828
imp 1829 80
imp 1830 1766
imp 1826 1831
= 1696 17
imp 1833 80
all 1834
imp 1835 80
= 1696 5
imp 1837 80
all 1838
imp 1839 80
imp 99 1840
imp 1836 1841
all 1842
spec 116 103 565
spec 1843 219 1844
spec 1832 308 1845
spec 93 103 565
mp 1822 1846 1847
mp 492 565 565
intro 1849
intro 1850
mp 494 565 1851
intro 1852
dne 1853
mp 458 1854 565
mp 483 565 565
intro 1856
intro 1857
mp 490 1855 1858
intro 1859
dne 1860
mp 483 1848 1861
mp 1762 1818 1862
subst 1747 529 1549 1758 1863
mp 1727 1742 1864
mp 534 565 1865
+ 606 51
* 454 1867
+ 1868 5
= 1869 1
* 308 18
+ 1871 528
* 454 606
+ 1873 1753
= 1874 1
+ 1871 529
+ 1873 971
= 1877 1
* 308 17
+ 1879 118
* 308 5
+ 1881 103
+ 1880 1882
+ 501 308
+ 515 118
+ 1884 1885
= 1886 1
+ 451 1882
+ 466 1885
= 1889 1046
imp 608 256
* 451 103
+ 1892 1
= 1893 466
imp 1894 80
imp 617 1895
imp 1896 80
imp 1897 80
all 1898
imp 1899 80
imp 613 1900
imp 1901 80
imp 1891 1902
imp 1903 80
= 1 451
imp 608 1905
+ 661 5
= 1907 466
imp 1908 80
all 1909
imp 1910 80
imp 1911 80
imp 500 1912
imp 1913 80
imp 613 1914
imp 1915 80
imp 1906 1916
imp 1917 80
imp 1918 517
imp 1904 1919
= 1 466
imp 695 1921
= 725 588
imp 1923 80
all 1924
imp 1925 80
imp 1926 80
imp 617 1927
imp 1928 80
imp 701 1929
imp 1930 80
imp 1922 1931
imp 1932 80
imp 1933 620
imp 970 1934
all 1935
= 268 710
imp 1937 80
imp 266 1938
imp 1939 80
imp 1940 80
all 1941
imp 1942 80
imp 262 1943
imp 1944 80
imp 258 1945
imp 1946 80
= 1 588
imp 256 1948
= 384 710
imp 1950 80
all 1951
imp 1952 80
imp 1953 80
imp 241 1954
imp 1955 80
imp 262 1956
imp 1957 80
imp 1949 1958
imp 1959 80
imp 1960 589
imp 1947 1961
all 1962
all 1963
spec 448 454 565
spec 1964 308 1965
spec 1936 5 1966
spec 1920 103 1967
mp 527 1968 565
mp 495 1969 565
refl 1888
law 1971
subst 1890 1882 454 1970 1972
+ 1 1885
= 1886 1974
imp 608 561
* 451 118
+ 1977 1
= 1978 588
imp 1979 80
imp 617 1980
imp 1981 80
imp 1982 80
all 1983
imp 1984 80
imp 613 1985
imp 1986 80
imp 1976 1987
imp 1988 80
imp 608 1921
= 1907 588
imp 1991 80
all 1992
imp 1993 80
imp 1994 80
imp 500 1995
imp 1996 80
imp 613 1997
imp 1998 80
imp 1990 1999
imp 2000 80
imp 2001 503
imp 1989 2002
= 959 710
imp 2004 80
imp 771 2005
imp 2006 80
imp 2007 80
all 2008
imp 2009 80
imp 701 2010
imp 2011 80
imp 957 2012
imp 2013 80
imp 695 1948
= 725 710
imp 2016 80
all 2017
imp 2018 80
imp 2019 80
imp 617 2020
imp 2021 80
imp 701 2022
imp 2023 80
imp 2015 2024
imp 2025 80
= 619 588
imp 2026 2027
imp 2014 2028
all 2029
= 268 753
imp 2031 80
imp 266 2032
imp 2033 80
imp 2034 80
all 2035
imp 2036 80
imp 262 2037
imp 2038 80
imp 258 2039
imp 2040 80
= 1 710
imp 256 2042
= 384 753
imp 2044 80
all 2045
imp 2046 80
imp 2047 80
imp 241 2048
imp 2049 80
imp 262 2050
imp 2051 80
imp 2043 2052
imp 2053 80
= 242 710
imp 2054 2055
imp 2041 2056
all 2057
all 2058
spec 448 451 565
spec 2059 308 2060
spec 2030 17 2061
spec 2003 118 2062
mp 513 2063 565
mp 477 2064 565
refl 1883
law 2066
subst 1975 1880 451 2065 2067
subst 1887 1888 538 1973 2068
* 5 308
* 17 308
+ 2071 570
+ 2070 2072
= 1 1886
+ 2071 118
+ 2070 103
+ 2075 2076
* 103 454
+ 2078 308
* 17 454
+ 2080 118
+ 2079 2081
= 2082 1
+ 2070 570
+ 2071 2084
+ 2080 1
+ 2078 2086
+ 2078 1
+ 2080 2088
= 2087 2089
* 118 451
+ 2091 8
+ 2091 1
+ 5 2093
= 2092 2094
all 2095
spec 34 2071 565
spec 2096 2070 2097
spec 2090 570 2098
+ 118 2076
+ 2071 2100
+ 308 2081
+ 2078 2102
= 2103 2088
= 2102 1
+ 2070 529
+ 2080 971
= 2107 2086
= 528 1549
spec 15 118 565
spec 2109 103 2110
refl 2106
law 2112
subst 2108 529 570 2111 2113
+ 308 2086
+ 2080 528
= 2115 2116
+ 454 8
+ 5 1696
= 2118 2119
all 2120
spec 34 118 565
spec 2121 2070 2122
spec 2117 103 2123
subst 2105 2106 2084 2114 2124
refl 2101
law 2126
subst 2104 2100 2084 2125 2127
+ 2079 1
+ 2078 528
= 2129 2130
+ 2091 5
+ 2132 1
= 2133 2092
all 2134
spec 23 2071 565
spec 2135 118 2136
spec 2131 2076 2137
subst 2083 2101 2085 2128 2138
subst 2083 2085 2073 2099 2139
+ 2075 1882
+ 2079 1885
= 2142 2129
+ 1 118
= 1885 2144
* 1 454
= 464 2146
spec 63 308 565
spec 2147 5 2148
refl 1882
law 2150
subst 2145 1881 2070 2149 2151
refl 2141
law 2153
subst 2143 1882 2076 2152 2154
= 1884 1549
spec 2147 17 2148
refl 1880
law 2158
subst 2156 1879 2071 2157 2159
subst 1975 1880 2075 2160 2067
subst 1887 2141 2077 2155 2161
subst 1887 2077 2073 2140 2162
subst 2074 1883 2073 2163 2067
+ 2070 2071
+ 2165 570
+ 2080 2078
+ 2167 1
= 2168 2089
* 103 451
+ 2170 5
+ 2171 1
+ 2170 8
= 2172 2173
all 2174
spec 23 2070 565
spec 2175 2071 2176
spec 2169 570 2177
+ 2165 529
+ 2167 971
= 2180 2168
refl 2179
law 2182
subst 2181 529 570 2111 2183
+ 1 971
= 1877 2185
= 1873 1
+ 5 17
* 308 2188
* 454 563
= 2190 1
+ 1881 1879
+ 515 501
= 2193 1
+ 2070 1879
+ 2080 501
= 2196 2086
refl 2195
law 2198
subst 2197 1879 2071 2157 2199
+ 1 501
= 2193 2201
refl 2192
law 2203
subst 2202 1881 2070 2149 2204
subst 2194 2195 2165 2200 2205
* 454 25
+ 515 464
= 2207 2208
* 451 8
+ 618 661
= 2210 2211
all 2212
spec 71 308 565
spec 2213 5 2214
spec 2209 17 2215
subst 2191 2192 2165 2206 2216
= 1873 464
+ 1 103
= 104 2219
spec 15 17 565
spec 2220 5 2221
refl 1871
law 2223
subst 2218 18 2188 2222 2224
subst 2187 2189 2165 2217 2225
refl 1876
law 2227
subst 2186 1871 2165 2226 2228
subst 1878 2179 2166 2184 2229
subst 1878 2166 2073 2178 2230
subst 1878 2073 1883 2164 2231
subst 1878 1883 538 2069 2232
+ 1873 1
= 1874 2234
refl 1872
law 2236
subst 2235 528 529 565 2237
subst 1875 1876 538 2233 2238
+ 2071 308
+ 2070 2240
+ 1 2241
= 1 1874
+ 2165 1549
+ 2167 1720
= 2245 1
+ 1 2240
+ 2070 2247
+ 2080 8
+ 5 2086
= 2249 2250
+ 2170 1
+ 5 2252
= 2173 2253
all 2254
spec 34 2070 565
spec 2255 1 2256
spec 2251 2240 2257
+ 2071 1549
+ 2070 2259
+ 2078 1720
+ 2080 2261
= 2262 2086
+ 2078 8
+ 5 2088
= 2264 2265
spec 2096 1 2097
spec 2266 308 2267
refl 2260
law 2269
subst 2263 2259 2247 2268 2270
spec 2169 1549 2177
subst 2246 2260 2248 2271 2272
subst 2246 2248 2242 2258 2273
+ 2165 528
+ 2167 1753
= 2276 2168
refl 2275
law 2278
subst 2277 528 1549 1752 2279
+ 1 1753
= 1874 2281
subst 2282 1871 2165 2226 2237
subst 1875 2275 2244 2280 2283
subst 1875 2244 2242 2274 2284
subst 2243 1872 2242 2285 2237
+ 2241 1
+ 2078 454
+ 2080 2288
+ 2289 5
= 2290 1
+ 2240 1
+ 2070 2292
+ 2288 5
+ 2080 2294
= 2295 2086
= 2294 1
+ 2071 528
+ 2078 1753
= 2299 2088
refl 2298
law 2301
subst 2300 528 1549 1752 2302
+ 2288 1
+ 2078 1696
= 2304 2305
spec 2135 308 2136
spec 2306 1 2307
subst 2297 2298 2259 2303 2308
subst 2297 2259 2247 2268 2309
refl 2293
law 2311
subst 2296 2292 2247 2310 2312
+ 2289 1
+ 2080 2304
= 2314 2315
spec 2175 2240 2176
spec 2316 1 2317
subst 2291 2293 2248 2313 2318
subst 2291 2248 2242 2258 2319
= 1869 13
= 1868 1
+ 51 2188
* 308 2323
+ 51 563
* 454 2325
= 2326 1
+ 308 2165
+ 454 2167
= 2329 1
+ 308 2071
+ 2070 2331
+ 454 2078
+ 2080 2333
= 2334 2086
spec 1750 2071 1751
refl 2332
law 2337
subst 2335 2331 2240 2336 2338
+ 454 2086
+ 2080 1696
= 2340 2341
+ 451 8
+ 5 644
= 2343 2344
all 2345
spec 34 308 565
spec 2346 2070 2347
spec 2342 2071 2348
subst 2330 2332 2241 2339 2349
* 308 51
+ 2351 2189
* 454 51
+ 2353 2190
= 2354 1
+ 308 2189
+ 454 2190
= 2357 1696
refl 2356
law 2359
subst 2358 2189 2165 2217 2360
+ 1 2190
= 2354 2362
spec 53 308 565
refl 2352
law 2365
subst 2363 2351 308 2364 2366
subst 2355 2356 2328 2361 2367
* 454 207
+ 2353 464
= 2369 2370
spec 2213 51 2214
spec 2371 2188 2372
subst 2327 2352 2328 2368 2373
subst 2327 2328 2241 2350 2374
= 1868 464
= 1867 1
+ 2188 51
+ 563 51
= 2379 1
+ 51 17
+ 5 2381
+ 17 207
+ 51 25
= 2383 2384
+ 103 8
+ 5 104
= 2386 2387
all 2388
spec 34 5 565
spec 2389 51 2390
spec 2385 17 2391
+ 17 51
+ 5 2393
+ 103 51
+ 17 2395
= 2396 25
spec 2220 51 2221
refl 2394
law 2399
subst 2397 2393 2381 2398 2400
+ 563 1
+ 17 104
= 2402 2403
= 150 2386
all 2405
spec 23 5 565
spec 2406 17 2407
spec 2404 51 2408
subst 2380 2394 2382 2401 2409
subst 2380 2382 2323 2392 2410
+ 1 51
= 1867 2412
refl 535
law 2414
subst 2413 18 2188 2222 2415
subst 2377 2378 2323 2411 2416
refl 536
law 2418
subst 2376 535 2323 2417 2419
subst 2322 2324 2241 2375 2420
refl 537
law 2422
subst 2321 536 2241 2421 2423
subst 1870 2287 2242 2320 2424
subst 1870 2242 1872 2286 2425
subst 1870 1872 538 2239 2426
mp 539 1866 2427
intro 2428
intro 2429
intro 2430
intro 2431
intro 2432
intro 2433
intro 2434
gen 2435
gen 2436
gen 2437
gen 2438
gen 2439
gen 2440
gen 2441
gen 2442
mp 556 1719 2443
intro 2444
imp 256 80
imp 561 256
+ 334 1
= 2448 308
imp 2449 80
imp 343 2450
imp 2451 80
imp 2452 80
all 2453
imp 2454 80
imp 569 2455
imp 2456 80
imp 2447 2457
imp 2458 80
imp 1622 272
imp 2459 2460
imp 569 2461
imp 1624 257
+ 1879 1
= 2464 454
imp 2465 80
imp 534 2466
imp 2467 80
imp 2468 80
all 2469
imp 2470 80
imp 1630 2471
imp 2472 80
imp 2463 2473
imp 2474 80
imp 1657 349
imp 2475 2476
imp 1630 2477
all 2478
= 268 451
imp 2480 80
imp 266 2481
imp 2482 80
imp 2483 80
all 2484
imp 2485 80
imp 262 2486
imp 2487 80
imp 258 2488
imp 2489 80
imp 256 1682
= 384 451
imp 2492 80
all 2493
imp 2494 80
imp 2495 80
imp 241 2496
imp 2497 80
imp 262 2498
imp 2499 80
imp 2491 2500
imp 2501 80
= 242 454
imp 2503 80
imp 241 2504
imp 2505 80
imp 2502 2506
imp 2490 2507
imp 262 2508
all 2509
all 2510
spec 442 103 565
spec 2511 17 2512
spec 2479 5 2513
spec 2462 1 2514
= 0 17
imp 2516 80
= 2 103
imp 2518 80
all 2519
imp 2520 80
spec 1498 17 1499
spec 88 17 565
mp 2521 2522 2523
subst 182 0 17 565 1504
mp 256 565 2525
intro 2526
mp 2517 2524 2527
mp 262 2515 2528
mp 279 2529 565
mp 395 2530 565
mp 243 565 565
intro 2532
intro 2533
mp 245 2531 2534
intro 2535
dne 2536
mp 243 565 2537
intro 2538
+ 267 5
= 2540 1
mp 383 565 565
intro 2542
intro 2543
mp 394 565 2544
intro 2545
dne 2546
mp 256 2547 565
spec 3 1 565
= 2540 13
= 267 1
* 0 5
spec 49 5 565
* 1 17
= 267 2554
refl 66
law 2556
subst 2555 17 0 565 2557
subst 2551 2552 0 2553 2558
refl 242
law 2560
subst 2550 66 0 2559 2561
subst 2541 2 1 2549 2562
subst 2541 1 103 2548 2563
mp 243 565 2564
intro 2565
mp 2446 2539 2566
intro 2567
dne 2568
intro 2569
intro 2570
gen 2571
gen 2572
gen 2573
gen 2574
mp 449 2445 2575
intro 2576
mp 276 565 565
intro 2578
intro 2579
mp 278 565 2580
intro 2581
dne 2582
mp 262 2583 565
= 2540 118
imp 2585 80
imp 1557 2586
imp 2587 80
= 1558 308
imp 2589 80
all 2590
imp 2591 80
imp 2592 80
imp 1557 2593
imp 2594 80
imp 333 2590
imp 2596 80
* 308 118
+ 2598 1
= 2599 454
imp 2600 80
imp 534 2601
imp 2602 80
= 5 17
imp 2604 80
imp 1516 2605
= 160 308
imp 2607 80
all 2608
imp 2609 80
+ 334 5
= 2611 308
imp 2612 80
imp 2610 2613
imp 2614 80
= 329 454
imp 2616 80
all 2617
imp 2618 80
+ 2598 17
= 2620 454
imp 2621 80
imp 2619 2622
imp 2623 80
+ 1881 1
= 2625 454
imp 2626 80
imp 534 2627
imp 2628 80
= 118 5
imp 2630 352
imp 2631 80
imp 2629 2632
imp 2624 2633
* 454 308
+ 2635 103
= 2636 451
imp 2637 80
imp 877 2638
imp 2639 80
= 574 451
imp 2641 80
imp 500 2642
imp 2643 80
= 308 5
imp 1516 80
imp 2645 2646
imp 2647 80
imp 2644 2648
imp 2640 2649
all 2650
= 329 466
imp 2652 80
all 2653
imp 2654 80
* 451 454
+ 2656 17
= 2657 466
imp 2658 80
imp 2655 2659
imp 2660 80
= 454 5
imp 2662 352
imp 2663 80
imp 623 2664
imp 2661 2665
all 2666
all 2667
= 329 588
imp 2669 80
all 2670
imp 2671 80
+ 944 17
= 2673 588
imp 2674 80
imp 2672 2675
imp 2676 80
= 839 588
imp 2678 80
imp 771 2679
imp 2680 80
imp 2681 354
imp 2677 2682
all 2683
all 2684
all 2685
= 335 710
imp 2687 80
imp 333 2688
imp 2689 80
= 345 710
imp 2691 80
imp 343 2692
imp 2693 80
imp 2694 354
imp 2690 2695
all 2696
all 2697
all 2698
all 2699
spec 361 308 565
spec 2700 118 2701
spec 2686 103 2702
spec 2668 5 2703
spec 2651 1 2704
spec 2634 17 2705
mp 2615 2706 565
mp 2597 2707 565
mp 2604 565 565
intro 2709
intro 2710
mp 2606 2708 2711
intro 2712
dne 2713
subst 2603 5 17 2714 565
intro 2715
mp 333 565 565
mp 2589 2717 565
intro 2718
mp 2597 2716 2719
mp 339 565 2720
intro 2721
gen 2722
mp 2591 565 2723
intro 2724
dne 2725
intro 2726
mp 2592 565 565
intro 2728
intro 2729
mp 2594 565 2730
intro 2731
dne 2732
mp 2592 2727 2733
intro 2734
mp 1557 565 565
intro 2736
intro 2737
mp 2594 565 2738
intro 2739
dne 2740
mp 1557 2735 2741
intro 2742
= 5 118
imp 561 2744
imp 569 2595
imp 2746 80
imp 2745 2747
mp 2746 565 565
intro 2749
intro 2750
mp 2748 565 2751
intro 2752
dne 2753
mp 569 2754 565
mp 2595 2743 2755
intro 2756
mp 269 565 565
intro 2758
intro 2759
mp 271 565 2760
intro 2761
dne 2762
mp 269 2757 2763
intro 2764
mp 266 565 565
intro 2766
intro 2767
mp 271 565 2768
intro 2769
dne 2770
mp 266 2765 2771
intro 2772
mp 272 2773 565
mp 2588 565 2774
intro 2775
gen 2776
mp 274 2584 2777
intro 2778
dne 2779
intro 2780
intro 2781
intro 2782
gen 2783
gen 2784
gen 2785
gen 2786
mp 443 2577 2787
intro 2788
+ 306 17
+ 2790 1
= 2791 126
imp 2792 80
all 2793
imp 2794 80
= 426 2790
imp 2796 80
all 2797
imp 2798 80
+ 308 103
s 2800
+ 2801 1
+ 309 103
= 2802 2803
imp 2804 80
all 2805
imp 2806 80
+ 2803 1
= 2808 5
imp 2809 80
all 2810
imp 2811 80
= 2802 5
imp 2813 80
all 2814
imp 2815 80
imp 2812 2816
imp 2807 2817
+ 454 118
s 2819
+ 2820 1
= 2821 17
imp 2822 80
all 2823
imp 2824 80
= 2821 5
imp 2826 80
all 2827
imp 2828 80
imp 99 2829
imp 2825 2830
all 2831
+ 219 5
spec 116 407 565
spec 2832 2833 2834
spec 2818 25 2835
= 407 2833
= 425 1
imp 2838 2816
spec 101 407 565
spec 2839 2833 2840
= 1 2790
s 119
= 307 2843
spec 11 103 565
spec 2844 5 2845
refl 2833
law 2847
subst 2842 2833 407 2846 2848
mp 2837 2841 2849
mp 2799 2836 2850
= 459 118
imp 2852 80
all 2853
imp 2854 80
+ 118 5
= 2808 2856
imp 2857 80
all 2858
imp 2859 80
imp 112 2860
imp 2855 2861
= 678 308
imp 2863 80
all 2864
imp 2865 80
+ 677 17
+ 2867 1
+ 308 5
= 2868 2869
imp 2870 80
all 2871
imp 2872 80
imp 99 2873
imp 2866 2874
all 2875
= 703 103
imp 2877 80
all 2878
imp 2879 80
+ 702 17
+ 2881 1
= 2882 126
imp 2883 80
all 2884
imp 2885 80
imp 99 2886
imp 2880 2887
all 2888
all 2889
spec 135 219 565
spec 2890 17 2891
spec 2876 5 2892
spec 2862 1 2893
mp 424 2894 565
mp 99 2895 565
mp 2795 2851 2896
intro 2897
intro 2898
gen 2899
gen 2900
gen 2901
gen 2902
mp 436 2789 2903
intro 2904
+ 2833 1
= 2906 18
imp 2907 80
all 2908
imp 2909 80
+ 306 5
+ 2911 1
= 2912 126
imp 2913 80
all 2914
imp 2915 80
imp 2916 424
+ 309 5
+ 2918 1
= 2919 18
imp 2920 80
all 2921
imp 2922 80
= 459 17
imp 2924 80
all 2925
imp 2926 80
imp 2923 2927
all 2928
spec 157 159 565
spec 2929 5 2930
spec 2917 1 2931
= 2906 407
imp 2933 80
all 2934
imp 2935 80
= 2791 425
imp 2937 80
all 2938
imp 2939 80
= 426 5
imp 2941 80
all 2942
imp 2943 80
= 2791 5
imp 2945 80
all 2946
imp 2947 80
imp 2944 2948
imp 2940 2949
= 2808 17
imp 2951 80
all 2952
imp 2953 80
imp 99 2812
imp 2954 2955
all 2956
s 25
spec 116 160 565
spec 2957 2958 2959
spec 2950 8 2960
= 160 2958
= 2833 1
imp 2963 2948
spec 101 160 565
spec 2964 2958 2965
s 104
= 329 2967
spec 11 17 565
spec 2968 1 2969
mp 2962 2966 2970
mp 2936 2961 2971
mp 412 2972 565
mp 2910 2932 2973
intro 2974
gen 2975
gen 2976
gen 2977
mp 420 2905 2978
intro 2979
imp 211 1496
spec 180 0 565
spec 2981 17 2982
= 207 159
imp 2984 80
all 2985
imp 2986 80
imp 177 211
imp 2987 2988
imp 99 211
imp 289 2990
all 2991
spec 116 51 565
spec 2992 184 2993
spec 2989 17 2994
imp 88 217
spec 166 0 565
spec 2996 1 2997
spec 88 1 565
mp 88 2998 2999
mp 217 2995 3000
mp 241 565 565
intro 3002
intro 3003
mp 245 565 3004
intro 3005
dne 3006
mp 241 3001 3007
mp 262 2983 3008
refl 17
law 3010
subst 382 17 0 565 3011
mp 2516 3009 3012
intro 3013
dne 3014
intro 3015
mp 383 565 3016
mp 241 565 3007
spec 386 5 565
mp 245 565 2534
intro 3020
dne 3021
mp 243 3019 3022
intro 3023
mp 388 3018 3024
intro 3025
intro 3026
mp 392 3017 3027
intro 3028
intro 3029
gen 3030
gen 3031
gen 3032
gen 3033
mp 406 2980 3034
intro 3035
imp 1588 372
imp 3037 80
= 103 17
imp 3039 80
imp 95 3040
= 307 308
imp 3042 80
all 3043
imp 3044 80
+ 344 103
= 3046 308
imp 3047 80
imp 3045 3048
imp 3049 80
= 1880 454
imp 3051 80
imp 463 3052
imp 3053 80
= 118 1
imp 3055 80
imp 37 3056
imp 3057 80
imp 2629 3058
imp 3054 3059
= 1884 451
imp 3061 80
imp 682 3062
imp 3063 80
= 308 1
imp 3065 80
imp 350 3066
imp 3067 80
imp 2644 3068
imp 3064 3069
all 3070
+ 1977 17
= 3072 466
imp 3073 80
imp 2655 3074
imp 3075 80
imp 623 2632
imp 3076 3077
all 3078
all 3079
spec 2686 5 2702
spec 3080 103 3081
spec 3071 1 3082
spec 3060 17 3083
mp 3050 3084 565
mp 2597 3085 565
mp 3039 565 565
intro 3087
intro 3088
mp 3041 3086 3089
intro 3090
dne 3091
intro 3092
mp 2597 3093 2719
mp 3039 565 3094
intro 3095
gen 3096
mp 2591 565 3097
intro 3098
dne 3099
intro 3100
mp 2592 3101 2733
intro 3102
mp 1557 3103 2741
intro 3104
mp 569 2754 1508
mp 2595 3105 3106
intro 3107
mp 1588 565 565
mp 371 3109 565
intro 3110
mp 3038 3108 3111
mp 37 565 3112
intro 3113
gen 3114
mp 373 565 3115
intro 3116
dne 3117
intro 3118
mp 374 565 565
intro 3120
intro 3121
mp 376 565 3122
intro 3123
dne 3124
mp 374 3119 3125
intro 3126
mp 368 565 565
intro 3128
intro 3129
mp 376 565 3130
intro 3131
dne 3132
mp 368 3127 3133
intro 3134
mp 378 565 565
intro 3136
intro 3137
mp 380 565 3138
intro 3139
dne 3140
mp 262 3141 2528
mp 377 3135 3142
mp 95 565 3143
intro 3144
subst 1521 1 103 2548 1544
mp 364 565 565
intro 3147
intro 3148
mp 380 565 3149
intro 3150
dne 3151
mp 256 3152 565
subst 351 103 1 3146 3153
mp 95 565 3154
intro 3155
mp 2446 3145 3156
intro 3157
dne 3158
intro 3159
intro 3160
gen 3161
gen 3162
gen 3163
gen 3164
mp 401 3036 3165
intro 3166
= 308 184
imp 3168 80
all 3169
spec 212 118 565
= 207 219
imp 3172 80
all 3173
imp 3174 80
= 207 306
imp 3176 80
all 3177
imp 3178 80
= 307 5
imp 3180 80
all 3181
imp 3182 80
imp 3183 211
imp 3179 3184
spec 2992 159 2993
spec 3185 118 3186
spec 2996 17 2997
mp 2521 3188 2523
mp 3175 3187 3189
intro 2717
intro 3191
mp 338 565 3192
intro 3193
dne 3194
mp 333 3190 3195
mp 1630 3171 3196
= 118 17
imp 350 80
imp 3198 3199
imp 3200 80
= 307 6
imp 3202 80
all 3203
imp 3204 80
* 184 118
+ 3206 103
= 3207 454
imp 3208 80
imp 3205 3209
imp 3210 80
* 184 17
+ 3212 5
= 3213 454
imp 3214 80
imp 164 3215
imp 3216 80
= 104 308
imp 3218 80
all 3219
imp 3220 80
= 528 103
imp 3222 80
all 3223
imp 3224 80
= 8 454
imp 3226 80
all 3227
imp 3228 80
imp 3229 3065
imp 1840 3230
spec 205 118 565
spec 3231 17 3232
= 329 159
imp 3234 80
all 3235
imp 3236 80
* 6 103
+ 3238 17
= 3239 451
+ 55 118
= 3241 451
= 8 118
imp 3243 80
all 3244
imp 3245 80
imp 3242 3246
imp 3240 3247
imp 3237 3248
= 307 219
imp 3250 80
all 3251
imp 3252 80
* 159 5
+ 3254 103
= 3255 466
* 159 1
+ 3257 308
= 3258 466
imp 3259 195
imp 3256 3260
imp 3253 3261
all 3262
= 459 306
imp 3264 80
all 3265
imp 3266 80
* 219 5
+ 3268 118
= 3269 588
+ 224 17
= 3271 588
imp 3272 195
imp 3270 3273
imp 3267 3274
all 3275
all 3276
= 315 710
= 318 710
imp 3279 195
imp 3278 3280
imp 313 3281
all 3282
all 3283
all 3284
= 315 753
= 318 753
imp 3287 195
imp 3286 3288
imp 313 3289
all 3290
all 3291
all 3292
all 3293
spec 327 454 565
spec 3294 1 3295
spec 3285 5 3296
spec 3277 103 3297
spec 3263 17 3298
spec 3249 118 3299
mp 164 3300 565
mp 3214 3301 565
mp 3208 3302 565
mp 3225 3233 3303
= 459 159
imp 3305 80
all 3306
imp 3307 80
* 6 308
+ 3309 118
= 3310 451
+ 55 17
= 3312 451
imp 3313 3229
imp 3311 3314
imp 3308 3315
= 678 219
imp 3317 80
all 3318
imp 3319 80
+ 3254 308
= 3321 466
+ 3257 103
= 3323 466
imp 3324 195
imp 3322 3325
imp 3320 3326
all 3327
= 703 306
imp 3329 80
all 3330
imp 3331 80
+ 3268 454
= 3333 588
imp 3334 3273
imp 3332 3335
all 3336
all 3337
spec 3285 103 3296
spec 3338 5 3339
spec 3328 118 3340
spec 3316 17 3341
mp 3205 3342 565
mp 3208 3343 565
mp 3214 3344 565
mp 3221 3304 3345
mp 3198 565 3346
+ 3206 5
= 3207 3348
= 2144 42
imp 3350 3198
= 1549 13
imp 3352 2645
all 3353
spec 46 103 565
spec 3354 5 3355
spec 3351 3206 3356
= 3310 1
= 451 1
= 3239 3312
refl 118
law 3361
subst 1644 118 17 3346 3362
refl 3213
law 3364
subst 3360 17 118 3363 3365
= 1 3239
subst 3367 3213 454 565 3365
subst 3359 3213 3348 3366 3368
subst 3358 454 3348 3369 565
mp 3349 3357 3370
mp 350 3347 3371
intro 3372
intro 3373
mp 3214 565 565
intro 3375
intro 3376
mp 3216 565 3377
intro 3378
dne 3379
mp 3214 3374 3380
intro 3381
mp 164 565 565
intro 3383
intro 3384
mp 3216 565 3385
intro 3386
dne 3387
mp 164 3382 3388
intro 3389
= 329 5
imp 3391 80
all 3392
imp 3393 80
* 1 103
+ 3395 17
= 3396 451
imp 3397 80
imp 3394 3398
imp 3399 80
subst 3400 308 184 565 565
mp 3217 3390 3401
intro 3402
mp 3208 565 565
intro 3404
intro 3405
mp 3210 565 3406
intro 3407
dne 3408
mp 3208 3403 3409
intro 3410
mp 3205 565 565
intro 3412
intro 3413
mp 3210 565 3414
intro 3415
dne 3416
mp 3205 3411 3417
intro 3418
* 1 308
+ 3420 118
= 3421 451
imp 3422 80
imp 1830 3423
imp 3424 80
subst 3425 308 184 565 565
mp 3211 3419 3426
mp 3201 565 3427
intro 3428
gen 3429
mp 3170 3197 3430
intro 3431
dne 3432
intro 3433
intro 3434
gen 3435
gen 3436
gen 3437
gen 3438
gen 3439
gen 3440
mp 362 3167 3441
intro 3442
* 309 17
+ 3444 118
s 3445
+ 3446 1
= 3447 3445
imp 3448 80
all 3449
imp 3450 80
spec 172 315 565
* 309 5
+ 3453 103
+ 3454 1
= 3455 3445
imp 3456 80
all 3457
imp 3458 80
= 3447 3454
imp 3460 80
all 3461
imp 3462 80
* 677 103
+ 3464 308
s 3465
+ 3466 1
* 677 17
+ 3468 118
= 3467 3469
imp 3470 80
all 3471
imp 3472 80
+ 3469 1
= 3474 5
imp 3475 80
all 3476
imp 3477 80
= 3467 5
imp 3479 80
all 3480
imp 3481 80
imp 3478 3482
imp 3473 3483
* 702 118
+ 3485 454
s 3486
+ 3487 1
= 3488 17
imp 3489 80
all 3490
imp 3491 80
= 3488 5
imp 3493 80
all 3494
imp 3495 80
imp 99 3496
imp 3492 3497
all 3498
s 315
spec 116 3500 565
spec 3499 318 3501
spec 3484 315 3502
+ 3444 309
+ 3504 1
= 3505 3454
imp 3506 80
all 3507
imp 3508 80
= 3447 3504
imp 3510 80
all 3511
imp 3512 80
+ 3464 677
= 3467 3514
imp 3515 80
all 3516
imp 3517 80
+ 3514 1
= 3519 5
imp 3520 80
all 3521
imp 3522 80
imp 3523 3482
imp 3518 3524
+ 314 306
spec 3499 3526 3501
spec 3525 318 3527
+ 3444 306
+ 3529 1
= 3530 3504
imp 3531 80
all 3532
imp 3533 80
= 3447 3529
imp 3535 80
all 3536
imp 3537 80
+ 3464 309
= 3467 3539
imp 3540 80
all 3541
imp 3542 80
+ 3539 1
= 3544 5
imp 3545 80
all 3546
imp 3547 80
imp 3548 3482
imp 3543 3549
+ 314 219
spec 3499 3551 3501
spec 3550 3526 3552
= 3500 3551
= 3446 1
imp 3555 3482
spec 101 3500 565
spec 3556 3551 3557
= 1 3529
addS 314 103
law 3560
refl 3551
law 3562
subst 3559 3551 3500 3561 3563
mp 3554 3558 3564
mp 3538 3553 3565
+ 3444 1
= 3567 3444
imp 3568 80
all 3569
imp 3570 80
+ 3464 1
= 3572 3464
imp 3573 80
all 3574
imp 3575 80
+ 3464 5
= 3544 3577
imp 3578 80
all 3579
imp 3580 80
imp 1830 3581
imp 3576 3582
+ 3485 1
= 3584 3485
imp 3585 80
all 3586
imp 3587 80
+ 3485 17
+ 3589 1
+ 3485 5
= 3590 3591
imp 3592 80
all 3593
imp 3594 80
imp 99 3595
imp 3588 3596
all 3597
* 1070 308
+ 3599 1
= 3600 103
imp 3601 80
all 3602
imp 3603 80
+ 3599 17
+ 3605 1
= 3606 126
imp 3607 80
all 3608
imp 3609 80
imp 99 3610
imp 3604 3611
all 3612
all 3613
spec 135 314 565
spec 3614 314 3615
spec 3598 219 3616
spec 3583 306 3617
spec 83 314 565
mp 3571 3618 3619
mp 313 3620 565
mp 3534 3566 3621
mp 3513 3528 3622
+ 3453 1
= 3624 3454
imp 3625 80
all 3626
imp 3627 80
= 3505 3453
imp 3629 80
all 3630
imp 3631 80
= 3519 3468
imp 3633 80
all 3634
imp 3635 80
+ 3468 1
= 3637 5
imp 3638 80
all 3639
imp 3640 80
imp 3641 3523
imp 3636 3642
+ 3485 702
+ 3644 1
= 3645 17
imp 3646 80
all 3647
imp 3648 80
= 3645 5
imp 3650 80
all 3651
imp 3652 80
imp 99 3653
imp 3649 3654
all 3655
spec 116 3526 565
spec 3656 317 3657
spec 3643 318 3658
* 309 159
+ 3660 1
= 3661 3453
imp 3662 80
all 3663
imp 3664 80
= 3505 3660
imp 3666 80
all 3667
imp 3668 80
* 677 219
= 3519 3670
imp 3671 80
all 3672
imp 3673 80
+ 3670 1
= 3675 5
imp 3676 80
all 3677
imp 3678 80
imp 3679 3523
imp 3674 3680
* 306 6
spec 3656 3682 3657
spec 3681 317 3683
= 3526 3682
= 3504 1
imp 3686 3523
spec 101 3526 565
spec 3687 3682 3688
= 1 3660
mulS 306 5
law 3691
refl 3682
law 3693
subst 3690 3682 3526 3692 3694
mp 3685 3689 3695
mp 3669 3684 3696
= 459 309
imp 3698 80
all 3699
imp 3700 80
= 678 677
imp 3702 80
all 3703
imp 3704 80
* 677 5
= 3675 3706
imp 3707 80
all 3708
imp 3709 80
imp 3394 3710
imp 3705 3711
= 703 702
imp 3713 80
all 3714
imp 3715 80
* 702 17
+ 3717 1
* 702 5
= 3718 3719
imp 3720 80
all 3721
imp 3722 80
imp 99 3723
imp 3716 3724
all 3725
* 1070 17
+ 3727 1
= 3728 139
imp 3729 80
all 3730
imp 3731 80
imp 99 3732
imp 1789 3733
all 3734
all 3735
spec 148 306 565
spec 3736 306 3737
spec 3726 6 3738
spec 3712 1 3739
spec 83 306 565
mp 3701 3740 3741
mp 177 3742 565
mp 3665 3697 3743
mp 3632 3659 3744
= 318 318
spec 3626 17 565
refl 318
law 3748
mp 3746 3747 3749
intro 3750
mp 3628 3745 3751
mp 3509 3623 3752
mp 3463 3503 3753
= 318 315
= 3454 1
imp 3756 3478
spec 101 318 565
spec 3757 315 3758
= 1 3445
refl 315
law 3761
subst 3760 315 308 565 3762
subst 3756 308 315 3763 565
mp 3755 3759 3764
mp 3459 3754 3765
mp 3451 3452 3766
intro 3767
imp 195 80
spec 304 1 565
spec 303 5 3770
mp 3769 3771 565
mp 177 3768 3772
intro 3773
dne 3774
intro 3775
intro 3776
intro 3777
gen 3778
gen 3779
gen 3780
gen 3781
gen 3782
gen 3783
mp 328 3443 3784
intro 3785
imp 1521 80
spec 201 1 565
spec 200 5 3788
imp 112 80
= 8 103
imp 3791 80
all 3792
imp 3793 80
imp 3790 3794
spec 197 5 565
spec 3795 1 3796
mp 191 3797 565
mp 195 3789 3798
imp 351 112
spec 101 5 565
spec 3800 1 3801
subst 1521 1 5 565 1544
mp 95 3802 3803
mp 99 565 3804
intro 3805
mp 3787 3799 3806
intro 3807
gen 3808
gen 3809
mp 305 3786 3810
intro 3811
= 242 118
imp 3813 80
imp 241 3814
imp 3815 80
imp 3816 80
all 3817
imp 3818 80
imp 3819 80
all 3820
imp 3821 80
imp 211 3822
spec 254 5 565
spec 3823 1 3824
spec 1498 1 1499
mp 88 3826 2999
subst 182 0 1 565 1504
mp 182 565 3828
intro 3829
mp 1496 3827 3830
mp 211 3825 3831
imp 256 182
+ 139 1
= 3834 118
imp 3835 80
imp 266 3836
imp 3837 80
imp 3838 80
all 3839
imp 3840 80
imp 262 3841
imp 3842 80
imp 3833 3843
imp 3844 80
imp 3845 80
all 3846
imp 3847 80
imp 561 182
imp 349 80
all 3850
imp 3851 80
imp 569 3852
imp 3853 80
imp 3849 3854
imp 3855 80
imp 3856 80
all 3857
imp 3858 80
spec 3857 5 565
imp 272 2459
imp 349 2475
all 3862
imp 2506 2490
all 3864
all 3865
spec 283 103 565
spec 3866 17 3867
spec 3863 5 3868
spec 3861 1 3869
mp 246 3870 565
mp 279 3860 3871
intro 3872
mp 3859 565 3873
intro 3874
gen 3875
mp 248 565 3876
intro 3877
dne 3878
mp 3848 565 3879
intro 3880
gen 3881
mp 251 3832 3882
intro 3883
dne 3884
mp 296 565 3885
intro 3886
= 0 0
imp 182 3888
* 5 0
+ 3890 1
= 3891 17
imp 3892 80
imp 302 3893
imp 3894 80
imp 3895 80
all 3896
imp 3897 80
imp 211 3898
imp 3899 80
imp 3889 3900
imp 3901 80
spec 294 0 565
intro 1504
mp 3889 565 3904
spec 2981 1 2982
mp 211 3906 565
subst 1521 1 0 565 1544
mp 1495 3907 3908
intro 3909
dne 3910
intro 3911
mp 3899 3905 3912
intro 3913
mp 3902 3903 3914
intro 3915
mp 296 565 3916
intro 3917
mp 183 3887 3918
intro 3919
dne 3920
gen 3921
gen 3922
mp 298 3812 3923
intro 3924
mp 258 565 3016
spec 273 1 565
mp 246 3927 565
intro 3928
intro 3929
mp 276 3926 3930
intro 3931
intro 3932
gen 3933
gen 3934
gen 3935
gen 3936
mp 284 3925 3937
intro 3938
spec 212 1 565
mp 211 3940 565
imp 3841 80
all 3942
imp 3943 80
= 242 308
imp 3945 80
imp 241 3946
imp 3947 80
imp 3948 80
all 3949
imp 3950 80
imp 3951 80
all 3952
imp 3953 80
subst 1551 5 184 565 1577
= 7 159
imp 3956 80
all 3957
imp 3958 80
+ 3257 5
= 3960 118
imp 3961 80
all 3962
imp 3963 80
imp 3964 80
imp 3959 3965
imp 3966 80
imp 3967 80
all 3968
spec 236 1 565
spec 235 17 3970
= 7 306
imp 3972 80
all 3973
imp 3974 80
+ 3268 1
= 3976 308
imp 3977 80
imp 3975 3978
imp 3979 80
imp 3980 80
all 3981
imp 3982 80
imp 3983 80
all 3984
imp 3985 80
= 7 309
imp 3987 80
all 3988
imp 3989 80
+ 314 1
= 3991 454
imp 3992 80
imp 3990 3993
imp 3994 80
imp 3995 80
all 3996
imp 3997 80
imp 3998 80
all 3999
imp 4000 80
spec 3999 1 565
= 160 219
imp 4003 80
all 4004
imp 4005 80
imp 4006 3962
imp 4007 80
spec 3981 5 565
mp 4006 565 565
mp 3961 4010 565
intro 4011
mp 4008 4009 4012
intro 4013
mp 3983 4002 4014
intro 4015
mp 4001 565 4016
intro 4017
gen 4018
mp 3963 565 4019
intro 4020
dne 4021
intro 4022
mp 3964 565 565
intro 4024
intro 4025
mp 3966 565 4026
intro 4027
dne 4028
mp 3964 4023 4029
intro 4030
mp 3959 565 565
intro 4032
intro 4033
mp 3966 565 4034
intro 4035
dne 4036
mp 3959 4031 4037
intro 4038
mp 3967 4039 565
mp 3986 565 4040
intro 4041
gen 4042
mp 3969 3971 4043
intro 4044
dne 4045
subst 3954 184 5 3955 4046
mp 3944 565 4047
intro 4048
gen 4049
mp 187 3941 4050
intro 4051
dne 4052
intro 4053
gen 4054
gen 4055
mp 255 3939 4056
intro 4057
= 225 159
imp 4059 80
all 4060
imp 4061 80
imp 4062 80
imp 223 4063
imp 4064 80
imp 4065 80
all 4066
imp 4067 80
imp 235 4068
all 4069
= 3960 0
imp 4071 80
all 4072
imp 4073 80
imp 4074 80
imp 3959 4075
imp 4076 80
imp 4077 80
all 4078
imp 4079 80
ind 235
+ 55 0
= 4082 0
imp 4083 80
all 4084
imp 4085 80
imp 4086 80
imp 217 4087
imp 4088 80
spec 4078 0 565
spec 217 1 565
mp 217 565 4091
* 184 0
+ 4093 0
= 4094 0
spec 4084 0 565
* 6 0
+ 4097 0
= 4098 1
mul0 184
law 4100
add0 4093
law 4102
subst 4099 4093 0 4101 4103
mp 4095 4096 4104
intro 4105
mp 4086 4092 4106
intro 4107
mp 4089 4090 4108
intro 4109
mp 4080 4081 4110
+ 317 5
= 4112 219
imp 4113 80
all 4114
imp 4115 80
imp 4116 80
imp 3975 4117
imp 4118 80
imp 4119 80
all 4120
imp 4121 80
mp 229 565 565
intro 4123
intro 4124
mp 231 565 4125
intro 4126
dne 4127
* 309 1
+ 4129 5
= 4130 306
imp 4131 80
all 4132
imp 4133 80
imp 4134 80
imp 3990 4135
imp 4136 80
imp 4137 80
all 4138
imp 4139 80
= 6 219
imp 4141 80
s 159
+ 4143 1
= 4144 306
imp 4145 80
all 4146
imp 4147 80
+ 317 159
= 4149 219
imp 4150 80
all 4151
imp 4152 80
imp 4153 80
imp 4148 4154
imp 4155 80
spec 4138 6 565
= 160 306
imp 4158 80
all 4159
imp 4160 80
= 159 1
imp 4162 80
s 219
+ 4164 1
= 4165 5
imp 4166 80
all 4167
imp 4168 80
imp 4163 4169
imp 3394 4170
spec 201 6 565
spec 4171 219 4172
mp 4161 4173 565
mp 4142 4174 565
mp 4148 565 4175
+ 224 6
= 4177 159
spec 4151 1 565
+ 314 159
= 4180 1
s 225
+ 314 17
s 4183
= 4184 184
refl 4182
law 4186
subst 4185 225 17 565 4187
addS 224 5
law 4189
subst 4181 4182 159 4188 4190
mp 4178 4179 4191
intro 4192
mp 4153 4176 4193
intro 4194
mp 4156 4157 4195
intro 4196
mp 4140 565 4197
intro 4198
+ 317 0
= 4200 219
imp 4201 80
all 4202
imp 4203 80
imp 4204 80
imp 3179 4205
imp 4206 80
spec 4138 0 565
spec 217 103 565
mp 3179 565 4209
* 219 184
+ 4211 0
= 4212 159
spec 4202 184 565
+ 3682 0
= 4215 1
+ 224 219
= 3526 1
+ 61 1
+ 61 159
= 4219 4220
= 1 306
= 1 159
refl 6
law 4224
subst 4223 6 219 565 4225
refl 219
law 4227
subst 4222 219 6 4226 4228
+ 55 6
refl 4230
law 4231
subst 4221 6 219 4229 4232
subst 4218 4177 159 4191 4233
mulS 219 1
law 4235
add0 4211
law 4237
subst 4216 4211 4217 4236 4238
subst 4216 4217 159 4234 4239
mp 4213 4214 4240
intro 4241
mp 4204 4210 4242
intro 4243
mp 4207 4208 4244
intro 4245
mp 4140 565 4246
intro 4247
mp 4142 4199 4248
intro 4249
dne 4250
mp 4140 565 4251
intro 4252
gen 4253
mp 228 4128 4254
intro 4255
dne 4256
intro 4257
mp 223 565 565
intro 4259
intro 4260
mp 231 565 4261
intro 4262
dne 4263
mp 223 4258 4264
mp 4122 565 4265
intro 4266
gen 4267
mp 234 565 4268
intro 4269
dne 4270
intro 4271
gen 4272
mp 4070 4111 4273
gen 4274
mp 237 4058 4275
intro 4276
gen 3000
mp 218 4277 4278
intro 4279
spec 189 1 565
mp 183 4281 3910
intro 4282
gen 4283
mp 213 4280 4284
intro 4285
= 160 17
imp 4287 80
all 4288
imp 4289 80
spec 172 5 565
imp 99 3394
imp 416 4292
= 307 17
imp 4294 80
all 4295
imp 4296 80
imp 99 3183
imp 4297 4298
all 4299
spec 116 6 565
spec 4300 1 4301
spec 4293 5 4302
imp 352 3394
imp 112 4304
spec 201 5 565
spec 4305 1 4306
mp 99 4307 565
mp 178 4308 565
mp 177 4303 4309
mp 195 4310 565
mp 4290 4291 4311
intro 4312
dne 4313
intro 4314
intro 4315
gen 4316
gen 4317
mp 206 4286 4318
intro 4319
mp 183 4281 565
spec 422 1 565
= 2911 1
= 1 124
refl 126
law 4325
subst 4324 126 17 565 4326
subst 382 17 126 4327 3011
= 2911 119
+ 51 2219
+ 103 184
+ 118 6
= 1 4332
= 4332 1
+ 103 207
+ 51 5
+ 118 4336
= 4337 1
+ 51 104
+ 51 2856
= 4340 207
= 119 2144
spec 15 103 565
spec 4342 1 4343
refl 4339
law 4345
subst 4341 104 2219 4344 4346
+ 118 207
+ 51 119
= 4348 4349
+ 308 8
+ 5 528
= 4351 4352
all 4353
spec 34 103 565
spec 4354 51 4355
spec 4350 1 4356
subst 4338 4339 4330 4347 4357
= 4332 119
= 6 1
spec 15 1 565
spec 14 51 4361
+ 5 51
= 1 4363
= 4363 1
+ 1 0
s 4366
+ 5 0
s 4368
= 4369 184
add0 1
law 4371
refl 4367
law 4373
subst 4370 4366 1 4372 4374
addS 1 0
law 4376
subst 4365 4367 184 4375 4377
refl 2412
law 4379
subst 4364 2412 184 4378 4380
subst 4360 2412 207 4362 4381
refl 4331
law 4383
subst 4359 184 207 4382 4384
subst 4334 4335 4330 4358 4385
subst 4333 4331 4330 4386 4384
+ 51 103
+ 4388 1
+ 51 118
+ 4390 5
= 4391 1
+ 4390 1
= 4393 4349
+ 4336 1
+ 51 8
= 4395 4396
all 4397
spec 23 51 565
spec 4398 103 4399
spec 4394 1 4400
subst 4392 4339 4330 4347 4401
= 2911 13
= 306 1
spec 4342 51 4343
+ 118 51
= 1 4406
= 4406 1
s 1514
+ 118 0
s 4410
= 4411 184
add0 103
law 4413
refl 4409
law 4415
subst 4412 1514 103 4414 4416
addS 103 0
law 4418
subst 4408 4409 219 4417 4419
refl 2395
law 4421
subst 4407 2395 219 4420 4422
subst 4404 2395 4388 4405 4423
refl 329
law 4425
subst 4403 219 4388 4424 4426
subst 4323 4389 4330 4402 4427
subst 4323 4330 4331 4387 4428
subst 4329 184 5 3955 4429
subst 4323 126 17 4328 4430
mp 413 4322 4431
intro 4432
mp 424 565 4433
intro 4434
gen 4435
mp 187 4321 4436
intro 4437
dne 4438
mp 416 565 4439
intro 4440
= 103 104
= 1 1514
refl 1513
law 4444
subst 4443 1513 17 1609 4445
subst 4442 0 1 3908 4446
subst 1516 25 5 565 4447
mp 37 565 4448
intro 4449
dne 4450
mp 416 565 4451
intro 4452
mp 183 4441 4453
intro 4454
dne 4455
mp 416 565 4456
intro 4457
gen 4458
mp 98 565 4459
intro 4460
dne 4461
intro 4462
intro 4463
gen 4464
gen 4465
mp 202 4320 4466
intro 4467
imp 177 80
= 8 159
imp 4470 80
all 4471
imp 4472 80
imp 4469 4473
all 4474
imp 197 4475
all 4476
imp 88 80
= 8 0
imp 4479 80
all 4480
imp 4481 80
imp 4478 4482
all 4483
ind 197
mp 88 565 2999
intro 4486
dne 4487
intro 4488
gen 4489
mp 4484 4485 4490
= 25 219
imp 4492 80
all 4493
imp 4494 80
= 8 306
imp 4496 80
all 4497
imp 4498 80
spec 166 1 565
spec 165 17 4500
= 119 5
imp 4502 80
all 4503
imp 4504 80
imp 4505 80
imp 4506 3246
spec 4507 1 565
imp 4505 3205
spec 166 17 565
spec 4509 1 4510
mp 112 4511 565
subst 3183 184 5 3955 4512
mp 416 565 4513
intro 4514
mp 3790 4508 4515
mp 3794 4501 4516
subst 4499 184 5 3955 4517
mp 4495 565 4518
intro 4519
gen 4520
mp 187 4321 4521
intro 4522
dne 4523
mp 4473 565 4524
intro 4525
= 8 219
imp 4527 80
all 4528
imp 4529 80
spec 88 6 565
subst 4530 0 1 3908 4531
mp 4473 565 4532
intro 4533
mp 183 4526 4534
intro 4535
dne 4536
intro 4537
gen 4538
intro 4539
gen 4540
mp 4477 4491 4541
mp 198 4468 4542
intro 4543
= 184 0
imp 4545 80
= 6 184
imp 4547 80
all 4548
imp 4549 80
imp 4546 4550
imp 189 4551
all 4552
imp 3888 80
= 0 184
imp 4555 80
all 4556
imp 4557 80
imp 4554 4558
ind 189
mp 3888 565 1504
intro 4561
dne 4562
intro 4563
mp 4559 4560 4564
= 184 184
spec 4548 1 565
refl 184
law 4568
mp 4566 4567 4569
intro 4570
intro 4571
intro 4572
gen 4573
mp 4553 4565 4574
mp 190 4544 4575
intro 4576
mp 177 4303 565
spec 101 1 565
spec 100 5 4579
subst 1551 5 1 565 1577
mp 1521 4580 4581
mp 195 4578 4582
mp 4290 4291 4583
intro 4584
intro 4585
gen 4586
gen 4587
mp 181 4577 4588
intro 4589
nz 1
law 4591
+ 5 184
= 4593 4368
+ 1 6
= 4595 4366
= 6 0
imp 4596 4597
+ 1 159
= 4599 13
= 159 5
imp 4600 4601
all 4602
spec 46 184 565
spec 4603 0 4604
spec 4598 5 4605
+ 17 6
= 4607 1
+ 159 5
= 4609 1
= 1 1513
add0 5
law 4612
refl 4368
law 4614
subst 4611 4368 5 4613 4615
subst 4610 5 4368 4616 565
+ 51 13
= 1 4609
+ 2381 5
= 4620 1
+ 51 18
= 4622 207
= 25 42
spec 15 5 565
spec 4624 1 4625
refl 4396
law 4627
subst 4623 8 13 4626 4628
+ 2381 1
= 4630 2384
spec 4398 5 4399
spec 4631 1 4632
subst 4621 4396 4618 4629 4633
= 4609 13
spec 4624 51 4625
= 1 2393
= 2393 1
s 1513
= 4639 184
refl 4369
law 4641
subst 4640 4368 5 4613 4642
addS 5 0
law 4644
subst 4638 4369 6 4643 4645
refl 4363
law 4647
subst 4637 4363 6 4646 4648
subst 4162 4363 4336 4636 4649
refl 7
law 4651
subst 4635 6 4336 4650 4652
subst 4610 4395 4618 4634 4653
subst 4619 7 4618 4654 4652
+ 5 207
+ 17 4336
= 4657 1
spec 2385 1 2391
subst 4658 4396 4618 4629 4659
= 4607 25
refl 4593
law 4662
subst 4661 184 207 4382 4663
subst 4608 4656 4618 4660 4664
subst 4608 4618 7 4655 4665
subst 4608 7 4368 4617 4666
mp 4594 4606 4667
mp 4545 4592 4668
mp 80 565 4669
intro 4670
gen 4671
mp 170 565 4672
intro 4673
dne 4674
intro 4675
gen 4676
mp 173 4590 4677
intro 4678
spec 3235 1 565
= 2833 184
= 1 126
refl 25
law 4683
subst 4682 25 5 565 4684
subst 1551 5 25 4685 1577
+ 51 42
= 1 407
= 407 1
+ 42 51
+ 5 103
+ 4691 51
= 4692 1
+ 1 2381
= 4656 4396
spec 34 1 565
spec 33 51 4696
spec 4695 17 4697
+ 1 2393
+ 5 2395
= 4700 8
refl 4699
law 4702
subst 4701 2393 2381 2398 4703
+ 4691 1
= 4705 2387
spec 23 1 565
spec 22 17 4707
spec 4706 51 4708
subst 4693 4699 4694 4704 4709
subst 4693 4694 4687 4698 4710
s 42
= 1 4692
+ 42 0
s 4714
+ 4691 0
s 4716
= 4717 184
add0 42
law 4719
refl 4715
law 4721
subst 4718 4714 42 4720 4722
addS 42 0
law 4724
subst 4693 4715 4712 4723 4725
refl 4690
law 4727
subst 4713 4690 4712 4726 4728
= 407 184
spec 2220 1 2221
refl 2958
law 4732
subst 4730 25 42 4731 4733
subst 4689 4712 4690 4729 4734
subst 4689 4690 4687 4711 4735
subst 4688 2958 4687 4736 4733
+ 4388 5
= 4738 1
+ 51 126
= 4740 207
refl 2384
law 4742
subst 4741 25 42 4731 4743
= 4389 4339
spec 4398 17 4399
spec 4745 1 4746
subst 4739 2384 4687 4744 4747
= 2833 13
= 219 1
= 1 2395
= 2395 1
= 4409 184
refl 4639
law 4754
subst 4753 1513 17 1609 4755
addS 17 0
law 4757
subst 4752 4639 159 4756 4758
refl 2393
law 4760
subst 4751 2393 159 4759 4761
subst 4750 2393 2381 2398 4762
refl 160
law 4764
subst 4749 159 2381 4763 4765
subst 2963 4630 4687 4748 4766
subst 2963 4687 2958 4737 4767
subst 4681 25 5 4686 4768
mp 161 4680 4769
intro 4770
mp 3237 565 4771
intro 4772
gen 4773
mp 98 565 4774
intro 4775
dne 4776
intro 4777
gen 4778
gen 4779
mp 167 4679 4780
intro 4781
spec 121 1 565
+ 104 5
= 4784 18
+ 2856 1
= 4786 104
= 2856 103
imp 4787 4788
+ 308 17
+ 4790 1
= 4791 8
= 4790 5
imp 4792 4793
all 4794
spec 40 104 565
spec 4795 17 4796
spec 4789 5 4797
+ 2856 17
= 4799 1
+ 1 4691
+ 124 5
= 1 4802
= 4802 1
+ 17 118
+ 4805 5
= 4806 1
+ 5 2219
spec 2389 1 2390
spec 32 103 4809
+ 17 2856
= 4811 25
refl 2387
law 4813
subst 4812 104 2219 4344 4814
+ 4805 1
+ 17 119
= 4816 4817
spec 2406 103 2407
spec 4818 1 4819
subst 4807 2387 4808 4815 4820
subst 4807 4808 4801 4810 4821
= 4802 13
spec 4342 5 4343
refl 150
law 4825
subst 4823 126 4691 4824 4826
subst 4804 4705 4801 4822 4827
subst 4803 150 4801 4828 4826
+ 2219 5
+ 1518 17
= 4831 1
+ 1 126
+ 5 124
= 4834 8
refl 4833
law 4836
subst 4835 126 4691 4824 4837
+ 1518 1
+ 5 119
= 4839 4840
spec 22 103 4707
spec 4841 5 4842
subst 4832 4833 4801 4838 4843
= 4799 42
refl 4784
law 4846
subst 4845 104 2219 4344 4847
subst 4800 4830 4801 4844 4848
subst 4800 4801 150 4829 4849
subst 4800 150 18 565 4850
mp 4785 4798 4851
mp 105 4783 4852
intro 4853
mp 123 565 4854
intro 4855
gen 4856
mp 153 565 4857
intro 4858
dne 4859
intro 4860
gen 4861
gen 4862
gen 4863
mp 158 4782 4864
intro 4865
* 308 103
+ 4867 1
= 4868 137
imp 4869 80
all 4870
imp 4871 80
* 454 118
+ 4873 1
= 4874 4867
imp 4875 80
all 4876
imp 4877 80
* 5 103
+ 4879 1524
+ 4867 4880
= 4881 137
spec 4876 4880 565
* 17 118
+ 4884 61
+ 4873 4885
= 4886 3395
= 1 641
refl 2869
law 4889
subst 4888 2869 118 565 4890
subst 1644 118 2869 4891 3362
* 641 5
+ 4884 4893
+ 4873 4894
* 641 1
= 4895 4896
= 1 2856
refl 104
law 4899
subst 4898 104 17 565 4900
subst 382 17 104 4901 3011
= 4895 1
* 103 308
+ 4879 4904
+ 3420 4905
+ 61 4906
* 2869 104
* 641 2856
= 1 4909
= 4909 1
+ 5 308
* 4912 2219
* 638 1518
= 4914 1
+ 61 4879
+ 3420 4904
+ 4916 4917
* 5 17
+ 4919 4884
* 5 454
* 118 454
+ 4921 4922
+ 4920 4923
= 4924 1
+ 4879 4917
+ 61 4926
+ 4884 4923
+ 4919 4928
+ 4919 1
= 4929 4930
+ 4921 1
+ 4884 4932
+ 4884 1
+ 4921 4934
= 4933 4935
+ 4904 8
+ 4904 1
+ 5 4938
= 4937 4939
all 4940
spec 34 4879 565
spec 4941 3420 4942
spec 4936 4904 4943
refl 4927
law 4945
subst 4931 4926 4906 4944 4946
+ 4920 1
+ 4919 4934
= 4948 4949
* 17 103
+ 4951 5
+ 4952 1
+ 4951 8
= 4953 4954
all 4955
spec 23 61 565
spec 4956 4879 4957
spec 4950 4917 4958
subst 4925 4927 4907 4947 4959
* 5 2219
* 308 2219
+ 4961 4962
* 17 1518
* 454 1518
+ 4964 4965
= 4966 1
+ 4916 4962
+ 4920 4965
= 4969 4948
= 4965 1
+ 1631 4867
+ 573 4873
= 4973 1
+ 3420 4867
+ 4921 4873
= 4976 4932
spec 2147 103 2148
refl 4975
law 4979
subst 4977 4867 4904 4978 4980
+ 1 4873
= 4973 4982
spec 2147 1 2148
refl 4972
law 4985
subst 4983 1631 3420 4984 4986
subst 4974 4975 4917 4981 4987
* 454 8
+ 573 464
= 4989 4990
spec 2213 1 2214
spec 4991 103 4992
subst 4971 4972 4917 4988 4993
refl 4968
law 4995
subst 4970 4962 4917 4994 4996
+ 1 4965
= 4966 4998
= 4964 1
+ 56 4879
+ 66 4884
+ 1 4884
= 5002 5003
= 67 2554
spec 63 5 565
spec 5005 1 5006
refl 5001
law 5008
subst 5004 56 61 5007 5009
* 103 8
+ 139 369
= 5011 5012
all 5013
spec 71 5 565
spec 5014 1 5015
spec 69 103 5016
subst 5000 5001 4916 5010 5017
refl 4963
law 5019
subst 4999 4961 4916 5018 5020
subst 4967 4968 4918 4997 5021
* 638 1
+ 67 464
= 5023 5024
* 126 1
+ 369 56
= 5026 5027
all 5028
spec 77 5 565
spec 5029 308 5030
spec 5025 2219 5031
subst 4915 4963 4918 5022 5032
subst 4915 4918 4907 4960 5033
* 4912 104
* 638 2856
= 5036 5023
refl 5035
law 5038
subst 5037 104 2219 4344 5039
* 1 2856
= 4909 5041
spec 1750 5 1751
refl 4908
law 5044
subst 5042 2869 4912 5043 5045
subst 4911 5035 4913 5040 5046
subst 4911 4913 4907 5034 5047
subst 4910 4908 4907 5048 5045
+ 3420 4879
+ 61 5050
+ 4904 5051
+ 4921 4884
+ 4919 5053
+ 4922 5054
= 5055 1
+ 4904 5050
+ 61 5057
+ 4922 5053
+ 4919 5059
= 5060 4930
= 5059 1
+ 4904 4879
+ 3420 5063
+ 4922 4884
+ 4921 5065
= 5066 4932
+ 4922 1
+ 1 4922
= 5068 5069
spec 15 4904 565
spec 5070 4879 5071
refl 5064
law 5073
subst 5067 5063 4905 5072 5074
+ 4922 4932
+ 4921 5068
= 5076 5077
* 308 451
+ 5079 8
+ 5079 1
+ 5 5081
= 5080 5082
all 5083
spec 34 4904 565
spec 5084 3420 5085
spec 5078 4879 5086
subst 5062 5064 4906 5075 5087
refl 5058
law 5089
subst 5061 5057 4906 5088 5090
+ 4922 4930
+ 4919 5068
= 5092 5093
spec 5084 61 5085
spec 5094 5050 5095
subst 5056 5058 4907 5091 5096
* 2869 1
+ 4879 5098
+ 4904 5099
+ 4922 4894
= 5101 5068
= 4894 1
+ 61 3420
+ 4879 5104
+ 4919 4921
+ 4884 5106
= 5107 1
+ 4879 3420
+ 61 5109
+ 4884 4921
+ 4919 5111
= 5112 4930
= 4934 5003
spec 15 4879 565
spec 5114 3420 5115
refl 5110
law 5117
subst 5113 5109 5050 5116 5118
+ 4884 4930
= 5120 4949
spec 4941 61 4942
spec 5121 3420 5122
subst 5108 5110 5051 5119 5123
= 4894 4934
= 4893 1
* 4912 1
* 638 5
= 5128 1
+ 56 1631
+ 66 573
= 5131 1
+ 61 1631
+ 4919 573
= 5134 4930
refl 5133
law 5136
subst 5135 1631 3420 4984 5137
+ 1 573
= 5131 5139
refl 5130
law 5141
subst 5140 56 61 5007 5142
subst 5132 5133 5104 5138 5143
spec 5025 1 5031
subst 5129 5130 5104 5144 5145
= 4893 61
refl 5098
law 5148
subst 5147 2869 4912 5043 5149
subst 5126 5127 5104 5146 5150
refl 5099
law 5152
subst 5125 5098 5104 5151 5153
subst 5103 5105 5051 5124 5154
refl 5100
law 5156
subst 5102 5099 5051 5155 5157
+ 1 4894
= 4895 5159
+ 4867 5099
refl 5161
law 5162
subst 5160 4867 4904 4978 5163
subst 4903 5100 5052 5158 5164
subst 4903 5052 4907 5097 5165
subst 4903 4907 4908 5049 5166
subst 4897 104 17 4902 5167
subst 4887 2869 118 4892 5168
mp 4882 4883 5169
intro 5170
mp 4878 565 5171
intro 5172
gen 5173
mp 107 565 5174
intro 5175
dne 5176
mp 4872 565 5177
intro 5178
gen 5179
mp 122 565 5180
intro 5181
dne 5182
intro 5183
intro 5184
gen 5185
gen 5186
gen 5187
gen 5188
mp 149 4866 5189
intro 5190
+ 2800 1
= 5192 124
imp 5193 80
all 5194
imp 5195 80
+ 2819 1
= 5197 2800
imp 5198 80
all 5199
imp 5200 80
+ 2800 8
= 5202 124
spec 5199 8 565
+ 2819 18
= 5205 2219
+ 641 1
= 5205 5207
= 5205 1
+ 103 308
+ 5 5210
+ 1 5211
+ 2869 104
+ 641 2856
= 1 5214
= 5214 1
+ 4912 2219
+ 638 1518
= 5218 1
+ 1 5210
+ 5 5220
spec 32 5210 4809
+ 308 2219
+ 5 5223
+ 454 1518
+ 17 5225
= 5226 25
= 5225 1
+ 1 2800
+ 5 2819
= 5230 8
spec 1750 103 1751
refl 5229
law 5233
subst 5231 2800 5210 5232 5234
spec 2346 1 2347
spec 2120 103 5236
subst 5228 5229 5220 5235 5237
refl 5224
law 5239
subst 5227 5223 5220 5238 5240
+ 638 1
+ 17 1696
= 5242 5243
spec 2406 308 2407
spec 5244 2219 5245
subst 5219 5224 5221 5241 5246
subst 5219 5221 5212 5222 5247
+ 4912 104
+ 638 2856
= 5250 5242
refl 5249
law 5252
subst 5251 104 2219 4344 5253
+ 1 2856
= 5214 5255
refl 5213
law 5257
subst 5256 2869 4912 5043 5258
subst 5216 5249 5217 5254 5259
subst 5216 5217 5212 5248 5260
subst 5215 5213 5212 5261 5258
+ 5210 13
+ 118 454
+ 5264 2188
= 5265 1
+ 1 4912
+ 103 5267
+ 5 638
+ 118 5269
= 5270 1
+ 103 4912
+ 1 5272
+ 118 638
+ 5 5274
= 5275 8
+ 118 25
= 5277 4817
spec 4354 5 4355
spec 5278 308 5279
refl 5273
law 5281
subst 5276 5272 5211 5280 5282
+ 118 8
= 5284 4840
spec 4354 1 4355
spec 5285 4912 5286
subst 5271 5273 5212 5283 5287
+ 308 13
+ 103 5289
+ 454 2188
+ 118 5291
= 5292 119
= 5291 1
+ 1 2869
+ 5 641
= 5296 8
refl 5295
law 5298
subst 5297 2869 4912 5043 5299
spec 2120 5 5236
subst 5294 5295 5267 5300 5301
refl 5290
law 5303
subst 5293 5289 5267 5302 5304
+ 5264 1
+ 118 1696
= 5306 5307
+ 2869 1
= 5309 4351
all 5310
spec 23 103 565
spec 5311 308 5312
spec 5308 13 5313
subst 5266 5290 5268 5305 5314
subst 5266 5268 5212 5288 5315
+ 5210 8
+ 5264 18
= 5318 5306
refl 5317
law 5320
subst 5319 8 13 4626 5321
+ 1 18
= 5205 5323
refl 5202
law 5325
subst 5324 2800 5210 5232 5326
subst 5209 5317 5263 5322 5327
subst 5209 5263 5212 5316 5328
subst 5209 5212 5213 5262 5329
subst 5208 104 17 4902 5330
subst 5206 2869 118 4892 5331
mp 5203 5204 5332
intro 5333
mp 5201 565 5334
intro 5335
gen 5336
mp 107 565 5337
intro 5338
dne 5339
mp 5196 565 5340
intro 5341
gen 5342
mp 122 565 5343
intro 5344
dne 5345
intro 5346
intro 5347
gen 5348
gen 5349
gen 5350
gen 5351
mp 136 5191 5352
intro 5353
= 119 17
imp 5355 80
all 5356
imp 5357 80
= 5284 17
spec 3223 8 565
+ 308 18
= 5361 1
= 5361 13
= 1 4790
refl 2856
law 5365
subst 5364 2856 103 565 5366
refl 103
law 5368
subst 1522 103 2856 5367 5369
+ 1 1518
+ 4790 5
= 1 5372
= 5372 1
+ 1519 5
= 5375 1
+ 5 2144
spec 32 118 4809
+ 17 2869
= 5379 25
spec 2109 1 2110
refl 4840
law 5382
subst 5380 119 2144 5381 5383
+ 1519 1
+ 17 528
= 5385 5386
spec 2406 118 2407
spec 5387 1 5388
subst 5376 4840 5377 5384 5389
subst 5376 5377 5371 5378 5390
= 5372 13
spec 2109 5 2110
refl 4786
law 5394
subst 5392 2856 1518 5393 5395
subst 5374 4839 5371 5391 5396
subst 5373 4786 5371 5397 5395
+ 118 13
+ 308 2188
= 5400 1
+ 5 4790
= 5402 8
refl 5255
law 5404
subst 5403 2856 1518 5393 5405
spec 2121 1 2122
spec 4353 5 5407
subst 5401 5255 5371 5406 5408
= 5361 528
refl 5284
law 5411
subst 5410 8 13 4626 5412
subst 5362 5399 5371 5409 5413
subst 5362 5371 4786 5398 5414
subst 5363 2856 103 5370 5415
subst 5362 104 17 4902 5416
mp 5359 5360 5417
intro 5418
mp 3225 565 5419
intro 5420
gen 5421
mp 107 565 5422
intro 5423
dne 5424
mp 5358 565 5425
intro 5426
gen 5427
mp 107 565 5428
intro 5429
dne 5430
intro 5431
intro 5432
gen 5433
gen 5434
gen 5435
mp 117 5354 5436
intro 5437
= 4368 1
spec 97 0 565
= 1513 1
subst 5441 5 1 565 4613
mp 5439 5440 5442
intro 5443
intro 5444
gen 5445
gen 5446
mp 102 5438 5447
intro 5448
= 2412 184
spec 91 51 565
= 1 6
subst 5452 184 207 4382 4569
subst 4365 207 184 5453 4362
mp 5450 5451 5454
intro 5455
gen 5456
mp 94 5449 5457
intro 5458
spec 86 1 565
mp 3 5460 2549
intro 5461
gen 5462
mp 89 5459 5463
intro 5464
= 4366 1
spec 81 0 565
mp 5466 5467 4372
intro 5468
gen 5469
mp 84 5465 5470
intro 5471
* 606 5
= 5473 1
* 1 18
* 5 606
= 5476 1
+ 2554 61
+ 4879 4919
= 5479 1
+ 67 61
+ 139 4919
= 5482 3834
spec 63 1 565
spec 62 5 5484
refl 5481
law 5486
subst 5483 61 56 5485 5487
+ 1 4919
= 5479 5489
spec 62 17 5484
refl 5478
law 5492
subst 5490 2554 67 5491 5493
subst 5480 5481 74 5488 5494
* 5 104
+ 4879 56
= 5496 5497
spec 71 1 565
spec 70 17 5499
spec 5498 5 5500
subst 5477 5478 74 5495 5501
* 606 1
* 1 606
= 5503 5504
spec 63 18 565
spec 5505 1 5506
subst 5474 5475 74 5502 5507
gen 5508
gen 5509
gen 5510
mp 78 5472 5511
intro 5512
* 17 4593
* 17 184
+ 66 5515
= 5514 5516
imp 69 5517
all 5518
* 5 4366
+ 56 3890
= 5520 5521
ind 69
* 17 4368
= 5524 1
= 66 1
+ 56 0
+ 66 0
= 5528 242
* 17 0
= 1 5530
mul0 5
law 5532
refl 3890
law 5534
subst 5531 3890 0 5533 5535
refl 5527
law 5537
subst 5529 0 3890 5536 5538
= 1 5528
add0 56
law 5541
subst 5540 5527 56 5542 5538
subst 5526 5527 5521 5539 5543
= 5524 67
refl 5520
law 5546
subst 5545 4366 1 4372 5547
subst 5525 56 5521 5544 5548
mp 5522 5523 5549
* 103 4607
= 5551 1
* 17 9
* 103 1728
= 5554 1
+ 65 17
* 103 18
+ 5557 103
= 5558 1
+ 68 17
+ 267 139
+ 5561 103
= 5562 1
+ 67 17
+ 66 5564
+ 139 103
+ 267 5566
= 5567 268
* 103 6
= 1 5569
mulS 17 1
law 5571
refl 5515
law 5573
subst 5570 5515 5564 5572 5574
refl 5565
law 5576
subst 5568 5564 5515 5575 5577
+ 5561 1
+ 267 3834
= 5579 5580
+ 2611 1
+ 334 8
= 5582 5583
all 5584
spec 23 66 565
spec 5585 67 5586
spec 5581 17 5587
subst 5563 5565 5516 5578 5588
= 5558 2219
refl 5556
law 5591
subst 5590 65 68 565 5592
subst 5559 5560 5516 5589 5593
mulS 17 8
law 5595
subst 5555 5556 5516 5594 5596
= 5551 369
addS 5 1
law 5599
refl 5514
law 5601
subst 5598 4593 9 5600 5602
subst 5552 5553 5516 5597 5603
intro 5604
gen 5605
mp 5519 5550 5606
gen 5607
gen 5608
mp 72 5513 5609
intro 5610
* 5 184
* 184 5
= 5612 5613
imp 62 5614
all 5615
* 1 0
= 5617 48
ind 62
= 3890 1
= 1 2552
spec 49 1 565
refl 48
law 5623
subst 5621 48 0 5622 5624
mul0 1
law 5626
subst 5620 0 48 5625 5627
mp 5618 5619 5628
* 17 6
= 5630 1
+ 56 5
+ 66 17
= 5633 1
+ 61 5
* 6 17
= 1 5636
spec 59 1 565
spec 58 5 5638
refl 5613
law 5640
subst 5637 5613 5635 5639 5641
= 5633 42
refl 5632
law 5644
subst 5643 56 61 565 5645
subst 5634 5635 5613 5642 5646
mulS 5 1
law 5648
subst 5631 5632 5613 5647 5649
intro 5650
gen 5651
mp 5616 5629 5652
gen 5653
mp 64 5611 5654
intro 5655
* 6 184
+ 5612 184
= 5657 5658
imp 58 5659
all 5660
+ 5617 0
= 4093 5662
ind 58
= 4097 1
+ 3890 0
= 1 5666
add0 5617
law 5668
refl 5662
law 5670
subst 5667 5662 5617 5669 5671
= 1 3890
refl 5617
law 5674
subst 5673 5617 0 5627 5675
subst 1495 5617 5662 5672 5676
subst 5665 0 5662 5677 4101
mp 5663 5664 5678
* 159 6
= 5680 1
+ 3254 159
= 5682 1
+ 57 6
+ 66 5
+ 5685 159
= 5686 1
+ 57 5
s 5688
+ 5685 17
s 5690
= 5691 1
+ 5632 1
s 5693
+ 5633 5
s 5695
= 5696 1
+ 5632 184
+ 5633 6
= 5699 4595
= 1 5630
refl 5612
law 5702
subst 5701 5612 5632 5649 5703
refl 5698
law 5705
subst 5700 5632 5612 5704 5706
= 1 5699
addS 5632 1
law 5709
subst 5708 5698 5694 5710 5706
subst 5697 5698 5658 5707 5711
= 5691 184
+ 5685 1
+ 242 5
= 5714 5715
+ 2540 1
+ 268 5
= 5717 5718
all 5719
spec 29 56 565
spec 5720 1 5721
spec 5716 5 5722
refl 5689
law 5724
subst 5713 5688 5693 5723 5725
subst 5692 5694 5658 5712 5726
addS 57 5
law 5728
subst 5687 5689 5658 5727 5729
= 5682 4599
subst 5731 55 57 565 4232
subst 5683 5684 5658 5730 5732
mulS 6 1
law 5734
subst 5681 4230 5658 5733 5735
intro 5736
gen 5737
mp 5661 5679 5738
gen 5739
mp 60 5656 5740
intro 5741
* 5 51
= 5743 1
+ 5617 1
+ 3890 5
= 5746 1
= 5746 13
refl 5745
law 5749
subst 5748 5617 0 5627 5750
subst 5747 2 1 2549 5751
mulS 1 0
law 5753
subst 5744 5745 1 5752 5754
gen 5755
mp 54 5742 5756
intro 5757
* 0 184
= 5759 0
imp 49 5760
all 5761
* 0 0
= 5763 0
ind 49
mul0 0
law 5766
mp 5764 5765 5767
* 0 6
= 5769 1
+ 48 0
+ 2552 0
= 5772 1
add0 48
law 5774
subst 5773 48 0 565 5775
mulS 0 1
law 5777
subst 5770 5771 0 5776 5778
intro 5779
gen 5780
mp 5762 5768 5781
mp 50 5758 5782
intro 5783
= 104 25
imp 5785 3039
= 119 8
imp 5787 2630
all 5788
spec 40 17 565
spec 5789 5 5790
spec 5786 1 5791
= 126 1
= 4691 1
spec 14 5 4361
subst 5794 13 8 5795 565
subst 5793 42 8 5796 4731
mp 36 5792 5797
intro 5798
gen 5799
gen 5800
gen 5801
mp 47 5784 5802
intro 5803
+ 17 184
= 5805 4593
imp 5806 37
imp 38 5807
all 5808
= 4368 4366
imp 5810 95
ind 38
subst 5441 4366 1 4372 565
subst 351 4368 1 5813 4616
intro 5814
mp 5811 5812 5815
= 2958 9
inj 25 8
law 5818
+ 103 6
= 5820 1
subst 5821 4593 9 5600 565
= 1 5820
addS 17 1
law 5824
refl 5805
law 5826
subst 5823 5805 2958 5825 5827
subst 4689 5805 9 5822 5828
mp 5817 5819 5829
mp 36 565 5830
intro 5831
intro 5832
gen 5833
mp 5809 5816 5834
gen 5835
gen 5836
mp 41 5804 5837
intro 5838
+ 103 18
= 5840 1
+ 606 5
= 5842 1
+ 2188 1
spec 2404 1 2408
= 5842 13
refl 19
law 5847
subst 5846 18 2188 2222 5848
subst 5843 5844 31 5845 5849
= 1 5842
+ 606 1
+ 103 25
= 5852 5853
= 4786 5284
all 5855
spec 23 17 565
spec 5856 5 5857
spec 5854 1 5858
subst 5851 19 20 5859 5848
subst 5841 19 31 5850 5860
gen 5861
gen 5862
gen 5863
mp 35 5839 5864
intro 5865
+ 17 13
+ 126 17
= 1 5868
spec 5856 1 5857
spec 2405 5 5870
refl 26
law 5872
subst 5869 26 5867 5871 5873
= 5840 104
refl 20
law 5876
subst 5875 8 13 4626 5877
subst 5841 5867 26 5874 5878
subst 5843 20 26 5879 5859
gen 5880
gen 5881
gen 5882
mp 30 5866 5883
intro 5884
+ 18 184
+ 17 4593
= 5886 5887
imp 21 5888
all 5889
+ 8 0
+ 5 4366
= 5891 5892
ind 21
+ 18 0
= 5895 1
= 18 25
= 1 4368
refl 4366
law 5899
subst 5898 4366 1 4372 5900
refl 8
law 5902
subst 5897 1 4366 5901 5903
add0 8
law 5905
subst 5896 8 5892 5904 5906
mp 5893 5894 5907
+ 606 6
= 5909 1
s 19
s 5842
= 5912 1
s 20
s 5840
= 5915 1
+ 17 9
+ 103 1728
= 5918 104
= 1 4607
subst 5920 4593 9 5600 4663
refl 5917
law 5922
subst 5919 9 4593 5921 5923
= 1 5918
addS 17 8
law 5926
subst 5925 5917 5914 5927 5923
subst 5916 5917 5887 5924 5928
= 5912 184
refl 5911
law 5931
subst 5930 19 20 565 5932
subst 5913 5914 5887 5929 5933
addS 18 1
law 5935
subst 5910 5911 5887 5934 5936
intro 5937
gen 5938
mp 5890 5908 5939
gen 5940
gen 5941
mp 24 5885 5942
intro 5943
+ 184 5
= 4593 5945
imp 14 5946
all 5947
= 4366 2
ind 14
+ 0 5
= 1 5951
refl 2
law 5953
subst 5952 2 1 2549 5954
subst 5439 1 2 5955 4372
mp 5949 5950 5956
= 1728 1
s 13
+ 6 17
= 1 5960
spec 11 1 565
spec 10 5 5962
refl 5945
law 5964
subst 5961 5945 5959 5963 5965
= 1728 184
refl 9
law 5968
subst 5967 8 13 565 5969
subst 5958 5959 5945 5966 5970
subst 4608 9 5945 5971 5600
intro 5972
gen 5973
mp 5948 5957 5974
gen 5975
mp 16 5944 5976
intro 5977
+ 6 184
s 4593
= 5979 5980
imp 10 5981
all 5982
+ 184 0
= 5984 4367
ind 10
+ 6 0
= 5987 1
subst 4547 1 4366 5901 4569
add0 184
law 5990
subst 5988 184 4367 5989 5991
mp 5985 5986 5992
+ 159 6
= 5994 1
s 7
s 4609
= 5997 1
s 9
s 1728
= 6000 184
refl 5999
law 6002
subst 6001 9 4593 5921 6003
= 5997 184
refl 5996
law 6006
subst 6005 7 9 565 6007
subst 5998 5999 5980 6004 6008
addS 6 1
law 6010
subst 5995 5996 5980 6009 6011
intro 6012
gen 6013
mp 5983 5993 6014
gen 6015
mp 12 5978 6016
intro 6017
+ 0 184
= 6019 184
imp 3 6020
all 6021
+ 0 0
= 6023 0
ind 3
add0 0
law 6026
mp 6024 6025 6027
+ 0 6
= 6029 1
s 2
s 5951
= 6032 184
refl 6031
law 6034
subst 6033 2 1 565 6035
addS 0 1
law 6037
subst 6030 6031 184 6036 6038
intro 6039
gen 6040
mp 6022 6028 6041
mp 4 6018 6042"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (∀ n4 : Nat, (((((n2 = 0) → (n3 = n0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n2) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n2) → False)) → False) → (((∀ n5 : Nat, ((((n2 * n5) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n2 = 0) → (n4 = n1)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n2) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → (((∀ n5 : Nat, ((((n2 * n5) + n4) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n5 : Nat, (((n2 + n5) = (n3 + n4)) → False)) → False))))) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n2 = 0) → (n3 = (n0 + n1))) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n2) → False)) → False) → (((∀ n6 : Nat, ((((n2 * n6) + n3) = (n0 + n1)) → False)) → False) → False)) → False)) → False)) → False) → (((((n2 = 0) → (n4 = n0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n2) → False)) → False) → (((∀ n6 : Nat, ((((n2 * n6) + n4) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n2 = 0) → (n5 = n1)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n2) → False)) → False) → (((∀ n6 : Nat, ((((n2 * n6) + n5) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((n3 + n2) = (n4 + n5)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (∀ n4 : Nat, ((((n2 = 0) → (n3 = n0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n2)) → ((∃ n5 : Nat, (((Nat.succ n3) + n5) = n2)) ∧ (∃ n5 : Nat, (((n2 * n5) + n3) = n0))))) → ((((n2 = 0) → (n4 = n1)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n2)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) ∧ (∃ n5 : Nat, (((n2 * n5) + n4) = n1))))) → (∃ n5 : Nat, ((n2 + n5) = (n3 + n4))))))) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((n2 = 0) → (n3 = (n0 + n1))) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → ((∃ n6 : Nat, (((Nat.succ n3) + n6) = n2)) ∧ (∃ n6 : Nat, (((n2 * n6) + n3) = (n0 + n1)))))) → ((((n2 = 0) → (n4 = n0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n2)) ∧ (∃ n6 : Nat, (((n2 * n6) + n4) = n0))))) → ((((n2 = 0) → (n5 = n1)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n2)) ∧ (∃ n6 : Nat, (((n2 * n6) + n5) = n1))))) → ((n3 + n2) = (n4 + n5)))))))))))) :=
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
