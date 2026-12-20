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
v n2
+ 0 1
v n4
v n1
* 3 4
+ 2 5
v n0
* 3 7
+ 0 8
= 6 9
bot
imp 10 11
all 12
imp 13 11
imp 14 11
all 15
imp 16 11
* 0 7
= 18 4
imp 19 11
all 20
imp 21 11
imp 17 22
imp 22 17
imp 24 11
imp 23 25
imp 26 11
all 27
all 28
all 29"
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
* 6 1
* 5 1
+ 52 1
= 51 53
all 54
all 55
* 1 5
= 52 57
all 58
all 59
* 17 8
* 17 5
* 17 1
+ 62 63
= 61 64
all 65
all 66
all 67
* 18 1
+ 63 52
= 69 70
all 71
all 72
all 73
= 52 0
bot
imp 75 76
all 77
imp 78 76
all 79
= 8 5
imp 81 76
all 82
imp 83 76
all 84
= 2 5
imp 86 76
all 87
imp 88 76
all 89
= 5 1
= 25 5
imp 92 76
all 93
imp 94 76
imp 91 95
all 96
all 97
v n3
+ 99 1
= 100 17
imp 101 76
all 102
imp 103 76
= 100 5
imp 105 76
all 106
imp 107 76
imp 95 108
imp 104 109
all 110
all 111
all 112
v n4
+ 114 1
= 115 99
imp 116 76
all 117
imp 118 76
* 114 17
+ 120 1
* 99 5
= 121 122
imp 123 76
all 124
imp 125 76
imp 95 126
imp 119 127
all 128
all 129
all 130
all 131
+ 99 5
+ 133 1
= 134 18
imp 135 76
all 136
imp 137 76
imp 138 104
all 139
all 140
all 141
s 17
+ 143 1
= 144 6
imp 145 76
all 146
imp 147 76
imp 95 148
all 149
all 150
= 7 5
imp 152 76
all 153
imp 154 76
imp 155 76
all 156
= 1 0
imp 158 76
s 1
= 5 160
imp 161 76
all 162
imp 163 76
imp 159 164
all 165
imp 95 76
= 8 17
imp 168 76
all 169
imp 170 76
imp 167 171
all 172
all 173
imp 91 76
= 144 5
imp 176 76
all 177
imp 178 76
imp 175 179
imp 95 180
all 181
all 182
imp 171 91
imp 95 184
all 185
all 186
= 8 0
imp 188 76
all 189
imp 190 76
imp 191 158
all 192
* 99 1
= 194 17
imp 195 76
all 196
imp 197 76
= 194 18
imp 199 76
all 200
imp 201 76
= 194 5
imp 203 76
all 204
imp 205 76
imp 202 206
imp 198 207
all 208
all 209
all 210
imp 202 198
imp 206 212
all 213
all 214
all 215
+ 17 122
+ 0 194
= 217 218
imp 219 76
all 220
imp 221 76
imp 222 76
all 223
imp 224 76
= 63 5
imp 226 76
all 227
imp 228 76
imp 225 229
all 230
all 231
+ 17 114
v n5
* 234 5
+ 233 235
+ 17 99
* 234 1
+ 237 238
= 236 239
imp 240 76
all 241
imp 242 76
imp 243 76
all 244
imp 245 76
+ 114 235
+ 99 238
= 247 248
imp 249 76
all 250
imp 251 76
imp 252 76
all 253
imp 254 76
imp 246 255
all 256
all 257
all 258
all 259
imp 255 246
all 261
all 262
all 263
all 264
imp 229 225
all 266
all 267
+ 99 17
* 114 5
+ 269 270
* 114 1
+ 99 272
= 271 273
imp 274 76
all 275
imp 276 76
imp 277 76
all 278
imp 279 76
imp 206 280
imp 280 206
hyp
+ 17 270
+ 0 272
= 284 285
imp 286 76
all 287
imp 288 76
imp 289 76
all 290
imp 291 76
+ 17 235
+ 0 238
= 293 294
imp 295 76
all 296
imp 297 76
imp 298 76
all 299
imp 300 76
= 272 5
imp 302 76
all 303
imp 304 76
imp 301 305
spec 231 17 283
spec 306 1 307
+ 99 0
+ 309 272
= 271 310
imp 311 76
all 312
imp 313 76
imp 314 76
all 315
imp 316 76
+ 237 235
+ 17 0
+ 319 238
= 318 320
imp 321 76
all 322
imp 323 76
imp 324 76
all 325
imp 326 76
+ 99 235
= 328 294
imp 329 76
all 330
imp 331 76
imp 332 76
all 333
imp 334 76
imp 327 335
v n6
* 337 5
+ 233 338
* 337 1
+ 237 340
= 339 341
imp 342 76
all 343
imp 344 76
imp 345 76
all 346
imp 347 76
+ 114 338
+ 99 340
= 349 350
imp 351 76
all 352
imp 353 76
imp 354 76
all 355
imp 356 76
imp 348 357
all 358
v n7
* 360 5
+ 233 361
* 360 1
+ 237 363
= 362 364
imp 365 76
all 366
imp 367 76
imp 368 76
all 369
imp 370 76
+ 114 361
+ 99 363
= 372 373
imp 374 76
all 375
imp 376 76
imp 377 76
all 378
imp 379 76
imp 371 380
all 381
all 382
spec 259 17 283
spec 383 1 384
spec 359 0 385
spec 336 5 386
+ 114 99
+ 388 235
+ 17 238
= 389 390
imp 391 76
all 392
imp 393 76
imp 394 76
all 395
imp 396 76
+ 5 0
= 1 319
add0 5
law 400
refl 398
law 402
subst 399 398 5 401 403
+ 114 238
= 293 405
imp 406 76
all 407
imp 408 76
imp 409 76
all 410
imp 411 76
refl 8
law 413
subst 412 8 8 414 283
subst 397 5 398 404 415
mp 317 387 416
mp 292 308 417
intro 418
mp 282 283 419
+ 114 0
+ 421 238
= 293 422
imp 423 76
all 424
imp 425 76
imp 426 76
all 427
imp 428 76
imp 335 327
imp 357 348
all 431
imp 380 371
all 433
all 434
spec 264 17 283
spec 435 1 436
spec 432 0 437
spec 430 5 438
imp 305 301
spec 267 17 283
spec 440 1 441
mp 206 442 283
mp 292 439 443
subst 429 8 8 414 444
subst 397 398 5 401 445
intro 446
mp 281 420 447
intro 448
gen 449
gen 450
gen 451
intro 452
+ 99 270
= 454 285
imp 455 76
all 456
imp 457 76
imp 458 76
all 459
imp 460 76
* 99 0
+ 17 462
= 463 218
imp 464 76
all 465
imp 466 76
spec 459 0 283
* 17 0
+ 5 469
+ 0 63
= 470 471
spec 465 1 283
= 463 1
= 17 1
= 122 1
* 1 17
+ 0 122
= 1 478
= 478 1
+ 0 477
spec 3 477 283
= 478 2
* 1 99
= 194 484
spec 59 17 283
spec 485 1 486
refl 471
law 488
subst 483 63 477 487 489
subst 480 481 477 482 490
subst 479 471 477 491 489
subst 476 477 471 492 487
= 1 122
refl 63
law 495
subst 494 63 5 283 496
subst 475 63 471 493 497
= 463 25
mul0 17
law 500
refl 470
law 502
subst 499 469 0 501 503
subst 474 398 5 401 504
subst 474 5 471 498 505
mp 472 473 506
intro 507
mp 467 468 508
intro 509
mp 461 283 510
intro 511
gen 512
mp 228 283 513
intro 514
dne 515
intro 516
gen 517
gen 518
mp 268 453 519
intro 520
+ 99 234
+ 522 338
+ 99 114
+ 524 340
= 523 525
imp 526 76
all 527
imp 528 76
imp 529 76
all 530
imp 531 76
+ 114 337
+ 533 361
+ 114 234
+ 535 363
= 534 536
imp 537 76
all 538
imp 539 76
imp 540 76
all 541
imp 542 76
* 337 17
+ 522 544
= 545 525
imp 546 76
all 547
imp 548 76
spec 541 5 283
spec 547 1 283
= 545 1
+ 17 247
+ 234 544
+ 99 554
= 555 1
+ 17 248
+ 99 349
= 558 1
* 1 234
+ 560 237
+ 524 338
= 1 562
= 562 1
+ 237 560
* 5 337
+ 524 566
= 567 1
+ 560 99
+ 17 569
+ 566 1
+ 99 571
+ 566 100
= 572 573
+ 114 8
+ 5 115
= 575 576
all 577
spec 34 17 283
spec 578 560 579
spec 574 99 580
+ 99 560
+ 17 582
+ 114 566
+ 99 584
= 585 100
+ 1 114
= 115 587
spec 15 99 283
spec 588 560 589
refl 583
law 591
subst 586 582 569 590 592
+ 524 1
+ 99 115
= 594 595
+ 114 5
+ 597 1
= 598 575
all 599
spec 23 17 283
spec 600 99 601
spec 596 560 602
subst 568 583 570 593 603
subst 568 570 561 581 604
= 562 594
* 1 337
= 340 607
spec 59 234 283
spec 608 1 609
refl 239
law 611
subst 606 238 560 610 612
subst 564 565 561 605 613
subst 563 239 561 614 612
= 558 100
= 349 1
= 349 115
refl 248
law 619
subst 618 238 560 610 620
subst 617 582 569 590 621
refl 557
law 623
subst 616 248 569 622 624
subst 559 570 561 581 625
subst 559 561 239 615 626
= 555 100
refl 553
law 629
subst 628 247 248 283 630
subst 556 557 239 627 631
* 5 234
+ 633 233
= 1 555
+ 633 114
+ 17 636
* 17 337
+ 638 1
+ 99 639
+ 638 100
= 640 641
spec 578 633 579
spec 642 114 643
= 554 1
+ 114 633
+ 234 1
+ 1 234
= 647 648
spec 15 114 283
spec 649 633 650
= 554 647
spec 608 5 609
refl 247
law 654
subst 652 235 633 653 655
subst 645 646 636 651 656
subst 628 247 636 657 630
subst 556 637 634 644 658
subst 635 553 634 659 630
+ 233 633
+ 522 638
= 662 1
+ 17 646
+ 234 638
+ 99 665
= 666 100
refl 664
law 668
subst 667 646 636 651 669
+ 522 1
+ 99 647
= 671 672
spec 600 114 601
spec 673 633 674
subst 663 664 637 670 675
subst 663 637 634 644 676
= 545 671
refl 236
law 679
subst 678 235 633 653 680
subst 552 661 634 677 681
subst 552 634 553 660 682
subst 552 553 239 632 683
mp 240 551 684
intro 685
mp 549 550 686
intro 687
mp 543 283 688
intro 689
gen 690
mp 251 283 691
intro 692
dne 693
mp 532 283 694
intro 695
gen 696
mp 254 283 697
intro 698
dne 699
intro 700
gen 701
gen 702
gen 703
gen 704
mp 265 521 705
intro 706
+ 234 338
+ 114 340
= 708 709
imp 710 76
all 711
imp 712 76
imp 713 76
all 714
imp 715 76
+ 337 361
+ 234 363
= 717 718
imp 719 76
all 720
imp 721 76
imp 722 76
all 723
imp 724 76
= 554 709
imp 726 76
all 727
imp 728 76
spec 723 5 283
spec 727 1 283
= 553 557
+ 1 554
+ 1 349
= 733 734
= 554 349
imp 735 736
* 360 99
+ 337 738
+ 1 739
= 740 13
= 739 5
imp 741 742
all 743
spec 46 247 283
spec 744 248 745
spec 737 17 746
= 1 558
subst 748 557 561 626 624
subst 564 561 557 749 614
subst 552 239 557 750 283
= 1 545
subst 752 236 634 682 680
subst 556 634 236 753 659
subst 556 236 557 751 754
mp 732 747 755
mp 249 731 756
intro 757
mp 729 730 758
intro 759
mp 725 283 760
intro 761
gen 762
mp 242 283 763
intro 764
dne 765
mp 716 283 766
intro 767
gen 768
mp 245 283 769
intro 770
dne 771
intro 772
gen 773
gen 774
gen 775
gen 776
mp 260 707 777
intro 778
= 272 99
imp 780 76
all 781
imp 782 76
+ 99 120
= 272 784
imp 785 76
all 786
imp 787 76
= 272 120
imp 789 76
all 790
imp 791 76
= 238 5
imp 793 76
all 794
imp 795 76
= 238 597
imp 797 76
all 798
imp 799 76
= 238 114
imp 801 76
all 802
imp 803 76
imp 800 804
imp 796 805
= 340 5
imp 807 76
all 808
imp 809 76
= 340 18
imp 811 76
all 812
imp 813 76
= 340 17
imp 815 76
all 816
imp 817 76
imp 814 818
imp 810 819
all 820
spec 215 99 283
spec 821 17 822
spec 806 122 823
= 122 122
spec 790 5 283
refl 122
law 827
mp 825 826 828
intro 829
mp 792 824 830
= 194 217
spec 786 1 283
= 270 1
= 1 784
refl 217
law 836
subst 835 217 218 283 837
+ 0 270
= 1 839
= 839 1
+ 0 484
spec 3 484 283
= 839 2
* 1 114
= 272 845
spec 59 99 283
spec 846 1 847
refl 218
law 849
subst 844 194 484 848 850
subst 841 842 484 843 851
subst 840 218 484 852 850
subst 834 484 218 853 848
subst 834 218 217 838 854
mp 832 833 855
intro 856
mp 788 831 857
mp 783 283 858
intro 859
gen 860
mp 221 283 861
intro 862
dne 863
mp 198 283 864
intro 865
gen 866
mp 224 283 867
intro 868
dne 869
intro 870
gen 871
gen 872
mp 232 779 873
intro 874
+ 5 17
= 194 876
imp 877 76
all 878
imp 879 76
= 272 17
imp 881 76
all 882
imp 883 76
= 272 18
imp 885 76
all 886
imp 887 76
imp 888 305
imp 884 889
= 238 17
imp 891 76
all 892
imp 893 76
= 238 18
imp 895 76
all 896
imp 897 76
imp 898 796
imp 894 899
all 900
spec 210 17 283
spec 901 1 902
spec 890 5 903
mp 206 904 283
= 25 42
spec 15 5 283
spec 906 1 907
subst 305 8 13 908 283
mp 880 905 909
intro 910
intro 911
gen 912
gen 913
gen 914
mp 216 875 915
intro 916
= 272 269
imp 918 76
all 919
= 238 99
imp 921 76
all 922
imp 923 76
+ 388 1
= 925 114
imp 926 76
all 927
imp 928 76
= 17 0
= 1 99
refl 17
law 932
subst 931 17 0 283 933
spec 79 114 283
subst 810 0 17 934 935
intro 936
= 100 0
imp 938 76
all 939
imp 940 76
spec 192 17 283
+ 0 114
= 594 943
imp 944 76
all 945
imp 946 76
+ 0 5
= 598 948
imp 949 76
all 950
imp 951 76
= 115 0
imp 953 76
all 954
imp 955 76
imp 952 956
+ 234 5
+ 958 1
= 959 18
imp 960 76
all 961
imp 962 76
= 647 17
imp 964 76
all 965
imp 966 76
imp 963 967
all 968
spec 141 17 283
spec 969 0 970
spec 957 99 971
= 925 943
imp 973 76
all 974
imp 975 76
= 594 388
imp 977 76
all 978
imp 979 76
+ 535 1
+ 234 114
= 981 982
imp 983 76
all 984
imp 985 76
+ 982 1
= 987 5
imp 988 76
all 989
imp 990 76
= 981 5
imp 992 76
all 993
imp 994 76
imp 991 995
imp 986 996
+ 0 99
+ 234 337
+ 999 1
= 1000 17
imp 1001 76
all 1002
imp 1003 76
= 1000 5
imp 1005 76
all 1006
imp 1007 76
imp 95 1008
imp 1004 1009
all 1010
spec 112 237 283
spec 1011 269 1012
spec 997 998 1013
= 237 269
= 524 1
imp 1016 995
spec 97 237 283
spec 1017 269 1018
= 1 388
spec 588 17 589
refl 269
law 1022
subst 1020 269 237 1021 1023
mp 1015 1019 1024
mp 980 1014 1025
= 115 943
imp 1027 76
all 1028
imp 1029 76
= 987 234
imp 1031 76
all 1032
imp 1033 76
= 647 5
imp 1035 76
all 1036
imp 1037 76
imp 1038 991
imp 1034 1039
+ 337 234
+ 1041 1
= 1042 17
imp 1043 76
all 1044
imp 1045 76
= 1042 5
imp 1047 76
all 1048
imp 1049 76
imp 95 1050
imp 1046 1051
all 1052
spec 112 269 283
spec 1053 99 1054
spec 1040 998 1055
mp 929 1056 283
= 99 998
= 114 1
imp 1059 1038
spec 97 99 283
spec 1060 998 1061
= 1 943
spec 3 99 283
refl 998
law 1065
subst 1063 998 99 1064 1066
mp 1058 1062 1067
mp 1030 1057 1068
mp 976 1026 1069
mp 947 972 1070
mp 941 942 1071
mp 930 937 1072
intro 1073
+ 235 1
= 1075 114
imp 1076 76
all 1077
imp 1078 76
= 925 235
imp 1080 76
all 1081
imp 1082 76
= 987 544
imp 1084 76
all 1085
imp 1086 76
+ 544 1
= 1088 5
imp 1089 76
all 1090
imp 1091 76
imp 1092 991
imp 1087 1093
spec 1053 272 1054
spec 1094 99 1095
= 269 272
= 388 1
imp 1098 991
spec 97 269 283
spec 1099 272 1100
= 1 235
refl 272
law 1103
subst 1102 272 269 283 1104
mp 1097 1101 1105
mp 1083 1096 1106
* 234 17
+ 1108 1
= 1109 114
imp 1110 76
all 1111
imp 1112 76
= 1075 1108
imp 1114 76
all 1115
imp 1116 76
* 337 99
= 1088 1118
imp 1119 76
all 1120
imp 1121 76
+ 1118 1
= 1123 5
imp 1124 76
all 1125
imp 1126 76
imp 1127 1092
imp 1122 1128
+ 738 1
= 1130 17
imp 1131 76
all 1132
imp 1133 76
= 1130 5
imp 1135 76
all 1136
imp 1137 76
imp 95 1138
imp 1134 1139
all 1140
spec 112 272 283
spec 1141 270 1142
spec 1129 99 1143
= 647 234
imp 1145 76
all 1146
imp 1147 76
+ 337 1
= 1149 337
imp 1150 76
all 1151
imp 1152 76
= 1088 338
imp 1154 76
all 1155
imp 1156 76
imp 95 1157
imp 1153 1158
+ 360 1
= 1160 360
imp 1161 76
all 1162
imp 1163 76
* 360 17
+ 1165 1
= 1166 361
imp 1167 76
all 1168
imp 1169 76
imp 95 1170
imp 1164 1171
all 1172
v n8
+ 1174 1
= 1175 99
imp 1176 76
all 1177
imp 1178 76
* 1174 17
+ 1180 1
= 1181 122
imp 1182 76
all 1183
imp 1184 76
imp 95 1185
imp 1179 1186
all 1187
all 1188
spec 131 114 283
spec 1189 114 1190
spec 1173 1 1191
spec 1159 5 1192
spec 84 114 283
mp 1148 1193 1194
imp 108 76
= 8 99
imp 1197 76
all 1198
imp 1199 76
imp 1196 1200
spec 173 5 283
spec 1201 1 1202
mp 167 1203 283
mp 171 1195 1204
mp 1117 1144 1205
= 270 99
= 1108 1
imp 1208 1127
spec 97 270 283
spec 1209 99 1210
mp 1207 1211 283
mp 1113 1206 1212
mp 1079 1107 1213
mp 929 1074 1214
mp 924 283 1215
intro 1216
= 340 114
imp 1218 76
all 1219
imp 1220 76
spec 1219 1 283
= 405 388
+ 1 338
= 1224 587
= 338 114
imp 1225 1226
+ 1 1165
= 1228 13
= 1165 5
imp 1229 1230
all 1231
spec 46 238 283
spec 1232 99 1233
spec 1227 114 1234
= 708 1
+ 1108 238
+ 1118 338
= 1238 1
* 234 25
* 337 133
= 1241 1
= 1241 340
refl 1240
law 1244
subst 1243 25 5 283 1245
subst 1242 235 388 283 1246
= 1 1241
* 337 100
+ 1118 340
= 1249 1250
* 360 8
+ 361 363
= 1252 1253
all 1254
spec 67 234 283
spec 1255 17 1256
spec 1251 1 1257
subst 1248 1240 1237 1258 1245
subst 1239 1240 388 1247 1259
= 708 1224
= 1 1118
refl 1108
law 1263
subst 1262 1108 114 283 1264
refl 405
law 1266
subst 1261 114 1108 1265 1267
subst 1236 1237 388 1260 1268
mp 1223 1235 1269
mp 921 1222 1270
intro 1271
mp 1221 283 1272
intro 1273
gen 1274
mp 94 283 1275
intro 1276
dne 1277
mp 924 283 1278
intro 1279
mp 167 1217 1280
intro 1281
dne 1282
mp 924 283 1283
intro 1284
gen 1285
mp 920 283 1286
intro 1287
dne 1288
mp 884 283 1289
intro 1290
gen 1291
mp 197 283 1292
intro 1293
dne 1294
intro 1295
intro 1296
gen 1297
gen 1298
gen 1299
mp 211 917 1300
intro 1301
spec 186 1 283
spec 185 0 1303
mp 191 1304 283
spec 89 1 283
mp 89 1305 1306
intro 1307
gen 1308
mp 193 1302 1309
intro 1310
= 144 17
imp 1312 76
all 1313
imp 1314 76
spec 156 5 283
s 99
+ 1317 1
= 1318 17
imp 1319 76
all 1320
imp 1321 76
= 1318 5
imp 1323 76
all 1324
imp 1325 76
imp 95 1326
imp 1322 1327
s 114
+ 1329 1
= 1330 17
imp 1331 76
all 1332
imp 1333 76
= 1330 5
imp 1335 76
all 1336
imp 1337 76
imp 95 1338
imp 1334 1339
all 1340
spec 112 6 283
spec 1341 1 1342
spec 1328 5 1343
imp 475 76
imp 1345 1326
imp 108 1346
spec 182 5 283
spec 1347 1 1348
mp 95 1349 283
mp 175 1350 283
mp 179 1344 1351
mp 171 1352 283
mp 1315 1316 1353
intro 1354
dne 1355
intro 1356
intro 1357
gen 1358
gen 1359
mp 187 1311 1360
intro 1361
spec 165 1 283
mp 159 1363 283
= 1330 99
imp 1365 76
all 1366
imp 1367 76
spec 1366 1 283
+ 1329 5
= 1370 1
+ 114 17
= 1 1372
refl 133
law 1374
subst 1373 133 17 283 1375
subst 931 17 133 1376 933
= 1370 115
= 1 17
refl 5
law 1380
subst 1379 5 160 283 1381
s 0
+ 1 99
+ 1383 1384
+ 99 160
+ 114 6
= 1 1387
= 1387 1
+ 1383 1
+ 99 1390
+ 1383 5
+ 114 1392
= 1393 1
+ 1383 100
+ 1383 597
= 1396 1390
spec 588 1 589
refl 1395
law 1399
subst 1397 100 1384 1398 1400
+ 114 1390
+ 1383 115
= 1402 1403
+ 234 8
+ 5 647
= 1405 1406
all 1407
spec 34 99 283
spec 1408 1383 1409
spec 1404 1 1410
subst 1394 1395 1385 1401 1411
= 1387 115
= 6 1
+ 1 1383
spec 15 1 283
spec 14 1383 1416
+ 5 1383
= 1 1418
= 1418 1
+ 1 0
s 1421
s 398
= 1423 160
add0 1
law 1425
refl 1422
law 1427
subst 1424 1421 1 1426 1428
addS 1 0
law 1430
subst 1420 1422 160 1429 1431
refl 1415
law 1433
subst 1419 1415 160 1432 1434
subst 1414 1415 1390 1417 1435
refl 1386
law 1437
subst 1413 160 1390 1436 1438
subst 1389 1391 1385 1412 1439
subst 1388 1386 1385 1440 1438
+ 1383 99
+ 1442 1
+ 1383 114
+ 1444 5
= 1445 1
+ 1444 1
= 1447 1403
+ 1392 1
+ 1383 8
= 1449 1450
all 1451
spec 23 1383 283
spec 1452 99 1453
spec 1448 1 1454
subst 1446 1395 1385 1401 1455
= 1370 13
= 1329 1
+ 99 1383
spec 588 1383 589
+ 114 1383
= 1 1461
= 1461 1
s 309
s 421
= 1465 160
add0 99
law 1467
refl 1464
law 1469
subst 1466 309 99 1468 1470
addS 99 0
law 1472
subst 1463 1464 1317 1471 1473
refl 1459
law 1475
subst 1462 1459 1317 1474 1476
subst 1458 1459 1442 1460 1477
refl 1318
law 1479
subst 1457 1317 1442 1478 1480
subst 1371 1443 1385 1456 1481
subst 1371 1385 1386 1441 1482
subst 1378 160 5 1382 1483
subst 1371 133 17 1377 1484
mp 1319 1369 1485
intro 1486
mp 1368 283 1487
intro 1488
gen 1489
mp 163 1364 1490
intro 1491
dne 1492
mp 1322 283 1493
intro 1494
= 99 1
= 99 100
= 1 5
refl 1
law 1499
subst 1498 1 0 283 1500
= 1 309
add0 17
law 1503
refl 319
law 1505
subst 1502 319 17 1504 1506
subst 1497 0 1 1501 1507
subst 1496 25 5 283 1508
mp 37 283 1509
intro 1510
dne 1511
mp 1322 283 1512
intro 1513
mp 159 1495 1514
intro 1515
dne 1516
mp 1322 283 1517
intro 1518
gen 1519
mp 94 283 1520
intro 1521
dne 1522
intro 1523
intro 1524
gen 1525
gen 1526
mp 183 1362 1527
intro 1528
imp 179 76
= 8 143
imp 1531 76
all 1532
imp 1533 76
imp 1530 1534
all 1535
imp 173 1536
all 1537
imp 89 76
imp 1539 191
all 1540
ind 173
mp 89 283 1306
intro 1543
dne 1544
intro 1545
gen 1546
mp 1541 1542 1547
= 25 1317
imp 1549 76
all 1550
imp 1551 76
= 8 1329
imp 1553 76
all 1554
imp 1555 76
spec 150 1 283
spec 149 17 1557
= 115 5
imp 1559 76
all 1560
imp 1561 76
imp 1562 76
= 8 114
imp 1564 76
all 1565
imp 1566 76
imp 1563 1567
spec 1568 1 283
= 1330 6
imp 1570 76
all 1571
imp 1572 76
imp 1562 1573
spec 150 17 283
spec 1574 1 1575
mp 108 1576 283
subst 1338 160 5 1382 1577
mp 1322 283 1578
intro 1579
mp 1196 1569 1580
mp 1200 1558 1581
subst 1556 160 5 1382 1582
mp 1552 283 1583
intro 1584
gen 1585
mp 163 1364 1586
intro 1587
dne 1588
mp 1534 283 1589
intro 1590
= 8 1317
imp 1592 76
all 1593
imp 1594 76
spec 89 6 283
subst 1595 0 1 1501 1596
mp 1534 283 1597
intro 1598
mp 159 1591 1599
intro 1600
dne 1601
intro 1602
gen 1603
intro 1604
gen 1605
mp 1538 1548 1606
mp 174 1529 1607
intro 1608
= 160 0
imp 1610 76
= 6 160
imp 1612 76
all 1613
imp 1614 76
imp 1611 1615
imp 165 1616
all 1617
= 0 0
imp 1619 76
= 0 160
imp 1621 76
all 1622
imp 1623 76
imp 1620 1624
ind 165
refl 0
law 1627
mp 1619 283 1628
intro 1629
dne 1630
intro 1631
mp 1625 1626 1632
= 160 160
spec 1613 1 283
refl 160
law 1636
mp 1634 1635 1637
intro 1638
intro 1639
intro 1640
gen 1641
mp 1618 1633 1642
mp 166 1609 1643
intro 1644
nz 1
law 1646
+ 5 160
= 1648 398
+ 1 6
= 1650 1421
= 6 0
imp 1651 1652
+ 1 143
= 1654 13
= 143 5
imp 1655 1656
all 1657
spec 46 160 283
spec 1658 0 1659
spec 1653 5 1660
+ 17 6
= 1662 1
+ 143 5
= 1664 1
subst 1665 5 398 404 283
+ 1383 13
= 1 1664
+ 1383 17
+ 1669 5
= 1670 1
+ 1383 18
= 1672 1390
refl 1450
law 1674
subst 1673 8 13 908 1675
+ 1669 1
+ 1383 25
= 1677 1678
spec 1452 5 1453
spec 1679 1 1680
subst 1671 1450 1667 1676 1681
= 1664 13
= 143 1
spec 906 1383 907
+ 17 1383
= 1 1686
= 1686 1
s 319
= 1689 160
refl 1423
law 1691
subst 1690 398 5 401 1692
addS 5 0
law 1694
subst 1688 1423 6 1693 1695
refl 1418
law 1697
subst 1687 1418 6 1696 1698
subst 1684 1418 1392 1685 1699
refl 7
law 1701
subst 1683 6 1392 1700 1702
subst 1665 1449 1667 1682 1703
subst 1668 7 1667 1704 1702
+ 5 1390
+ 17 1392
= 1707 1
+ 17 1390
= 1709 1678
+ 99 8
+ 5 100
= 1711 1712
all 1713
spec 34 5 283
spec 1714 1383 1715
spec 1710 1 1716
subst 1708 1450 1667 1676 1717
= 1662 25
refl 1648
law 1720
subst 1719 160 1390 1436 1721
subst 1663 1706 1667 1718 1722
subst 1663 1667 7 1705 1723
subst 1663 7 398 1666 1724
mp 1649 1661 1725
mp 1610 1647 1726
mp 76 283 1727
intro 1728
gen 1729
mp 154 283 1730
intro 1731
dne 1732
intro 1733
gen 1734
mp 157 1645 1735
intro 1736
= 1318 143
imp 1738 76
all 1739
imp 1740 76
spec 1739 1 283
+ 1317 5
= 1743 160
= 1 133
refl 25
law 1746
subst 1745 25 5 283 1747
subst 1379 5 25 1748 1381
= 1743 1
+ 1383 42
s 25
s 133
= 1 1753
= 1753 1
+ 42 1383
+ 5 99
+ 1757 1383
= 1758 1
+ 1 1669
= 1706 1450
spec 34 1 283
spec 33 1383 1762
spec 1761 17 1763
+ 1 1686
+ 5 1459
= 1766 8
= 100 1384
spec 15 17 283
spec 1768 1383 1769
refl 1765
law 1771
subst 1767 1686 1669 1770 1772
+ 1757 1
= 1774 1712
spec 23 1 283
spec 22 17 1776
spec 1775 1383 1777
subst 1759 1765 1760 1773 1778
subst 1759 1760 1751 1764 1779
s 42
= 1 1758
+ 42 0
s 1783
+ 1757 0
s 1785
= 1786 160
add0 42
law 1788
refl 1784
law 1790
subst 1787 1783 42 1789 1791
addS 42 0
law 1793
subst 1759 1784 1781 1792 1794
refl 1756
law 1796
subst 1782 1756 1781 1795 1797
= 1753 160
spec 1768 1 1769
refl 1752
law 1801
subst 1799 25 42 1800 1802
subst 1755 1781 1756 1798 1803
subst 1755 1756 1751 1780 1804
subst 1754 1752 1751 1805 1802
+ 1442 5
= 1807 1
+ 1383 133
= 1809 1390
refl 1678
law 1811
subst 1810 25 42 1800 1812
= 1443 1395
spec 1452 17 1453
spec 1814 1 1815
subst 1808 1678 1751 1813 1816
= 1743 13
= 1317 1
= 1 1459
= 1459 1
= 1464 160
refl 1689
law 1823
subst 1822 319 17 1504 1824
addS 17 0
law 1826
subst 1821 1689 143 1825 1827
refl 1686
law 1829
subst 1820 1686 143 1828 1830
subst 1819 1686 1669 1770 1831
refl 144
law 1833
subst 1818 143 1669 1832 1834
subst 1750 1677 1751 1817 1835
subst 1750 1751 1752 1806 1836
subst 1744 25 5 1749 1837
mp 145 1742 1838
intro 1839
mp 1741 283 1840
intro 1841
gen 1842
mp 94 283 1843
intro 1844
dne 1845
intro 1846
gen 1847
gen 1848
mp 151 1737 1849
intro 1850
spec 117 1 283
+ 100 5
= 1853 18
= 598 100
= 597 99
imp 1855 1856
+ 234 17
+ 1858 1
= 1859 8
= 1858 5
imp 1860 1861
all 1862
spec 40 100 283
spec 1863 17 1864
spec 1857 5 1865
+ 597 17
= 1867 1
+ 1 1757
+ 1372 5
= 1 1870
= 1870 1
+ 233 5
= 1873 1
+ 5 1384
spec 1714 1 1715
spec 32 99 1876
+ 17 597
= 1878 25
refl 1712
law 1880
subst 1879 100 1384 1398 1881
+ 233 1
+ 17 115
= 1883 1884
= 134 1711
all 1886
spec 23 5 283
spec 1887 99 1888
spec 1885 1 1889
subst 1874 1712 1875 1882 1890
subst 1874 1875 1869 1877 1891
= 1870 13
spec 588 5 589
refl 134
law 1895
subst 1893 133 1757 1894 1896
subst 1872 1774 1869 1892 1897
subst 1871 134 1869 1898 1896
+ 1384 5
+ 5 114
+ 1901 17
= 1902 1
+ 1 133
+ 5 1372
= 1905 8
refl 1904
law 1907
subst 1906 133 1757 1894 1908
+ 1901 1
= 1910 576
spec 22 99 1776
spec 1911 5 1912
subst 1903 1904 1869 1909 1913
= 1867 42
refl 1853
law 1916
subst 1915 100 1384 1398 1917
subst 1868 1900 1869 1914 1918
subst 1868 1869 134 1899 1919
subst 1868 134 18 283 1920
mp 1854 1866 1921
mp 101 1852 1922
intro 1923
mp 119 283 1924
intro 1925
gen 1926
mp 137 283 1927
intro 1928
dne 1929
intro 1930
gen 1931
gen 1932
gen 1933
mp 142 1851 1934
intro 1935
* 234 99
+ 1937 1
= 1938 120
imp 1939 76
all 1940
imp 1941 76
* 337 114
+ 1943 1
= 1944 1937
imp 1945 76
all 1946
imp 1947 76
* 5 99
+ 1949 272
+ 1937 1950
= 1951 120
spec 1946 1950 283
* 17 114
+ 1954 57
+ 1943 1955
= 1956 484
= 1 234
+ 337 17
= 1 1959
refl 958
law 1961
subst 1960 958 114 283 1962
refl 114
law 1964
subst 1958 114 958 1963 1965
* 1959 5
+ 1954 1967
+ 1943 1968
* 1959 1
= 1969 1970
= 1 597
refl 100
law 1973
subst 1972 100 17 283 1974
subst 931 17 100 1975 933
= 1969 1
* 99 234
+ 1949 1978
+ 560 1979
+ 57 1980
* 958 100
* 1959 597
= 1 1983
= 1983 1
+ 5 234
* 1986 1384
+ 17 337
* 1988 1901
= 1989 1
+ 57 1949
+ 560 1978
+ 1991 1992
* 5 17
+ 1994 1954
* 114 337
+ 566 1996
+ 1995 1997
= 1998 1
+ 1949 1992
+ 57 2000
+ 1954 1997
+ 1994 2002
+ 1994 1
= 2003 2004
+ 1954 571
+ 1954 1
+ 566 2007
= 2006 2008
+ 1978 8
+ 1978 1
+ 5 2011
= 2010 2012
all 2013
spec 34 1949 283
spec 2014 560 2015
spec 2009 1978 2016
refl 2001
law 2018
subst 2005 2000 1980 2017 2019
+ 1995 1
+ 1994 2007
= 2021 2022
* 17 99
+ 2024 5
+ 2025 1
+ 2024 8
= 2026 2027
all 2028
spec 23 57 283
spec 2029 1949 2030
spec 2023 1992 2031
subst 1999 2001 1981 2020 2032
* 5 1384
* 234 1384
+ 2034 2035
* 17 1901
* 337 1901
+ 2037 2038
= 2039 1
+ 1991 2035
+ 1995 2038
= 2042 2021
= 2038 1
+ 238 1937
+ 338 1943
= 2046 1
+ 560 1937
+ 566 1943
= 2049 571
spec 608 99 609
refl 2048
law 2052
subst 2050 1937 1978 2051 2053
+ 1 1943
= 2046 2055
refl 2045
law 2057
subst 2056 238 560 610 2058
subst 2047 2048 1992 2054 2059
* 337 8
+ 338 340
= 2061 2062
spec 1255 1 1256
spec 2063 99 2064
subst 2044 2045 1992 2060 2065
refl 2041
law 2067
subst 2043 2035 1992 2066 2068
+ 1 2038
= 2039 2070
= 2037 1
+ 52 1949
+ 62 1954
+ 1 1954
= 2074 2075
= 63 477
spec 59 5 283
spec 2077 1 2078
refl 2073
law 2080
subst 2076 52 57 2079 2081
* 99 8
+ 122 194
= 2083 2084
all 2085
spec 67 5 283
spec 2086 1 2087
spec 65 99 2088
subst 2072 2073 1991 2082 2089
refl 2036
law 2091
subst 2071 2034 1991 2090 2092
subst 2040 2041 1993 2069 2093
* 1988 1
+ 63 340
= 2095 2096
* 133 1
+ 194 52
= 2098 2099
all 2100
spec 73 5 283
spec 2101 234 2102
spec 2097 1384 2103
subst 1990 2036 1993 2094 2104
subst 1990 1993 1981 2033 2105
* 1986 100
* 1988 597
= 2108 2095
refl 2107
law 2110
subst 2109 100 1384 1398 2111
* 1 597
= 1983 2113
+ 1 337
= 1149 2115
spec 15 234 283
spec 2116 5 2117
refl 1982
law 2119
subst 2114 958 1986 2118 2120
subst 1985 2107 1987 2112 2121
subst 1985 1987 1981 2106 2122
subst 1984 1982 1981 2123 2120
+ 560 1949
+ 57 2125
+ 1978 2126
+ 566 1954
+ 1994 2128
+ 1996 2129
= 2130 1
+ 1978 2125
+ 57 2132
+ 1996 2128
+ 1994 2134
= 2135 2004
= 2134 1
+ 1978 1949
+ 560 2138
+ 1996 1954
+ 566 2140
= 2141 571
+ 1996 1
+ 1 1996
= 2143 2144
spec 15 1978 283
spec 2145 1949 2146
refl 2139
law 2148
subst 2142 2138 1979 2147 2149
+ 1996 571
+ 566 2143
= 2151 2152
* 234 360
+ 2154 8
+ 2154 1
+ 5 2156
= 2155 2157
all 2158
spec 34 1978 283
spec 2159 560 2160
spec 2153 1949 2161
subst 2137 2139 1980 2150 2162
refl 2133
law 2164
subst 2136 2132 1980 2163 2165
+ 1996 2004
+ 1994 2143
= 2167 2168
spec 2159 57 2160
spec 2169 2125 2170
subst 2131 2133 1981 2166 2171
* 958 1
+ 1949 2173
+ 1978 2174
+ 1996 1968
= 2176 2143
= 1968 1
+ 57 560
+ 1949 2179
+ 1994 566
+ 1954 2181
= 2182 1
+ 1949 560
+ 57 2184
+ 1954 566
+ 1994 2186
= 2187 2004
= 2007 2075
spec 15 1949 283
spec 2189 560 2190
refl 2185
law 2192
subst 2188 2184 2125 2191 2193
+ 1954 2004
= 2195 2022
spec 2014 57 2015
spec 2196 560 2197
subst 2183 2185 2126 2194 2198
= 1968 2007
= 1967 1
* 1986 1
* 1988 5
= 2203 1
+ 52 238
+ 62 338
= 2206 1
+ 57 238
+ 1994 338
= 2209 2004
refl 2208
law 2211
subst 2210 238 560 610 2212
= 2206 1224
refl 2205
law 2215
subst 2214 52 57 2079 2216
subst 2207 2208 2179 2213 2217
spec 2097 1 2103
subst 2204 2205 2179 2218 2219
= 1967 57
refl 2173
law 2222
subst 2221 958 1986 2118 2223
subst 2201 2202 2179 2220 2224
refl 2174
law 2226
subst 2200 2173 2179 2225 2227
subst 2178 2180 2126 2199 2228
refl 2175
law 2230
subst 2177 2174 2126 2229 2231
+ 1 1968
= 1969 2233
+ 1937 2174
refl 2235
law 2236
subst 2234 1937 1978 2051 2237
subst 1977 2175 2127 2232 2238
subst 1977 2127 1981 2172 2239
subst 1977 1981 1982 2124 2240
subst 1971 100 17 1976 2241
subst 1957 958 114 1966 2242
mp 1952 1953 2243
intro 2244
mp 1948 283 2245
intro 2246
gen 2247
mp 103 283 2248
intro 2249
dne 2250
mp 1942 283 2251
intro 2252
gen 2253
mp 118 283 2254
intro 2255
dne 2256
intro 2257
intro 2258
gen 2259
gen 2260
gen 2261
gen 2262
mp 132 1936 2263
intro 2264
= 115 17
imp 2266 76
all 2267
imp 2268 76
= 647 99
imp 2270 76
all 2271
imp 2272 76
= 575 17
spec 2271 8 283
+ 234 18
= 2276 1
= 2276 13
= 1 114
= 1 1858
refl 597
law 2281
subst 2280 597 99 283 2282
refl 99
law 2284
subst 2279 99 597 2283 2285
+ 1 1901
+ 1858 5
= 1 2288
= 2288 1
+ 17 234
+ 2291 5
= 2292 1
+ 5 587
spec 32 114 1876
+ 17 958
= 2296 25
spec 649 1 650
refl 576
law 2299
subst 2297 115 587 2298 2300
+ 2291 1
+ 17 647
= 2302 2303
spec 1887 114 1888
spec 2304 1 2305
subst 2293 576 2294 2301 2306
subst 2293 2294 2287 2295 2307
= 2288 13
spec 649 5 650
refl 598
law 2311
subst 2309 597 1901 2310 2312
subst 2290 1910 2287 2308 2313
subst 2289 598 2287 2314 2312
+ 114 13
+ 234 876
= 2317 1
+ 1 597
+ 5 1858
= 2320 8
refl 2319
law 2322
subst 2321 597 1901 2310 2323
+ 337 8
+ 5 1149
= 2325 2326
all 2327
spec 34 114 283
spec 2328 1 2329
spec 1407 5 2330
subst 2318 2319 2287 2324 2331
= 2276 647
refl 575
law 2334
subst 2333 8 13 908 2335
subst 2277 2316 2287 2332 2336
subst 2277 2287 598 2315 2337
subst 2278 597 99 2286 2338
subst 2277 100 17 1976 2339
mp 2274 2275 2340
intro 2341
mp 2273 283 2342
intro 2343
gen 2344
mp 103 283 2345
intro 2346
dne 2347
mp 2269 283 2348
intro 2349
gen 2350
mp 103 283 2351
intro 2352
dne 2353
intro 2354
intro 2355
gen 2356
gen 2357
gen 2358
mp 113 2265 2359
intro 2360
= 398 1
spec 93 0 283
= 319 1
subst 2364 5 1 283 401
mp 2362 2363 2365
intro 2366
intro 2367
gen 2368
gen 2369
mp 98 2361 2370
intro 2371
spec 87 1 283
spec 3 1 283
mp 3 2373 2374
intro 2375
gen 2376
mp 90 2372 2377
intro 2378
= 1421 1
spec 82 0 283
mp 2380 2381 1426
intro 2382
gen 2383
mp 85 2379 2384
intro 2385
* 1 0
= 2387 0
spec 77 0 283
mul0 1
law 2390
mp 2388 2389 2391
intro 2392
gen 2393
mp 80 2386 2394
intro 2395
* 269 5
= 2397 1
* 1 18
* 5 269
= 2400 1
+ 477 57
+ 1949 1994
= 2403 1
+ 63 57
+ 122 1994
+ 122 1
= 2406 2407
spec 59 1 283
spec 58 5 2409
refl 2405
law 2411
subst 2408 57 52 2410 2412
+ 1 1994
= 2403 2414
spec 58 17 2409
refl 2402
law 2417
subst 2415 477 63 2416 2418
subst 2404 2405 70 2413 2419
* 5 100
+ 1949 52
= 2421 2422
spec 67 1 283
spec 66 17 2424
spec 2423 5 2425
subst 2401 2402 70 2420 2426
* 269 1
* 1 269
= 2428 2429
spec 59 18 283
spec 2430 1 2431
subst 2398 2399 70 2427 2432
gen 2433
gen 2434
gen 2435
mp 74 2396 2436
intro 2437
* 17 1648
* 17 160
+ 62 2440
= 2439 2441
imp 65 2442
all 2443
* 5 1421
* 5 0
+ 52 2446
= 2445 2447
ind 65
* 17 398
= 2450 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 2454 2455
= 1 469
mul0 5
law 2458
refl 2446
law 2460
subst 2457 2446 0 2459 2461
refl 2453
law 2463
subst 2456 0 2446 2462 2464
= 1 2454
add0 52
law 2467
subst 2466 2453 52 2468 2464
subst 2452 2453 2447 2465 2469
= 2450 63
refl 2445
law 2472
subst 2471 1421 1 1426 2473
subst 2451 52 2447 2470 2474
mp 2448 2449 2475
* 99 1662
= 2477 1
* 17 9
s 18
* 99 2480
= 2481 1
+ 61 17
* 99 18
+ 2484 99
= 2485 1
+ 64 17
* 99 17
+ 2488 122
+ 2489 99
= 2490 1
+ 63 17
+ 62 2492
+ 122 99
+ 2488 2494
+ 2488 1
= 2495 2496
* 99 6
= 1 2498
mulS 17 1
law 2500
refl 2440
law 2502
subst 2499 2440 2492 2501 2503
refl 2493
law 2505
subst 2497 2492 2440 2504 2506
+ 2489 1
+ 2488 2407
= 2508 2509
* 114 99
+ 2511 5
+ 2512 1
+ 2511 8
= 2513 2514
all 2515
spec 23 62 283
spec 2516 63 2517
spec 2510 17 2518
subst 2491 2493 2441 2507 2519
= 2485 1384
refl 2483
law 2522
subst 2521 61 64 283 2523
subst 2486 2487 2441 2520 2524
mulS 17 8
law 2526
subst 2482 2483 2441 2525 2527
= 2477 194
addS 5 1
law 2530
refl 2439
law 2532
subst 2529 1648 9 2531 2533
subst 2478 2479 2441 2528 2534
intro 2535
gen 2536
mp 2444 2476 2537
gen 2538
gen 2539
mp 68 2438 2540
intro 2541
* 5 160
* 160 5
= 2543 2544
imp 58 2545
all 2546
= 2387 48
ind 58
= 2446 1
* 0 5
= 1 2551
spec 49 1 283
refl 48
law 2554
subst 2552 48 0 2553 2555
subst 2550 0 48 2556 2391
mp 2548 2549 2557
* 17 6
= 2559 1
+ 52 5
+ 62 17
= 2562 1
+ 57 5
* 6 17
= 1 2565
spec 55 1 283
spec 54 5 2567
refl 2544
law 2569
subst 2566 2544 2564 2568 2570
= 2562 42
refl 2561
law 2573
subst 2572 52 57 283 2574
subst 2563 2564 2544 2571 2575
mulS 5 1
law 2577
subst 2560 2561 2544 2576 2578
intro 2579
gen 2580
mp 2547 2558 2581
gen 2582
mp 60 2542 2583
intro 2584
* 6 160
+ 2543 160
= 2586 2587
imp 54 2588
all 2589
* 160 0
+ 2387 0
= 2591 2592
ind 54
* 6 0
= 2595 1
= 0 1
+ 2446 0
= 1 2598
add0 2387
law 2600
refl 2592
law 2602
subst 2599 2592 2387 2601 2603
= 1 2446
refl 2387
law 2606
subst 2605 2387 0 2391 2607
subst 2597 2387 2592 2604 2608
mul0 160
law 2610
subst 2596 0 2592 2609 2611
mp 2593 2594 2612
* 143 6
= 2614 1
+ 51 6
* 143 5
+ 2617 143
= 2618 1
+ 53 6
+ 62 5
+ 2621 143
= 2622 1
+ 53 5
s 2624
+ 2621 17
s 2626
= 2627 1
+ 2561 1
s 2629
+ 2562 5
s 2631
= 2632 1
+ 2561 160
+ 2562 6
= 2635 1650
= 1 2559
refl 2543
law 2638
subst 2637 2543 2561 2578 2639
refl 2634
law 2641
subst 2636 2561 2543 2640 2642
= 1 2635
addS 2561 1
law 2645
subst 2644 2634 2630 2646 2642
subst 2633 2634 2587 2643 2647
= 2627 160
+ 2621 1
+ 2455 5
= 2650 2651
+ 2488 5
+ 2653 1
+ 2496 5
= 2654 2655
all 2656
spec 29 52 283
spec 2657 1 2658
spec 2652 5 2659
refl 2625
law 2661
subst 2649 2624 2629 2660 2662
subst 2628 2630 2587 2648 2663
addS 53 5
law 2665
subst 2623 2625 2587 2664 2666
= 2618 1654
refl 2616
law 2669
subst 2668 51 53 283 2670
subst 2619 2620 2587 2667 2671
mulS 6 1
law 2673
subst 2615 2616 2587 2672 2674
intro 2675
gen 2676
mp 2590 2613 2677
gen 2678
mp 56 2585 2679
intro 2680
* 0 160
= 2682 0
imp 49 2683
all 2684
* 0 0
= 2686 0
ind 49
mul0 0
law 2689
mp 2687 2688 2690
* 0 6
= 2692 1
+ 48 0
+ 2551 0
= 2695 1
add0 48
law 2697
subst 2696 48 0 283 2698
mulS 0 1
law 2700
subst 2693 2694 0 2699 2701
intro 2702
gen 2703
mp 2685 2691 2704
mp 50 2681 2705
intro 2706
= 100 25
= 99 17
imp 2708 2709
= 115 8
= 114 5
imp 2711 2712
all 2713
spec 40 17 283
spec 2714 5 2715
spec 2710 1 2716
= 133 1
= 1757 1
spec 14 5 1416
subst 2719 13 8 2720 283
subst 2718 42 8 2721 1800
mp 36 2717 2722
intro 2723
gen 2724
gen 2725
gen 2726
mp 47 2707 2727
intro 2728
+ 17 160
= 2730 1648
imp 2731 37
imp 38 2732
all 2733
= 398 1421
imp 2735 91
ind 38
subst 2364 1421 1 1426 283
subst 475 398 1 2738 404
intro 2739
mp 2736 2737 2740
= 1752 9
inj 25 8
law 2743
+ 99 6
= 2745 1
subst 2746 1648 9 2531 283
= 1 2745
addS 17 1
law 2749
refl 2730
law 2751
subst 2748 2730 1752 2750 2752
subst 1755 2730 9 2747 2753
mp 2742 2744 2754
mp 36 283 2755
intro 2756
intro 2757
gen 2758
mp 2734 2741 2759
gen 2760
gen 2761
mp 41 2729 2762
intro 2763
+ 99 18
= 2765 1
+ 269 5
= 2767 1
+ 876 1
+ 237 1
+ 17 100
= 2770 2771
spec 1887 17 1888
spec 2772 1 2773
= 2767 13
spec 1768 5 1769
refl 19
law 2777
subst 2775 18 876 2776 2778
subst 2768 2769 31 2774 2779
= 1 2767
+ 269 1
+ 99 25
= 2782 2783
spec 600 5 601
spec 2784 1 2785
subst 2781 19 20 2786 2778
subst 2766 19 31 2780 2787
gen 2788
gen 2789
gen 2790
mp 35 2764 2791
intro 2792
+ 17 13
+ 133 17
= 1 2795
spec 600 1 601
spec 1886 5 2797
refl 26
law 2799
subst 2796 26 2794 2798 2800
= 2765 100
refl 20
law 2803
subst 2802 8 13 908 2804
subst 2766 2794 26 2801 2805
subst 2768 20 26 2806 2786
gen 2807
gen 2808
gen 2809
mp 30 2793 2810
intro 2811
+ 18 160
+ 17 1648
= 2813 2814
imp 21 2815
all 2816
+ 8 0
+ 5 1421
= 2818 2819
ind 21
+ 18 0
= 2822 1
= 18 25
= 1 398
refl 1421
law 2826
subst 2825 1421 1 1426 2827
subst 2824 1 1421 2828 414
add0 8
law 2830
subst 2823 8 2819 2829 2831
mp 2820 2821 2832
+ 269 6
= 2834 1
s 19
s 2767
= 2837 1
s 20
s 2765
= 2840 1
+ 17 9
+ 99 2480
= 2843 100
= 1 1662
subst 2845 1648 9 2531 1721
refl 2842
law 2847
subst 2844 9 1648 2846 2848
= 1 2843
addS 17 8
law 2851
subst 2850 2842 2839 2852 2848
subst 2841 2842 2814 2849 2853
= 2837 160
refl 2836
law 2856
subst 2855 19 20 283 2857
subst 2838 2839 2814 2854 2858
addS 18 1
law 2860
subst 2835 2836 2814 2859 2861
intro 2862
gen 2863
mp 2817 2833 2864
gen 2865
gen 2866
mp 24 2812 2867
intro 2868
+ 160 5
= 1648 2870
imp 14 2871
all 2872
= 1421 2
ind 14
= 1 948
refl 2
law 2877
subst 2876 2 1 2374 2878
subst 2362 1 2 2879 1426
mp 2874 2875 2880
= 2480 1
s 13
+ 6 17
= 1 2884
spec 11 1 283
spec 10 5 2886
refl 2870
law 2888
subst 2885 2870 2883 2887 2889
= 2480 160
refl 9
law 2892
subst 2891 8 13 283 2893
subst 2882 2883 2870 2890 2894
subst 1663 9 2870 2895 2531
intro 2896
gen 2897
mp 2873 2881 2898
gen 2899
mp 16 2869 2900
intro 2901
+ 6 160
s 1648
= 2903 2904
imp 10 2905
all 2906
+ 160 0
= 2908 1422
ind 10
+ 6 0
= 2911 1
subst 1612 1 1421 2828 1637
add0 160
law 2914
subst 2912 160 1422 2913 2915
mp 2909 2910 2916
+ 143 6
= 2918 1
s 7
s 1664
= 2921 1
s 9
s 2480
= 2924 160
refl 2923
law 2926
subst 2925 9 1648 2846 2927
= 2921 160
refl 2920
law 2930
subst 2929 7 9 283 2931
subst 2922 2923 2904 2928 2932
addS 6 1
law 2934
subst 2919 2920 2904 2933 2935
intro 2936
gen 2937
mp 2907 2917 2938
gen 2939
mp 12 2902 2940
intro 2941
+ 0 160
= 2943 160
imp 3 2944
all 2945
+ 0 0
= 2947 0
ind 3
add0 0
law 2950
mp 2948 2949 2951
+ 0 6
= 2953 1
s 2
s 948
= 2956 160
refl 2955
law 2958
subst 2957 2 1 283 2959
addS 0 1
law 2961
subst 2954 2955 160 2960 2962
intro 2963
gen 2964
mp 2946 2952 2965
mp 4 2942 2966"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 11 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, (((∀ n4 : Nat, ((((n1 + n2) + (n0 * n3)) = (n1 + (n0 * n4))) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False)) → ((((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((n1 + n2) + (n0 * n3)) = (n1 + (n0 * n4))) → False)) → False) → False)) → False)) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (∃ n4 : Nat, (((n1 + n2) + (n0 * n3)) = (n1 + (n0 * n4))))) → (∃ n3 : Nat, ((n0 * n3) = n2))) ∧ ((∃ n3 : Nat, ((n0 * n3) = n2)) → (∃ n3 : Nat, (∃ n4 : Nat, (((n1 + n2) + (n0 * n3)) = (n1 + (n0 * n4)))))))))) :=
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
