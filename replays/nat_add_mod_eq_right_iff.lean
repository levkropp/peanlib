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
+ 1 8
= 6 9
bot
imp 10 11
all 12
imp 13 11
imp 14 11
all 15
imp 16 11
* 0 7
= 18 1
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
+ 114 17
v n5
* 234 5
+ 233 235
+ 99 17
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
* 114 5
+ 237 269
* 114 1
+ 17 271
= 270 272
imp 273 76
all 274
imp 275 76
imp 276 76
all 277
imp 278 76
imp 198 279
imp 279 198
hyp
+ 99 269
+ 0 271
= 283 284
imp 285 76
all 286
imp 287 76
imp 288 76
all 289
imp 290 76
+ 17 235
+ 0 238
= 292 293
imp 294 76
all 295
imp 296 76
imp 297 76
all 298
imp 299 76
= 271 5
imp 301 76
all 302
imp 303 76
imp 300 304
spec 231 17 282
spec 305 5 306
+ 0 17
+ 308 271
= 270 309
imp 310 76
all 311
imp 312 76
imp 313 76
all 314
imp 315 76
+ 308 238
= 236 317
imp 318 76
all 319
imp 320 76
imp 321 76
all 322
imp 323 76
= 247 293
imp 325 76
all 326
imp 327 76
imp 328 76
all 329
imp 330 76
imp 324 331
+ 234 17
v n6
* 334 5
+ 333 335
* 334 1
+ 237 337
= 336 338
imp 339 76
all 340
imp 341 76
imp 342 76
all 343
imp 344 76
+ 234 335
+ 99 337
= 346 347
imp 348 76
all 349
imp 350 76
imp 351 76
all 352
imp 353 76
imp 345 354
all 355
v n7
* 357 5
+ 233 358
* 357 1
+ 237 360
= 359 361
imp 362 76
all 363
imp 364 76
imp 365 76
all 366
imp 367 76
+ 114 358
+ 99 360
= 369 370
imp 371 76
all 372
imp 373 76
imp 374 76
all 375
imp 376 76
imp 368 377
all 378
all 379
spec 259 17 282
spec 380 5 381
spec 356 0 382
spec 332 1 383
+ 114 99
+ 385 235
+ 17 238
= 386 387
imp 388 76
all 389
imp 390 76
imp 391 76
all 392
imp 393 76
+ 0 5
= 1 395
spec 3 1 282
refl 2
law 398
subst 396 2 1 397 399
= 292 248
imp 401 76
all 402
imp 403 76
imp 404 76
all 405
imp 406 76
refl 8
law 408
subst 407 8 8 409 282
subst 394 1 2 400 410
mp 316 384 411
mp 291 307 412
intro 413
mp 281 282 414
+ 0 99
+ 416 238
= 292 417
imp 418 76
all 419
imp 420 76
imp 421 76
all 422
imp 423 76
imp 331 324
imp 354 345
all 426
imp 377 368
all 428
all 429
spec 264 17 282
spec 430 5 431
spec 427 0 432
spec 425 1 433
imp 304 300
spec 267 17 282
spec 435 5 436
mp 198 437 282
mp 291 434 438
subst 424 8 8 409 439
subst 394 2 1 397 440
intro 441
mp 280 415 442
intro 443
gen 444
gen 445
gen 446
intro 447
* 99 0
+ 17 449
= 450 218
imp 451 76
all 452
imp 453 76
spec 289 0 282
* 17 0
+ 5 456
+ 0 63
= 457 458
spec 452 1 282
= 450 1
= 17 1
= 122 1
* 1 17
+ 0 122
= 1 465
= 465 1
+ 0 464
spec 3 464 282
= 465 2
* 1 99
= 194 471
spec 59 17 282
spec 472 1 473
refl 458
law 475
subst 470 63 464 474 476
subst 467 468 464 469 477
subst 466 458 464 478 476
subst 463 464 458 479 474
= 1 122
refl 63
law 482
subst 481 63 5 282 483
subst 462 63 458 480 484
+ 5 0
add0 5
law 487
= 450 25
mul0 17
law 490
refl 457
law 492
subst 489 456 0 491 493
subst 461 486 5 488 494
subst 461 5 458 485 495
mp 459 460 496
intro 497
mp 454 455 498
intro 499
mp 291 282 500
intro 501
gen 502
mp 228 282 503
intro 504
dne 505
intro 506
gen 507
gen 508
mp 268 448 509
intro 510
+ 234 99
+ 512 335
+ 385 337
= 513 514
imp 515 76
all 516
imp 517 76
imp 518 76
all 519
imp 520 76
+ 334 114
+ 522 358
+ 234 114
+ 524 360
= 523 525
imp 526 76
all 527
imp 528 76
imp 529 76
all 530
imp 531 76
* 334 17
+ 512 533
= 534 514
imp 535 76
all 536
imp 537 76
spec 530 5 282
spec 536 1 282
= 534 1
+ 247 17
+ 234 533
+ 543 99
= 544 1
+ 248 17
+ 114 335
+ 547 99
= 548 1
* 1 234
+ 17 99
+ 550 551
+ 385 335
= 1 553
= 553 1
+ 551 550
+ 99 114
* 5 334
+ 557 558
= 559 1
+ 550 99
+ 17 561
+ 558 1
+ 99 563
+ 558 100
= 564 565
+ 114 8
+ 5 115
= 567 568
all 569
spec 34 17 282
spec 570 550 571
spec 566 99 572
+ 99 550
+ 17 574
+ 114 558
+ 99 576
= 577 100
+ 1 114
= 115 579
spec 15 99 282
spec 580 550 581
refl 575
law 583
subst 578 574 561 582 584
+ 557 1
+ 99 115
= 586 587
+ 114 5
+ 589 1
= 590 567
all 591
spec 23 17 282
spec 592 99 593
spec 588 550 594
subst 560 575 562 585 595
subst 560 562 552 573 596
+ 551 238
+ 557 335
= 599 586
* 1 334
= 337 601
spec 59 234 282
spec 602 1 603
refl 598
law 605
subst 600 238 550 604 606
+ 1 335
= 553 608
spec 580 17 581
refl 239
law 611
subst 609 237 551 610 612
subst 555 598 556 607 613
subst 555 556 552 597 614
subst 554 239 552 615 612
+ 561 17
+ 558 114
+ 618 99
= 619 1
+ 550 237
+ 558 385
= 622 563
refl 621
law 624
subst 623 237 551 610 625
+ 618 1
+ 558 115
= 627 628
* 17 357
+ 630 5
+ 631 1
+ 630 8
= 632 633
all 634
spec 23 550 282
spec 635 99 636
spec 629 17 637
subst 620 621 552 626 638
+ 1 99
= 548 640
= 547 1
= 547 115
refl 248
law 644
subst 643 238 550 604 645
subst 642 574 561 582 646
refl 546
law 648
subst 641 248 561 647 649
subst 549 617 552 639 650
subst 549 552 239 616 651
= 544 640
refl 542
law 654
subst 653 247 248 282 655
subst 545 546 239 652 656
* 5 234
+ 17 114
+ 658 659
= 1 544
+ 658 114
+ 662 17
* 17 334
+ 664 234
+ 665 99
= 666 1
+ 658 233
+ 664 512
+ 664 1
= 669 670
+ 234 1
+ 1 234
= 672 673
spec 15 114 282
spec 674 17 675
refl 668
law 677
subst 671 233 659 676 678
+ 665 1
+ 664 672
= 680 681
* 99 357
+ 683 5
+ 684 1
+ 683 8
= 685 686
all 687
spec 23 658 282
spec 688 114 689
spec 682 17 690
subst 667 668 660 679 691
= 543 1
+ 114 658
spec 674 658 675
= 543 672
spec 602 5 603
refl 247
law 698
subst 696 235 658 697 699
subst 693 694 662 695 700
subst 653 247 662 701 655
subst 545 663 660 692 702
subst 661 542 660 703 655
+ 659 658
+ 99 234
+ 706 664
= 707 1
+ 17 662
+ 99 670
+ 664 100
= 710 711
spec 570 658 571
spec 712 114 713
+ 17 694
+ 234 664
+ 99 716
= 717 100
refl 715
law 719
subst 718 694 662 695 720
+ 706 1
+ 99 672
= 722 723
spec 592 114 593
spec 724 658 725
subst 708 715 709 721 726
subst 708 709 660 714 727
+ 659 235
+ 706 533
= 730 722
refl 729
law 732
subst 731 235 658 697 733
+ 1 533
= 534 735
refl 236
law 737
subst 736 233 659 676 738
subst 541 729 705 734 739
subst 541 705 660 728 740
subst 541 660 542 704 741
subst 541 542 239 657 742
mp 240 540 743
intro 744
mp 538 539 745
intro 746
mp 532 282 747
intro 748
gen 749
mp 251 282 750
intro 751
dne 752
mp 521 282 753
intro 754
gen 755
mp 254 282 756
intro 757
dne 758
intro 759
gen 760
gen 761
gen 762
gen 763
mp 265 511 764
intro 765
+ 114 337
= 346 767
imp 768 76
all 769
imp 770 76
imp 771 76
all 772
imp 773 76
+ 334 358
+ 234 360
= 775 776
imp 777 76
all 778
imp 779 76
imp 780 76
all 781
imp 782 76
= 543 767
imp 784 76
all 785
imp 786 76
spec 781 5 282
spec 785 1 282
+ 17 247
+ 17 248
= 790 791
+ 1 543
+ 1 547
= 793 794
= 543 547
imp 795 796
* 357 99
+ 334 798
+ 1 799
= 800 13
= 799 5
imp 801 802
all 803
spec 46 247 282
spec 804 248 805
spec 797 17 806
+ 99 543
= 808 1
+ 99 547
= 1 810
= 810 1
= 810 100
refl 791
law 814
subst 813 248 561 647 815
subst 812 562 552 573 816
subst 811 791 552 817 815
subst 555 552 791 818 615
subst 541 239 791 819 282
= 1 534
subst 821 236 660 741 738
= 808 100
refl 790
law 824
subst 823 247 662 701 825
subst 809 709 660 714 826
subst 809 660 236 822 827
subst 809 236 791 820 828
mp 792 807 829
mp 249 789 830
intro 831
mp 787 788 832
intro 833
mp 783 282 834
intro 835
gen 836
mp 242 282 837
intro 838
dne 839
mp 774 282 840
intro 841
gen 842
mp 245 282 843
intro 844
dne 845
intro 846
gen 847
gen 848
gen 849
gen 850
mp 260 766 851
intro 852
= 271 99
imp 854 76
all 855
imp 856 76
+ 99 120
= 271 858
imp 859 76
all 860
imp 861 76
= 271 120
imp 863 76
all 864
imp 865 76
= 238 5
imp 867 76
all 868
imp 869 76
= 238 589
imp 871 76
all 872
imp 873 76
= 238 114
imp 875 76
all 876
imp 877 76
imp 874 878
imp 870 879
= 337 5
imp 881 76
all 882
imp 883 76
= 337 18
imp 885 76
all 886
imp 887 76
= 337 17
imp 889 76
all 890
imp 891 76
imp 888 892
imp 884 893
all 894
spec 215 99 282
spec 895 17 896
spec 880 122 897
= 122 122
spec 864 5 282
refl 122
law 901
mp 899 900 902
intro 903
mp 866 898 904
= 194 217
spec 860 1 282
= 269 1
= 1 858
refl 217
law 910
subst 909 217 218 282 911
+ 0 269
= 1 913
= 913 1
+ 0 471
spec 3 471 282
= 913 2
* 1 114
= 271 919
spec 59 99 282
spec 920 1 921
refl 218
law 923
subst 918 194 471 922 924
subst 915 916 471 917 925
subst 914 218 471 926 924
subst 908 471 218 927 922
subst 908 218 217 912 928
mp 906 907 929
intro 930
mp 862 905 931
mp 857 282 932
intro 933
gen 934
mp 221 282 935
intro 936
dne 937
mp 198 282 938
intro 939
gen 940
mp 224 282 941
intro 942
dne 943
intro 944
gen 945
gen 946
mp 232 853 947
intro 948
+ 5 17
= 194 950
imp 951 76
all 952
imp 953 76
= 271 17
imp 955 76
all 956
imp 957 76
= 271 18
imp 959 76
all 960
imp 961 76
imp 962 304
imp 958 963
= 238 17
imp 965 76
all 966
imp 967 76
= 238 18
imp 969 76
all 970
imp 971 76
imp 972 870
imp 968 973
all 974
spec 210 17 282
spec 975 1 976
spec 964 5 977
mp 206 978 282
= 25 42
spec 15 5 282
spec 980 1 981
subst 304 8 13 982 282
mp 954 979 983
intro 984
intro 985
gen 986
gen 987
gen 988
mp 216 949 989
intro 990
= 271 237
imp 992 76
all 993
= 238 99
imp 995 76
all 996
imp 997 76
+ 385 1
= 999 114
imp 1000 76
all 1001
imp 1002 76
= 17 0
= 1 99
refl 17
law 1006
subst 1005 17 0 282 1007
spec 79 114 282
subst 884 0 17 1008 1009
intro 1010
= 100 0
imp 1012 76
all 1013
imp 1014 76
spec 192 17 282
+ 0 114
= 586 1017
imp 1018 76
all 1019
imp 1020 76
= 590 395
imp 1022 76
all 1023
imp 1024 76
= 115 0
imp 1026 76
all 1027
imp 1028 76
imp 1025 1029
+ 234 5
+ 1031 1
= 1032 18
imp 1033 76
all 1034
imp 1035 76
= 672 17
imp 1037 76
all 1038
imp 1039 76
imp 1036 1040
all 1041
spec 141 17 282
spec 1042 0 1043
spec 1030 99 1044
= 999 1017
imp 1046 76
all 1047
imp 1048 76
= 586 385
imp 1050 76
all 1051
imp 1052 76
+ 114 234
+ 1054 1
= 1055 524
imp 1056 76
all 1057
imp 1058 76
+ 524 1
= 1060 5
imp 1061 76
all 1062
imp 1063 76
= 1055 5
imp 1065 76
all 1066
imp 1067 76
imp 1064 1068
imp 1059 1069
+ 234 334
+ 1071 1
= 1072 17
imp 1073 76
all 1074
imp 1075 76
= 1072 5
imp 1077 76
all 1078
imp 1079 76
imp 95 1080
imp 1076 1081
all 1082
spec 112 551 282
spec 1083 237 1084
spec 1070 416 1085
= 551 237
= 557 1
imp 1088 1068
spec 97 551 282
spec 1089 237 1090
= 1 385
refl 237
law 1093
subst 1092 237 551 610 1094
mp 1087 1091 1095
mp 1053 1086 1096
= 115 1017
imp 1098 76
all 1099
imp 1100 76
= 1060 234
imp 1102 76
all 1103
imp 1104 76
= 672 5
imp 1106 76
all 1107
imp 1108 76
imp 1109 1064
imp 1105 1110
+ 334 234
+ 1112 1
= 1113 17
imp 1114 76
all 1115
imp 1116 76
= 1113 5
imp 1118 76
all 1119
imp 1120 76
imp 95 1121
imp 1117 1122
all 1123
spec 112 237 282
spec 1124 99 1125
spec 1111 416 1126
mp 1003 1127 282
= 99 416
= 114 1
imp 1130 1109
spec 97 99 282
spec 1131 416 1132
= 1 1017
spec 3 99 282
refl 416
law 1136
subst 1134 416 99 1135 1137
mp 1129 1133 1138
mp 1101 1128 1139
mp 1049 1097 1140
mp 1021 1045 1141
mp 1015 1016 1142
mp 1004 1011 1143
intro 1144
+ 235 1
= 1146 114
imp 1147 76
all 1148
imp 1149 76
= 999 235
imp 1151 76
all 1152
imp 1153 76
= 1060 533
imp 1155 76
all 1156
imp 1157 76
+ 533 1
= 1159 5
imp 1160 76
all 1161
imp 1162 76
imp 1163 1064
imp 1158 1164
spec 1124 271 1125
spec 1165 99 1166
= 237 271
= 385 1
imp 1169 1064
spec 97 237 282
spec 1170 271 1171
= 1 235
refl 271
law 1174
subst 1173 271 237 282 1175
mp 1168 1172 1176
mp 1154 1167 1177
* 234 17
+ 1179 1
= 1180 114
imp 1181 76
all 1182
imp 1183 76
= 1146 1179
imp 1185 76
all 1186
imp 1187 76
* 334 99
= 1159 1189
imp 1190 76
all 1191
imp 1192 76
+ 1189 1
= 1194 5
imp 1195 76
all 1196
imp 1197 76
imp 1198 1163
imp 1193 1199
+ 798 1
= 1201 17
imp 1202 76
all 1203
imp 1204 76
= 1201 5
imp 1206 76
all 1207
imp 1208 76
imp 95 1209
imp 1205 1210
all 1211
spec 112 271 282
spec 1212 269 1213
spec 1200 99 1214
= 672 234
imp 1216 76
all 1217
imp 1218 76
+ 334 1
= 1220 334
imp 1221 76
all 1222
imp 1223 76
= 1159 335
imp 1225 76
all 1226
imp 1227 76
imp 95 1228
imp 1224 1229
+ 357 1
= 1231 357
imp 1232 76
all 1233
imp 1234 76
* 357 17
+ 1236 1
= 1237 358
imp 1238 76
all 1239
imp 1240 76
imp 95 1241
imp 1235 1242
all 1243
v n8
+ 1245 1
= 1246 99
imp 1247 76
all 1248
imp 1249 76
* 1245 17
+ 1251 1
= 1252 122
imp 1253 76
all 1254
imp 1255 76
imp 95 1256
imp 1250 1257
all 1258
all 1259
spec 131 114 282
spec 1260 114 1261
spec 1244 1 1262
spec 1230 5 1263
spec 84 114 282
mp 1219 1264 1265
imp 108 76
= 8 99
imp 1268 76
all 1269
imp 1270 76
imp 1267 1271
spec 173 5 282
spec 1272 1 1273
mp 167 1274 282
mp 171 1266 1275
mp 1188 1215 1276
= 269 99
= 1179 1
imp 1279 1198
spec 97 269 282
spec 1280 99 1281
mp 1278 1282 282
mp 1184 1277 1283
mp 1150 1178 1284
mp 1003 1145 1285
mp 998 282 1286
intro 1287
= 337 114
imp 1289 76
all 1290
imp 1291 76
spec 1290 1 282
+ 114 238
= 1294 385
= 608 579
= 335 114
imp 1296 1297
+ 1 1236
= 1299 13
= 1236 5
imp 1300 1301
all 1302
spec 46 238 282
spec 1303 99 1304
spec 1298 114 1305
= 346 1
+ 1179 238
+ 1189 335
= 1309 1
* 234 25
* 334 133
= 1312 1
= 1312 337
refl 1311
law 1315
subst 1314 25 5 282 1316
subst 1313 235 385 282 1317
= 1 1312
* 334 100
+ 1189 337
= 1320 1321
* 357 8
+ 358 360
= 1323 1324
all 1325
spec 67 234 282
spec 1326 17 1327
spec 1322 1 1328
subst 1319 1311 1308 1329 1316
subst 1310 1311 385 1318 1330
= 346 608
= 1 1189
refl 1179
law 1334
subst 1333 1179 114 282 1335
refl 1294
law 1337
subst 1332 114 1179 1336 1338
subst 1307 1308 385 1331 1339
mp 1295 1306 1340
mp 995 1293 1341
intro 1342
mp 1292 282 1343
intro 1344
gen 1345
mp 94 282 1346
intro 1347
dne 1348
mp 998 282 1349
intro 1350
mp 167 1288 1351
intro 1352
dne 1353
mp 998 282 1354
intro 1355
gen 1356
mp 994 282 1357
intro 1358
dne 1359
mp 958 282 1360
intro 1361
gen 1362
mp 197 282 1363
intro 1364
dne 1365
intro 1366
intro 1367
gen 1368
gen 1369
gen 1370
mp 211 991 1371
intro 1372
spec 186 1 282
spec 185 0 1374
mp 191 1375 282
spec 89 1 282
mp 89 1376 1377
intro 1378
gen 1379
mp 193 1373 1380
intro 1381
= 144 17
imp 1383 76
all 1384
imp 1385 76
spec 156 5 282
s 99
+ 1388 1
= 1389 17
imp 1390 76
all 1391
imp 1392 76
= 1389 5
imp 1394 76
all 1395
imp 1396 76
imp 95 1397
imp 1393 1398
s 114
+ 1400 1
= 1401 17
imp 1402 76
all 1403
imp 1404 76
= 1401 5
imp 1406 76
all 1407
imp 1408 76
imp 95 1409
imp 1405 1410
all 1411
spec 112 6 282
spec 1412 1 1413
spec 1399 5 1414
imp 462 76
imp 1416 1397
imp 108 1417
spec 182 5 282
spec 1418 1 1419
mp 95 1420 282
mp 175 1421 282
mp 179 1415 1422
mp 171 1423 282
mp 1386 1387 1424
intro 1425
dne 1426
intro 1427
intro 1428
gen 1429
gen 1430
mp 187 1382 1431
intro 1432
spec 165 1 282
mp 159 1434 282
= 1401 99
imp 1436 76
all 1437
imp 1438 76
spec 1437 1 282
+ 1400 5
= 1441 1
= 1 233
refl 133
law 1444
subst 1443 133 17 282 1445
subst 1005 17 133 1446 1007
= 1441 115
= 1 17
refl 5
law 1450
subst 1449 5 160 282 1451
s 0
+ 1453 640
+ 99 160
+ 114 6
= 1 1456
= 1456 1
+ 1453 1
+ 99 1459
+ 1453 5
+ 114 1461
= 1462 1
+ 1453 100
+ 1453 589
= 1465 1459
spec 580 1 581
refl 1464
law 1468
subst 1466 100 640 1467 1469
+ 114 1459
+ 1453 115
= 1471 1472
+ 234 8
+ 5 672
= 1474 1475
all 1476
spec 34 99 282
spec 1477 1453 1478
spec 1473 1 1479
subst 1463 1464 1454 1470 1480
= 1456 115
= 6 1
+ 1 1453
spec 15 1 282
spec 14 1453 1485
+ 5 1453
= 1 1487
= 1487 1
+ 1 0
s 1490
s 486
= 1492 160
add0 1
law 1494
refl 1491
law 1496
subst 1493 1490 1 1495 1497
addS 1 0
law 1499
subst 1489 1491 160 1498 1500
refl 1484
law 1502
subst 1488 1484 160 1501 1503
subst 1483 1484 1459 1486 1504
refl 1455
law 1506
subst 1482 160 1459 1505 1507
subst 1458 1460 1454 1481 1508
subst 1457 1455 1454 1509 1507
+ 1453 99
+ 1511 1
+ 1453 114
+ 1513 5
= 1514 1
+ 1513 1
= 1516 1472
+ 1461 1
+ 1453 8
= 1518 1519
all 1520
spec 23 1453 282
spec 1521 99 1522
spec 1517 1 1523
subst 1515 1464 1454 1470 1524
= 1441 13
= 1400 1
+ 99 1453
spec 580 1453 581
+ 114 1453
= 1 1530
= 1530 1
+ 99 0
s 1533
+ 114 0
s 1535
= 1536 160
add0 99
law 1538
refl 1534
law 1540
subst 1537 1533 99 1539 1541
addS 99 0
law 1543
subst 1532 1534 1388 1542 1544
refl 1528
law 1546
subst 1531 1528 1388 1545 1547
subst 1527 1528 1511 1529 1548
refl 1389
law 1550
subst 1526 1388 1511 1549 1551
subst 1442 1512 1454 1525 1552
subst 1442 1454 1455 1510 1553
subst 1448 160 5 1452 1554
subst 1442 133 17 1447 1555
mp 1390 1440 1556
intro 1557
mp 1439 282 1558
intro 1559
gen 1560
mp 163 1435 1561
intro 1562
dne 1563
mp 1393 282 1564
intro 1565
= 99 1
= 99 100
= 1 5
refl 1
law 1570
subst 1569 1 0 282 1571
= 1 1533
+ 17 0
add0 17
law 1575
refl 1574
law 1577
subst 1573 1574 17 1576 1578
subst 1568 0 1 1572 1579
subst 1567 25 5 282 1580
mp 37 282 1581
intro 1582
dne 1583
mp 1393 282 1584
intro 1585
mp 159 1566 1586
intro 1587
dne 1588
mp 1393 282 1589
intro 1590
gen 1591
mp 94 282 1592
intro 1593
dne 1594
intro 1595
intro 1596
gen 1597
gen 1598
mp 183 1433 1599
intro 1600
imp 179 76
= 8 143
imp 1603 76
all 1604
imp 1605 76
imp 1602 1606
all 1607
imp 173 1608
all 1609
imp 89 76
imp 1611 191
all 1612
ind 173
mp 89 282 1377
intro 1615
dne 1616
intro 1617
gen 1618
mp 1613 1614 1619
= 25 1388
imp 1621 76
all 1622
imp 1623 76
= 8 1400
imp 1625 76
all 1626
imp 1627 76
spec 150 1 282
spec 149 17 1629
= 115 5
imp 1631 76
all 1632
imp 1633 76
imp 1634 76
= 8 114
imp 1636 76
all 1637
imp 1638 76
imp 1635 1639
spec 1640 1 282
= 1401 6
imp 1642 76
all 1643
imp 1644 76
imp 1634 1645
spec 150 17 282
spec 1646 1 1647
mp 108 1648 282
subst 1409 160 5 1452 1649
mp 1393 282 1650
intro 1651
mp 1267 1641 1652
mp 1271 1630 1653
subst 1628 160 5 1452 1654
mp 1624 282 1655
intro 1656
gen 1657
mp 163 1435 1658
intro 1659
dne 1660
mp 1606 282 1661
intro 1662
= 8 1388
imp 1664 76
all 1665
imp 1666 76
spec 89 6 282
subst 1667 0 1 1572 1668
mp 1606 282 1669
intro 1670
mp 159 1663 1671
intro 1672
dne 1673
intro 1674
gen 1675
intro 1676
gen 1677
mp 1610 1620 1678
mp 174 1601 1679
intro 1680
= 160 0
imp 1682 76
= 6 160
imp 1684 76
all 1685
imp 1686 76
imp 1683 1687
imp 165 1688
all 1689
= 0 0
imp 1691 76
= 0 160
imp 1693 76
all 1694
imp 1695 76
imp 1692 1696
ind 165
refl 0
law 1699
mp 1691 282 1700
intro 1701
dne 1702
intro 1703
mp 1697 1698 1704
= 160 160
spec 1685 1 282
refl 160
law 1708
mp 1706 1707 1709
intro 1710
intro 1711
intro 1712
gen 1713
mp 1690 1705 1714
mp 166 1681 1715
intro 1716
nz 1
law 1718
+ 5 160
= 1720 486
+ 1 6
= 1722 1490
= 6 0
imp 1723 1724
+ 1 143
= 1726 13
= 143 5
imp 1727 1728
all 1729
spec 46 160 282
spec 1730 0 1731
spec 1725 5 1732
+ 17 6
= 1734 1
+ 143 5
= 1736 1
= 1 1574
refl 486
law 1739
subst 1738 486 5 488 1740
subst 1737 5 486 1741 282
+ 1453 13
= 1 1736
+ 1453 17
+ 1745 5
= 1746 1
+ 1453 18
= 1748 1459
refl 1519
law 1750
subst 1749 8 13 982 1751
+ 1745 1
+ 1453 25
= 1753 1754
spec 1521 5 1522
spec 1755 1 1756
subst 1747 1519 1743 1752 1757
= 1736 13
= 143 1
spec 980 1453 981
+ 17 1453
= 1 1762
= 1762 1
s 1574
= 1765 160
refl 1492
law 1767
subst 1766 486 5 488 1768
addS 5 0
law 1770
subst 1764 1492 6 1769 1771
refl 1487
law 1773
subst 1763 1487 6 1772 1774
subst 1760 1487 1461 1761 1775
refl 7
law 1777
subst 1759 6 1461 1776 1778
subst 1737 1518 1743 1758 1779
subst 1744 7 1743 1780 1778
+ 5 1459
+ 17 1461
= 1783 1
+ 17 1459
= 1785 1754
+ 99 8
+ 5 100
= 1787 1788
all 1789
spec 34 5 282
spec 1790 1453 1791
spec 1786 1 1792
subst 1784 1519 1743 1752 1793
= 1734 25
refl 1720
law 1796
subst 1795 160 1459 1505 1797
subst 1735 1782 1743 1794 1798
subst 1735 1743 7 1781 1799
subst 1735 7 486 1742 1800
mp 1721 1733 1801
mp 1682 1719 1802
mp 76 282 1803
intro 1804
gen 1805
mp 154 282 1806
intro 1807
dne 1808
intro 1809
gen 1810
mp 157 1717 1811
intro 1812
= 1389 143
imp 1814 76
all 1815
imp 1816 76
spec 1815 1 282
+ 1388 5
= 1819 160
= 1 133
refl 25
law 1822
subst 1821 25 5 282 1823
subst 1449 5 25 1824 1451
= 1819 1
+ 1453 42
s 25
s 133
= 1 1829
= 1829 1
+ 42 1453
+ 5 99
+ 1833 1453
= 1834 1
+ 1 1745
= 1782 1519
spec 34 1 282
spec 33 1453 1838
spec 1837 17 1839
+ 1 1762
+ 5 1528
= 1842 8
= 100 640
spec 15 17 282
spec 1844 1453 1845
refl 1841
law 1847
subst 1843 1762 1745 1846 1848
+ 1833 1
= 1850 1788
spec 23 1 282
spec 22 17 1852
spec 1851 1453 1853
subst 1835 1841 1836 1849 1854
subst 1835 1836 1827 1840 1855
s 42
= 1 1834
+ 42 0
s 1859
+ 1833 0
s 1861
= 1862 160
add0 42
law 1864
refl 1860
law 1866
subst 1863 1859 42 1865 1867
addS 42 0
law 1869
subst 1835 1860 1857 1868 1870
refl 1832
law 1872
subst 1858 1832 1857 1871 1873
= 1829 160
spec 1844 1 1845
refl 1828
law 1877
subst 1875 25 42 1876 1878
subst 1831 1857 1832 1874 1879
subst 1831 1832 1827 1856 1880
subst 1830 1828 1827 1881 1878
+ 1511 5
= 1883 1
+ 1453 133
= 1885 1459
refl 1754
law 1887
subst 1886 25 42 1876 1888
= 1512 1464
spec 1521 17 1522
spec 1890 1 1891
subst 1884 1754 1827 1889 1892
= 1819 13
= 1388 1
= 1 1528
= 1528 1
= 1534 160
refl 1765
law 1899
subst 1898 1574 17 1576 1900
addS 17 0
law 1902
subst 1897 1765 143 1901 1903
refl 1762
law 1905
subst 1896 1762 143 1904 1906
subst 1895 1762 1745 1846 1907
refl 144
law 1909
subst 1894 143 1745 1908 1910
subst 1826 1753 1827 1893 1911
subst 1826 1827 1828 1882 1912
subst 1820 25 5 1825 1913
mp 145 1818 1914
intro 1915
mp 1817 282 1916
intro 1917
gen 1918
mp 94 282 1919
intro 1920
dne 1921
intro 1922
gen 1923
gen 1924
mp 151 1813 1925
intro 1926
spec 117 1 282
+ 100 5
= 1929 18
= 590 100
= 589 99
imp 1931 1932
+ 333 1
= 1934 8
= 333 5
imp 1935 1936
all 1937
spec 40 100 282
spec 1938 17 1939
spec 1933 5 1940
+ 589 17
= 1942 1
+ 1 1833
+ 233 5
= 1 1945
= 1945 1
+ 659 5
= 1948 1
+ 5 640
spec 1790 1 1791
spec 32 99 1951
+ 17 589
= 1953 25
refl 1788
law 1955
subst 1954 100 640 1467 1956
+ 659 1
+ 17 115
= 1958 1959
= 134 1787
all 1961
spec 23 5 282
spec 1962 99 1963
spec 1960 1 1964
subst 1949 1788 1950 1957 1965
subst 1949 1950 1944 1952 1966
= 1945 13
spec 580 5 581
refl 134
law 1970
subst 1968 133 1833 1969 1971
subst 1947 1850 1944 1967 1972
subst 1946 134 1944 1973 1971
+ 640 5
+ 5 114
+ 1976 17
= 1977 1
+ 1 133
+ 5 233
= 1980 8
refl 1979
law 1982
subst 1981 133 1833 1969 1983
+ 1976 1
= 1985 568
spec 22 99 1852
spec 1986 5 1987
subst 1978 1979 1944 1984 1988
= 1942 42
refl 1929
law 1991
subst 1990 100 640 1467 1992
subst 1943 1975 1944 1989 1993
subst 1943 1944 134 1974 1994
subst 1943 134 18 282 1995
mp 1930 1941 1996
mp 101 1928 1997
intro 1998
mp 119 282 1999
intro 2000
gen 2001
mp 137 282 2002
intro 2003
dne 2004
intro 2005
gen 2006
gen 2007
gen 2008
mp 142 1927 2009
intro 2010
* 234 99
+ 2012 1
= 2013 120
imp 2014 76
all 2015
imp 2016 76
* 334 114
+ 2018 1
= 2019 2012
imp 2020 76
all 2021
imp 2022 76
* 5 99
+ 2024 271
+ 2012 2025
= 2026 120
spec 2021 2025 282
* 17 114
+ 2029 57
+ 2018 2030
= 2031 471
= 1 234
+ 334 17
= 1 2034
refl 1031
law 2036
subst 2035 1031 114 282 2037
refl 114
law 2039
subst 2033 114 1031 2038 2040
* 2034 5
+ 2029 2042
+ 2018 2043
* 2034 1
= 2044 2045
= 1 589
refl 100
law 2048
subst 2047 100 17 282 2049
subst 1005 17 100 2050 1007
= 2044 1
* 99 234
+ 2024 2053
+ 550 2054
+ 57 2055
* 1031 100
* 2034 589
= 1 2058
= 2058 1
+ 5 234
* 2061 640
+ 17 334
* 2063 1976
= 2064 1
+ 57 2024
+ 550 2053
+ 2066 2067
* 5 17
+ 2069 2029
* 114 334
+ 558 2071
+ 2070 2072
= 2073 1
+ 2024 2067
+ 57 2075
+ 2029 2072
+ 2069 2077
+ 2069 1
= 2078 2079
+ 2029 563
+ 2029 1
+ 558 2082
= 2081 2083
+ 2053 8
+ 2053 1
+ 5 2086
= 2085 2087
all 2088
spec 34 2024 282
spec 2089 550 2090
spec 2084 2053 2091
refl 2076
law 2093
subst 2080 2075 2055 2092 2094
+ 2070 1
+ 2069 2082
= 2096 2097
* 17 99
+ 2099 5
+ 2100 1
+ 2099 8
= 2101 2102
all 2103
spec 23 57 282
spec 2104 2024 2105
spec 2098 2067 2106
subst 2074 2076 2056 2095 2107
* 5 640
* 234 640
+ 2109 2110
* 17 1976
* 334 1976
+ 2112 2113
= 2114 1
+ 2066 2110
+ 2070 2113
= 2117 2096
= 2113 1
+ 238 2012
+ 335 2018
= 2121 1
+ 550 2012
+ 558 2018
= 2124 563
spec 602 99 603
refl 2123
law 2127
subst 2125 2012 2053 2126 2128
+ 1 2018
= 2121 2130
refl 2120
law 2132
subst 2131 238 550 604 2133
subst 2122 2123 2067 2129 2134
* 334 8
+ 335 337
= 2136 2137
spec 1326 1 1327
spec 2138 99 2139
subst 2119 2120 2067 2135 2140
refl 2116
law 2142
subst 2118 2110 2067 2141 2143
+ 1 2113
= 2114 2145
= 2112 1
+ 52 2024
+ 62 2029
+ 1 2029
= 2149 2150
= 63 464
spec 59 5 282
spec 2152 1 2153
refl 2148
law 2155
subst 2151 52 57 2154 2156
* 99 8
+ 122 194
= 2158 2159
all 2160
spec 67 5 282
spec 2161 1 2162
spec 65 99 2163
subst 2147 2148 2066 2157 2164
refl 2111
law 2166
subst 2146 2109 2066 2165 2167
subst 2115 2116 2068 2144 2168
* 2063 1
+ 63 337
= 2170 2171
* 133 1
+ 194 52
= 2173 2174
all 2175
spec 73 5 282
spec 2176 234 2177
spec 2172 640 2178
subst 2065 2111 2068 2169 2179
subst 2065 2068 2056 2108 2180
* 2061 100
* 2063 589
= 2183 2170
refl 2182
law 2185
subst 2184 100 640 1467 2186
* 1 589
= 2058 2188
+ 1 334
= 1220 2190
spec 15 234 282
spec 2191 5 2192
refl 2057
law 2194
subst 2189 1031 2061 2193 2195
subst 2060 2182 2062 2187 2196
subst 2060 2062 2056 2181 2197
subst 2059 2057 2056 2198 2195
+ 550 2024
+ 57 2200
+ 2053 2201
+ 558 2029
+ 2069 2203
+ 2071 2204
= 2205 1
+ 2053 2200
+ 57 2207
+ 2071 2203
+ 2069 2209
= 2210 2079
= 2209 1
+ 2053 2024
+ 550 2213
+ 2071 2029
+ 558 2215
= 2216 563
+ 2071 1
+ 1 2071
= 2218 2219
spec 15 2053 282
spec 2220 2024 2221
refl 2214
law 2223
subst 2217 2213 2054 2222 2224
+ 2071 563
+ 558 2218
= 2226 2227
* 234 357
+ 2229 8
+ 2229 1
+ 5 2231
= 2230 2232
all 2233
spec 34 2053 282
spec 2234 550 2235
spec 2228 2024 2236
subst 2212 2214 2055 2225 2237
refl 2208
law 2239
subst 2211 2207 2055 2238 2240
+ 2071 2079
+ 2069 2218
= 2242 2243
spec 2234 57 2235
spec 2244 2200 2245
subst 2206 2208 2056 2241 2246
* 1031 1
+ 2024 2248
+ 2053 2249
+ 2071 2043
= 2251 2218
= 2043 1
+ 57 550
+ 2024 2254
+ 2069 558
+ 2029 2256
= 2257 1
+ 2024 550
+ 57 2259
+ 2029 558
+ 2069 2261
= 2262 2079
= 2082 2150
spec 15 2024 282
spec 2264 550 2265
refl 2260
law 2267
subst 2263 2259 2200 2266 2268
+ 2029 2079
= 2270 2097
spec 2089 57 2090
spec 2271 550 2272
subst 2258 2260 2201 2269 2273
= 2043 2082
= 2042 1
* 2061 1
* 2063 5
= 2278 1
+ 52 238
+ 62 335
= 2281 1
+ 57 238
+ 2069 335
= 2284 2079
refl 2283
law 2286
subst 2285 238 550 604 2287
= 2281 608
refl 2280
law 2290
subst 2289 52 57 2154 2291
subst 2282 2283 2254 2288 2292
spec 2172 1 2178
subst 2279 2280 2254 2293 2294
= 2042 57
refl 2248
law 2297
subst 2296 1031 2061 2193 2298
subst 2276 2277 2254 2295 2299
refl 2249
law 2301
subst 2275 2248 2254 2300 2302
subst 2253 2255 2201 2274 2303
refl 2250
law 2305
subst 2252 2249 2201 2304 2306
+ 1 2043
= 2044 2308
+ 2012 2249
refl 2310
law 2311
subst 2309 2012 2053 2126 2312
subst 2052 2250 2202 2307 2313
subst 2052 2202 2056 2247 2314
subst 2052 2056 2057 2199 2315
subst 2046 100 17 2051 2316
subst 2032 1031 114 2041 2317
mp 2027 2028 2318
intro 2319
mp 2023 282 2320
intro 2321
gen 2322
mp 103 282 2323
intro 2324
dne 2325
mp 2017 282 2326
intro 2327
gen 2328
mp 118 282 2329
intro 2330
dne 2331
intro 2332
intro 2333
gen 2334
gen 2335
gen 2336
gen 2337
mp 132 2011 2338
intro 2339
= 115 17
imp 2341 76
all 2342
imp 2343 76
= 672 99
imp 2345 76
all 2346
imp 2347 76
= 567 17
spec 2346 8 282
+ 234 18
= 2351 1
= 2351 13
= 1 114
= 1 333
refl 589
law 2356
subst 2355 589 99 282 2357
refl 99
law 2359
subst 2354 99 589 2358 2360
+ 1 1976
+ 333 5
= 1 2363
= 2363 1
+ 17 234
+ 2366 5
= 2367 1
+ 5 579
spec 32 114 1951
+ 17 1031
= 2371 25
spec 674 1 675
refl 568
law 2374
subst 2372 115 579 2373 2375
+ 2366 1
+ 17 672
= 2377 2378
spec 1962 114 1963
spec 2379 1 2380
subst 2368 568 2369 2376 2381
subst 2368 2369 2362 2370 2382
= 2363 13
spec 674 5 675
refl 590
law 2386
subst 2384 589 1976 2385 2387
subst 2365 1985 2362 2383 2388
subst 2364 590 2362 2389 2387
+ 114 13
+ 234 950
= 2392 1
+ 1 589
+ 5 333
= 2395 8
refl 2394
law 2397
subst 2396 589 1976 2385 2398
+ 334 8
+ 5 1220
= 2400 2401
all 2402
spec 34 114 282
spec 2403 1 2404
spec 1476 5 2405
subst 2393 2394 2362 2399 2406
= 2351 672
refl 567
law 2409
subst 2408 8 13 982 2410
subst 2352 2391 2362 2407 2411
subst 2352 2362 590 2390 2412
subst 2353 589 99 2361 2413
subst 2352 100 17 2051 2414
mp 2349 2350 2415
intro 2416
mp 2348 282 2417
intro 2418
gen 2419
mp 103 282 2420
intro 2421
dne 2422
mp 2344 282 2423
intro 2424
gen 2425
mp 103 282 2426
intro 2427
dne 2428
intro 2429
intro 2430
gen 2431
gen 2432
gen 2433
mp 113 2340 2434
intro 2435
= 486 1
spec 93 0 282
= 1574 1
subst 2439 5 1 282 488
mp 2437 2438 2440
intro 2441
intro 2442
gen 2443
gen 2444
mp 98 2436 2445
intro 2446
spec 87 1 282
mp 3 2448 397
intro 2449
gen 2450
mp 90 2447 2451
intro 2452
= 1490 1
spec 82 0 282
mp 2454 2455 1495
intro 2456
gen 2457
mp 85 2453 2458
intro 2459
* 1 0
= 2461 0
spec 77 0 282
mul0 1
law 2464
mp 2462 2463 2465
intro 2466
gen 2467
mp 80 2460 2468
intro 2469
* 237 5
= 2471 1
* 1 18
* 5 237
= 2474 1
+ 464 57
+ 2024 2069
= 2477 1
+ 63 57
+ 122 2069
+ 122 1
= 2480 2481
spec 59 1 282
spec 58 5 2483
refl 2479
law 2485
subst 2482 57 52 2484 2486
+ 1 2069
= 2477 2488
spec 58 17 2483
refl 2476
law 2491
subst 2489 464 63 2490 2492
subst 2478 2479 70 2487 2493
* 5 100
+ 2024 52
= 2495 2496
spec 67 1 282
spec 66 17 2498
spec 2497 5 2499
subst 2475 2476 70 2494 2500
* 237 1
* 1 237
= 2502 2503
spec 59 18 282
spec 2504 1 2505
subst 2472 2473 70 2501 2506
gen 2507
gen 2508
gen 2509
mp 74 2470 2510
intro 2511
* 17 1720
* 17 160
+ 62 2514
= 2513 2515
imp 65 2516
all 2517
* 5 1490
* 5 0
+ 52 2520
= 2519 2521
ind 65
* 17 486
= 2524 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 2528 2529
= 1 456
mul0 5
law 2532
refl 2520
law 2534
subst 2531 2520 0 2533 2535
refl 2527
law 2537
subst 2530 0 2520 2536 2538
= 1 2528
add0 52
law 2541
subst 2540 2527 52 2542 2538
subst 2526 2527 2521 2539 2543
= 2524 63
refl 2519
law 2546
subst 2545 1490 1 1495 2547
subst 2525 52 2521 2544 2548
mp 2522 2523 2549
* 99 1734
= 2551 1
* 17 9
s 18
* 99 2554
= 2555 1
+ 61 17
* 99 18
+ 2558 99
= 2559 1
+ 64 17
* 99 17
+ 2562 122
+ 2563 99
= 2564 1
+ 63 17
+ 62 2566
+ 122 99
+ 2562 2568
+ 2562 1
= 2569 2570
* 99 6
= 1 2572
mulS 17 1
law 2574
refl 2514
law 2576
subst 2573 2514 2566 2575 2577
refl 2567
law 2579
subst 2571 2566 2514 2578 2580
+ 2563 1
+ 2562 2481
= 2582 2583
* 114 99
+ 2585 5
+ 2586 1
+ 2585 8
= 2587 2588
all 2589
spec 23 62 282
spec 2590 63 2591
spec 2584 17 2592
subst 2565 2567 2515 2581 2593
= 2559 640
refl 2557
law 2596
subst 2595 61 64 282 2597
subst 2560 2561 2515 2594 2598
mulS 17 8
law 2600
subst 2556 2557 2515 2599 2601
= 2551 194
addS 5 1
law 2604
refl 2513
law 2606
subst 2603 1720 9 2605 2607
subst 2552 2553 2515 2602 2608
intro 2609
gen 2610
mp 2518 2550 2611
gen 2612
gen 2613
mp 68 2512 2614
intro 2615
* 5 160
* 160 5
= 2617 2618
imp 58 2619
all 2620
= 2461 48
ind 58
= 2520 1
* 0 5
= 1 2625
spec 49 1 282
refl 48
law 2628
subst 2626 48 0 2627 2629
subst 2624 0 48 2630 2465
mp 2622 2623 2631
* 17 6
= 2633 1
+ 52 5
+ 62 17
= 2636 1
+ 57 5
* 6 17
= 1 2639
spec 55 1 282
spec 54 5 2641
refl 2618
law 2643
subst 2640 2618 2638 2642 2644
= 2636 42
refl 2635
law 2647
subst 2646 52 57 282 2648
subst 2637 2638 2618 2645 2649
mulS 5 1
law 2651
subst 2634 2635 2618 2650 2652
intro 2653
gen 2654
mp 2621 2632 2655
gen 2656
mp 60 2616 2657
intro 2658
* 6 160
+ 2617 160
= 2660 2661
imp 54 2662
all 2663
* 160 0
+ 2461 0
= 2665 2666
ind 54
* 6 0
= 2669 1
= 0 1
+ 2520 0
= 1 2672
add0 2461
law 2674
refl 2666
law 2676
subst 2673 2666 2461 2675 2677
= 1 2520
refl 2461
law 2680
subst 2679 2461 0 2465 2681
subst 2671 2461 2666 2678 2682
mul0 160
law 2684
subst 2670 0 2666 2683 2685
mp 2667 2668 2686
* 143 6
= 2688 1
+ 51 6
* 143 5
+ 2691 143
= 2692 1
+ 53 6
+ 62 5
+ 2695 143
= 2696 1
+ 53 5
s 2698
+ 2695 17
s 2700
= 2701 1
+ 2635 1
s 2703
+ 2636 5
s 2705
= 2706 1
+ 2635 160
+ 2636 6
= 2709 1722
= 1 2633
refl 2617
law 2712
subst 2711 2617 2635 2652 2713
refl 2708
law 2715
subst 2710 2635 2617 2714 2716
= 1 2709
addS 2635 1
law 2719
subst 2718 2708 2704 2720 2716
subst 2707 2708 2661 2717 2721
= 2701 160
+ 2695 1
+ 2529 5
= 2724 2725
+ 2562 5
+ 2727 1
+ 2570 5
= 2728 2729
all 2730
spec 29 52 282
spec 2731 1 2732
spec 2726 5 2733
refl 2699
law 2735
subst 2723 2698 2703 2734 2736
subst 2702 2704 2661 2722 2737
addS 53 5
law 2739
subst 2697 2699 2661 2738 2740
= 2692 1726
refl 2690
law 2743
subst 2742 51 53 282 2744
subst 2693 2694 2661 2741 2745
mulS 6 1
law 2747
subst 2689 2690 2661 2746 2748
intro 2749
gen 2750
mp 2664 2687 2751
gen 2752
mp 56 2659 2753
intro 2754
* 0 160
= 2756 0
imp 49 2757
all 2758
* 0 0
= 2760 0
ind 49
mul0 0
law 2763
mp 2761 2762 2764
* 0 6
= 2766 1
+ 48 0
+ 2625 0
= 2769 1
add0 48
law 2771
subst 2770 48 0 282 2772
mulS 0 1
law 2774
subst 2767 2768 0 2773 2775
intro 2776
gen 2777
mp 2759 2765 2778
mp 50 2755 2779
intro 2780
= 100 25
= 99 17
imp 2782 2783
= 115 8
= 114 5
imp 2785 2786
all 2787
spec 40 17 282
spec 2788 5 2789
spec 2784 1 2790
= 133 1
= 1833 1
spec 14 5 1485
subst 2793 13 8 2794 282
subst 2792 42 8 2795 1876
mp 36 2791 2796
intro 2797
gen 2798
gen 2799
gen 2800
mp 47 2781 2801
intro 2802
+ 17 160
= 2804 1720
imp 2805 37
imp 38 2806
all 2807
= 486 1490
imp 2809 91
ind 38
subst 2439 1490 1 1495 282
subst 462 486 1 2812 1741
intro 2813
mp 2810 2811 2814
= 1828 9
inj 25 8
law 2817
+ 99 6
= 2819 1
subst 2820 1720 9 2605 282
= 1 2819
addS 17 1
law 2823
refl 2804
law 2825
subst 2822 2804 1828 2824 2826
subst 1831 2804 9 2821 2827
mp 2816 2818 2828
mp 36 282 2829
intro 2830
intro 2831
gen 2832
mp 2808 2815 2833
gen 2834
gen 2835
mp 41 2803 2836
intro 2837
+ 99 18
= 2839 1
+ 237 5
= 2841 1
+ 950 1
+ 551 1
+ 17 100
= 2844 2845
spec 1962 17 1963
spec 2846 1 2847
= 2841 13
spec 1844 5 1845
refl 19
law 2851
subst 2849 18 950 2850 2852
subst 2842 2843 31 2848 2853
= 1 2841
+ 237 1
+ 99 25
= 2856 2857
spec 592 5 593
spec 2858 1 2859
subst 2855 19 20 2860 2852
subst 2840 19 31 2854 2861
gen 2862
gen 2863
gen 2864
mp 35 2838 2865
intro 2866
+ 17 13
+ 133 17
= 1 2869
spec 592 1 593
spec 1961 5 2871
refl 26
law 2873
subst 2870 26 2868 2872 2874
= 2839 100
refl 20
law 2877
subst 2876 8 13 982 2878
subst 2840 2868 26 2875 2879
subst 2842 20 26 2880 2860
gen 2881
gen 2882
gen 2883
mp 30 2867 2884
intro 2885
+ 18 160
+ 17 1720
= 2887 2888
imp 21 2889
all 2890
+ 8 0
+ 5 1490
= 2892 2893
ind 21
+ 18 0
= 2896 1
= 18 25
= 1 486
refl 1490
law 2900
subst 2899 1490 1 1495 2901
subst 2898 1 1490 2902 409
add0 8
law 2904
subst 2897 8 2893 2903 2905
mp 2894 2895 2906
+ 237 6
= 2908 1
s 19
s 2841
= 2911 1
s 20
s 2839
= 2914 1
+ 17 9
+ 99 2554
= 2917 100
= 1 1734
subst 2919 1720 9 2605 1797
refl 2916
law 2921
subst 2918 9 1720 2920 2922
= 1 2917
addS 17 8
law 2925
subst 2924 2916 2913 2926 2922
subst 2915 2916 2888 2923 2927
= 2911 160
refl 2910
law 2930
subst 2929 19 20 282 2931
subst 2912 2913 2888 2928 2932
addS 18 1
law 2934
subst 2909 2910 2888 2933 2935
intro 2936
gen 2937
mp 2891 2907 2938
gen 2939
gen 2940
mp 24 2886 2941
intro 2942
+ 160 5
= 1720 2944
imp 14 2945
all 2946
= 1490 2
ind 14
subst 2437 1 2 400 1495
mp 2948 2949 2950
= 2554 1
s 13
+ 6 17
= 1 2954
spec 11 1 282
spec 10 5 2956
refl 2944
law 2958
subst 2955 2944 2953 2957 2959
= 2554 160
refl 9
law 2962
subst 2961 8 13 282 2963
subst 2952 2953 2944 2960 2964
subst 1735 9 2944 2965 2605
intro 2966
gen 2967
mp 2947 2951 2968
gen 2969
mp 16 2943 2970
intro 2971
+ 6 160
s 1720
= 2973 2974
imp 10 2975
all 2976
+ 160 0
= 2978 1491
ind 10
+ 6 0
= 2981 1
subst 1684 1 1490 2902 1709
add0 160
law 2984
subst 2982 160 1491 2983 2985
mp 2979 2980 2986
+ 143 6
= 2988 1
s 7
s 1736
= 2991 1
s 9
s 2554
= 2994 160
refl 2993
law 2996
subst 2995 9 1720 2920 2997
= 2991 160
refl 2990
law 3000
subst 2999 7 9 282 3001
subst 2992 2993 2974 2998 3002
addS 6 1
law 3004
subst 2989 2990 2974 3003 3005
intro 3006
gen 3007
mp 2977 2987 3008
gen 3009
mp 12 2972 3010
intro 3011
+ 0 160
= 3013 160
imp 3 3014
all 3015
+ 0 0
= 3017 0
ind 3
add0 0
law 3020
mp 3018 3019 3021
+ 0 6
= 3023 1
s 2
s 395
= 3026 160
refl 3025
law 3028
subst 3027 2 1 282 3029
addS 0 1
law 3031
subst 3024 3025 160 3030 3032
intro 3033
gen 3034
mp 3016 3022 3035
mp 4 3012 3036"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, (((∀ n4 : Nat, ((((n1 + n2) + (n0 * n3)) = (n2 + (n0 * n4))) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False)) → ((((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((n1 + n2) + (n0 * n3)) = (n2 + (n0 * n4))) → False)) → False) → False)) → False)) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (∃ n4 : Nat, (((n1 + n2) + (n0 * n3)) = (n2 + (n0 * n4))))) → (∃ n3 : Nat, ((n0 * n3) = n1))) ∧ ((∃ n3 : Nat, ((n0 * n3) = n1)) → (∃ n3 : Nat, (∃ n4 : Nat, (((n1 + n2) + (n0 * n3)) = (n2 + (n0 * n4)))))))))) :=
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
