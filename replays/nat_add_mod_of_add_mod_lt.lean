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
+ 0 3
s 56
+ 57 8
= 58 10
imp 59 12
all 60
imp 61 12
imp 55 62
imp 35 63
all 64
all 65
= 10 1
+ 24 4
= 0 68
imp 67 69
= 9 4
imp 71 12
all 72
imp 73 12
s 10
+ 75 8
= 76 4
imp 77 12
all 78
imp 79 12
* 4 8
+ 81 10
v n6
+ 83 24
= 82 84
imp 85 12
all 86
imp 87 12
imp 88 12
imp 80 89
imp 90 12
imp 74 91
imp 92 12
imp 70 93
imp 94 12
= 3 24
imp 67 96
= 17 4
imp 98 12
all 99
imp 100 12
+ 81 0
= 102 83
imp 103 12
all 104
imp 105 12
imp 106 12
imp 101 107
imp 108 12
imp 74 109
imp 110 12
imp 97 111
imp 112 12
= 8 4
imp 67 114
= 39 4
imp 116 12
all 117
imp 118 12
+ 81 3
= 120 24
imp 121 12
all 122
imp 123 12
imp 124 12
imp 119 125
imp 126 12
imp 74 127
imp 128 12
imp 115 129
imp 130 12
+ 3 8
= 0 132
imp 131 133
imp 113 134
imp 95 135
all 136
all 137
all 138
imp 66 139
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
= 8 5
bot
imp 75 76
all 77
imp 78 76
all 79
= 2 5
imp 81 76
all 82
imp 83 76
all 84
= 5 1
= 25 5
imp 87 76
all 88
imp 89 76
imp 86 90
all 91
all 92
v n3
+ 94 1
= 95 17
imp 96 76
all 97
imp 98 76
= 95 5
imp 100 76
all 101
imp 102 76
imp 90 103
imp 99 104
all 105
all 106
all 107
v n4
+ 109 1
= 110 94
imp 111 76
all 112
imp 113 76
+ 109 17
+ 115 1
+ 94 5
= 116 117
imp 118 76
all 119
imp 120 76
imp 90 121
imp 114 122
all 123
all 124
all 125
all 126
* 109 17
+ 128 1
* 94 5
= 129 130
imp 131 76
all 132
imp 133 76
imp 90 134
imp 114 135
all 136
all 137
all 138
all 139
s 17
+ 141 1
= 142 6
imp 143 76
all 144
imp 145 76
imp 90 146
all 147
all 148
= 7 5
imp 150 76
all 151
imp 152 76
imp 153 76
all 154
= 142 5
imp 156 76
all 157
imp 158 76
imp 86 76
imp 159 160
all 161
all 162
= 1 0
imp 164 76
s 1
= 5 166
imp 167 76
all 168
imp 169 76
imp 165 170
all 171
imp 90 76
= 8 17
imp 174 76
all 175
imp 176 76
imp 173 177
all 178
all 179
imp 160 159
imp 90 181
all 182
all 183
imp 177 86
imp 90 185
all 186
all 187
s 0
+ 189 1
= 190 5
imp 191 76
all 192
imp 193 76
imp 194 170
all 195
= 190 6
imp 197 76
all 198
imp 199 76
all 200
s 94
= 7 202
imp 203 76
all 204
imp 205 76
* 202 1
+ 207 5
= 208 17
imp 209 76
all 210
imp 211 76
imp 212 76
imp 206 213
imp 214 76
imp 215 76
all 216
imp 217 76
all 218
all 219
= 7 94
imp 221 76
all 222
imp 223 76
+ 62 1
= 225 94
imp 226 76
imp 224 227
imp 228 76
imp 229 76
all 230
imp 231 76
imp 232 76
all 233
imp 234 76
imp 194 235
all 236
all 237
= 17 0
= 5 0
imp 239 240
= 190 94
imp 242 76
all 243
imp 244 76
= 7 109
imp 246 76
all 247
imp 248 76
* 94 17
+ 250 1
= 251 109
imp 252 76
imp 249 253
imp 254 76
imp 255 76
all 256
imp 257 76
imp 245 258
imp 259 76
imp 241 260
imp 261 76
imp 229 262
all 263
all 264
all 265
all 266
imp 240 164
= 190 17
imp 269 76
all 270
imp 271 76
imp 272 232
imp 273 76
imp 268 274
imp 275 76
imp 276 76
all 277
imp 278 76
all 279
all 280
= 7 17
imp 282 76
all 283
imp 284 76
imp 173 285
all 286
all 287
s 109
+ 289 1
v n5
s 291
= 290 292
imp 293 76
all 294
imp 295 76
* 289 5
+ 297 94
= 298 291
* 289 1
+ 300 17
= 301 291
imp 302 177
imp 299 303
imp 296 304
all 305
all 306
all 307
all 308
all 309
all 310
+ 202 1
= 312 291
imp 313 76
all 314
imp 315 76
* 109 94
+ 317 17
= 318 291
imp 319 76
imp 316 320
imp 321 76
= 7 291
imp 323 76
all 324
imp 325 76
* 109 5
+ 327 1
= 328 291
imp 329 76
imp 326 330
imp 331 76
= 94 5
= 17 1
imp 334 76
imp 333 335
imp 336 76
imp 332 337
imp 322 338
all 339
all 340
all 341
all 342
all 343
all 344
= 5 94
imp 239 346
= 142 94
imp 348 76
all 349
imp 350 76
* 94 1
+ 352 17
= 353 109
imp 354 76
all 355
imp 356 76
imp 357 76
imp 351 358
imp 359 76
imp 245 360
imp 361 76
imp 347 362
imp 363 76
= 1 94
imp 239 365
+ 352 5
= 367 109
imp 368 76
all 369
imp 370 76
imp 371 76
imp 224 372
imp 373 76
imp 245 374
imp 375 76
imp 366 376
imp 377 76
imp 378 86
imp 364 379
all 380
all 381
all 382
all 383
imp 229 378
all 385
all 386
all 387
all 388
imp 378 229
imp 262 390
imp 245 391
all 392
all 393
all 394
all 395
imp 378 226
imp 262 397
all 398
all 399
all 400
all 401
= 109 0
v n6
= 94 404
imp 403 405
= 190 291
imp 407 76
all 408
imp 409 76
= 290 291
imp 411 76
all 412
imp 413 76
* 291 1
+ 415 109
v n7
= 416 417
imp 418 76
all 419
imp 420 76
imp 421 76
imp 414 422
imp 423 76
imp 410 424
imp 425 76
imp 406 426
imp 427 76
= 17 291
imp 403 429
+ 415 94
= 431 404
imp 432 76
all 433
imp 434 76
imp 435 76
imp 316 436
imp 437 76
imp 410 438
imp 439 76
imp 430 440
imp 441 76
imp 403 240
= 7 404
imp 444 76
all 445
imp 446 76
* 291 17
+ 448 1
= 449 417
imp 450 76
imp 447 451
imp 452 76
imp 453 76
all 454
imp 455 76
imp 410 456
imp 457 76
imp 443 458
imp 459 76
imp 403 164
* 291 5
+ 462 1
= 463 404
imp 464 76
imp 447 465
imp 466 76
imp 467 76
all 468
imp 469 76
imp 410 470
imp 471 76
imp 461 472
imp 473 76
+ 109 94
s 475
+ 476 1
= 477 291
imp 478 76
all 479
imp 480 76
* 109 8
+ 94 17
+ 482 483
+ 404 291
= 484 485
imp 486 76
imp 481 487
imp 488 76
imp 481 489
imp 474 490
imp 460 491
imp 442 492
imp 428 493
all 494
all 495
all 496
all 497
all 498
all 499
all 500
s 18
+ 502 1
= 503 109
imp 504 76
all 505
imp 506 76
= 463 417
imp 508 76
imp 447 509
imp 510 76
imp 511 76
all 512
imp 513 76
imp 410 514
imp 515 76
imp 461 516
imp 517 76
imp 518 76
all 519
v n8
= 225 521
imp 522 76
imp 224 523
imp 524 76
imp 525 76
all 526
imp 527 76
imp 272 528
imp 529 76
imp 268 530
imp 531 76
imp 532 76
all 533
imp 534 76
hyp
spec 280 291 536
spec 535 94 537
= 94 18
= 291 0
imp 540 164
= 190 404
imp 542 76
all 543
imp 544 76
= 7 417
imp 546 76
all 547
imp 548 76
* 404 5
+ 550 1
= 551 417
imp 552 76
imp 549 553
imp 554 76
imp 555 76
all 556
imp 557 76
imp 545 558
imp 559 76
imp 541 560
imp 561 76
imp 562 76
all 563
spec 535 109 537
= 109 483
+ 417 404
= 483 567
imp 540 568
= 477 404
imp 570 76
all 571
imp 572 76
* 404 1
+ 574 475
+ 521 417
= 575 576
imp 577 76
all 578
imp 579 76
imp 580 76
imp 573 581
imp 582 76
imp 545 583
imp 584 76
imp 569 585
imp 586 76
= 109 567
imp 540 588
+ 292 1
= 590 404
imp 591 76
all 592
imp 593 76
+ 574 291
= 595 576
imp 596 76
all 597
imp 598 76
imp 599 76
imp 594 600
imp 601 76
imp 545 602
imp 603 76
imp 589 604
imp 605 76
= 404 0
= 291 576
imp 607 608
= 190 417
imp 610 76
all 611
imp 612 76
s 404
+ 614 1
= 615 417
imp 616 76
all 617
imp 618 76
* 417 1
+ 620 404
v n9
+ 622 521
= 621 623
imp 624 76
all 625
imp 626 76
imp 627 76
imp 619 628
imp 629 76
imp 613 630
imp 631 76
imp 609 632
imp 633 76
= 1 576
imp 607 635
+ 620 5
= 637 623
imp 638 76
all 639
imp 640 76
imp 641 76
imp 549 642
imp 643 76
imp 613 644
imp 645 76
imp 636 646
imp 647 76
= 291 1
imp 648 649
imp 634 650
= 417 0
= 5 623
imp 652 653
= 190 521
imp 655 76
all 656
imp 657 76
= 142 521
imp 659 76
all 660
imp 661 76
* 521 1
+ 663 17
v n10
+ 665 622
= 664 666
imp 667 76
all 668
imp 669 76
imp 670 76
imp 662 671
imp 672 76
imp 658 673
imp 674 76
imp 654 675
imp 676 76
= 1 623
imp 652 678
= 7 521
imp 680 76
all 681
imp 682 76
+ 663 5
= 684 666
imp 685 76
all 686
imp 687 76
imp 688 76
imp 683 689
imp 690 76
imp 658 691
imp 692 76
imp 679 693
imp 694 76
imp 695 86
imp 677 696
all 697
= 5 666
imp 239 699
v n11
+ 701 665
= 353 702
imp 703 76
all 704
imp 705 76
imp 706 76
imp 351 707
imp 708 76
imp 245 709
imp 710 76
imp 700 711
imp 712 76
= 1 666
imp 239 714
= 367 702
imp 716 76
all 717
imp 718 76
imp 719 76
imp 224 720
imp 721 76
imp 245 722
imp 723 76
imp 715 724
imp 725 76
imp 726 86
imp 713 727
all 728
all 729
spec 383 567 536
spec 730 291 731
spec 698 109 732
spec 651 483 733
mp 606 734 536
* 291 8
+ 736 483
= 737 567
imp 738 76
imp 573 739
imp 740 76
* 404 18
+ 742 1
= 743 576
imp 744 76
imp 549 745
imp 746 76
imp 747 648
* 417 5
+ 749 1
= 750 623
imp 751 76
imp 683 752
imp 753 76
imp 754 695
all 755
= 225 666
imp 757 76
imp 224 758
imp 759 76
imp 760 726
all 761
all 762
spec 388 567 536
spec 763 291 764
spec 756 8 765
spec 748 483 766
imp 540 240
* 404 17
+ 769 1
= 770 521
imp 771 76
imp 549 772
imp 773 76
imp 774 76
all 775
imp 776 76
imp 545 777
imp 778 76
imp 768 779
imp 780 76
= 17 404
imp 540 782
= 312 404
imp 784 76
all 785
imp 786 76
+ 574 94
= 788 417
imp 789 76
all 790
imp 791 76
imp 792 76
imp 787 793
imp 794 76
imp 545 795
imp 796 76
imp 783 797
imp 798 76
= 94 417
imp 540 800
= 290 404
imp 802 76
all 803
imp 804 76
+ 574 109
= 806 521
imp 807 76
all 808
imp 809 76
imp 810 76
imp 805 811
imp 812 76
imp 545 813
imp 814 76
imp 801 815
imp 816 76
= 109 521
imp 607 818
= 590 417
imp 820 76
all 821
imp 822 76
+ 620 291
= 824 622
imp 825 76
all 826
imp 827 76
imp 828 76
imp 823 829
imp 830 76
imp 613 831
imp 832 76
imp 819 833
imp 834 76
imp 607 800
= 290 417
imp 837 76
all 838
imp 839 76
+ 620 109
= 841 521
imp 842 76
all 843
imp 844 76
imp 845 76
imp 840 846
imp 847 76
imp 613 848
imp 849 76
imp 836 850
imp 851 76
imp 607 239
* 417 94
+ 854 1
= 855 622
imp 856 76
imp 683 857
imp 858 76
imp 859 76
all 860
imp 861 76
imp 613 862
imp 863 76
imp 853 864
imp 865 76
imp 607 164
= 750 521
imp 868 76
imp 683 869
imp 870 76
imp 871 76
all 872
imp 873 76
imp 613 874
imp 875 76
imp 867 876
imp 877 76
+ 291 109
s 879
+ 880 1
= 881 417
imp 882 76
all 883
imp 884 76
* 404 25
+ 886 475
= 887 576
imp 888 76
imp 885 889
imp 890 76
imp 885 891
imp 878 892
imp 866 893
imp 852 894
imp 835 895
= 291 622
imp 652 897
= 615 521
imp 899 76
all 900
imp 901 76
+ 663 404
= 903 665
imp 904 76
all 905
imp 906 76
imp 907 76
imp 902 908
imp 909 76
imp 658 910
imp 911 76
imp 898 912
imp 913 76
imp 652 818
= 590 521
imp 916 76
all 917
imp 918 76
+ 663 291
= 920 622
imp 921 76
all 922
imp 923 76
imp 924 76
imp 919 925
imp 926 76
imp 658 927
imp 928 76
imp 915 929
imp 930 76
imp 652 240
= 7 622
imp 933 76
all 934
imp 935 76
* 521 17
+ 937 1
= 938 665
imp 939 76
imp 936 940
imp 941 76
imp 942 76
all 943
imp 944 76
imp 658 945
imp 946 76
imp 932 947
imp 948 76
imp 652 164
* 521 5
+ 951 1
= 952 622
imp 953 76
imp 936 954
imp 955 76
imp 956 76
all 957
imp 958 76
imp 658 959
imp 960 76
imp 950 961
imp 962 76
s 485
+ 964 1
= 965 521
imp 966 76
all 967
imp 968 76
* 417 8
+ 970 879
= 971 623
imp 972 76
imp 969 973
imp 974 76
imp 969 975
imp 963 976
imp 949 977
imp 931 978
imp 914 979
all 980
= 521 0
= 404 665
imp 982 983
= 190 622
imp 985 76
all 986
imp 987 76
s 417
+ 989 1
= 990 622
imp 991 76
all 992
imp 993 76
* 622 1
+ 995 417
= 996 701
imp 997 76
all 998
imp 999 76
imp 1000 76
imp 994 1001
imp 1002 76
imp 988 1003
imp 1004 76
imp 984 1005
imp 1006 76
= 17 622
imp 982 1008
= 312 622
imp 1010 76
all 1011
imp 1012 76
+ 995 94
= 1014 665
imp 1015 76
all 1016
imp 1017 76
imp 1018 76
imp 1013 1019
imp 1020 76
imp 988 1021
imp 1022 76
imp 1009 1023
imp 1024 76
imp 982 240
= 7 665
imp 1027 76
all 1028
imp 1029 76
* 622 17
+ 1031 1
= 1032 701
imp 1033 76
imp 1030 1034
imp 1035 76
imp 1036 76
all 1037
imp 1038 76
imp 988 1039
imp 1040 76
imp 1026 1041
imp 1042 76
imp 982 164
* 622 5
+ 1045 1
= 1046 665
imp 1047 76
imp 1030 1048
imp 1049 76
imp 1050 76
all 1051
imp 1052 76
imp 988 1053
imp 1054 76
imp 1044 1055
imp 1056 76
+ 417 94
s 1058
+ 1059 1
= 1060 622
imp 1061 76
all 1062
imp 1063 76
* 521 8
+ 404 17
+ 1065 1066
= 1067 666
imp 1068 76
imp 1064 1069
imp 1070 76
imp 1064 1071
imp 1057 1072
imp 1043 1073
imp 1025 1074
imp 1007 1075
all 1076
all 1077
= 622 0
= 94 701
imp 1079 1080
= 190 665
imp 1082 76
all 1083
imp 1084 76
= 290 665
imp 1086 76
all 1087
imp 1088 76
* 665 1
+ 1090 109
v n12
= 1091 1092
imp 1093 76
all 1094
imp 1095 76
imp 1096 76
imp 1089 1097
imp 1098 76
imp 1085 1099
imp 1100 76
imp 1081 1101
imp 1102 76
= 17 665
imp 1079 1104
= 312 665
imp 1106 76
all 1107
imp 1108 76
+ 1090 94
= 1110 701
imp 1111 76
all 1112
imp 1113 76
imp 1114 76
imp 1109 1115
imp 1116 76
imp 1085 1117
imp 1118 76
imp 1105 1119
imp 1120 76
imp 1079 240
= 7 701
imp 1123 76
all 1124
imp 1125 76
* 665 17
+ 1127 1
= 1128 1092
imp 1129 76
imp 1126 1130
imp 1131 76
imp 1132 76
all 1133
imp 1134 76
imp 1085 1135
imp 1136 76
imp 1122 1137
imp 1138 76
imp 1079 164
* 665 5
+ 1141 1
= 1142 701
imp 1143 76
imp 1126 1144
imp 1145 76
imp 1146 76
all 1147
imp 1148 76
imp 1085 1149
imp 1150 76
imp 1140 1151
imp 1152 76
= 477 665
imp 1154 76
all 1155
imp 1156 76
* 622 8
+ 1158 483
= 1159 702
imp 1160 76
imp 1157 1161
imp 1162 76
imp 1157 1163
imp 1153 1164
imp 1139 1165
imp 1121 1166
imp 1103 1167
all 1168
all 1169
all 1170
= 94 1092
imp 403 1172
v n13
= 416 1174
imp 1175 76
all 1176
imp 1177 76
imp 1178 76
imp 414 1179
imp 1180 76
imp 410 1181
imp 1182 76
imp 1173 1183
imp 1184 76
= 17 701
imp 403 1186
= 431 1092
imp 1188 76
all 1189
imp 1190 76
imp 1191 76
imp 316 1192
imp 1193 76
imp 410 1194
imp 1195 76
imp 1187 1196
imp 1197 76
= 449 1174
imp 1199 76
imp 447 1200
imp 1201 76
imp 1202 76
all 1203
imp 1204 76
imp 410 1205
imp 1206 76
imp 443 1207
imp 1208 76
= 463 1092
imp 1210 76
imp 447 1211
imp 1212 76
imp 1213 76
all 1214
imp 1215 76
imp 410 1216
imp 1217 76
imp 461 1218
imp 1219 76
+ 1092 701
= 484 1221
imp 1222 76
imp 481 1223
imp 1224 76
imp 481 1225
imp 1220 1226
imp 1209 1227
imp 1198 1228
imp 1185 1229
all 1230
all 1231
all 1232
all 1233
= 94 1174
imp 403 1235
v n14
= 416 1237
imp 1238 76
all 1239
imp 1240 76
imp 1241 76
imp 414 1242
imp 1243 76
imp 410 1244
imp 1245 76
imp 1236 1246
imp 1247 76
= 449 1237
imp 1249 76
imp 447 1250
imp 1251 76
imp 1252 76
all 1253
imp 1254 76
imp 410 1255
imp 1256 76
imp 443 1257
imp 1258 76
+ 1174 291
= 484 1260
imp 1261 76
imp 481 1262
imp 1263 76
imp 481 1264
imp 474 1265
imp 1259 1266
imp 442 1267
imp 1248 1268
all 1269
all 1270
all 1271
all 1272
all 1273
spec 500 417 536
spec 1274 404 1275
spec 1234 291 1276
spec 1171 94 1277
spec 1078 17 1278
spec 981 5 1279
spec 896 1 1280
mp 817 1281 536
mp 799 1282 536
mp 781 1283 536
mp 562 1284 536
mp 573 1285 536
mp 741 767 1286
mp 587 735 1287
mp 566 536 1288
intro 1289
gen 1290
mp 564 565 1291
intro 1292
dne 1293
mp 539 536 1294
intro 1295
gen 1296
mp 520 538 1297
intro 1298
dne 1299
intro 1300
= 94 0
= 1 109
imp 1302 1303
= 190 109
imp 1305 76
all 1306
imp 1307 76
* 109 1
+ 1309 5
= 1310 291
imp 1311 76
all 1312
imp 1313 76
imp 1314 76
imp 249 1315
imp 1316 76
imp 1308 1317
imp 1318 76
imp 1304 1319
imp 1320 76
= 5 291
imp 1302 1322
= 142 109
imp 1324 76
all 1325
imp 1326 76
+ 1309 17
= 1328 404
imp 1329 76
all 1330
imp 1331 76
imp 1332 76
imp 1327 1333
imp 1334 76
imp 1308 1335
imp 1336 76
imp 1323 1337
imp 1338 76
imp 403 782
= 431 417
imp 1341 76
all 1342
imp 1343 76
imp 1344 76
imp 316 1345
imp 1346 76
imp 410 1347
imp 1348 76
imp 1340 1349
imp 1350 76
= 1 291
imp 403 1352
+ 415 5
= 1354 404
imp 1355 76
all 1356
imp 1357 76
imp 1358 76
imp 326 1359
imp 1360 76
imp 410 1361
imp 1362 76
imp 1353 1363
imp 1364 76
s 117
+ 1366 1
= 1367 291
imp 1368 76
all 1369
imp 1370 76
imp 1365 1371
imp 1351 1372
= 5 417
imp 540 1374
= 142 404
imp 1376 76
all 1377
imp 1378 76
+ 574 17
= 1380 521
imp 1381 76
all 1382
imp 1383 76
imp 1384 76
imp 1379 1385
imp 1386 76
imp 545 1387
imp 1388 76
imp 1375 1389
imp 1390 76
= 1 404
imp 540 1392
+ 574 5
= 1394 417
imp 1395 76
all 1396
imp 1397 76
imp 1398 76
imp 447 1399
imp 1400 76
imp 545 1401
imp 1402 76
imp 1393 1403
imp 1404 76
= 503 404
imp 1406 76
all 1407
imp 1408 76
imp 1405 1409
imp 1391 1410
all 1411
spec 1412 5 536
spec 1373 1 1413
mp 1339 1414 536
mp 1321 1415 536
mp 507 1301 1416
intro 1417
intro 1418
intro 1419
gen 1420
gen 1421
gen 1422
intro 1423
gen 1424
gen 1425
gen 1426
intro 1427
mp 481 536 536
* 291 18
+ 1430 475
= 1431 1
+ 327 94
+ 1433 1328
+ 448 109
+ 462 94
+ 1435 1436
= 1437 1
+ 404 1328
+ 417 1436
+ 417 1
= 1440 1441
= 770 417
imp 1443 76
imp 549 1444
imp 1445 76
imp 1446 76
all 1447
imp 1448 76
imp 545 1449
imp 1450 76
imp 768 1451
imp 1452 76
imp 1405 464
imp 1453 1454
imp 607 240
* 417 17
+ 1457 1
= 1458 521
imp 1459 76
imp 683 1460
imp 1461 76
imp 1462 76
all 1463
imp 1464 76
imp 613 1465
imp 1466 76
imp 1456 1467
imp 1468 76
= 1 417
imp 607 1470
= 637 521
imp 1472 76
all 1473
imp 1474 76
imp 1475 76
imp 549 1476
imp 1477 76
imp 613 1478
imp 1479 76
imp 1471 1480
imp 1481 76
imp 1482 552
imp 1469 1483
all 1484
= 251 622
imp 1486 76
imp 249 1487
imp 1488 76
imp 1489 76
all 1490
imp 1491 76
imp 245 1492
imp 1493 76
imp 241 1494
imp 1495 76
= 1 521
imp 239 1497
= 367 622
imp 1499 76
all 1500
imp 1501 76
imp 1502 76
imp 224 1503
imp 1504 76
imp 245 1505
imp 1506 76
imp 1498 1507
imp 1508 76
imp 1509 522
imp 1496 1510
all 1511
all 1512
spec 401 291 536
spec 1513 109 1514
spec 1485 1 1515
spec 1455 17 1516
mp 474 1517 536
mp 442 1518 536
refl 1439
law 1520
subst 1442 1328 291 1519 1521
+ 1 1436
= 1437 1523
imp 540 239
* 404 94
+ 1526 1
= 1527 521
imp 1528 76
imp 549 1529
imp 1530 76
imp 1531 76
all 1532
imp 1533 76
imp 545 1534
imp 1535 76
imp 1525 1536
imp 1537 76
imp 540 1470
= 1394 521
imp 1540 76
all 1541
imp 1542 76
imp 1543 76
imp 447 1544
imp 1545 76
imp 545 1546
imp 1547 76
imp 1539 1548
imp 1549 76
imp 1550 450
imp 1538 1551
= 1458 622
imp 1553 76
imp 683 1554
imp 1555 76
imp 1556 76
all 1557
imp 1558 76
imp 613 1559
imp 1560 76
imp 1456 1561
imp 1562 76
imp 607 1497
= 637 622
imp 1565 76
all 1566
imp 1567 76
imp 1568 76
imp 549 1569
imp 1570 76
imp 613 1571
imp 1572 76
imp 1564 1573
imp 1574 76
= 551 521
imp 1575 1576
imp 1563 1577
all 1578
= 251 665
imp 1580 76
imp 249 1581
imp 1582 76
imp 1583 76
all 1584
imp 1585 76
imp 245 1586
imp 1587 76
imp 241 1588
imp 1589 76
= 1 622
imp 239 1591
= 367 665
imp 1593 76
all 1594
imp 1595 76
imp 1596 76
imp 224 1597
imp 1598 76
imp 245 1599
imp 1600 76
imp 1592 1601
imp 1602 76
= 225 622
imp 1603 1604
imp 1590 1605
all 1606
all 1607
spec 401 404 536
spec 1608 109 1609
spec 1579 5 1610
spec 1552 94 1611
mp 460 1612 536
mp 428 1613 536
refl 1434
law 1615
subst 1524 1433 404 1614 1616
subst 1438 1439 485 1522 1617
* 1 109
* 5 109
+ 17 94
+ 1620 1621
+ 1619 1622
= 1 1437
+ 1620 94
+ 1619 17
+ 1625 1626
* 17 291
+ 1628 109
* 5 291
+ 1630 94
+ 1629 1631
= 1632 1
+ 1619 1621
+ 1620 1634
+ 1630 1
+ 1628 1636
+ 1628 1
+ 1630 1638
= 1637 1639
* 94 404
+ 1641 8
+ 1641 1
+ 5 1643
= 1642 1644
all 1645
spec 34 1620 536
spec 1646 1619 1647
spec 1640 1621 1648
+ 94 1626
+ 1620 1650
+ 109 1631
+ 1628 1652
= 1653 1638
= 1652 1
+ 1619 483
+ 1630 475
= 1657 1636
+ 1 109
= 110 1659
spec 15 94 536
spec 1660 17 1661
refl 1656
law 1663
subst 1658 483 1621 1662 1664
+ 109 1636
+ 1630 110
= 1666 1667
+ 291 8
+ 291 1
+ 5 1670
= 1669 1671
all 1672
spec 34 94 536
spec 1673 1619 1674
spec 1668 17 1675
subst 1655 1656 1634 1665 1676
refl 1651
law 1678
subst 1654 1650 1634 1677 1679
+ 1629 1
+ 1628 110
= 1681 1682
+ 1641 5
+ 1684 1
= 1685 1642
all 1686
spec 23 1620 536
spec 1687 94 1688
spec 1683 1626 1689
subst 1633 1651 1635 1680 1690
subst 1633 1635 1623 1649 1691
+ 1625 1328
+ 1629 1436
= 1694 1681
+ 1 94
= 1436 1696
* 1 291
= 415 1698
spec 59 109 536
spec 1699 1 1700
refl 1328
law 1702
subst 1697 1309 1619 1701 1703
refl 1693
law 1705
subst 1695 1328 1626 1704 1706
= 1435 1659
spec 1699 5 1700
refl 1433
law 1710
subst 1708 327 1620 1709 1711
subst 1524 1433 1625 1712 1616
subst 1438 1693 1627 1707 1713
subst 1438 1627 1623 1692 1714
subst 1624 1434 1623 1715 1616
+ 1619 1620
+ 1717 1621
+ 1630 1628
+ 1719 1
= 1720 1639
* 17 404
+ 1722 5
+ 1723 1
+ 1722 8
= 1724 1725
all 1726
spec 23 1619 536
spec 1727 1620 1728
spec 1721 1621 1729
+ 1717 483
+ 1719 475
= 1732 1720
refl 1731
law 1734
subst 1733 483 1621 1662 1735
+ 1 475
= 1431 1737
= 1430 1
* 109 13
+ 5 17
* 291 1741
= 1742 1
+ 1309 327
+ 462 448
= 1745 1
+ 1619 327
+ 1630 448
= 1748 1636
refl 1747
law 1750
subst 1749 327 1620 1709 1751
+ 1 448
= 1745 1753
refl 1744
law 1755
subst 1754 1309 1619 1701 1756
subst 1746 1747 1717 1752 1757
+ 462 415
= 736 1759
* 404 8
+ 550 574
= 1761 1762
all 1763
spec 67 109 536
spec 1764 1 1765
spec 1760 5 1766
subst 1743 1744 1717 1758 1767
= 1430 415
= 25 42
spec 15 5 536
spec 1770 1 1771
refl 482
law 1773
subst 1769 8 13 1772 1774
subst 1739 1740 1717 1768 1775
refl 484
law 1777
subst 1738 482 1717 1776 1778
subst 1432 1731 1718 1736 1779
subst 1432 1718 1623 1730 1780
subst 1432 1623 1434 1716 1781
subst 1432 1434 485 1618 1782
mp 486 1429 1783
intro 1784
intro 1785
intro 1786
intro 1787
intro 1788
intro 1789
gen 1790
gen 1791
gen 1792
gen 1793
gen 1794
gen 1795
gen 1796
mp 501 1428 1797
intro 1798
imp 239 76
imp 1302 239
+ 317 1
= 1802 291
imp 1803 76
imp 326 1804
imp 1805 76
imp 1806 76
all 1807
imp 1808 76
imp 1308 1809
imp 1810 76
imp 1801 1811
imp 1812 76
imp 1321 255
imp 1813 1814
imp 1308 1815
= 449 404
imp 1817 76
imp 447 1818
imp 1819 76
imp 1820 76
all 1821
imp 1822 76
imp 410 1823
imp 1824 76
imp 443 1825
imp 1826 76
imp 1365 332
imp 1827 1828
imp 410 1829
all 1830
= 251 417
imp 1832 76
imp 249 1833
imp 1834 76
imp 1835 76
all 1836
imp 1837 76
imp 245 1838
imp 1839 76
imp 241 1840
imp 1841 76
imp 239 1392
= 367 417
imp 1844 76
all 1845
imp 1846 76
imp 1847 76
imp 224 1848
imp 1849 76
imp 245 1850
imp 1851 76
imp 1843 1852
imp 1853 76
= 225 404
imp 1855 76
imp 224 1856
imp 1857 76
imp 1854 1858
imp 1842 1859
imp 245 1860
all 1861
all 1862
spec 395 94 536
spec 1863 17 1864
spec 1831 5 1865
spec 1816 1 1866
= 0 17
imp 1868 76
= 2 94
imp 1870 76
all 1871
imp 1872 76
= 0 1
imp 1874 76
imp 1875 194
imp 84 1876
spec 183 0 536
spec 1877 17 1878
spec 84 17 536
mp 1873 1879 1880
refl 0
law 1882
subst 164 0 17 536 1883
mp 239 536 1884
intro 1885
mp 1869 1881 1886
mp 245 1867 1887
mp 262 1888 536
mp 378 1889 536
mp 226 536 536
intro 1891
intro 1892
mp 228 1890 1893
intro 1894
dne 1895
mp 226 536 1896
intro 1897
+ 250 5
= 1899 1
mp 366 536 536
intro 1901
intro 1902
mp 377 536 1903
intro 1904
dne 1905
mp 239 1906 536
spec 3 1 536
= 1899 13
= 250 1
* 0 5
spec 49 5 536
* 1 17
= 250 1913
refl 62
law 1915
subst 1914 17 0 536 1916
subst 1910 1911 0 1912 1917
refl 225
law 1919
subst 1909 62 0 1918 1920
subst 1900 2 1 1908 1921
subst 1900 1 94 1907 1922
mp 226 536 1923
intro 1924
mp 1800 1898 1925
intro 1926
dne 1927
intro 1928
intro 1929
gen 1930
gen 1931
gen 1932
gen 1933
mp 402 1799 1934
intro 1935
mp 259 536 536
intro 1937
intro 1938
mp 261 536 1939
intro 1940
dne 1941
mp 245 1942 536
= 1899 109
imp 1944 76
imp 1327 1945
imp 1946 76
= 1328 291
imp 1948 76
all 1949
imp 1950 76
imp 1951 76
imp 1327 1952
imp 1953 76
imp 316 1949
imp 1955 76
* 291 109
+ 1957 1
= 1958 404
imp 1959 76
imp 447 1960
imp 1961 76
= 94 1
= 5 17
imp 1964 76
imp 1963 1965
= 142 291
imp 1967 76
all 1968
imp 1969 76
+ 317 5
= 1971 291
imp 1972 76
imp 1970 1973
imp 1974 76
+ 1957 17
= 1976 404
imp 1977 76
imp 787 1978
imp 1979 76
= 109 5
imp 1981 335
imp 1982 76
imp 467 1983
imp 1980 1984
* 404 291
+ 1986 94
= 1987 417
imp 1988 76
imp 840 1989
imp 1990 76
= 291 5
imp 1963 76
imp 1992 1993
imp 1994 76
imp 555 1995
imp 1991 1996
all 1997
= 312 521
imp 1999 76
all 2000
imp 2001 76
* 417 404
+ 2003 17
= 2004 521
imp 2005 76
imp 2002 2006
imp 2007 76
= 404 5
imp 2009 335
imp 2010 76
imp 871 2011
imp 2008 2012
all 2013
all 2014
* 521 94
+ 2016 17
= 2017 622
imp 2018 76
imp 1013 2019
imp 2020 76
imp 956 337
imp 2021 2022
all 2023
all 2024
all 2025
= 318 665
imp 2027 76
imp 316 2028
imp 2029 76
= 328 665
imp 2031 76
imp 326 2032
imp 2033 76
imp 2034 337
imp 2030 2035
all 2036
all 2037
all 2038
all 2039
spec 344 291 536
spec 2040 109 2041
spec 2026 94 2042
spec 2015 5 2043
spec 1998 1 2044
spec 1985 17 2045
mp 1975 2046 536
mp 1956 2047 536
mp 1964 536 536
intro 2049
intro 2050
mp 1966 2048 2051
intro 2052
dne 2053
subst 1962 5 17 2054 536
intro 2055
mp 316 536 536
mp 1948 2057 536
intro 2058
mp 1956 2056 2059
mp 322 536 2060
intro 2061
gen 2062
mp 1950 536 2063
intro 2064
dne 2065
intro 2066
mp 1951 536 536
intro 2068
intro 2069
mp 1953 536 2070
intro 2071
dne 2072
mp 1951 2067 2073
intro 2074
mp 1327 536 536
intro 2076
intro 2077
mp 1953 536 2078
intro 2079
dne 2080
mp 1327 2075 2081
intro 2082
= 5 109
imp 1302 2084
imp 1308 1954
imp 2086 76
imp 2085 2087
mp 2086 536 536
intro 2089
intro 2090
mp 2088 536 2091
intro 2092
dne 2093
mp 1308 2094 536
mp 1954 2083 2095
intro 2096
mp 252 536 536
intro 2098
intro 2099
mp 254 536 2100
intro 2101
dne 2102
mp 252 2097 2103
intro 2104
mp 249 536 536
intro 2106
intro 2107
mp 254 536 2108
intro 2109
dne 2110
mp 249 2105 2111
intro 2112
mp 255 2113 536
mp 1947 536 2114
intro 2115
gen 2116
mp 257 1943 2117
intro 2118
dne 2119
intro 2120
intro 2121
intro 2122
gen 2123
gen 2124
gen 2125
gen 2126
mp 396 1936 2127
intro 2128
imp 194 1875
spec 162 0 536
spec 2130 17 2131
= 190 141
imp 2133 76
all 2134
imp 2135 76
imp 159 194
imp 2136 2137
imp 90 194
imp 272 2139
all 2140
spec 107 189 536
spec 2141 166 2142
spec 2138 17 2143
imp 84 200
spec 148 0 536
spec 2145 1 2146
spec 84 1 536
mp 84 2147 2148
mp 200 2144 2149
mp 224 536 536
intro 2151
intro 2152
mp 228 536 2153
intro 2154
dne 2155
mp 224 2150 2156
mp 245 2132 2157
refl 17
law 2159
subst 365 17 0 536 2160
mp 1868 2158 2161
intro 2162
dne 2163
intro 2164
mp 366 536 2165
mp 224 536 2156
spec 369 5 536
mp 228 536 1893
intro 2169
dne 2170
mp 226 2168 2171
intro 2172
mp 371 2167 2173
intro 2174
intro 2175
mp 375 2166 2176
intro 2177
intro 2178
gen 2179
gen 2180
gen 2181
gen 2182
mp 389 2129 2183
intro 2184
= 312 109
imp 2186 76
all 2187
imp 2188 76
imp 2189 355
imp 2190 76
= 94 17
imp 2192 76
imp 86 2193
= 1433 291
imp 2195 76
imp 414 2196
imp 2197 76
= 1435 404
imp 2199 76
imp 594 2200
imp 2201 76
= 109 1
imp 2203 76
imp 37 2204
imp 2205 76
imp 467 2206
imp 2202 2207
+ 1526 291
= 2209 417
imp 2210 76
imp 619 2211
imp 2212 76
imp 649 76
imp 333 2214
imp 2215 76
imp 555 2216
imp 2213 2217
all 2218
* 417 109
+ 2220 17
= 2221 521
imp 2222 76
imp 2002 2223
imp 2224 76
imp 871 1983
imp 2225 2226
all 2227
all 2228
spec 2026 5 2042
spec 2229 94 2230
spec 2219 1 2231
spec 2208 17 2232
mp 2198 2233 536
mp 1956 2234 536
mp 2192 536 536
intro 2236
intro 2237
mp 2194 2235 2238
intro 2239
dne 2240
intro 2241
mp 1956 2242 2059
mp 2192 536 2243
intro 2244
gen 2245
mp 1950 536 2246
intro 2247
dne 2248
intro 2249
mp 1951 2250 2073
intro 2251
mp 1327 2252 2081
intro 2253
= 0 94
imp 2255 76
= 2 109
imp 2257 76
all 2258
imp 2259 76
spec 1877 94 1878
spec 84 94 536
mp 2260 2261 2262
subst 164 0 94 536 1883
mp 1302 536 2264
intro 2265
mp 2256 2263 2266
mp 1308 2094 2267
mp 1954 2254 2268
intro 2269
mp 2189 536 536
mp 354 2271 536
intro 2272
mp 2191 2270 2273
mp 37 536 2274
intro 2275
gen 2276
mp 356 536 2277
intro 2278
dne 2279
intro 2280
mp 357 536 536
intro 2282
intro 2283
mp 359 536 2284
intro 2285
dne 2286
mp 357 2281 2287
intro 2288
mp 351 536 536
intro 2290
intro 2291
mp 359 536 2292
intro 2293
dne 2294
mp 351 2289 2295
intro 2296
mp 361 536 536
intro 2298
intro 2299
mp 363 536 2300
intro 2301
dne 2302
mp 245 2303 1887
mp 360 2297 2304
mp 86 536 2305
intro 2306
= 1 5
refl 1
law 2309
subst 2308 1 94 1907 2310
mp 347 536 536
intro 2312
intro 2313
mp 363 536 2314
intro 2315
dne 2316
mp 239 2317 536
subst 334 94 1 2311 2318
mp 86 536 2319
intro 2320
mp 1800 2307 2321
intro 2322
dne 2323
intro 2324
intro 2325
gen 2326
gen 2327
gen 2328
gen 2329
mp 384 2185 2330
intro 2331
= 291 166
imp 2333 76
all 2334
spec 195 109 536
= 190 202
imp 2337 76
all 2338
imp 2339 76
= 190 289
imp 2341 76
all 2342
imp 2343 76
= 290 5
imp 2345 76
all 2346
imp 2347 76
imp 2348 194
imp 2344 2349
spec 2141 141 2142
spec 2350 109 2351
spec 2145 17 2146
mp 1873 2353 1880
mp 2340 2352 2354
intro 2057
intro 2356
mp 321 536 2357
intro 2358
dne 2359
mp 316 2355 2360
mp 410 2336 2361
= 109 17
imp 333 76
imp 2363 2364
imp 2365 76
= 290 6
imp 2367 76
all 2368
imp 2369 76
* 166 109
+ 2371 94
= 2372 404
imp 2373 76
imp 2370 2374
imp 2375 76
* 166 17
+ 2377 5
= 2378 404
imp 2379 76
imp 146 2380
imp 2381 76
= 95 291
imp 2383 76
all 2384
imp 2385 76
= 1670 94
imp 2387 76
all 2388
imp 2389 76
+ 404 1
= 2391 5
imp 2392 76
all 2393
imp 2394 76
= 8 404
imp 2396 76
all 2397
imp 2398 76
imp 2399 649
imp 2395 2400
spec 187 109 536
spec 2401 17 2402
= 312 141
imp 2404 76
all 2405
imp 2406 76
* 6 94
+ 2408 17
= 2409 417
+ 51 109
= 2411 417
= 8 109
imp 2413 76
all 2414
imp 2415 76
imp 2412 2416
imp 2410 2417
imp 2407 2418
= 290 202
imp 2420 76
all 2421
imp 2422 76
* 141 5
+ 2424 94
= 2425 521
* 141 1
+ 2427 291
= 2428 521
imp 2429 177
imp 2426 2430
imp 2423 2431
all 2432
= 590 289
imp 2434 76
all 2435
imp 2436 76
* 202 5
+ 2438 109
= 2439 622
+ 207 17
= 2441 622
imp 2442 177
imp 2440 2443
imp 2437 2444
all 2445
all 2446
= 298 665
= 301 665
imp 2449 177
imp 2448 2450
imp 296 2451
all 2452
all 2453
all 2454
= 298 701
= 301 701
imp 2457 177
imp 2456 2458
imp 296 2459
all 2460
all 2461
all 2462
all 2463
spec 310 404 536
spec 2464 1 2465
spec 2455 5 2466
spec 2447 94 2467
spec 2433 17 2468
spec 2419 109 2469
mp 146 2470 536
mp 2379 2471 536
mp 2373 2472 536
mp 2390 2403 2473
= 590 141
imp 2475 76
all 2476
imp 2477 76
* 6 291
+ 2479 109
= 2480 417
+ 51 17
= 2482 417
imp 2483 2399
imp 2481 2484
imp 2478 2485
= 615 202
imp 2487 76
all 2488
imp 2489 76
+ 2424 291
= 2491 521
+ 2427 94
= 2493 521
imp 2494 177
imp 2492 2495
imp 2490 2496
all 2497
= 990 289
imp 2499 76
all 2500
imp 2501 76
+ 2438 404
= 2503 622
imp 2504 2443
imp 2502 2505
all 2506
all 2507
spec 2455 94 2466
spec 2508 5 2509
spec 2498 109 2510
spec 2486 17 2511
mp 2370 2512 536
mp 2373 2513 536
mp 2379 2514 536
mp 2386 2474 2515
mp 2363 536 2516
+ 2371 5
= 2372 2518
= 1659 42
imp 2520 2363
+ 1 291
= 2522 13
imp 2523 1992
all 2524
spec 46 94 536
spec 2525 5 2526
spec 2521 2371 2527
= 2480 1
= 417 1
= 2409 2482
refl 109
law 2532
subst 1352 109 17 2516 2533
refl 2378
law 2535
subst 2531 17 109 2534 2536
= 1 2409
subst 2538 2378 404 536 2536
subst 2530 2378 2518 2537 2539
subst 2529 404 2518 2540 536
mp 2519 2528 2541
mp 333 2517 2542
intro 2543
intro 2544
mp 2379 536 536
intro 2546
intro 2547
mp 2381 536 2548
intro 2549
dne 2550
mp 2379 2545 2551
intro 2552
mp 146 536 536
intro 2554
intro 2555
mp 2381 536 2556
intro 2557
dne 2558
mp 146 2553 2559
intro 2560
= 312 5
imp 2562 76
all 2563
imp 2564 76
* 1 94
+ 2566 17
= 2567 417
imp 2568 76
imp 2565 2569
imp 2570 76
subst 2571 291 166 536 536
mp 2382 2561 2572
intro 2573
mp 2373 536 536
intro 2575
intro 2576
mp 2375 536 2577
intro 2578
dne 2579
mp 2373 2574 2580
intro 2581
mp 2370 536 536
intro 2583
intro 2584
mp 2375 536 2585
intro 2586
dne 2587
mp 2370 2582 2588
intro 2589
= 590 5
imp 2591 76
all 2592
imp 2593 76
+ 1698 109
= 2595 417
imp 2596 76
imp 2594 2597
imp 2598 76
subst 2599 291 166 536 536
mp 2376 2590 2600
mp 2366 536 2601
intro 2602
gen 2603
mp 2335 2362 2604
intro 2605
dne 2606
intro 2607
intro 2608
gen 2609
gen 2610
gen 2611
gen 2612
gen 2613
gen 2614
mp 345 2332 2615
intro 2616
* 292 17
+ 2618 109
s 2619
+ 2620 1
= 2621 2619
imp 2622 76
all 2623
imp 2624 76
spec 154 298 536
* 292 5
+ 2627 94
+ 2628 1
= 2629 2619
imp 2630 76
all 2631
imp 2632 76
= 2621 2628
imp 2634 76
all 2635
imp 2636 76
* 614 94
+ 2638 291
s 2639
+ 2640 1
* 614 17
+ 2642 109
= 2641 2643
imp 2644 76
all 2645
imp 2646 76
+ 2643 1
= 2648 5
imp 2649 76
all 2650
imp 2651 76
= 2641 5
imp 2653 76
all 2654
imp 2655 76
imp 2652 2656
imp 2647 2657
* 989 109
+ 2659 404
s 2660
+ 2661 1
= 2662 17
imp 2663 76
all 2664
imp 2665 76
= 2662 5
imp 2667 76
all 2668
imp 2669 76
imp 90 2670
imp 2666 2671
all 2672
s 298
spec 107 2674 536
spec 2673 301 2675
spec 2658 298 2676
+ 2618 292
+ 2678 1
= 2679 2628
imp 2680 76
all 2681
imp 2682 76
= 2621 2678
imp 2684 76
all 2685
imp 2686 76
+ 2638 614
= 2641 2688
imp 2689 76
all 2690
imp 2691 76
+ 2688 1
= 2693 5
imp 2694 76
all 2695
imp 2696 76
imp 2697 2656
imp 2692 2698
+ 297 289
spec 2673 2700 2675
spec 2699 301 2701
+ 2618 289
+ 2703 1
= 2704 2678
imp 2705 76
all 2706
imp 2707 76
= 2621 2703
imp 2709 76
all 2710
imp 2711 76
+ 2638 292
= 2641 2713
imp 2714 76
all 2715
imp 2716 76
+ 2713 1
= 2718 5
imp 2719 76
all 2720
imp 2721 76
imp 2722 2656
imp 2717 2723
+ 297 202
spec 2673 2725 2675
spec 2724 2700 2726
= 2674 2725
= 2620 1
imp 2729 2656
spec 92 2674 536
spec 2730 2725 2731
= 1 2703
addS 297 94
law 2734
refl 2725
law 2736
subst 2733 2725 2674 2735 2737
mp 2728 2732 2738
mp 2712 2727 2739
+ 2618 1
= 2741 2618
imp 2742 76
all 2743
imp 2744 76
+ 2638 1
= 2746 2638
imp 2747 76
all 2748
imp 2749 76
+ 2638 5
= 2718 2751
imp 2752 76
all 2753
imp 2754 76
imp 2594 2755
imp 2750 2756
+ 2659 1
= 2758 2659
imp 2759 76
all 2760
imp 2761 76
+ 2659 17
+ 2763 1
+ 2659 5
= 2764 2765
imp 2766 76
all 2767
imp 2768 76
imp 90 2769
imp 2762 2770
all 2771
s 521
* 2773 291
+ 2774 1
= 2775 94
imp 2776 76
all 2777
imp 2778 76
+ 2774 17
+ 2780 1
= 2781 117
imp 2782 76
all 2783
imp 2784 76
imp 90 2785
imp 2779 2786
all 2787
all 2788
spec 126 297 536
spec 2789 297 2790
spec 2772 202 2791
spec 2757 289 2792
spec 79 297 536
mp 2745 2793 2794
mp 296 2795 536
mp 2708 2740 2796
mp 2687 2702 2797
+ 2627 1
= 2799 2628
imp 2800 76
all 2801
imp 2802 76
= 2679 2627
imp 2804 76
all 2805
imp 2806 76
= 2693 2642
imp 2808 76
all 2809
imp 2810 76
+ 2642 1
= 2812 5
imp 2813 76
all 2814
imp 2815 76
imp 2816 2697
imp 2811 2817
+ 2659 989
+ 2819 1
= 2820 17
imp 2821 76
all 2822
imp 2823 76
= 2820 5
imp 2825 76
all 2826
imp 2827 76
imp 90 2828
imp 2824 2829
all 2830
spec 107 2700 536
spec 2831 300 2832
spec 2818 301 2833
* 292 141
+ 2835 1
= 2836 2627
imp 2837 76
all 2838
imp 2839 76
= 2679 2835
imp 2841 76
all 2842
imp 2843 76
* 614 202
= 2693 2845
imp 2846 76
all 2847
imp 2848 76
+ 2845 1
= 2850 5
imp 2851 76
all 2852
imp 2853 76
imp 2854 2697
imp 2849 2855
* 289 6
spec 2831 2857 2832
spec 2856 300 2858
= 2700 2857
= 2678 1
imp 2861 2697
spec 92 2700 536
spec 2862 2857 2863
= 1 2835
mulS 289 5
law 2866
refl 2857
law 2868
subst 2865 2857 2700 2867 2869
mp 2860 2864 2870
mp 2844 2859 2871
= 590 292
imp 2873 76
all 2874
imp 2875 76
= 615 614
imp 2877 76
all 2878
imp 2879 76
* 614 5
= 2850 2881
imp 2882 76
all 2883
imp 2884 76
imp 2565 2885
imp 2880 2886
= 990 989
imp 2888 76
all 2889
imp 2890 76
* 989 17
+ 2892 1
* 989 5
= 2893 2894
imp 2895 76
all 2896
imp 2897 76
imp 90 2898
imp 2891 2899
all 2900
+ 2773 1
= 2902 94
imp 2903 76
all 2904
imp 2905 76
* 2773 17
+ 2907 1
= 2908 130
imp 2909 76
all 2910
imp 2911 76
imp 90 2912
imp 2906 2913
all 2914
all 2915
spec 139 289 536
spec 2916 289 2917
spec 2901 6 2918
spec 2887 1 2919
spec 79 289 536
mp 2876 2920 2921
mp 159 2922 536
mp 2840 2872 2923
mp 2807 2834 2924
= 301 301
spec 2801 17 536
refl 301
law 2928
mp 2926 2927 2929
intro 2930
mp 2803 2925 2931
mp 2683 2798 2932
mp 2637 2677 2933
= 301 298
= 2628 1
imp 2936 2652
spec 92 301 536
spec 2937 298 2938
= 1 2619
refl 298
law 2941
subst 2940 298 291 536 2942
subst 2936 291 298 2943 536
mp 2935 2939 2944
mp 2633 2934 2945
mp 2625 2626 2946
intro 2947
imp 177 76
spec 287 1 536
spec 286 5 2950
mp 2949 2951 536
mp 159 2948 2952
intro 2953
dne 2954
intro 2955
intro 2956
intro 2957
gen 2958
gen 2959
gen 2960
gen 2961
gen 2962
gen 2963
mp 311 2617 2964
intro 2965
imp 2308 76
spec 183 1 536
spec 182 5 2968
imp 103 76
= 8 94
imp 2971 76
all 2972
imp 2973 76
imp 2970 2974
spec 179 5 536
spec 2975 1 2976
mp 173 2977 536
mp 177 2969 2978
imp 334 103
spec 92 5 536
spec 2980 1 2981
subst 2308 1 5 536 2310
mp 86 2982 2983
mp 90 536 2984
intro 2985
mp 2967 2979 2986
intro 2987
gen 2988
gen 2989
mp 288 2966 2990
intro 2991
= 225 109
imp 2993 76
imp 224 2994
imp 2995 76
imp 2996 76
all 2997
imp 2998 76
imp 2999 76
all 3000
imp 3001 76
imp 194 3002
spec 237 5 536
spec 3003 1 3004
spec 1877 1 1878
mp 84 3006 2148
subst 164 0 1 536 1883
mp 164 536 3008
intro 3009
mp 1875 3007 3010
mp 194 3005 3011
imp 239 164
+ 130 1
= 3014 109
imp 3015 76
imp 249 3016
imp 3017 76
imp 3018 76
all 3019
imp 3020 76
imp 245 3021
imp 3022 76
imp 3013 3023
imp 3024 76
imp 3025 76
all 3026
imp 3027 76
imp 1302 164
imp 332 76
all 3030
imp 3031 76
imp 1308 3032
imp 3033 76
imp 3029 3034
imp 3035 76
imp 3036 76
all 3037
imp 3038 76
spec 3037 5 536
imp 255 1813
imp 332 1827
all 3042
imp 1858 1842
all 3044
all 3045
spec 266 94 536
spec 3046 17 3047
spec 3043 5 3048
spec 3041 1 3049
mp 229 3050 536
mp 262 3040 3051
intro 3052
mp 3039 536 3053
intro 3054
gen 3055
mp 231 536 3056
intro 3057
dne 3058
mp 3028 536 3059
intro 3060
gen 3061
mp 234 3012 3062
intro 3063
dne 3064
mp 279 536 3065
intro 3066
= 0 0
imp 164 3068
* 5 0
+ 3070 1
= 3071 17
imp 3072 76
imp 285 3073
imp 3074 76
imp 3075 76
all 3076
imp 3077 76
imp 194 3078
imp 3079 76
imp 3069 3080
imp 3081 76
spec 277 0 536
intro 1883
mp 3069 536 3084
spec 2130 1 2131
mp 194 3086 536
subst 2308 1 0 536 2310
mp 1874 3087 3088
intro 3089
dne 3090
intro 3091
mp 3079 3085 3092
intro 3093
mp 3082 3083 3094
intro 3095
mp 279 536 3096
intro 3097
mp 165 3067 3098
intro 3099
dne 3100
gen 3101
gen 3102
mp 281 2992 3103
intro 3104
mp 241 536 2165
spec 256 1 536
mp 229 3107 536
intro 3108
intro 3109
mp 259 3106 3110
intro 3111
intro 3112
gen 3113
gen 3114
gen 3115
gen 3116
mp 267 3105 3117
intro 3118
spec 195 1 536
mp 194 3120 536
imp 3021 76
all 3122
imp 3123 76
= 225 291
imp 3125 76
imp 224 3126
imp 3127 76
imp 3128 76
all 3129
imp 3130 76
imp 3131 76
all 3132
imp 3133 76
= 1 17
refl 5
law 3136
subst 3135 5 166 536 3137
= 7 141
imp 3139 76
all 3140
imp 3141 76
+ 2427 5
= 3143 109
imp 3144 76
all 3145
imp 3146 76
imp 3147 76
imp 3142 3148
imp 3149 76
imp 3150 76
all 3151
spec 219 1 536
spec 218 17 3153
= 7 289
imp 3155 76
all 3156
imp 3157 76
+ 2438 1
= 3159 291
imp 3160 76
imp 3158 3161
imp 3162 76
imp 3163 76
all 3164
imp 3165 76
imp 3166 76
all 3167
imp 3168 76
= 7 292
imp 3170 76
all 3171
imp 3172 76
+ 297 1
= 3174 404
imp 3175 76
imp 3173 3176
imp 3177 76
imp 3178 76
all 3179
imp 3180 76
imp 3181 76
all 3182
imp 3183 76
spec 3182 1 536
= 142 202
imp 3186 76
all 3187
imp 3188 76
imp 3189 3145
imp 3190 76
spec 3164 5 536
mp 3189 536 536
mp 3144 3193 536
intro 3194
mp 3191 3192 3195
intro 3196
mp 3166 3185 3197
intro 3198
mp 3184 536 3199
intro 3200
gen 3201
mp 3146 536 3202
intro 3203
dne 3204
intro 3205
mp 3147 536 536
intro 3207
intro 3208
mp 3149 536 3209
intro 3210
dne 3211
mp 3147 3206 3212
intro 3213
mp 3142 536 536
intro 3215
intro 3216
mp 3149 536 3217
intro 3218
dne 3219
mp 3142 3214 3220
intro 3221
mp 3150 3222 536
mp 3169 536 3223
intro 3224
gen 3225
mp 3152 3154 3226
intro 3227
dne 3228
subst 3134 166 5 3138 3229
mp 3124 536 3230
intro 3231
gen 3232
mp 169 3121 3233
intro 3234
dne 3235
intro 3236
gen 3237
gen 3238
mp 238 3119 3239
intro 3240
= 208 141
imp 3242 76
all 3243
imp 3244 76
imp 3245 76
imp 206 3246
imp 3247 76
imp 3248 76
all 3249
imp 3250 76
imp 218 3251
all 3252
= 3143 0
imp 3254 76
all 3255
imp 3256 76
imp 3257 76
imp 3142 3258
imp 3259 76
imp 3260 76
all 3261
imp 3262 76
ind 218
+ 51 0
= 3265 0
imp 3266 76
all 3267
imp 3268 76
imp 3269 76
imp 200 3270
imp 3271 76
spec 3261 0 536
spec 200 1 536
mp 200 536 3274
* 166 0
+ 3276 0
= 3277 0
spec 3267 0 536
* 6 0
+ 3280 0
= 3281 1
mul0 166
law 3283
add0 3276
law 3285
subst 3282 3276 0 3284 3286
mp 3278 3279 3287
intro 3288
mp 3269 3275 3289
intro 3290
mp 3272 3273 3291
intro 3292
mp 3263 3264 3293
+ 300 5
= 3295 202
imp 3296 76
all 3297
imp 3298 76
imp 3299 76
imp 3158 3300
imp 3301 76
imp 3302 76
all 3303
imp 3304 76
mp 212 536 536
intro 3306
intro 3307
mp 214 536 3308
intro 3309
dne 3310
* 292 1
+ 3312 5
= 3313 289
imp 3314 76
all 3315
imp 3316 76
imp 3317 76
imp 3173 3318
imp 3319 76
imp 3320 76
all 3321
imp 3322 76
= 6 202
imp 3324 76
s 141
+ 3326 1
= 3327 289
imp 3328 76
all 3329
imp 3330 76
+ 300 141
= 3332 202
imp 3333 76
all 3334
imp 3335 76
imp 3336 76
imp 3331 3337
imp 3338 76
spec 3321 6 536
= 142 289
imp 3341 76
all 3342
imp 3343 76
= 141 1
imp 3345 76
s 202
+ 3347 1
= 3348 5
imp 3349 76
all 3350
imp 3351 76
imp 3346 3352
imp 2565 3353
spec 183 6 536
spec 3354 202 3355
mp 3344 3356 536
mp 3325 3357 536
mp 3331 536 3358
+ 207 6
= 3360 141
spec 3334 1 536
+ 297 141
= 3363 1
s 208
+ 297 17
s 3366
= 3367 166
refl 3365
law 3369
subst 3368 208 17 536 3370
addS 207 5
law 3372
subst 3364 3365 141 3371 3373
mp 3361 3362 3374
intro 3375
mp 3336 3359 3376
intro 3377
mp 3339 3340 3378
intro 3379
mp 3323 536 3380
intro 3381
+ 300 0
= 3383 202
imp 3384 76
all 3385
imp 3386 76
imp 3387 76
imp 2344 3388
imp 3389 76
spec 3321 0 536
spec 200 94 536
mp 2344 536 3392
* 202 166
+ 3394 0
= 3395 141
spec 3385 166 536
+ 2857 0
= 3398 1
+ 207 202
= 2700 1
+ 57 1
+ 57 141
= 3402 3403
= 1 289
= 1 141
refl 6
law 3407
subst 3406 6 202 536 3408
refl 202
law 3410
subst 3405 202 6 3409 3411
+ 51 6
refl 3413
law 3414
subst 3404 6 202 3412 3415
subst 3401 3360 141 3374 3416
mulS 202 1
law 3418
add0 3394
law 3420
subst 3399 3394 3400 3419 3421
subst 3399 3400 141 3417 3422
mp 3396 3397 3423
intro 3424
mp 3387 3393 3425
intro 3426
mp 3390 3391 3427
intro 3428
mp 3323 536 3429
intro 3430
mp 3325 3382 3431
intro 3432
dne 3433
mp 3323 536 3434
intro 3435
gen 3436
mp 211 3311 3437
intro 3438
dne 3439
intro 3440
mp 206 536 536
intro 3442
intro 3443
mp 214 536 3444
intro 3445
dne 3446
mp 206 3441 3447
mp 3305 536 3448
intro 3449
gen 3450
mp 217 536 3451
intro 3452
dne 3453
intro 3454
gen 3455
mp 3253 3294 3456
gen 3457
mp 220 3241 3458
intro 3459
gen 2149
mp 201 3460 3461
intro 3462
spec 171 1 536
mp 165 3464 3090
intro 3465
gen 3466
mp 196 3463 3467
intro 3468
= 142 17
imp 3470 76
all 3471
imp 3472 76
spec 154 5 536
= 312 17
imp 3475 76
all 3476
imp 3477 76
imp 90 2565
imp 3478 3479
= 290 17
imp 3481 76
all 3482
imp 3483 76
imp 90 2348
imp 3484 3485
all 3486
spec 107 6 536
spec 3487 1 3488
spec 3480 5 3489
imp 335 2565
imp 103 3491
spec 183 5 536
spec 3492 1 3493
mp 90 3494 536
mp 160 3495 536
mp 159 3490 3496
mp 177 3497 536
mp 3473 3474 3498
intro 3499
dne 3500
intro 3501
intro 3502
gen 3503
gen 3504
mp 188 3469 3505
intro 3506
mp 165 3464 536
= 290 94
imp 3509 76
all 3510
imp 3511 76
spec 3510 1 536
+ 289 5
= 3514 1
= 1 115
refl 117
law 3517
subst 3516 117 17 536 3518
subst 365 17 117 3519 2160
= 3514 110
+ 189 1696
+ 94 166
+ 109 6
= 1 3524
= 3524 1
+ 94 190
+ 189 5
+ 109 3528
= 3529 1
+ 189 95
+ 109 5
+ 189 3532
= 3533 190
spec 1660 1 1661
refl 3531
law 3536
subst 3534 95 1696 3535 3537
+ 109 190
+ 189 110
= 3539 3540
spec 1673 189 1674
spec 3541 1 3542
subst 3530 3531 3522 3538 3543
= 3524 110
= 6 1
+ 1 189
spec 15 1 536
spec 14 189 3548
+ 5 189
= 1 3550
= 3550 1
+ 1 0
s 3553
+ 5 0
s 3555
= 3556 166
add0 1
law 3558
refl 3554
law 3560
subst 3557 3553 1 3559 3561
addS 1 0
law 3563
subst 3552 3554 166 3562 3564
refl 3547
law 3566
subst 3551 3547 166 3565 3567
subst 3546 3547 190 3549 3568
refl 3523
law 3570
subst 3545 166 190 3569 3571
subst 3526 3527 3522 3544 3572
subst 3525 3523 3522 3573 3571
+ 189 94
+ 3575 1
+ 189 109
+ 3577 5
= 3578 1
+ 3577 1
= 3580 3540
+ 3528 1
+ 189 8
= 3582 3583
all 3584
spec 23 189 536
spec 3585 94 3586
spec 3581 1 3587
subst 3579 3531 3522 3538 3588
= 3514 13
= 289 1
+ 94 189
spec 1660 189 1661
+ 109 189
= 1 3594
= 3594 1
+ 94 0
s 3597
+ 109 0
s 3599
= 3600 166
add0 94
law 3602
refl 3598
law 3604
subst 3601 3597 94 3603 3605
addS 94 0
law 3607
subst 3596 3598 202 3606 3608
refl 3592
law 3610
subst 3595 3592 202 3609 3611
subst 3591 3592 3575 3593 3612
refl 312
law 3614
subst 3590 202 3575 3613 3615
subst 3515 3576 3522 3589 3616
subst 3515 3522 3523 3574 3617
subst 3521 166 5 3138 3618
subst 3515 117 17 3520 3619
mp 3475 3513 3620
intro 3621
mp 3512 536 3622
intro 3623
gen 3624
mp 169 3508 3625
intro 3626
dne 3627
mp 3478 536 3628
intro 3629
= 94 95
= 1 3597
+ 17 0
add0 17
law 3634
refl 3633
law 3636
subst 3632 3633 17 3635 3637
subst 3631 0 1 3088 3638
subst 1963 25 5 536 3639
mp 37 536 3640
intro 3641
dne 3642
mp 3478 536 3643
intro 3644
mp 165 3630 3645
intro 3646
dne 3647
mp 3478 536 3648
intro 3649
gen 3650
mp 89 536 3651
intro 3652
dne 3653
intro 3654
intro 3655
gen 3656
gen 3657
mp 184 3507 3658
intro 3659
imp 159 76
= 8 141
imp 3662 76
all 3663
imp 3664 76
imp 3661 3665
all 3666
imp 179 3667
all 3668
imp 84 76
= 8 0
imp 3671 76
all 3672
imp 3673 76
imp 3670 3674
all 3675
ind 179
mp 84 536 2148
intro 3678
dne 3679
intro 3680
gen 3681
mp 3676 3677 3682
= 25 202
imp 3684 76
all 3685
imp 3686 76
= 8 289
imp 3688 76
all 3689
imp 3690 76
spec 148 1 536
spec 147 17 3692
= 110 5
imp 3694 76
all 3695
imp 3696 76
imp 3697 76
imp 3698 2416
spec 3699 1 536
imp 3697 2370
spec 148 17 536
spec 3701 1 3702
mp 103 3703 536
subst 2348 166 5 3138 3704
mp 3478 536 3705
intro 3706
mp 2970 3700 3707
mp 2974 3693 3708
subst 3691 166 5 3138 3709
mp 3687 536 3710
intro 3711
gen 3712
mp 169 3508 3713
intro 3714
dne 3715
mp 3665 536 3716
intro 3717
= 8 202
imp 3719 76
all 3720
imp 3721 76
spec 84 6 536
subst 3722 0 1 3088 3723
mp 3665 536 3724
intro 3725
mp 165 3718 3726
intro 3727
dne 3728
intro 3729
gen 3730
intro 3731
gen 3732
mp 3669 3683 3733
mp 180 3660 3734
intro 3735
= 166 0
imp 3737 76
= 6 166
imp 3739 76
all 3740
imp 3741 76
imp 3738 3742
imp 171 3743
all 3744
imp 3068 76
= 0 166
imp 3747 76
all 3748
imp 3749 76
imp 3746 3750
ind 171
mp 3068 536 1883
intro 3753
dne 3754
intro 3755
mp 3751 3752 3756
= 166 166
spec 3740 1 536
refl 166
law 3760
mp 3758 3759 3761
intro 3762
intro 3763
intro 3764
gen 3765
mp 3745 3757 3766
mp 172 3736 3767
intro 3768
mp 159 3490 536
spec 92 1 536
spec 91 5 3771
subst 3135 5 1 536 3137
mp 2308 3772 3773
mp 177 3770 3774
mp 3473 3474 3775
intro 3776
intro 3777
gen 3778
gen 3779
mp 163 3769 3780
intro 3781
nz 1
law 3783
+ 5 166
= 3785 3555
+ 1 6
= 3787 3553
= 6 0
imp 3788 3789
+ 1 141
= 3791 13
= 141 5
imp 3792 3793
all 3794
spec 46 166 536
spec 3795 0 3796
spec 3790 5 3797
+ 17 6
= 3799 1
+ 141 5
= 3801 1
= 1 3633
add0 5
law 3804
refl 3555
law 3806
subst 3803 3555 5 3805 3807
subst 3802 5 3555 3808 536
+ 189 13
= 1 3801
+ 189 17
+ 3812 5
= 3813 1
+ 189 18
= 3815 190
refl 3583
law 3817
subst 3816 8 13 1772 3818
+ 3812 1
+ 189 25
= 3820 3821
spec 3585 5 3586
spec 3822 1 3823
subst 3814 3583 3810 3819 3824
= 3801 13
spec 1770 189 1771
+ 17 189
= 1 3828
= 3828 1
s 3633
= 3831 166
refl 3556
law 3833
subst 3832 3555 5 3805 3834
addS 5 0
law 3836
subst 3830 3556 6 3835 3837
refl 3550
law 3839
subst 3829 3550 6 3838 3840
subst 3345 3550 3528 3827 3841
refl 7
law 3843
subst 3826 6 3528 3842 3844
subst 3802 3582 3810 3825 3845
subst 3811 7 3810 3846 3844
+ 5 190
+ 17 3528
= 3849 1
+ 17 190
= 3851 3821
+ 94 8
+ 5 95
= 3853 3854
all 3855
spec 34 5 536
spec 3856 189 3857
spec 3852 1 3858
subst 3850 3583 3810 3819 3859
= 3799 25
refl 3785
law 3862
subst 3861 166 190 3569 3863
subst 3800 3848 3810 3860 3864
subst 3800 3810 7 3847 3865
subst 3800 7 3555 3809 3866
mp 3786 3798 3867
mp 3737 3784 3868
mp 76 536 3869
intro 3870
gen 3871
mp 152 536 3872
intro 3873
dne 3874
intro 3875
gen 3876
mp 155 3782 3877
intro 3878
spec 2405 1 536
+ 202 5
= 3881 166
= 1 117
refl 25
law 3884
subst 3883 25 5 536 3885
subst 3135 5 25 3886 3137
= 3881 1
+ 189 42
s 25
= 1 1366
= 1366 1
+ 42 189
+ 5 94
+ 3894 189
= 3895 1
+ 1 3812
= 3848 3583
spec 34 1 536
spec 33 189 3899
spec 3898 17 3900
+ 1 3828
+ 5 3592
= 3903 8
= 95 1696
spec 15 17 536
spec 3905 189 3906
refl 3902
law 3908
subst 3904 3828 3812 3907 3909
+ 3894 1
= 3911 3854
spec 23 1 536
spec 22 17 3913
spec 3912 189 3914
subst 3896 3902 3897 3910 3915
subst 3896 3897 3889 3901 3916
s 42
= 1 3895
+ 42 0
s 3920
+ 3894 0
s 3922
= 3923 166
add0 42
law 3925
refl 3921
law 3927
subst 3924 3920 42 3926 3928
addS 42 0
law 3930
subst 3896 3921 3918 3929 3931
refl 3893
law 3933
subst 3919 3893 3918 3932 3934
= 1366 166
spec 3905 1 3906
refl 3890
law 3938
subst 3936 25 42 3937 3939
subst 3892 3918 3893 3935 3940
subst 3892 3893 3889 3917 3941
subst 3891 3890 3889 3942 3939
+ 3575 5
= 3944 1
+ 189 117
= 3946 190
refl 3821
law 3948
subst 3947 25 42 3937 3949
= 3576 3531
spec 3585 17 3586
spec 3951 1 3952
subst 3945 3821 3889 3950 3953
= 3881 13
= 202 1
= 1 3592
= 3592 1
= 3598 166
refl 3831
law 3960
subst 3959 3633 17 3635 3961
addS 17 0
law 3963
subst 3958 3831 141 3962 3964
refl 3828
law 3966
subst 3957 3828 141 3965 3967
subst 3956 3828 3812 3907 3968
refl 142
law 3970
subst 3955 141 3812 3969 3971
subst 3888 3820 3889 3954 3972
subst 3888 3889 3890 3943 3973
subst 3882 25 5 3887 3974
mp 143 3880 3975
intro 3976
mp 2407 536 3977
intro 3978
gen 3979
mp 89 536 3980
intro 3981
dne 3982
intro 3983
gen 3984
gen 3985
mp 149 3879 3986
intro 3987
* 291 94
+ 3989 1
= 3990 128
imp 3991 76
all 3992
imp 3993 76
* 404 109
+ 3995 1
= 3996 3989
imp 3997 76
all 3998
imp 3999 76
* 5 94
+ 4001 1309
+ 3989 4002
= 4003 128
spec 3998 4002 536
* 17 109
+ 4006 57
+ 3995 4007
= 4008 2566
+ 291 5
= 1 1066
refl 4010
law 4012
subst 4011 4010 109 536 4013
subst 1352 109 4010 4014 2533
* 1066 5
+ 4006 4016
+ 3995 4017
* 1066 1
= 4018 4019
= 1 3532
refl 95
law 4022
subst 4021 95 17 536 4023
subst 365 17 95 4024 2160
= 4018 1
* 94 291
+ 4001 4027
+ 1698 4028
+ 57 4029
* 4010 95
* 1066 3532
= 1 4032
= 4032 1
+ 5 291
* 4035 1696
+ 17 404
+ 5 109
* 4037 4038
= 4039 1
+ 57 4001
+ 1698 4027
+ 4041 4042
* 5 17
+ 4044 4006
* 5 404
* 109 404
+ 4046 4047
+ 4045 4048
= 4049 1
+ 4001 4042
+ 57 4051
+ 4006 4048
+ 4044 4053
+ 4044 1
= 4054 4055
+ 4046 1
+ 4006 4057
+ 4006 1
+ 4046 4059
= 4058 4060
+ 4027 8
+ 4027 1
+ 5 4063
= 4062 4064
all 4065
spec 34 4001 536
spec 4066 1698 4067
spec 4061 4027 4068
refl 4052
law 4070
subst 4056 4051 4029 4069 4071
+ 4045 1
+ 4044 4059
= 4073 4074
* 17 94
+ 4076 5
+ 4077 1
+ 4076 8
= 4078 4079
all 4080
spec 23 57 536
spec 4081 4001 4082
spec 4075 4042 4083
subst 4050 4052 4030 4072 4084
* 5 1696
* 291 1696
+ 4086 4087
* 17 4038
* 404 4038
+ 4089 4090
= 4091 1
+ 4041 4087
+ 4045 4090
= 4094 4073
= 4090 1
+ 415 3989
+ 550 3995
= 4098 1
+ 1698 3989
+ 4046 3995
= 4101 4057
* 1 404
= 574 4103
spec 59 291 536
spec 4104 94 4105
refl 4100
law 4107
subst 4102 3989 4027 4106 4108
+ 1 3995
= 4098 4110
spec 4104 1 4105
refl 4097
law 4113
subst 4111 415 1698 4112 4114
subst 4099 4100 4042 4109 4115
+ 749 620
= 970 4117
all 4118
spec 67 291 536
spec 4119 1 4120
spec 1763 94 4121
subst 4096 4097 4042 4116 4122
refl 4093
law 4124
subst 4095 4087 4042 4123 4125
+ 1 4090
= 4091 4127
= 4089 1
+ 52 4001
+ 62 4006
+ 1 4006
= 4131 4132
= 63 1913
spec 59 5 536
spec 4134 1 4135
refl 4130
law 4137
subst 4133 52 57 4136 4138
* 94 8
+ 130 352
= 4140 4141
all 4142
spec 67 5 536
spec 4143 1 4144
spec 65 94 4145
subst 4129 4130 4041 4139 4146
refl 4088
law 4148
subst 4128 4086 4041 4147 4149
subst 4092 4093 4043 4126 4150
* 4037 1
+ 63 574
= 4152 4153
* 117 1
+ 352 52
= 4155 4156
all 4157
spec 73 5 536
spec 4158 291 4159
spec 4154 1696 4160
subst 4040 4088 4043 4151 4161
subst 4040 4043 4030 4085 4162
* 4035 95
* 4037 3532
= 4165 4152
refl 4164
law 4167
subst 4166 95 1696 3535 4168
* 1 3532
= 4032 4170
+ 1 404
= 2391 4172
spec 15 291 536
spec 4173 5 4174
refl 4031
law 4176
subst 4171 4010 4035 4175 4177
subst 4034 4164 4036 4169 4178
subst 4034 4036 4030 4163 4179
subst 4033 4031 4030 4180 4177
+ 1698 4001
+ 57 4182
+ 4027 4183
+ 4046 4006
+ 4044 4185
+ 4047 4186
= 4187 1
+ 4027 4182
+ 57 4189
+ 4047 4185
+ 4044 4191
= 4192 4055
= 4191 1
+ 4027 4001
+ 1698 4195
+ 4047 4006
+ 4046 4197
= 4198 4057
+ 4047 1
+ 1 4047
= 4200 4201
spec 15 4027 536
spec 4202 4001 4203
refl 4196
law 4205
subst 4199 4195 4028 4204 4206
+ 4047 4057
+ 4046 4200
= 4208 4209
* 291 417
+ 4211 8
+ 4211 1
+ 5 4213
= 4212 4214
all 4215
spec 34 4027 536
spec 4216 1698 4217
spec 4210 4001 4218
subst 4194 4196 4029 4207 4219
refl 4190
law 4221
subst 4193 4189 4029 4220 4222
+ 4047 4055
+ 4044 4200
= 4224 4225
spec 4216 57 4217
spec 4226 4182 4227
subst 4188 4190 4030 4223 4228
* 4010 1
+ 4001 4230
+ 4027 4231
+ 4047 4017
= 4233 4200
= 4017 1
+ 57 1698
+ 4001 4236
+ 4044 4046
+ 4006 4238
= 4239 1
+ 4001 1698
+ 57 4241
+ 4006 4046
+ 4044 4243
= 4244 4055
= 4059 4132
spec 15 4001 536
spec 4246 1698 4247
refl 4242
law 4249
subst 4245 4241 4182 4248 4250
+ 4006 4055
= 4252 4074
spec 4066 57 4067
spec 4253 1698 4254
subst 4240 4242 4183 4251 4255
= 4017 4059
= 4016 1
* 4035 1
* 4037 5
= 4260 1
+ 52 415
+ 62 550
= 4263 1
+ 57 415
+ 4044 550
= 4266 4055
refl 4265
law 4268
subst 4267 415 1698 4112 4269
+ 1 550
= 4263 4271
refl 4262
law 4273
subst 4272 52 57 4136 4274
subst 4264 4265 4236 4270 4275
spec 4154 1 4160
subst 4261 4262 4236 4276 4277
= 4016 57
refl 4230
law 4280
subst 4279 4010 4035 4175 4281
subst 4258 4259 4236 4278 4282
refl 4231
law 4284
subst 4257 4230 4236 4283 4285
subst 4235 4237 4183 4256 4286
refl 4232
law 4288
subst 4234 4231 4183 4287 4289
+ 1 4017
= 4018 4291
+ 3989 4231
refl 4293
law 4294
subst 4292 3989 4027 4106 4295
subst 4026 4232 4184 4290 4296
subst 4026 4184 4030 4229 4297
subst 4026 4030 4031 4181 4298
subst 4020 95 17 4025 4299
subst 4009 4010 109 4015 4300
mp 4004 4005 4301
intro 4302
mp 4000 536 4303
intro 4304
gen 4305
mp 98 536 4306
intro 4307
dne 4308
mp 3994 536 4309
intro 4310
gen 4311
mp 113 536 4312
intro 4313
dne 4314
intro 4315
intro 4316
gen 4317
gen 4318
gen 4319
gen 4320
mp 140 3988 4321
intro 4322
+ 291 94
+ 4324 1
= 4325 115
imp 4326 76
all 4327
imp 4328 76
+ 404 109
+ 4330 1
= 4331 4324
imp 4332 76
all 4333
imp 4334 76
+ 4324 8
= 4336 115
spec 4333 8 536
+ 4330 18
= 4339 1696
+ 1066 1
= 4339 4341
= 4339 1
+ 94 291
+ 5 4344
+ 1 4345
+ 4010 95
+ 1066 3532
= 1 4348
= 4348 1
+ 4035 1696
+ 4037 4038
= 4352 1
+ 1 4344
+ 5 4354
spec 3856 1 3857
spec 32 4344 4356
+ 291 1696
+ 5 4358
+ 404 4038
+ 17 4360
= 4361 25
= 4360 1
+ 1 4324
+ 5 4330
= 4365 8
spec 4173 94 4174
refl 4364
law 4368
subst 4366 4324 4344 4367 4369
+ 404 8
+ 5 2391
= 4371 4372
+ 417 8
+ 5 1441
= 4374 4375
all 4376
spec 34 291 536
spec 4377 1 4378
spec 4373 94 4379
subst 4363 4364 4354 4370 4380
refl 4359
law 4382
subst 4362 4358 4354 4381 4383
+ 4037 1
+ 17 2391
= 4385 4386
+ 117 1
= 4388 3853
all 4389
spec 23 5 536
spec 4390 291 4391
spec 4387 1696 4392
subst 4353 4359 4355 4384 4393
subst 4353 4355 4346 4357 4394
+ 4035 95
+ 4037 3532
= 4397 4385
refl 4396
law 4399
subst 4398 95 1696 3535 4400
+ 1 3532
= 4348 4402
refl 4347
law 4404
subst 4403 4010 4035 4175 4405
subst 4350 4396 4351 4401 4406
subst 4350 4351 4346 4395 4407
subst 4349 4347 4346 4408 4405
+ 4344 13
+ 109 404
+ 4411 1741
= 4412 1
+ 1 4035
+ 94 4414
+ 5 4037
+ 109 4416
= 4417 1
+ 94 4035
+ 1 4419
+ 109 4037
+ 5 4421
= 4422 8
+ 109 25
+ 17 110
= 4424 4425
spec 1673 5 1674
spec 4426 291 4427
refl 4420
law 4429
subst 4423 4419 4345 4428 4430
+ 109 8
+ 5 110
= 4432 4433
spec 1673 1 1674
spec 4434 4035 4435
subst 4418 4420 4346 4431 4436
+ 291 13
+ 94 4438
+ 404 1741
+ 109 4440
= 4441 110
= 4440 1
+ 1 4010
+ 5 1066
= 4445 8
refl 4444
law 4447
subst 4446 4010 4035 4175 4448
spec 4373 5 4379
subst 4443 4444 4414 4449 4450
refl 4439
law 4452
subst 4442 4438 4414 4451 4453
+ 4411 1
+ 109 2391
= 4455 4456
+ 4010 1
= 4458 1669
all 4459
spec 23 94 536
spec 4460 291 4461
spec 4457 13 4462
subst 4413 4439 4415 4454 4463
subst 4413 4415 4346 4437 4464
+ 4344 8
+ 4411 18
= 4467 4455
refl 4466
law 4469
subst 4468 8 13 1772 4470
+ 1 18
= 4339 4472
refl 4336
law 4474
subst 4473 4324 4344 4367 4475
subst 4343 4466 4410 4471 4476
subst 4343 4410 4346 4465 4477
subst 4343 4346 4347 4409 4478
subst 4342 95 17 4025 4479
subst 4340 4010 109 4015 4480
mp 4337 4338 4481
intro 4482
mp 4335 536 4483
intro 4484
gen 4485
mp 98 536 4486
intro 4487
dne 4488
mp 4329 536 4489
intro 4490
gen 4491
mp 113 536 4492
intro 4493
dne 4494
intro 4495
intro 4496
gen 4497
gen 4498
gen 4499
gen 4500
mp 127 4323 4501
intro 4502
= 110 17
imp 4504 76
all 4505
imp 4506 76
= 4432 17
spec 2388 8 536
+ 291 18
= 4510 1
= 4510 13
+ 291 17
= 1 4513
refl 3532
law 4515
subst 4514 3532 94 536 4516
refl 94
law 4518
subst 1303 94 3532 4517 4519
+ 1 4038
+ 3532 1
+ 4513 5
= 1 4523
= 4523 1
+ 4038 1
+ 17 291
+ 4527 5
= 4528 1
+ 5 1659
spec 32 109 4356
+ 17 4010
= 4532 25
= 1670 2522
spec 15 109 536
spec 4534 1 4535
refl 4433
law 4537
subst 4533 110 1659 4536 4538
+ 4527 1
+ 17 1670
= 4540 4541
spec 4390 109 4391
spec 4542 1 4543
subst 4529 4433 4530 4539 4544
subst 4529 4530 4521 4531 4545
= 4523 13
spec 4534 5 4535
refl 4522
law 4549
subst 4547 3532 4038 4548 4550
subst 4525 4526 4521 4546 4551
subst 4524 4522 4521 4552 4550
+ 109 13
+ 291 1741
= 4555 1
+ 5 4513
= 4557 8
refl 4402
law 4559
subst 4558 3532 4038 4548 4560
all 4373
spec 34 109 536
spec 4562 1 4563
spec 1672 5 4564
subst 4556 4402 4521 4561 4565
= 4510 1670
refl 4432
law 4568
subst 4567 8 13 1772 4569
subst 4511 4554 4521 4566 4570
subst 4511 4521 4522 4553 4571
subst 4512 3532 94 4520 4572
subst 4511 95 17 4025 4573
mp 4508 4509 4574
intro 4575
mp 2390 536 4576
intro 4577
gen 4578
mp 98 536 4579
intro 4580
dne 4581
mp 4507 536 4582
intro 4583
gen 4584
mp 98 536 4585
intro 4586
dne 4587
intro 4588
intro 4589
gen 4590
gen 4591
gen 4592
mp 108 4503 4593
intro 4594
= 3555 1
spec 88 0 536
= 3633 1
subst 4598 5 1 536 3805
mp 4596 4597 4599
intro 4600
intro 4601
gen 4602
gen 4603
mp 93 4595 4604
intro 4605
spec 82 1 536
mp 3 4607 1908
intro 4608
gen 4609
mp 85 4606 4610
intro 4611
= 3553 1
spec 77 0 536
mp 4613 4614 3559
intro 4615
gen 4616
mp 80 4612 4617
intro 4618
* 483 5
= 4620 1
* 1 18
* 5 483
= 4623 1
+ 1913 57
+ 4001 4044
= 4626 1
+ 63 57
+ 130 4044
= 4629 3014
spec 59 1 536
spec 58 5 4631
refl 4628
law 4633
subst 4630 57 52 4632 4634
+ 1 4044
= 4626 4636
spec 58 17 4631
refl 4625
law 4639
subst 4637 1913 63 4638 4640
subst 4627 4628 70 4635 4641
* 5 95
+ 4001 52
= 4643 4644
spec 67 1 536
spec 66 17 4646
spec 4645 5 4647
subst 4624 4625 70 4642 4648
* 483 1
* 1 483
= 4650 4651
spec 59 18 536
spec 4652 1 4653
subst 4621 4622 70 4649 4654
gen 4655
gen 4656
gen 4657
mp 74 4619 4658
intro 4659
* 17 3785
* 17 166
+ 62 4662
= 4661 4663
imp 65 4664
all 4665
* 5 3553
+ 52 3070
= 4667 4668
ind 65
* 17 3555
= 4671 1
= 62 1
+ 52 0
+ 62 0
= 4675 225
* 17 0
= 1 4677
mul0 5
law 4679
refl 3070
law 4681
subst 4678 3070 0 4680 4682
refl 4674
law 4684
subst 4676 0 3070 4683 4685
= 1 4675
add0 52
law 4688
subst 4687 4674 52 4689 4685
subst 4673 4674 4668 4686 4690
= 4671 63
refl 4667
law 4693
subst 4692 3553 1 3559 4694
subst 4672 52 4668 4691 4695
mp 4669 4670 4696
* 94 3799
= 4698 1
* 17 9
* 94 502
= 4701 1
+ 61 17
* 94 18
+ 4704 94
= 4705 1
+ 64 17
+ 250 130
+ 4708 94
= 4709 1
+ 63 17
+ 62 4711
+ 130 94
+ 250 4713
= 4714 251
* 94 6
= 1 4716
mulS 17 1
law 4718
refl 4662
law 4720
subst 4717 4662 4711 4719 4721
refl 4712
law 4723
subst 4715 4711 4662 4722 4724
+ 4708 1
+ 250 3014
= 4726 4727
+ 1971 1
+ 317 8
= 4729 4730
all 4731
spec 23 62 536
spec 4732 63 4733
spec 4728 17 4734
subst 4710 4712 4663 4725 4735
= 4705 1696
refl 4703
law 4738
subst 4737 61 64 536 4739
subst 4706 4707 4663 4736 4740
mulS 17 8
law 4742
subst 4702 4703 4663 4741 4743
= 4698 352
addS 5 1
law 4746
refl 4661
law 4748
subst 4745 3785 9 4747 4749
subst 4699 4700 4663 4744 4750
intro 4751
gen 4752
mp 4666 4697 4753
gen 4754
gen 4755
mp 68 4660 4756
intro 4757
* 5 166
* 166 5
= 4759 4760
imp 58 4761
all 4762
* 1 0
= 4764 48
ind 58
= 3070 1
= 1 1911
spec 49 1 536
refl 48
law 4770
subst 4768 48 0 4769 4771
mul0 1
law 4773
subst 4767 0 48 4772 4774
mp 4765 4766 4775
* 17 6
= 4777 1
+ 52 5
+ 62 17
= 4780 1
+ 57 5
* 6 17
= 1 4783
spec 55 1 536
spec 54 5 4785
refl 4760
law 4787
subst 4784 4760 4782 4786 4788
= 4780 42
refl 4779
law 4791
subst 4790 52 57 536 4792
subst 4781 4782 4760 4789 4793
mulS 5 1
law 4795
subst 4778 4779 4760 4794 4796
intro 4797
gen 4798
mp 4763 4776 4799
gen 4800
mp 60 4758 4801
intro 4802
* 6 166
+ 4759 166
= 4804 4805
imp 54 4806
all 4807
+ 4764 0
= 3276 4809
ind 54
= 3280 1
+ 3070 0
= 1 4813
add0 4764
law 4815
refl 4809
law 4817
subst 4814 4809 4764 4816 4818
= 1 3070
refl 4764
law 4821
subst 4820 4764 0 4774 4822
subst 1874 4764 4809 4819 4823
subst 4812 0 4809 4824 3284
mp 4810 4811 4825
* 141 6
= 4827 1
+ 2424 141
= 4829 1
+ 53 6
+ 62 5
+ 4832 141
= 4833 1
+ 53 5
s 4835
+ 4832 17
s 4837
= 4838 1
+ 4779 1
s 4840
+ 4780 5
s 4842
= 4843 1
+ 4779 166
+ 4780 6
= 4846 3787
= 1 4777
refl 4759
law 4849
subst 4848 4759 4779 4796 4850
refl 4845
law 4852
subst 4847 4779 4759 4851 4853
= 1 4846
addS 4779 1
law 4856
subst 4855 4845 4841 4857 4853
subst 4844 4845 4805 4854 4858
= 4838 166
+ 4832 1
+ 225 5
= 4861 4862
+ 1899 1
+ 251 5
= 4864 4865
all 4866
spec 29 52 536
spec 4867 1 4868
spec 4863 5 4869
refl 4836
law 4871
subst 4860 4835 4840 4870 4872
subst 4839 4841 4805 4859 4873
addS 53 5
law 4875
subst 4834 4836 4805 4874 4876
= 4829 3791
subst 4878 51 53 536 3415
subst 4830 4831 4805 4877 4879
mulS 6 1
law 4881
subst 4828 3413 4805 4880 4882
intro 4883
gen 4884
mp 4808 4826 4885
gen 4886
mp 56 4803 4887
intro 4888
* 0 166
= 4890 0
imp 49 4891
all 4892
* 0 0
= 4894 0
ind 49
mul0 0
law 4897
mp 4895 4896 4898
* 0 6
= 4900 1
+ 48 0
+ 1911 0
= 4903 1
add0 48
law 4905
subst 4904 48 0 536 4906
mulS 0 1
law 4908
subst 4901 4902 0 4907 4909
intro 4910
gen 4911
mp 4893 4899 4912
mp 50 4889 4913
intro 4914
= 95 25
imp 4916 2192
= 110 8
imp 4918 1981
all 4919
spec 40 17 536
spec 4920 5 4921
spec 4917 1 4922
= 117 1
= 3894 1
spec 14 5 3548
subst 4925 13 8 4926 536
subst 4924 42 8 4927 3937
mp 36 4923 4928
intro 4929
gen 4930
gen 4931
gen 4932
mp 47 4915 4933
intro 4934
+ 17 166
= 4936 3785
imp 4937 37
imp 38 4938
all 4939
= 3555 3553
imp 4941 86
ind 38
subst 4598 3553 1 3559 536
subst 334 3555 1 4944 3808
intro 4945
mp 4942 4943 4946
= 3890 9
inj 25 8
law 4949
+ 94 6
= 4951 1
subst 4952 3785 9 4747 536
= 1 4951
addS 17 1
law 4955
refl 4936
law 4957
subst 4954 4936 3890 4956 4958
subst 3892 4936 9 4953 4959
mp 4948 4950 4960
mp 36 536 4961
intro 4962
intro 4963
gen 4964
mp 4940 4947 4965
gen 4966
gen 4967
mp 41 4935 4968
intro 4969
+ 94 18
= 4971 1
+ 483 5
= 4973 1
+ 1741 1
+ 1621 1
+ 17 95
= 4976 4977
spec 4390 17 4391
spec 4978 1 4979
= 4973 13
spec 3905 5 3906
refl 19
law 4983
subst 4981 18 1741 4982 4984
subst 4974 4975 31 4980 4985
= 1 4973
+ 483 1
+ 94 25
= 4988 4989
= 4522 4432
all 4991
spec 23 17 536
spec 4992 5 4993
spec 4990 1 4994
subst 4987 19 20 4995 4984
subst 4972 19 31 4986 4996
gen 4997
gen 4998
gen 4999
mp 35 4970 5000
intro 5001
+ 17 13
+ 117 17
= 1 5004
spec 4992 1 4993
spec 4389 5 5006
refl 26
law 5008
subst 5005 26 5003 5007 5009
= 4971 95
refl 20
law 5012
subst 5011 8 13 1772 5013
subst 4972 5003 26 5010 5014
subst 4974 20 26 5015 4995
gen 5016
gen 5017
gen 5018
mp 30 5002 5019
intro 5020
+ 18 166
+ 17 3785
= 5022 5023
imp 21 5024
all 5025
+ 8 0
+ 5 3553
= 5027 5028
ind 21
+ 18 0
= 5031 1
= 18 25
= 1 3555
refl 3553
law 5035
subst 5034 3553 1 3559 5036
refl 8
law 5038
subst 5033 1 3553 5037 5039
add0 8
law 5041
subst 5032 8 5028 5040 5042
mp 5029 5030 5043
+ 483 6
= 5045 1
s 19
s 4973
= 5048 1
s 20
s 4971
= 5051 1
+ 17 9
+ 94 502
= 5054 95
= 1 3799
subst 5056 3785 9 4747 3863
refl 5053
law 5058
subst 5055 9 3785 5057 5059
= 1 5054
addS 17 8
law 5062
subst 5061 5053 5050 5063 5059
subst 5052 5053 5023 5060 5064
= 5048 166
refl 5047
law 5067
subst 5066 19 20 536 5068
subst 5049 5050 5023 5065 5069
addS 18 1
law 5071
subst 5046 5047 5023 5070 5072
intro 5073
gen 5074
mp 5026 5044 5075
gen 5076
gen 5077
mp 24 5021 5078
intro 5079
+ 166 5
= 3785 5081
imp 14 5082
all 5083
= 3553 2
ind 14
+ 0 5
= 1 5087
refl 2
law 5089
subst 5088 2 1 1908 5090
subst 4596 1 2 5091 3559
mp 5085 5086 5092
= 502 1
s 13
+ 6 17
= 1 5096
spec 11 1 536
spec 10 5 5098
refl 5081
law 5100
subst 5097 5081 5095 5099 5101
= 502 166
refl 9
law 5104
subst 5103 8 13 536 5105
subst 5094 5095 5081 5102 5106
subst 3800 9 5081 5107 4747
intro 5108
gen 5109
mp 5084 5093 5110
gen 5111
mp 16 5080 5112
intro 5113
+ 6 166
s 3785
= 5115 5116
imp 10 5117
all 5118
+ 166 0
= 5120 3554
ind 10
+ 6 0
= 5123 1
subst 3739 1 3553 5037 3761
add0 166
law 5126
subst 5124 166 3554 5125 5127
mp 5121 5122 5128
+ 141 6
= 5130 1
s 7
s 3801
= 5133 1
s 9
s 502
= 5136 166
refl 5135
law 5138
subst 5137 9 3785 5057 5139
= 5133 166
refl 5132
law 5142
subst 5141 7 9 536 5143
subst 5134 5135 5116 5140 5144
addS 6 1
law 5146
subst 5131 5132 5116 5145 5147
intro 5148
gen 5149
mp 5119 5129 5150
gen 5151
mp 12 5114 5152
intro 5153
+ 0 166
= 5155 166
imp 3 5156
all 5157
+ 0 0
= 5159 0
ind 3
add0 0
law 5162
mp 5160 5161 5163
+ 0 6
= 5165 1
s 2
s 5087
= 5168 166
refl 5167
law 5170
subst 5169 2 1 536 5171
addS 0 1
law 5173
subst 5166 5167 166 5172 5174
intro 5175
gen 5176
mp 5158 5164 5177
mp 4 5154 5178"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 20
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 6
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 20 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 6 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (∀ n4 : Nat, (((((n2 = 0) → (n3 = n0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n2) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n2) → False)) → False) → (((∀ n5 : Nat, ((((n2 * n5) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n2 = 0) → (n4 = n1)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n2) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → (((∀ n5 : Nat, ((((n2 * n5) + n4) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ (n3 + n4)) + n5) = n2) → False)) → False))))) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n2 = 0) → (n3 = (n0 + n1))) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n2) → False)) → False) → (((∀ n6 : Nat, ((((n2 * n6) + n3) = (n0 + n1)) → False)) → False) → False)) → False)) → False)) → False) → (((((n2 = 0) → (n4 = n0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n2) → False)) → False) → (((∀ n6 : Nat, ((((n2 * n6) + n4) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n2 = 0) → (n5 = n1)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n2) → False)) → False) → (((∀ n6 : Nat, ((((n2 * n6) + n5) = n1) → False)) → False) → False)) → False)) → False)) → False) → (n3 = (n4 + n5)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (∀ n4 : Nat, ((((n2 = 0) → (n3 = n0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n2)) → ((∃ n5 : Nat, (((Nat.succ n3) + n5) = n2)) ∧ (∃ n5 : Nat, (((n2 * n5) + n3) = n0))))) → ((((n2 = 0) → (n4 = n1)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n2)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) ∧ (∃ n5 : Nat, (((n2 * n5) + n4) = n1))))) → (∃ n5 : Nat, (((Nat.succ (n3 + n4)) + n5) = n2)))))) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((n2 = 0) → (n3 = (n0 + n1))) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → ((∃ n6 : Nat, (((Nat.succ n3) + n6) = n2)) ∧ (∃ n6 : Nat, (((n2 * n6) + n3) = (n0 + n1)))))) → ((((n2 = 0) → (n4 = n0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n2)) ∧ (∃ n6 : Nat, (((n2 * n6) + n4) = n0))))) → ((((n2 = 0) → (n5 = n1)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n2)) ∧ (∃ n6 : Nat, (((n2 * n6) + n5) = n1))))) → (n3 = (n4 + n5)))))))))))) :=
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
