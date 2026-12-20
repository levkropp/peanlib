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


namespace Replay
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n3
v n4
+ 0 1
v n1
* 1 3
+ 2 4
v n2
v n0
* 1 7
+ 6 8
= 5 9
bot
imp 10 11
all 12
imp 13 11
imp 14 11
all 15
imp 16 11
+ 0 4
= 18 9
imp 19 11
all 20
imp 21 11
imp 22 11
all 23
imp 24 11
imp 17 25
imp 25 17
imp 27 11
imp 26 28
imp 29 11
all 30
all 31
all 32"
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
* 0 1
= 36 0
all 37
s 0
* 1 39
= 40 1
all 41
* 6 1
* 5 1
+ 44 1
= 43 45
all 46
all 47
* 1 5
= 44 49
all 50
all 51
* 17 8
* 17 5
* 17 1
+ 54 55
= 53 56
all 57
all 58
all 59
v n4
v n5
* 62 5
+ 61 63
v n3
* 62 1
+ 65 66
= 64 67
bot
imp 68 69
all 70
imp 71 69
imp 72 69
all 73
imp 74 69
+ 65 63
+ 17 66
= 76 77
imp 78 69
all 79
imp 80 69
imp 81 69
all 82
imp 83 69
= 64 77
imp 85 69
all 86
imp 87 69
imp 88 69
all 89
imp 90 69
imp 84 91
imp 75 92
all 93
all 94
all 95
all 96
* 61 5
+ 65 98
* 61 1
+ 17 100
= 99 101
imp 102 69
all 103
imp 104 69
imp 105 69
all 106
imp 107 69
+ 17 98
+ 65 100
= 109 110
imp 111 69
all 112
imp 113 69
imp 114 69
all 115
imp 116 69
imp 108 117
all 118
all 119
all 120
+ 65 61
+ 122 98
= 123 101
imp 124 69
all 125
imp 126 69
imp 127 69
all 128
imp 129 69
imp 108 130
imp 130 108
hyp
+ 122 100
= 99 134
imp 135 69
all 136
imp 137 69
imp 138 69
all 139
imp 140 69
+ 61 62
+ 142 66
= 64 143
imp 144 69
all 145
imp 146 69
imp 147 69
all 148
imp 149 69
+ 142 63
= 151 77
imp 152 69
all 153
imp 154 69
imp 155 69
all 156
imp 157 69
imp 158 91
imp 150 159
v n6
* 161 5
+ 62 162
* 161 1
+ 65 164
= 163 165
imp 166 69
all 167
imp 168 69
imp 169 69
all 170
imp 171 69
+ 65 162
+ 17 164
= 173 174
imp 175 69
all 176
imp 177 69
imp 178 69
all 179
imp 180 69
= 163 174
imp 182 69
all 183
imp 184 69
imp 185 69
all 186
imp 187 69
imp 181 188
imp 172 189
all 190
+ 5 17
v n7
* 193 5
+ 61 194
* 193 1
+ 65 196
= 195 197
imp 198 69
all 199
imp 200 69
imp 201 69
all 202
imp 203 69
+ 65 194
+ 17 196
= 205 206
imp 207 69
all 208
imp 209 69
imp 210 69
all 211
imp 212 69
= 195 206
imp 214 69
all 215
imp 216 69
imp 217 69
all 218
imp 219 69
imp 213 220
imp 204 221
all 222
all 223
spec 96 17 133
spec 224 5 225
spec 191 192 226
spec 160 1 227
= 123 110
imp 229 69
all 230
imp 231 69
imp 232 69
all 233
imp 234 69
+ 17 63
= 236 143
imp 237 69
all 238
imp 239 69
imp 240 69
all 241
imp 242 69
imp 158 243
+ 17 162
= 245 165
imp 246 69
all 247
imp 248 69
imp 249 69
all 250
imp 251 69
imp 181 252
all 253
spec 120 17 133
spec 254 192 255
spec 244 5 256
+ 17 65
* 65 0
+ 258 259
* 65 1
+ 17 261
= 260 262
imp 263 69
all 264
imp 265 69
spec 233 0 133
* 17 0
+ 192 268
* 17 39
+ 5 270
= 269 271
spec 264 39 133
= 260 1
* 65 39
+ 17 275
= 1 276
= 276 25
spec 41 17 133
refl 271
law 280
subst 278 270 17 279 281
subst 277 271 192 282 281
+ 192 0
add0 192
law 285
+ 258 1
= 260 287
mul0 17
law 289
refl 269
law 291
subst 288 268 0 290 292
subst 274 284 192 286 293
subst 274 192 271 283 294
mp 272 273 295
intro 296
mp 266 267 297
intro 298
mp 235 257 299
mp 141 228 300
mp 130 301 133
intro 302
mp 132 133 303
+ 61 66
= 151 305
imp 306 69
all 307
imp 308 69
imp 309 69
all 310
imp 311 69
imp 91 158
imp 312 313
+ 62 161
+ 315 162
= 316 165
imp 317 69
all 318
imp 319 69
imp 320 69
all 321
imp 322 69
= 316 174
imp 324 69
all 325
imp 326 69
imp 327 69
all 328
imp 329 69
imp 181 330
imp 323 331
all 332
spec 224 192 225
spec 333 5 334
spec 314 1 335
mp 235 336 299
mp 108 337 133
intro 338
mp 131 304 339
intro 340
gen 341
gen 342
gen 343
intro 344
= 76 305
imp 346 69
all 347
imp 348 69
imp 349 69
all 350
imp 351 69
+ 61 162
+ 62 164
= 353 354
imp 355 69
all 356
imp 357 69
imp 358 69
all 359
imp 360 69
spec 359 1 133
= 101 99
spec 347 5 133
* 62 17
+ 61 365
= 1 366
refl 99
law 368
subst 367 99 101 133 369
mp 363 364 370
intro 371
mp 349 362 372
intro 373
mp 361 133 374
intro 375
gen 376
mp 104 133 377
intro 378
dne 379
mp 352 133 380
intro 381
gen 382
mp 107 133 383
intro 384
dne 385
intro 386
gen 387
gen 388
gen 389
mp 121 345 390
intro 391
+ 161 194
+ 61 196
= 393 394
imp 395 69
all 396
imp 397 69
imp 398 69
all 399
imp 400 69
+ 62 194
= 402 394
imp 403 69
all 404
imp 405 69
imp 406 69
all 407
v n8
* 409 5
+ 193 410
* 409 1
+ 62 412
= 411 413
imp 414 69
all 415
imp 416 69
imp 417 69
all 418
imp 419 69
v n9
* 421 5
+ 409 422
* 421 1
+ 161 424
= 423 425
imp 426 69
all 427
imp 428 69
imp 429 69
all 430
imp 431 69
+ 61 17
* 409 433
+ 193 434
= 435 413
imp 436 69
all 437
imp 438 69
+ 65 5
spec 430 440 133
* 193 440
+ 161 442
* 193 25
+ 61 444
= 443 445
spec 437 25 133
= 435 1
* 193 65
+ 161 449
+ 450 194
* 409 61
+ 193 452
* 409 17
+ 453 454
= 455 1
* 193 17
+ 62 457
+ 458 194
* 409 65
+ 161 460
+ 461 454
= 462 1
+ 402 457
+ 161 454
+ 465 460
= 466 1
+ 394 457
+ 62 410
+ 469 460
= 470 1
* 1 193
* 17 193
+ 473 61
+ 472 474
* 409 440
+ 62 476
= 1 477
= 477 1
+ 472 473
+ 61 480
* 5 409
* 65 409
+ 482 483
+ 62 484
= 485 1
+ 61 473
+ 472 487
+ 62 483
+ 482 489
+ 482 1
= 490 491
+ 62 1
+ 1 62
= 493 494
spec 15 61 133
spec 495 473 496
refl 488
law 498
subst 492 487 474 497 499
+ 62 491
+ 482 493
= 501 502
+ 161 8
+ 161 1
+ 5 505
= 504 506
all 507
spec 34 61 133
spec 508 472 509
spec 503 473 510
subst 486 488 475 500 511
= 477 493
= 476 1
+ 1 17
* 193 515
+ 5 65
* 409 517
= 518 1
+ 196 457
+ 410 460
= 521 1
+ 472 457
+ 482 460
= 524 491
* 1 409
= 412 526
spec 51 193 133
spec 527 17 528
refl 523
law 530
subst 525 457 473 529 531
+ 1 460
= 521 533
spec 527 1 528
refl 520
law 536
subst 534 196 472 535 537
subst 522 523 480 532 538
* 409 8
+ 410 412
= 540 541
* 421 8
+ 422 424
= 543 544
all 545
spec 59 193 133
spec 546 1 547
spec 542 17 548
subst 519 520 480 539 549
= 476 412
+ 65 1
+ 1 65
= 552 553
spec 15 17 133
spec 554 1 555
refl 444
law 557
subst 551 25 515 556 558
subst 514 516 480 550 559
refl 445
law 561
subst 513 444 480 560 562
subst 479 481 475 512 563
subst 478 445 475 564 562
+ 472 61
+ 566 473
+ 482 62
+ 568 483
= 569 1
+ 568 1
= 571 502
* 17 421
+ 573 5
+ 574 1
+ 573 8
= 575 576
all 577
spec 23 472 133
spec 578 61 579
spec 572 473 580
subst 570 488 475 500 581
+ 566 457
+ 568 460
= 584 571
refl 583
law 586
subst 585 457 473 529 587
= 470 533
= 469 1
+ 61 472
spec 495 472 496
= 469 493
refl 394
law 594
subst 593 196 472 535 595
subst 590 591 566 592 596
refl 468
law 598
subst 589 394 566 597 599
subst 471 583 567 588 600
subst 471 567 475 582 601
subst 471 475 445 565 602
= 466 533
refl 464
law 605
subst 604 402 394 133 606
subst 467 468 445 603 607
* 5 193
+ 473 62
+ 609 610
= 1 466
+ 609 62
+ 613 473
* 17 409
+ 615 161
+ 616 483
= 617 1
+ 62 473
+ 609 619
+ 161 483
+ 615 621
+ 615 1
= 622 623
+ 1 161
= 505 625
spec 15 62 133
spec 626 473 627
refl 620
law 629
subst 624 619 610 628 630
+ 616 1
+ 615 505
= 632 633
* 65 421
+ 635 5
+ 636 1
+ 635 8
= 637 638
all 639
spec 23 609 133
spec 640 62 641
spec 634 473 642
subst 618 620 611 631 643
+ 613 457
+ 616 460
= 646 632
refl 645
law 648
subst 647 457 473 529 649
= 465 1
+ 62 609
spec 626 609 627
= 465 505
spec 527 5 528
refl 402
law 656
subst 654 194 609 655 657
subst 651 652 613 653 658
subst 604 402 613 659 606
subst 467 645 614 650 660
subst 467 614 611 644 661
subst 612 464 611 662 606
+ 610 609
+ 483 161
+ 665 615
= 666 1
+ 473 613
+ 483 623
+ 483 1
+ 615 670
= 669 671
* 61 421
+ 673 8
+ 673 1
+ 5 675
= 674 676
all 677
spec 34 473 133
spec 678 609 679
spec 672 62 680
+ 473 652
+ 161 615
+ 483 683
= 684 670
refl 682
law 686
subst 685 652 613 653 687
+ 665 1
+ 483 505
= 689 690
+ 673 5
+ 692 1
= 693 674
all 694
spec 23 473 133
spec 695 62 696
spec 691 609 697
subst 667 682 668 688 698
subst 667 668 611 681 699
+ 610 194
+ 665 454
= 702 689
refl 701
law 704
subst 703 194 609 655 705
+ 1 454
= 462 707
= 461 1
= 461 505
refl 458
law 711
subst 710 457 473 529 712
subst 709 619 610 628 713
refl 459
law 715
subst 708 458 610 714 716
subst 463 701 664 706 717
subst 463 664 611 700 718
subst 463 611 464 663 719
subst 463 464 445 608 720
= 455 707
refl 451
law 723
subst 722 450 458 133 724
subst 456 459 445 721 725
* 65 193
+ 727 161
+ 609 728
= 1 455
+ 728 609
* 61 409
+ 732 193
+ 733 615
= 734 1
+ 609 161
+ 727 736
+ 732 623
+ 732 1
+ 615 739
= 738 740
* 62 421
+ 742 8
+ 742 1
+ 5 744
= 743 745
all 746
spec 34 727 133
spec 747 609 748
spec 741 161 749
+ 161 609
+ 727 751
+ 193 615
+ 732 753
= 754 739
+ 193 1
+ 1 193
= 756 757
spec 15 161 133
spec 758 609 759
refl 752
law 761
subst 755 751 736 760 762
+ 733 1
+ 732 756
= 764 765
+ 742 5
+ 767 1
= 768 743
all 769
spec 23 727 133
spec 770 161 771
spec 766 609 772
subst 735 752 737 763 773
subst 735 737 729 750 774
+ 728 194
+ 733 454
= 777 764
refl 776
law 779
subst 778 194 609 655 780
= 453 1
+ 161 727
spec 758 727 759
= 453 756
spec 527 65 528
refl 450
law 787
subst 785 449 727 786 788
subst 782 783 728 784 789
subst 722 450 728 790 724
subst 456 776 731 781 791
subst 456 731 729 775 792
subst 730 451 729 793 724
+ 609 727
+ 161 795
+ 615 732
+ 193 797
= 798 1
+ 609 783
+ 193 732
+ 615 801
= 802 623
refl 800
law 804
subst 803 783 728 784 805
+ 193 623
+ 615 756
= 807 808
+ 409 8
+ 409 1
+ 5 811
= 810 812
all 813
spec 34 161 133
spec 814 609 815
spec 809 727 816
subst 799 800 729 806 817
= 435 756
= 434 1
* 193 517
+ 17 61
* 409 822
= 823 1
+ 194 449
+ 454 452
= 826 1
+ 609 449
+ 615 452
= 829 623
refl 828
law 831
subst 830 449 727 786 832
+ 1 452
= 826 834
refl 825
law 836
subst 835 194 609 655 837
subst 827 828 795 833 838
* 409 25
+ 454 412
= 840 841
spec 546 5 547
spec 842 65 843
subst 824 825 795 839 844
= 434 412
+ 61 1
+ 1 61
= 847 848
spec 15 65 133
spec 849 5 850
refl 442
law 852
subst 846 440 517 851 853
subst 820 821 795 845 854
refl 443
law 856
subst 819 442 795 855 857
subst 448 796 729 818 858
subst 448 729 451 794 859
subst 448 451 445 726 860
mp 446 447 861
intro 862
mp 439 441 863
intro 864
mp 432 133 865
intro 866
gen 867
mp 405 133 868
intro 869
dne 870
mp 420 133 871
intro 872
gen 873
mp 408 133 874
intro 875
dne 876
mp 401 133 877
intro 878
gen 879
mp 71 133 880
intro 881
dne 882
mp 172 133 883
intro 884
gen 885
mp 74 133 886
intro 887
dne 888
intro 889
intro 890
gen 891
gen 892
gen 893
gen 894
mp 97 392 895
intro 896
s 1
+ 5 898
* 17 899
* 17 898
+ 54 901
= 900 902
imp 57 903
all 904
+ 1 0
* 5 906
* 5 0
+ 44 908
= 907 909
ind 57
+ 5 0
* 17 912
= 913 1
= 54 1
+ 44 0
+ 54 0
+ 54 1
= 917 918
= 1 268
mul0 5
law 921
refl 908
law 923
subst 920 908 0 922 924
refl 916
law 926
subst 919 0 908 925 927
= 1 917
add0 44
law 930
subst 929 916 44 931 927
subst 915 916 909 928 932
= 913 55
add0 1
law 935
refl 907
law 937
subst 934 906 1 936 938
subst 914 44 909 933 939
mp 910 911 940
+ 17 6
* 65 942
= 943 1
* 17 9
s 18
* 65 946
= 947 1
+ 53 17
* 65 18
+ 950 65
= 951 1
+ 56 17
* 65 17
* 65 5
+ 954 955
+ 956 65
= 957 1
+ 55 17
+ 54 959
+ 955 65
+ 954 961
+ 954 1
= 962 963
* 65 6
= 1 965
mulS 17 1
law 967
refl 901
law 969
subst 966 901 959 968 970
refl 960
law 972
subst 964 959 901 971 973
+ 956 1
+ 955 1
+ 954 976
= 975 977
* 61 65
+ 979 5
+ 980 1
+ 979 8
= 981 982
all 983
spec 23 54 133
spec 984 55 985
spec 978 17 986
subst 958 960 902 974 987
= 951 553
refl 949
law 990
subst 989 53 56 133 991
subst 952 953 902 988 992
mulS 17 8
law 994
subst 948 949 902 993 995
= 943 261
addS 5 1
law 998
refl 900
law 1000
subst 997 899 9 999 1001
subst 944 945 902 996 1002
intro 1003
gen 1004
mp 905 941 1005
gen 1006
gen 1007
mp 60 897 1008
intro 1009
* 5 898
* 898 5
= 1011 1012
imp 50 1013
all 1014
* 1 0
= 1016 36
ind 50
= 908 1
* 0 5
= 1 1020
spec 37 1 133
refl 36
law 1023
subst 1021 36 0 1022 1024
mul0 1
law 1026
subst 1019 0 36 1025 1027
mp 1017 1018 1028
* 17 6
= 1030 1
+ 44 5
+ 54 17
= 1033 1
+ 49 5
* 6 17
= 1 1036
spec 47 1 133
spec 46 5 1038
refl 1012
law 1040
subst 1037 1012 1035 1039 1041
= 1033 515
refl 1032
law 1044
subst 1043 44 49 133 1045
subst 1034 1035 1012 1042 1046
mulS 5 1
law 1048
subst 1031 1032 1012 1047 1049
intro 1050
gen 1051
mp 1015 1029 1052
gen 1053
mp 52 1010 1054
intro 1055
* 6 898
+ 1011 898
= 1057 1058
imp 46 1059
all 1060
* 898 0
+ 1016 0
= 1062 1063
ind 46
* 6 0
= 1066 1
= 0 1
+ 908 0
= 1 1069
add0 1016
law 1071
refl 1063
law 1073
subst 1070 1063 1016 1072 1074
= 1 908
refl 1016
law 1077
subst 1076 1016 0 1027 1078
subst 1068 1016 1063 1075 1079
mul0 898
law 1081
subst 1067 0 1063 1080 1082
mp 1064 1065 1083
s 17
* 1085 6
= 1086 1
+ 43 6
* 1085 5
+ 1089 1085
= 1090 1
+ 45 6
+ 54 5
+ 1093 1085
= 1094 1
+ 45 5
s 1096
+ 1093 17
s 1098
= 1099 1
+ 1032 1
s 1101
+ 1033 5
s 1103
= 1104 1
+ 1032 898
+ 1033 6
+ 1 6
= 1107 1108
= 1 1030
refl 1011
law 1111
subst 1110 1011 1032 1049 1112
refl 1106
law 1114
subst 1109 1032 1011 1113 1115
= 1 1107
addS 1032 1
law 1118
subst 1117 1106 1102 1119 1115
subst 1105 1106 1058 1116 1120
= 1099 898
+ 1093 1
+ 918 5
= 1123 1124
+ 954 5
+ 1126 1
+ 963 5
= 1127 1128
all 1129
spec 29 44 133
spec 1130 1 1131
spec 1125 5 1132
refl 1097
law 1134
subst 1122 1096 1101 1133 1135
subst 1100 1102 1058 1121 1136
addS 45 5
law 1138
subst 1095 1097 1058 1137 1139
+ 1 1085
= 1090 1141
refl 1088
law 1143
subst 1142 43 45 133 1144
subst 1091 1092 1058 1140 1145
mulS 6 1
law 1147
subst 1087 1088 1058 1146 1148
intro 1149
gen 1150
mp 1061 1084 1151
gen 1152
mp 48 1056 1153
intro 1154
* 5 39
= 1156 1
+ 1016 1
+ 908 5
= 1159 1
spec 3 1 133
= 1159 13
refl 1158
law 1163
subst 1162 1016 0 1027 1164
subst 1160 2 1 1161 1165
mulS 1 0
law 1167
subst 1157 1158 1 1166 1168
gen 1169
mp 42 1155 1170
intro 1171
* 0 898
= 1173 0
imp 37 1174
all 1175
* 0 0
= 1177 0
ind 37
mul0 0
law 1180
mp 1178 1179 1181
* 0 6
= 1183 1
+ 36 0
+ 1020 0
= 1186 1
add0 36
law 1188
subst 1187 36 0 133 1189
mulS 0 1
law 1191
subst 1184 1185 0 1190 1192
intro 1193
gen 1194
mp 1176 1182 1195
mp 38 1172 1196
intro 1197
+ 65 18
= 1199 1
+ 65 17
+ 1201 5
= 1202 1
+ 192 1
+ 17 552
= 287 1205
+ 440 1
+ 65 8
= 1207 1208
all 1209
spec 23 5 133
spec 1210 17 1211
spec 1206 1 1212
= 1202 13
spec 554 5 555
refl 19
law 1216
subst 1214 18 192 1215 1217
subst 1203 1204 31 1213 1218
= 1 1202
+ 1201 1
+ 65 25
= 1221 1222
+ 61 5
+ 1224 1
+ 61 8
= 1225 1226
all 1227
spec 23 17 133
spec 1228 5 1229
spec 1223 1 1230
subst 1220 19 20 1231 1217
subst 1200 19 31 1219 1232
gen 1233
gen 1234
gen 1235
mp 35 1198 1236
intro 1237
+ 17 13
+ 440 17
= 1 1240
spec 1228 1 1229
spec 1209 5 1242
refl 26
law 1244
subst 1241 26 1239 1243 1245
= 1199 552
= 25 515
spec 15 5 133
spec 1248 1 1249
refl 20
law 1251
subst 1247 8 13 1250 1252
subst 1200 1239 26 1246 1253
subst 1203 20 26 1254 1231
gen 1255
gen 1256
gen 1257
mp 30 1238 1258
intro 1259
+ 18 898
+ 17 899
= 1261 1262
imp 21 1263
all 1264
+ 8 0
+ 5 906
= 1266 1267
ind 21
+ 18 0
= 1270 1
= 18 25
= 1 912
refl 906
law 1274
subst 1273 906 1 936 1275
refl 8
law 1277
subst 1272 1 906 1276 1278
add0 8
law 1280
subst 1271 8 1267 1279 1281
mp 1268 1269 1282
+ 1201 6
= 1284 1
s 19
s 1202
= 1287 1
s 20
s 1199
= 1290 1
+ 17 9
+ 65 946
= 1293 552
= 1 942
refl 899
law 1296
subst 1295 899 9 999 1297
refl 1292
law 1299
subst 1294 9 899 1298 1300
= 1 1293
addS 17 8
law 1303
subst 1302 1292 1289 1304 1300
subst 1291 1292 1262 1301 1305
= 1287 898
refl 1286
law 1308
subst 1307 19 20 133 1309
subst 1288 1289 1262 1306 1310
addS 18 1
law 1312
subst 1285 1286 1262 1311 1313
intro 1314
gen 1315
mp 1265 1283 1316
gen 1317
gen 1318
mp 24 1260 1319
intro 1320
+ 898 5
= 899 1322
imp 14 1323
all 1324
= 906 2
ind 14
= 912 1
+ 0 5
= 1 1329
refl 2
law 1331
subst 1330 2 1 1161 1332
subst 1328 1 2 1333 936
mp 1326 1327 1334
= 942 1
= 946 1
s 13
+ 6 17
= 1 1339
spec 11 1 133
spec 10 5 1341
refl 1322
law 1343
subst 1340 1322 1338 1342 1344
= 946 898
refl 9
law 1347
subst 1346 8 13 133 1348
subst 1337 1338 1322 1345 1349
subst 1336 9 1322 1350 999
intro 1351
gen 1352
mp 1325 1335 1353
gen 1354
mp 16 1321 1355
intro 1356
+ 6 898
s 899
= 1358 1359
imp 10 1360
all 1361
+ 898 0
s 906
= 1363 1364
ind 10
+ 6 0
= 1367 1
= 6 898
refl 898
law 1370
subst 1369 1 906 1276 1371
add0 898
law 1373
subst 1368 898 1364 1372 1374
mp 1365 1366 1375
+ 1085 6
= 1377 1
s 7
+ 1085 5
s 1380
= 1381 1
s 9
s 946
= 1384 898
refl 1383
law 1386
subst 1385 9 899 1298 1387
= 1381 898
refl 1379
law 1390
subst 1389 7 9 133 1391
subst 1382 1383 1359 1388 1392
addS 6 1
law 1394
subst 1378 1379 1359 1393 1395
intro 1396
gen 1397
mp 1362 1376 1398
gen 1399
mp 12 1357 1400
intro 1401
+ 0 898
= 1403 898
imp 3 1404
all 1405
+ 0 0
= 1407 0
ind 3
add0 0
law 1410
mp 1408 1409 1411
+ 0 6
= 1413 1
s 2
s 1329
= 1416 898
refl 1415
law 1418
subst 1417 2 1 133 1419
addS 0 1
law 1421
subst 1414 1415 898 1420 1422
intro 1423
gen 1424
mp 1406 1412 1425
mp 4 1402 1426"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, (((∀ n4 : Nat, ((((n1 + n0) + (n0 * n3)) = (n2 + (n0 * n4))) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n1 + (n0 * n3)) = (n2 + (n0 * n4))) → False)) → False) → False)) → False)) → ((((∀ n3 : Nat, (((∀ n4 : Nat, (((n1 + (n0 * n3)) = (n2 + (n0 * n4))) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((n1 + n0) + (n0 * n3)) = (n2 + (n0 * n4))) → False)) → False) → False)) → False)) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (∃ n4 : Nat, (((n1 + n0) + (n0 * n3)) = (n2 + (n0 * n4))))) → (∃ n3 : Nat, (∃ n4 : Nat, ((n1 + (n0 * n3)) = (n2 + (n0 * n4)))))) ∧ ((∃ n3 : Nat, (∃ n4 : Nat, ((n1 + (n0 * n3)) = (n2 + (n0 * n4))))) → (∃ n3 : Nat, (∃ n4 : Nat, (((n1 + n0) + (n0 * n3)) = (n2 + (n0 * n4)))))))))) :=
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
