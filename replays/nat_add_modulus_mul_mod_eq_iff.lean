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
  peanis_table% "v n4
v n5
v n3
* 1 2
+ 0 3
v n1
* 1 5
+ 4 6
v n2
v n0
* 1 9
+ 8 10
= 7 11
bot
imp 12 13
all 14
imp 15 13
imp 16 13
all 17
imp 18 13
+ 0 6
= 20 11
imp 21 13
all 22
imp 23 13
imp 24 13
all 25
imp 26 13
imp 19 27
imp 27 19
imp 29 13
imp 28 30
imp 31 13
all 32
all 33
all 34
all 35"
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
* 6 1
* 5 1
+ 40 1
= 39 41
all 42
all 43
* 1 5
= 40 45
all 46
all 47
* 17 8
* 17 5
* 17 1
+ 50 51
= 49 52
all 53
all 54
all 55
v n4
v n5
* 58 5
+ 57 59
v n3
* 58 1
+ 61 62
= 60 63
bot
imp 64 65
all 66
imp 67 65
imp 68 65
all 69
imp 70 65
+ 61 59
+ 17 62
= 72 73
imp 74 65
all 75
imp 76 65
imp 77 65
all 78
imp 79 65
= 60 73
imp 81 65
all 82
imp 83 65
imp 84 65
all 85
imp 86 65
imp 80 87
imp 71 88
all 89
all 90
all 91
all 92
* 57 5
+ 61 94
* 57 1
+ 17 96
= 95 97
imp 98 65
all 99
imp 100 65
imp 101 65
all 102
imp 103 65
+ 17 94
+ 61 96
= 105 106
imp 107 65
all 108
imp 109 65
imp 110 65
all 111
imp 112 65
imp 104 113
all 114
all 115
all 116
* 58 61
+ 57 118
+ 119 59
= 120 73
imp 121 65
all 122
imp 123 65
imp 124 65
all 125
imp 126 65
imp 87 127
imp 127 87
hyp
+ 119 62
= 60 131
imp 132 65
all 133
imp 134 65
imp 135 65
all 136
imp 137 65
v n6
* 139 5
+ 58 140
* 139 57
+ 58 142
* 139 1
+ 143 144
= 141 145
imp 146 65
all 147
imp 148 65
imp 149 65
all 150
imp 151 65
+ 143 140
+ 17 144
= 153 154
imp 155 65
all 156
imp 157 65
imp 158 65
all 159
imp 160 65
= 141 154
imp 162 65
all 163
imp 164 65
imp 165 65
all 166
imp 167 65
imp 161 168
imp 152 169
v n7
* 171 5
+ 139 172
* 171 1
+ 61 174
= 173 175
imp 176 65
all 177
imp 178 65
imp 179 65
all 180
imp 181 65
+ 61 172
+ 17 174
= 183 184
imp 185 65
all 186
imp 187 65
imp 188 65
all 189
imp 190 65
= 173 184
imp 192 65
all 193
imp 194 65
imp 195 65
all 196
imp 197 65
imp 191 198
imp 182 199
all 200
* 61 5
+ 17 202
v n8
* 204 5
+ 57 205
* 204 1
+ 61 207
= 206 208
imp 209 65
all 210
imp 211 65
imp 212 65
all 213
imp 214 65
+ 61 205
+ 17 207
= 216 217
imp 218 65
all 219
imp 220 65
imp 221 65
all 222
imp 223 65
= 206 217
imp 225 65
all 226
imp 227 65
imp 228 65
all 229
imp 230 65
imp 224 231
imp 215 232
all 233
all 234
spec 92 61 130
spec 235 17 236
spec 201 203 237
spec 170 1 238
+ 57 62
= 120 240
imp 241 65
all 242
imp 243 65
imp 244 65
all 245
imp 246 65
+ 17 140
= 248 145
imp 249 65
all 250
imp 251 65
imp 252 65
all 253
imp 254 65
imp 161 255
+ 17 172
= 257 175
imp 258 65
all 259
imp 260 65
imp 261 65
all 262
imp 263 65
imp 191 264
all 265
spec 116 61 130
spec 266 203 267
spec 256 17 268
* 57 17
+ 61 270
* 57 0
+ 271 272
= 273 106
imp 274 65
all 275
imp 276 65
spec 245 0 130
* 61 0
+ 203 279
= 280 203
spec 275 5 130
= 273 1
* 5 61
+ 284 17
= 1 271
= 271 1
+ 17 284
+ 61 1
+ 1 61
= 289 290
spec 15 17 130
spec 291 284 292
= 271 289
* 1 57
= 96 295
spec 47 61 130
spec 296 5 297
refl 203
law 299
subst 294 202 284 298 300
subst 287 288 285 293 301
subst 286 203 285 302 300
+ 285 0
add0 285
law 305
+ 285 279
* 17 57
+ 308 61
+ 309 272
+ 309 1
= 310 311
mul0 61
law 313
refl 307
law 315
subst 312 279 0 314 316
+ 1 272
= 273 318
refl 280
law 320
subst 319 203 285 302 321
subst 283 307 304 317 322
subst 283 304 285 306 323
subst 283 285 203 303 324
mp 281 282 325
intro 326
mp 277 278 327
intro 328
mp 247 269 329
mp 138 239 330
mp 127 331 130
intro 332
mp 129 130 333
+ 58 144
= 153 335
imp 336 65
all 337
imp 338 65
imp 339 65
all 340
imp 341 65
imp 168 161
imp 342 343
* 171 58
+ 139 345
+ 346 172
= 347 175
imp 348 65
all 349
imp 350 65
imp 351 65
all 352
imp 353 65
= 347 184
imp 355 65
all 356
imp 357 65
imp 358 65
all 359
imp 360 65
imp 191 361
imp 354 362
all 363
spec 235 203 236
spec 364 17 365
spec 344 1 366
mp 247 367 329
mp 87 368 130
intro 369
mp 128 334 370
intro 371
gen 372
gen 373
gen 374
gen 375
intro 376
= 72 240
imp 378 65
all 379
imp 380 65
imp 381 65
all 382
imp 383 65
+ 57 140
= 385 335
imp 386 65
all 387
imp 388 65
imp 389 65
all 390
imp 391 65
spec 390 1 130
= 97 95
spec 379 5 130
* 58 17
+ 57 396
= 1 397
refl 95
law 399
subst 398 95 97 130 400
mp 394 395 401
intro 402
mp 381 393 403
intro 404
mp 392 130 405
intro 406
gen 407
mp 100 130 408
intro 409
dne 410
mp 384 130 411
intro 412
gen 413
mp 103 130 414
intro 415
dne 416
intro 417
gen 418
gen 419
gen 420
mp 117 377 421
intro 422
+ 61 144
= 141 424
imp 425 65
all 426
imp 427 65
imp 428 65
all 429
imp 430 65
+ 57 174
= 173 432
imp 433 65
all 434
imp 435 65
imp 436 65
all 437
imp 438 65
+ 58 172
= 440 432
imp 441 65
all 442
imp 443 65
imp 444 65
all 445
+ 171 205
+ 58 207
= 447 448
imp 449 65
all 450
imp 451 65
imp 452 65
all 453
imp 454 65
v n9
* 456 5
+ 204 457
* 456 1
+ 139 459
= 458 460
imp 461 65
all 462
imp 463 65
imp 464 65
all 465
imp 466 65
+ 57 17
* 204 468
+ 171 469
= 470 448
imp 471 65
all 472
imp 473 65
+ 61 5
spec 465 475 130
* 171 475
+ 139 477
* 171 25
+ 57 479
= 478 480
spec 472 25 130
= 470 1
* 171 61
+ 139 484
+ 485 172
* 204 57
+ 171 487
* 204 17
+ 488 489
= 490 1
* 171 17
+ 58 492
+ 493 172
* 204 61
+ 139 495
+ 496 489
= 497 1
+ 440 492
+ 139 489
+ 500 495
= 501 1
+ 432 492
+ 58 205
+ 504 495
= 505 1
* 1 171
* 17 171
+ 508 57
+ 507 509
* 204 475
+ 58 511
= 1 512
= 512 1
+ 507 508
+ 57 515
* 5 204
* 61 204
+ 517 518
+ 58 519
= 520 1
+ 57 508
+ 507 522
+ 58 518
+ 517 524
+ 517 1
= 525 526
+ 58 1
+ 1 58
= 528 529
spec 15 57 130
spec 530 508 531
refl 523
law 533
subst 527 522 509 532 534
+ 58 526
+ 517 528
= 536 537
+ 139 8
+ 139 1
+ 5 540
= 539 541
all 542
spec 34 57 130
spec 543 507 544
spec 538 508 545
subst 521 523 510 535 546
= 512 528
= 511 1
+ 1 17
* 171 550
+ 5 61
* 204 552
= 553 1
+ 174 492
+ 205 495
= 556 1
+ 507 492
+ 517 495
= 559 526
* 1 204
= 207 561
spec 47 171 130
spec 562 17 563
refl 558
law 565
subst 560 492 508 564 566
+ 1 495
= 556 568
spec 562 1 563
refl 555
law 571
subst 569 174 507 570 572
subst 557 558 515 567 573
* 204 8
+ 205 207
= 575 576
* 456 8
+ 457 459
= 578 579
all 580
spec 55 171 130
spec 581 1 582
spec 577 17 583
subst 554 555 515 574 584
= 511 207
spec 291 1 292
refl 479
law 588
subst 586 25 550 587 589
subst 549 551 515 585 590
refl 480
law 592
subst 548 479 515 591 593
subst 514 516 510 547 594
subst 513 480 510 595 593
+ 507 57
+ 597 508
+ 517 58
+ 599 518
= 600 1
+ 599 1
= 602 537
* 17 456
+ 604 5
+ 605 1
+ 604 8
= 606 607
all 608
spec 23 507 130
spec 609 57 610
spec 603 508 611
subst 601 523 510 535 612
+ 597 492
+ 599 495
= 615 602
refl 614
law 617
subst 616 492 508 564 618
= 505 568
= 504 1
+ 57 507
spec 530 507 531
= 504 528
refl 432
law 625
subst 624 174 507 570 626
subst 621 622 597 623 627
refl 503
law 629
subst 620 432 597 628 630
subst 506 614 598 619 631
subst 506 598 510 613 632
subst 506 510 480 596 633
= 501 568
refl 499
law 636
subst 635 440 432 130 637
subst 502 503 480 634 638
* 5 171
+ 508 58
+ 640 641
= 1 501
+ 640 58
+ 644 508
* 17 204
+ 646 139
+ 647 518
= 648 1
+ 58 508
+ 640 650
+ 139 518
+ 646 652
+ 646 1
= 653 654
+ 1 139
= 540 656
spec 15 58 130
spec 657 508 658
refl 651
law 660
subst 655 650 641 659 661
+ 647 1
+ 646 540
= 663 664
* 61 456
+ 666 5
+ 667 1
+ 666 8
= 668 669
all 670
spec 23 640 130
spec 671 58 672
spec 665 508 673
subst 649 651 642 662 674
+ 644 492
+ 647 495
= 677 663
refl 676
law 679
subst 678 492 508 564 680
= 500 1
+ 58 640
spec 657 640 658
= 500 540
spec 562 5 563
refl 440
law 687
subst 685 172 640 686 688
subst 682 683 644 684 689
subst 635 440 644 690 637
subst 502 676 645 681 691
subst 502 645 642 675 692
subst 643 499 642 693 637
+ 641 640
+ 518 139
+ 696 646
= 697 1
+ 508 644
+ 518 654
+ 518 1
+ 646 701
= 700 702
* 57 456
+ 704 8
+ 704 1
+ 5 706
= 705 707
all 708
spec 34 508 130
spec 709 640 710
spec 703 58 711
+ 508 683
+ 139 646
+ 518 714
= 715 701
refl 713
law 717
subst 716 683 644 684 718
+ 696 1
+ 518 540
= 720 721
+ 704 5
+ 723 1
= 724 705
all 725
spec 23 508 130
spec 726 58 727
spec 722 640 728
subst 698 713 699 719 729
subst 698 699 642 712 730
+ 641 172
+ 696 489
= 733 720
refl 732
law 735
subst 734 172 640 686 736
+ 1 489
= 497 738
= 496 1
= 496 540
refl 493
law 742
subst 741 492 508 564 743
subst 740 650 641 659 744
refl 494
law 746
subst 739 493 641 745 747
subst 498 732 695 737 748
subst 498 695 642 731 749
subst 498 642 499 694 750
subst 498 499 480 639 751
= 490 738
refl 486
law 754
subst 753 485 493 130 755
subst 491 494 480 752 756
* 61 171
+ 758 139
+ 640 759
= 1 490
+ 759 640
* 57 204
+ 763 171
+ 764 646
= 765 1
+ 640 139
+ 758 767
+ 763 654
+ 763 1
+ 646 770
= 769 771
* 58 456
+ 773 8
+ 773 1
+ 5 775
= 774 776
all 777
spec 34 758 130
spec 778 640 779
spec 772 139 780
+ 139 640
+ 758 782
+ 171 646
+ 763 784
= 785 770
+ 171 1
+ 1 171
= 787 788
spec 15 139 130
spec 789 640 790
refl 783
law 792
subst 786 782 767 791 793
+ 764 1
+ 763 787
= 795 796
+ 773 5
+ 798 1
= 799 774
all 800
spec 23 758 130
spec 801 139 802
spec 797 640 803
subst 766 783 768 794 804
subst 766 768 760 781 805
+ 759 172
+ 764 489
= 808 795
refl 807
law 810
subst 809 172 640 686 811
= 488 1
+ 139 758
spec 789 758 790
= 488 787
spec 562 61 563
refl 485
law 818
subst 816 484 758 817 819
subst 813 814 759 815 820
subst 753 485 759 821 755
subst 491 807 762 812 822
subst 491 762 760 806 823
subst 761 486 760 824 755
+ 640 758
+ 139 826
+ 646 763
+ 171 828
= 829 1
+ 640 814
+ 171 763
+ 646 832
= 833 654
refl 831
law 835
subst 834 814 759 815 836
+ 171 654
+ 646 787
= 838 839
+ 204 8
+ 204 1
+ 5 842
= 841 843
all 844
spec 34 139 130
spec 845 640 846
spec 840 758 847
subst 830 831 760 837 848
= 470 787
= 469 1
* 171 552
+ 17 57
* 204 853
= 854 1
+ 172 484
+ 489 487
= 857 1
+ 640 484
+ 646 487
= 860 654
refl 859
law 862
subst 861 484 758 817 863
+ 1 487
= 857 865
refl 856
law 867
subst 866 172 640 686 868
subst 858 859 826 864 869
* 204 25
+ 489 207
= 871 872
spec 581 5 582
spec 873 61 874
subst 855 856 826 870 875
= 469 207
+ 57 1
+ 1 57
= 878 879
spec 15 61 130
spec 880 5 881
refl 477
law 883
subst 877 475 552 882 884
subst 851 852 826 876 885
refl 478
law 887
subst 850 477 826 886 888
subst 483 827 760 849 889
subst 483 760 486 825 890
subst 483 486 480 757 891
mp 481 482 892
intro 893
mp 474 476 894
intro 895
mp 467 130 896
intro 897
gen 898
mp 443 130 899
intro 900
dne 901
mp 455 130 902
intro 903
gen 904
mp 446 130 905
intro 906
dne 907
mp 439 130 908
intro 909
gen 910
mp 67 130 911
intro 912
dne 913
mp 431 130 914
intro 915
gen 916
mp 70 130 917
intro 918
dne 919
intro 920
intro 921
gen 922
gen 923
gen 924
gen 925
mp 93 423 926
intro 927
s 1
+ 5 929
* 17 930
* 17 929
+ 50 932
= 931 933
imp 53 934
all 935
+ 1 0
* 5 937
* 5 0
+ 40 939
= 938 940
ind 53
+ 5 0
* 17 943
= 944 1
= 50 1
+ 40 0
+ 50 0
+ 50 1
= 948 949
* 17 0
= 1 951
mul0 5
law 953
refl 939
law 955
subst 952 939 0 954 956
refl 947
law 958
subst 950 0 939 957 959
= 1 948
add0 40
law 962
subst 961 947 40 963 959
subst 946 947 940 960 964
= 944 51
add0 1
law 967
refl 938
law 969
subst 966 937 1 968 970
subst 945 40 940 965 971
mp 941 942 972
+ 17 6
* 61 974
= 975 1
* 17 9
s 18
* 61 978
= 979 1
+ 49 17
* 61 18
+ 982 61
= 983 1
+ 52 17
* 61 17
+ 986 202
+ 987 61
= 988 1
+ 51 17
+ 50 990
+ 202 61
+ 986 992
+ 986 1
= 993 994
* 61 6
= 1 996
mulS 17 1
law 998
refl 932
law 1000
subst 997 932 990 999 1001
refl 991
law 1003
subst 995 990 932 1002 1004
+ 987 1
+ 202 1
+ 986 1007
= 1006 1008
* 57 61
+ 1010 5
+ 1011 1
+ 1010 8
= 1012 1013
all 1014
spec 23 50 130
spec 1015 51 1016
spec 1009 17 1017
subst 989 991 933 1005 1018
= 983 290
refl 981
law 1021
subst 1020 49 52 130 1022
subst 984 985 933 1019 1023
mulS 17 8
law 1025
subst 980 981 933 1024 1026
* 61 1
= 975 1028
addS 5 1
law 1030
refl 931
law 1032
subst 1029 930 9 1031 1033
subst 976 977 933 1027 1034
intro 1035
gen 1036
mp 936 973 1037
gen 1038
gen 1039
mp 56 928 1040
intro 1041
* 5 929
* 929 5
= 1043 1044
imp 46 1045
all 1046
* 1 0
= 1048 36
ind 46
= 939 1
* 0 5
= 1 1052
spec 37 1 130
refl 36
law 1055
subst 1053 36 0 1054 1056
mul0 1
law 1058
subst 1051 0 36 1057 1059
mp 1049 1050 1060
* 17 6
= 1062 1
+ 40 5
+ 50 17
= 1065 1
+ 45 5
* 6 17
= 1 1068
spec 43 1 130
spec 42 5 1070
refl 1044
law 1072
subst 1069 1044 1067 1071 1073
= 1065 550
refl 1064
law 1076
subst 1075 40 45 130 1077
subst 1066 1067 1044 1074 1078
mulS 5 1
law 1080
subst 1063 1064 1044 1079 1081
intro 1082
gen 1083
mp 1047 1061 1084
gen 1085
mp 48 1042 1086
intro 1087
* 6 929
+ 1043 929
= 1089 1090
imp 42 1091
all 1092
* 929 0
+ 1048 0
= 1094 1095
ind 42
* 6 0
= 1098 1
= 0 1
+ 939 0
= 1 1101
add0 1048
law 1103
refl 1095
law 1105
subst 1102 1095 1048 1104 1106
= 1 939
refl 1048
law 1109
subst 1108 1048 0 1059 1110
subst 1100 1048 1095 1107 1111
mul0 929
law 1113
subst 1099 0 1095 1112 1114
mp 1096 1097 1115
s 17
* 1117 6
= 1118 1
+ 39 6
* 1117 5
+ 1121 1117
= 1122 1
+ 41 6
+ 50 5
+ 1125 1117
= 1126 1
+ 41 5
s 1128
+ 1125 17
s 1130
= 1131 1
+ 1064 1
s 1133
+ 1065 5
s 1135
= 1136 1
+ 1064 929
+ 1065 6
+ 1 6
= 1139 1140
= 1 1062
refl 1043
law 1143
subst 1142 1043 1064 1081 1144
refl 1138
law 1146
subst 1141 1064 1043 1145 1147
= 1 1139
addS 1064 1
law 1150
subst 1149 1138 1134 1151 1147
subst 1137 1138 1090 1148 1152
= 1131 929
+ 1125 1
+ 949 5
= 1155 1156
+ 986 5
+ 1158 1
+ 994 5
= 1159 1160
all 1161
spec 29 40 130
spec 1162 1 1163
spec 1157 5 1164
refl 1129
law 1166
subst 1154 1128 1133 1165 1167
subst 1132 1134 1090 1153 1168
addS 41 5
law 1170
subst 1127 1129 1090 1169 1171
+ 1 1117
= 1122 1173
refl 1120
law 1175
subst 1174 39 41 130 1176
subst 1123 1124 1090 1172 1177
mulS 6 1
law 1179
subst 1119 1120 1090 1178 1180
intro 1181
gen 1182
mp 1093 1116 1183
gen 1184
mp 44 1088 1185
intro 1186
* 0 929
= 1188 0
imp 37 1189
all 1190
* 0 0
= 1192 0
ind 37
mul0 0
law 1195
mp 1193 1194 1196
* 0 6
= 1198 1
+ 36 0
+ 1052 0
= 1201 1
add0 36
law 1203
subst 1202 36 0 130 1204
mulS 0 1
law 1206
subst 1199 1200 0 1205 1207
intro 1208
gen 1209
mp 1191 1197 1210
mp 38 1187 1211
intro 1212
+ 61 18
= 1214 1
+ 61 17
+ 1216 5
= 1217 1
+ 5 17
+ 1219 1
+ 17 61
+ 1221 1
+ 17 289
= 1222 1223
+ 475 1
+ 61 8
= 1225 1226
all 1227
spec 23 5 130
spec 1228 17 1229
spec 1224 1 1230
= 1217 13
spec 291 5 292
refl 19
law 1234
subst 1232 18 1219 1233 1235
subst 1218 1220 31 1231 1236
= 1 1217
+ 1216 1
+ 61 25
= 1239 1240
+ 57 5
+ 1242 1
+ 57 8
= 1243 1244
all 1245
spec 23 17 130
spec 1246 5 1247
spec 1241 1 1248
subst 1238 19 20 1249 1235
subst 1215 19 31 1237 1250
gen 1251
gen 1252
gen 1253
mp 35 1213 1254
intro 1255
+ 17 13
+ 475 17
= 1 1258
spec 1246 1 1247
spec 1227 5 1260
refl 26
law 1262
subst 1259 26 1257 1261 1263
= 1214 289
= 25 550
spec 15 5 130
spec 1266 1 1267
refl 20
law 1269
subst 1265 8 13 1268 1270
subst 1215 1257 26 1264 1271
subst 1218 20 26 1272 1249
gen 1273
gen 1274
gen 1275
mp 30 1256 1276
intro 1277
+ 18 929
+ 17 930
= 1279 1280
imp 21 1281
all 1282
+ 8 0
+ 5 937
= 1284 1285
ind 21
+ 18 0
= 1288 1
= 18 25
= 1 943
refl 937
law 1292
subst 1291 937 1 968 1293
refl 8
law 1295
subst 1290 1 937 1294 1296
add0 8
law 1298
subst 1289 8 1285 1297 1299
mp 1286 1287 1300
+ 1216 6
= 1302 1
s 19
s 1217
= 1305 1
s 20
s 1214
= 1308 1
+ 17 9
+ 61 978
= 1311 289
= 1 974
refl 930
law 1314
subst 1313 930 9 1031 1315
refl 1310
law 1317
subst 1312 9 930 1316 1318
= 1 1311
addS 17 8
law 1321
subst 1320 1310 1307 1322 1318
subst 1309 1310 1280 1319 1323
= 1305 929
refl 1304
law 1326
subst 1325 19 20 130 1327
subst 1306 1307 1280 1324 1328
addS 18 1
law 1330
subst 1303 1304 1280 1329 1331
intro 1332
gen 1333
mp 1283 1301 1334
gen 1335
gen 1336
mp 24 1278 1337
intro 1338
+ 929 5
= 930 1340
imp 14 1341
all 1342
= 937 2
ind 14
= 943 1
+ 0 5
= 1 1347
spec 3 1 130
refl 2
law 1350
subst 1348 2 1 1349 1351
subst 1346 1 2 1352 968
mp 1344 1345 1353
= 974 1
= 978 1
s 13
+ 6 17
= 1 1358
spec 11 1 130
spec 10 5 1360
refl 1340
law 1362
subst 1359 1340 1357 1361 1363
= 978 929
refl 9
law 1366
subst 1365 8 13 130 1367
subst 1356 1357 1340 1364 1368
subst 1355 9 1340 1369 1031
intro 1370
gen 1371
mp 1343 1354 1372
gen 1373
mp 16 1339 1374
intro 1375
+ 6 929
s 930
= 1377 1378
imp 10 1379
all 1380
+ 929 0
s 937
= 1382 1383
ind 10
+ 6 0
= 1386 1
= 6 929
refl 929
law 1389
subst 1388 1 937 1294 1390
add0 929
law 1392
subst 1387 929 1383 1391 1393
mp 1384 1385 1394
+ 1117 6
= 1396 1
s 7
+ 1117 5
s 1399
= 1400 1
s 9
s 978
= 1403 929
refl 1402
law 1405
subst 1404 9 930 1316 1406
= 1400 929
refl 1398
law 1409
subst 1408 7 9 130 1410
subst 1401 1402 1378 1407 1411
addS 6 1
law 1413
subst 1397 1398 1378 1412 1414
intro 1415
gen 1416
mp 1381 1395 1417
gen 1418
mp 12 1376 1419
intro 1420
+ 0 929
= 1422 929
imp 3 1423
all 1424
+ 0 0
= 1426 0
ind 3
add0 0
law 1429
mp 1427 1428 1430
+ 0 6
= 1432 1
s 2
s 1347
= 1435 929
refl 1434
law 1437
subst 1436 2 1 130 1438
addS 0 1
law 1440
subst 1433 1434 929 1439 1441
intro 1442
gen 1443
mp 1425 1431 1444
mp 4 1421 1445"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, ((((n1 + (n0 * n2)) + (n0 * n4)) = (n3 + (n0 * n5))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + (n0 * n4)) = (n3 + (n0 * n5))) → False)) → False) → False)) → False)) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + (n0 * n4)) = (n3 + (n0 * n5))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, ((((n1 + (n0 * n2)) + (n0 * n4)) = (n3 + (n0 * n5))) → False)) → False) → False)) → False)) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (∃ n5 : Nat, (((n1 + (n0 * n2)) + (n0 * n4)) = (n3 + (n0 * n5))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n1 + (n0 * n4)) = (n3 + (n0 * n5)))))) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, ((n1 + (n0 * n4)) = (n3 + (n0 * n5))))) → (∃ n4 : Nat, (∃ n5 : Nat, (((n1 + (n0 * n2)) + (n0 * n4)) = (n3 + (n0 * n5))))))))))) :=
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
