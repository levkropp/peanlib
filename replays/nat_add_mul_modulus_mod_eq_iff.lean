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
v n3
v n5
* 1 2
+ 0 3
v n1
* 2 5
+ 4 6
v n2
v n0
* 2 9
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
* 61 58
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
* 57 139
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
* 5 61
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
* 17 57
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
* 61 5
+ 17 281
= 280 282
spec 275 5 130
= 273 1
+ 202 17
* 57 17
+ 61 287
= 1 288
= 288 1
+ 61 1
+ 1 61
= 291 292
spec 15 17 130
spec 293 202 294
= 288 291
* 1 57
= 96 297
spec 47 61 130
spec 298 5 299
refl 282
law 301
subst 296 281 202 300 302
subst 290 203 286 295 303
subst 289 282 286 304 302
+ 286 0
add0 286
law 307
+ 286 279
+ 270 61
+ 310 272
+ 310 1
= 311 312
mul0 61
law 314
refl 309
law 316
subst 313 279 0 315 317
+ 1 272
= 273 319
refl 280
law 321
subst 320 203 286 295 322
subst 285 309 306 318 323
subst 285 306 286 308 324
subst 285 286 282 305 325
mp 283 284 326
intro 327
mp 277 278 328
intro 329
mp 247 269 330
mp 138 239 331
mp 127 332 130
intro 333
mp 129 130 334
+ 58 144
= 153 336
imp 337 65
all 338
imp 339 65
imp 340 65
all 341
imp 342 65
imp 168 161
imp 343 344
* 58 171
+ 139 346
+ 347 172
= 348 175
imp 349 65
all 350
imp 351 65
imp 352 65
all 353
imp 354 65
= 348 184
imp 356 65
all 357
imp 358 65
imp 359 65
all 360
imp 361 65
imp 191 362
imp 355 363
all 364
spec 235 203 236
spec 365 17 366
spec 345 1 367
mp 247 368 330
mp 87 369 130
intro 370
mp 128 335 371
intro 372
gen 373
gen 374
gen 375
gen 376
intro 377
= 72 240
imp 379 65
all 380
imp 381 65
imp 382 65
all 383
imp 384 65
+ 57 140
= 386 336
imp 387 65
all 388
imp 389 65
imp 390 65
all 391
imp 392 65
spec 391 1 130
= 97 95
spec 380 5 130
* 58 17
+ 57 397
= 1 398
refl 95
law 400
subst 399 95 97 130 401
mp 395 396 402
intro 403
mp 382 394 404
intro 405
mp 393 130 406
intro 407
gen 408
mp 100 130 409
intro 410
dne 411
mp 385 130 412
intro 413
gen 414
mp 103 130 415
intro 416
dne 417
intro 418
gen 419
gen 420
gen 421
mp 117 378 422
intro 423
+ 61 144
= 141 425
imp 426 65
all 427
imp 428 65
imp 429 65
all 430
imp 431 65
+ 57 174
= 173 433
imp 434 65
all 435
imp 436 65
imp 437 65
all 438
imp 439 65
+ 58 172
= 441 433
imp 442 65
all 443
imp 444 65
imp 445 65
all 446
+ 171 205
+ 58 207
= 448 449
imp 450 65
all 451
imp 452 65
imp 453 65
all 454
imp 455 65
v n9
* 457 5
+ 204 458
* 457 1
+ 139 460
= 459 461
imp 462 65
all 463
imp 464 65
imp 465 65
all 466
imp 467 65
+ 57 17
* 204 469
+ 171 470
= 471 449
imp 472 65
all 473
imp 474 65
+ 61 5
spec 466 476 130
* 171 476
+ 139 478
* 171 25
+ 57 480
= 479 481
spec 473 25 130
= 471 1
* 171 61
+ 139 485
+ 486 172
* 204 57
+ 171 488
* 204 17
+ 489 490
= 491 1
* 171 17
+ 58 493
+ 494 172
* 204 61
+ 139 496
+ 497 490
= 498 1
+ 441 493
+ 139 490
+ 501 496
= 502 1
+ 433 493
+ 58 205
+ 505 496
= 506 1
* 1 171
* 17 171
+ 509 57
+ 508 510
* 204 476
+ 58 512
= 1 513
= 513 1
+ 508 509
+ 57 516
* 5 204
* 61 204
+ 518 519
+ 58 520
= 521 1
+ 57 509
+ 508 523
+ 58 519
+ 518 525
+ 518 1
= 526 527
+ 58 1
+ 1 58
= 529 530
spec 15 57 130
spec 531 509 532
refl 524
law 534
subst 528 523 510 533 535
+ 58 527
+ 518 529
= 537 538
+ 139 8
+ 139 1
+ 5 541
= 540 542
all 543
spec 34 57 130
spec 544 508 545
spec 539 509 546
subst 522 524 511 536 547
= 513 529
= 512 1
+ 1 17
* 171 551
+ 5 61
* 204 553
= 554 1
+ 174 493
+ 205 496
= 557 1
+ 508 493
+ 518 496
= 560 527
* 1 204
= 207 562
spec 47 171 130
spec 563 17 564
refl 559
law 566
subst 561 493 509 565 567
+ 1 496
= 557 569
spec 563 1 564
refl 556
law 572
subst 570 174 508 571 573
subst 558 559 516 568 574
* 204 8
+ 205 207
= 576 577
* 457 8
+ 458 460
= 579 580
all 581
spec 55 171 130
spec 582 1 583
spec 578 17 584
subst 555 556 516 575 585
= 512 207
spec 293 1 294
refl 480
law 589
subst 587 25 551 588 590
subst 550 552 516 586 591
refl 481
law 593
subst 549 480 516 592 594
subst 515 517 511 548 595
subst 514 481 511 596 594
+ 508 57
+ 598 509
+ 518 58
+ 600 519
= 601 1
+ 600 1
= 603 538
* 17 457
+ 605 5
+ 606 1
+ 605 8
= 607 608
all 609
spec 23 508 130
spec 610 57 611
spec 604 509 612
subst 602 524 511 536 613
+ 598 493
+ 600 496
= 616 603
refl 615
law 618
subst 617 493 509 565 619
= 506 569
= 505 1
+ 57 508
spec 531 508 532
= 505 529
refl 433
law 626
subst 625 174 508 571 627
subst 622 623 598 624 628
refl 504
law 630
subst 621 433 598 629 631
subst 507 615 599 620 632
subst 507 599 511 614 633
subst 507 511 481 597 634
= 502 569
refl 500
law 637
subst 636 441 433 130 638
subst 503 504 481 635 639
* 5 171
+ 509 58
+ 641 642
= 1 502
+ 641 58
+ 645 509
* 17 204
+ 647 139
+ 648 519
= 649 1
+ 58 509
+ 641 651
+ 139 519
+ 647 653
+ 647 1
= 654 655
+ 1 139
= 541 657
spec 15 58 130
spec 658 509 659
refl 652
law 661
subst 656 651 642 660 662
+ 648 1
+ 647 541
= 664 665
* 61 457
+ 667 5
+ 668 1
+ 667 8
= 669 670
all 671
spec 23 641 130
spec 672 58 673
spec 666 509 674
subst 650 652 643 663 675
+ 645 493
+ 648 496
= 678 664
refl 677
law 680
subst 679 493 509 565 681
= 501 1
+ 58 641
spec 658 641 659
= 501 541
spec 563 5 564
refl 441
law 688
subst 686 172 641 687 689
subst 683 684 645 685 690
subst 636 441 645 691 638
subst 503 677 646 682 692
subst 503 646 643 676 693
subst 644 500 643 694 638
+ 642 641
+ 519 139
+ 697 647
= 698 1
+ 509 645
+ 519 655
+ 519 1
+ 647 702
= 701 703
* 57 457
+ 705 8
+ 705 1
+ 5 707
= 706 708
all 709
spec 34 509 130
spec 710 641 711
spec 704 58 712
+ 509 684
+ 139 647
+ 519 715
= 716 702
refl 714
law 718
subst 717 684 645 685 719
+ 697 1
+ 519 541
= 721 722
+ 705 5
+ 724 1
= 725 706
all 726
spec 23 509 130
spec 727 58 728
spec 723 641 729
subst 699 714 700 720 730
subst 699 700 643 713 731
+ 642 172
+ 697 490
= 734 721
refl 733
law 736
subst 735 172 641 687 737
+ 1 490
= 498 739
= 497 1
= 497 541
refl 494
law 743
subst 742 493 509 565 744
subst 741 651 642 660 745
refl 495
law 747
subst 740 494 642 746 748
subst 499 733 696 738 749
subst 499 696 643 732 750
subst 499 643 500 695 751
subst 499 500 481 640 752
= 491 739
refl 487
law 755
subst 754 486 494 130 756
subst 492 495 481 753 757
* 61 171
+ 759 139
+ 641 760
= 1 491
+ 760 641
* 57 204
+ 764 171
+ 765 647
= 766 1
+ 641 139
+ 759 768
+ 764 655
+ 764 1
+ 647 771
= 770 772
* 58 457
+ 774 8
+ 774 1
+ 5 776
= 775 777
all 778
spec 34 759 130
spec 779 641 780
spec 773 139 781
+ 139 641
+ 759 783
+ 171 647
+ 764 785
= 786 771
+ 171 1
+ 1 171
= 788 789
spec 15 139 130
spec 790 641 791
refl 784
law 793
subst 787 783 768 792 794
+ 765 1
+ 764 788
= 796 797
+ 774 5
+ 799 1
= 800 775
all 801
spec 23 759 130
spec 802 139 803
spec 798 641 804
subst 767 784 769 795 805
subst 767 769 761 782 806
+ 760 172
+ 765 490
= 809 796
refl 808
law 811
subst 810 172 641 687 812
= 489 1
+ 139 759
spec 790 759 791
= 489 788
spec 563 61 564
refl 486
law 819
subst 817 485 759 818 820
subst 814 815 760 816 821
subst 754 486 760 822 756
subst 492 808 763 813 823
subst 492 763 761 807 824
subst 762 487 761 825 756
+ 641 759
+ 139 827
+ 647 764
+ 171 829
= 830 1
+ 641 815
+ 171 764
+ 647 833
= 834 655
refl 832
law 836
subst 835 815 760 816 837
+ 171 655
+ 647 788
= 839 840
+ 204 8
+ 204 1
+ 5 843
= 842 844
all 845
spec 34 139 130
spec 846 641 847
spec 841 759 848
subst 831 832 761 838 849
= 471 788
= 470 1
* 171 553
+ 17 57
* 204 854
= 855 1
+ 172 485
+ 490 488
= 858 1
+ 641 485
+ 647 488
= 861 655
refl 860
law 863
subst 862 485 759 818 864
+ 1 488
= 858 866
refl 857
law 868
subst 867 172 641 687 869
subst 859 860 827 865 870
* 204 25
+ 490 207
= 872 873
spec 582 5 583
spec 874 61 875
subst 856 857 827 871 876
= 470 207
+ 57 1
+ 1 57
= 879 880
spec 15 61 130
spec 881 5 882
refl 478
law 884
subst 878 476 553 883 885
subst 852 853 827 877 886
refl 479
law 888
subst 851 478 827 887 889
subst 484 828 761 850 890
subst 484 761 487 826 891
subst 484 487 481 758 892
mp 482 483 893
intro 894
mp 475 477 895
intro 896
mp 468 130 897
intro 898
gen 899
mp 444 130 900
intro 901
dne 902
mp 456 130 903
intro 904
gen 905
mp 447 130 906
intro 907
dne 908
mp 440 130 909
intro 910
gen 911
mp 67 130 912
intro 913
dne 914
mp 432 130 915
intro 916
gen 917
mp 70 130 918
intro 919
dne 920
intro 921
intro 922
gen 923
gen 924
gen 925
gen 926
mp 93 424 927
intro 928
s 1
+ 5 930
* 17 931
* 17 930
+ 50 933
= 932 934
imp 53 935
all 936
+ 1 0
* 5 938
* 5 0
+ 40 940
= 939 941
ind 53
+ 5 0
* 17 944
= 945 1
= 50 1
+ 40 0
+ 50 0
+ 50 1
= 949 950
* 17 0
= 1 952
mul0 5
law 954
refl 940
law 956
subst 953 940 0 955 957
refl 948
law 959
subst 951 0 940 958 960
= 1 949
add0 40
law 963
subst 962 948 40 964 960
subst 947 948 941 961 965
= 945 51
add0 1
law 968
refl 939
law 970
subst 967 938 1 969 971
subst 946 40 941 966 972
mp 942 943 973
+ 17 6
* 61 975
= 976 1
* 17 9
s 18
* 61 979
= 980 1
+ 49 17
* 61 18
+ 983 61
= 984 1
+ 52 17
* 61 17
+ 987 281
+ 988 61
= 989 1
+ 51 17
+ 50 991
+ 281 61
+ 987 993
+ 987 1
= 994 995
* 61 6
= 1 997
mulS 17 1
law 999
refl 933
law 1001
subst 998 933 991 1000 1002
refl 992
law 1004
subst 996 991 933 1003 1005
+ 988 1
+ 281 1
+ 987 1008
= 1007 1009
* 57 61
+ 1011 5
+ 1012 1
+ 1011 8
= 1013 1014
all 1015
spec 23 50 130
spec 1016 51 1017
spec 1010 17 1018
subst 990 992 934 1006 1019
= 984 292
refl 982
law 1022
subst 1021 49 52 130 1023
subst 985 986 934 1020 1024
mulS 17 8
law 1026
subst 981 982 934 1025 1027
* 61 1
= 976 1029
addS 5 1
law 1031
refl 932
law 1033
subst 1030 931 9 1032 1034
subst 977 978 934 1028 1035
intro 1036
gen 1037
mp 937 974 1038
gen 1039
gen 1040
mp 56 929 1041
intro 1042
* 5 930
* 930 5
= 1044 1045
imp 46 1046
all 1047
* 1 0
= 1049 36
ind 46
= 940 1
* 0 5
= 1 1053
spec 37 1 130
refl 36
law 1056
subst 1054 36 0 1055 1057
mul0 1
law 1059
subst 1052 0 36 1058 1060
mp 1050 1051 1061
* 17 6
= 1063 1
+ 40 5
+ 50 17
= 1066 1
+ 45 5
* 6 17
= 1 1069
spec 43 1 130
spec 42 5 1071
refl 1045
law 1073
subst 1070 1045 1068 1072 1074
= 1066 551
refl 1065
law 1077
subst 1076 40 45 130 1078
subst 1067 1068 1045 1075 1079
mulS 5 1
law 1081
subst 1064 1065 1045 1080 1082
intro 1083
gen 1084
mp 1048 1062 1085
gen 1086
mp 48 1043 1087
intro 1088
* 6 930
+ 1044 930
= 1090 1091
imp 42 1092
all 1093
* 930 0
+ 1049 0
= 1095 1096
ind 42
* 6 0
= 1099 1
= 0 1
+ 940 0
= 1 1102
add0 1049
law 1104
refl 1096
law 1106
subst 1103 1096 1049 1105 1107
= 1 940
refl 1049
law 1110
subst 1109 1049 0 1060 1111
subst 1101 1049 1096 1108 1112
mul0 930
law 1114
subst 1100 0 1096 1113 1115
mp 1097 1098 1116
s 17
* 1118 6
= 1119 1
+ 39 6
* 1118 5
+ 1122 1118
= 1123 1
+ 41 6
+ 50 5
+ 1126 1118
= 1127 1
+ 41 5
s 1129
+ 1126 17
s 1131
= 1132 1
+ 1065 1
s 1134
+ 1066 5
s 1136
= 1137 1
+ 1065 930
+ 1066 6
+ 1 6
= 1140 1141
= 1 1063
refl 1044
law 1144
subst 1143 1044 1065 1082 1145
refl 1139
law 1147
subst 1142 1065 1044 1146 1148
= 1 1140
addS 1065 1
law 1151
subst 1150 1139 1135 1152 1148
subst 1138 1139 1091 1149 1153
= 1132 930
+ 1126 1
+ 950 5
= 1156 1157
+ 987 5
+ 1159 1
+ 995 5
= 1160 1161
all 1162
spec 29 40 130
spec 1163 1 1164
spec 1158 5 1165
refl 1130
law 1167
subst 1155 1129 1134 1166 1168
subst 1133 1135 1091 1154 1169
addS 41 5
law 1171
subst 1128 1130 1091 1170 1172
+ 1 1118
= 1123 1174
refl 1121
law 1176
subst 1175 39 41 130 1177
subst 1124 1125 1091 1173 1178
mulS 6 1
law 1180
subst 1120 1121 1091 1179 1181
intro 1182
gen 1183
mp 1094 1117 1184
gen 1185
mp 44 1089 1186
intro 1187
* 0 930
= 1189 0
imp 37 1190
all 1191
* 0 0
= 1193 0
ind 37
mul0 0
law 1196
mp 1194 1195 1197
* 0 6
= 1199 1
+ 36 0
+ 1053 0
= 1202 1
add0 36
law 1204
subst 1203 36 0 130 1205
mulS 0 1
law 1207
subst 1200 1201 0 1206 1208
intro 1209
gen 1210
mp 1192 1198 1211
mp 38 1188 1212
intro 1213
+ 61 18
= 1215 1
+ 61 17
+ 1217 5
= 1218 1
+ 5 17
+ 1220 1
+ 17 61
+ 1222 1
+ 17 291
= 1223 1224
+ 476 1
+ 61 8
= 1226 1227
all 1228
spec 23 5 130
spec 1229 17 1230
spec 1225 1 1231
= 1218 13
spec 293 5 294
refl 19
law 1235
subst 1233 18 1220 1234 1236
subst 1219 1221 31 1232 1237
= 1 1218
+ 1217 1
+ 61 25
= 1240 1241
+ 57 5
+ 1243 1
+ 57 8
= 1244 1245
all 1246
spec 23 17 130
spec 1247 5 1248
spec 1242 1 1249
subst 1239 19 20 1250 1236
subst 1216 19 31 1238 1251
gen 1252
gen 1253
gen 1254
mp 35 1214 1255
intro 1256
+ 17 13
+ 476 17
= 1 1259
spec 1247 1 1248
spec 1228 5 1261
refl 26
law 1263
subst 1260 26 1258 1262 1264
= 1215 291
= 25 551
spec 15 5 130
spec 1267 1 1268
refl 20
law 1270
subst 1266 8 13 1269 1271
subst 1216 1258 26 1265 1272
subst 1219 20 26 1273 1250
gen 1274
gen 1275
gen 1276
mp 30 1257 1277
intro 1278
+ 18 930
+ 17 931
= 1280 1281
imp 21 1282
all 1283
+ 8 0
+ 5 938
= 1285 1286
ind 21
+ 18 0
= 1289 1
= 18 25
= 1 944
refl 938
law 1293
subst 1292 938 1 969 1294
refl 8
law 1296
subst 1291 1 938 1295 1297
add0 8
law 1299
subst 1290 8 1286 1298 1300
mp 1287 1288 1301
+ 1217 6
= 1303 1
s 19
s 1218
= 1306 1
s 20
s 1215
= 1309 1
+ 17 9
+ 61 979
= 1312 291
= 1 975
refl 931
law 1315
subst 1314 931 9 1032 1316
refl 1311
law 1318
subst 1313 9 931 1317 1319
= 1 1312
addS 17 8
law 1322
subst 1321 1311 1308 1323 1319
subst 1310 1311 1281 1320 1324
= 1306 930
refl 1305
law 1327
subst 1326 19 20 130 1328
subst 1307 1308 1281 1325 1329
addS 18 1
law 1331
subst 1304 1305 1281 1330 1332
intro 1333
gen 1334
mp 1284 1302 1335
gen 1336
gen 1337
mp 24 1279 1338
intro 1339
+ 930 5
= 931 1341
imp 14 1342
all 1343
= 938 2
ind 14
= 944 1
+ 0 5
= 1 1348
spec 3 1 130
refl 2
law 1351
subst 1349 2 1 1350 1352
subst 1347 1 2 1353 969
mp 1345 1346 1354
= 975 1
= 979 1
s 13
+ 6 17
= 1 1359
spec 11 1 130
spec 10 5 1361
refl 1341
law 1363
subst 1360 1341 1358 1362 1364
= 979 930
refl 9
law 1367
subst 1366 8 13 130 1368
subst 1357 1358 1341 1365 1369
subst 1356 9 1341 1370 1032
intro 1371
gen 1372
mp 1344 1355 1373
gen 1374
mp 16 1340 1375
intro 1376
+ 6 930
s 931
= 1378 1379
imp 10 1380
all 1381
+ 930 0
s 938
= 1383 1384
ind 10
+ 6 0
= 1387 1
= 6 930
refl 930
law 1390
subst 1389 1 938 1295 1391
add0 930
law 1393
subst 1388 930 1384 1392 1394
mp 1385 1386 1395
+ 1118 6
= 1397 1
s 7
+ 1118 5
s 1400
= 1401 1
s 9
s 979
= 1404 930
refl 1403
law 1406
subst 1405 9 931 1317 1407
= 1401 930
refl 1399
law 1410
subst 1409 7 9 130 1411
subst 1402 1403 1379 1408 1412
addS 6 1
law 1414
subst 1398 1399 1379 1413 1415
intro 1416
gen 1417
mp 1382 1396 1418
gen 1419
mp 12 1377 1420
intro 1421
+ 0 930
= 1423 930
imp 3 1424
all 1425
+ 0 0
= 1427 0
ind 3
add0 0
law 1430
mp 1428 1429 1431
+ 0 6
= 1433 1
s 2
s 1348
= 1436 930
refl 1435
law 1438
subst 1437 2 1 130 1439
addS 0 1
law 1441
subst 1434 1435 930 1440 1442
intro 1443
gen 1444
mp 1426 1432 1445
mp 4 1422 1446"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, ((((n1 + (n2 * n0)) + (n0 * n4)) = (n3 + (n0 * n5))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + (n0 * n4)) = (n3 + (n0 * n5))) → False)) → False) → False)) → False)) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + (n0 * n4)) = (n3 + (n0 * n5))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, ((((n1 + (n2 * n0)) + (n0 * n4)) = (n3 + (n0 * n5))) → False)) → False) → False)) → False)) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (∃ n5 : Nat, (((n1 + (n2 * n0)) + (n0 * n4)) = (n3 + (n0 * n5))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n1 + (n0 * n4)) = (n3 + (n0 * n5)))))) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, ((n1 + (n0 * n4)) = (n3 + (n0 * n5))))) → (∃ n4 : Nat, (∃ n5 : Nat, (((n1 + (n2 * n0)) + (n0 * n4)) = (n3 + (n0 * n5))))))))))) :=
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
