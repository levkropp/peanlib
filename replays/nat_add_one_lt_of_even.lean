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
  peanis_table% "v n1
v n0
+ 1 1
= 0 2
bot
imp 3 4
all 5
imp 6 4
v n2
= 8 2
imp 9 4
all 10
imp 11 4
s 0
+ 13 1
= 14 8
imp 15 4
all 16
imp 17 4
z
s 19
+ 0 20
s 21
+ 22 1
= 23 8
imp 24 4
all 25
imp 26 4
imp 18 27
imp 12 28
imp 7 29
all 30
all 31"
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
= 59 0
bot
imp 82 83
all 84
imp 85 83
all 86
= 8 5
imp 88 83
all 89
imp 90 83
all 91
= 2 5
imp 93 83
all 94
imp 95 83
all 96
= 8 6
imp 98 83
all 99
imp 100 83
all 101
= 5 1
= 25 5
imp 104 83
all 105
imp 106 83
imp 103 107
all 108
all 109
v n3
+ 111 1
= 112 17
imp 113 83
all 114
imp 115 83
= 112 5
imp 117 83
all 118
imp 119 83
imp 107 120
imp 116 121
all 122
all 123
all 124
v n4
+ 126 1
= 127 111
imp 128 83
all 129
imp 130 83
+ 126 17
+ 132 1
+ 111 5
= 133 134
imp 135 83
all 136
imp 137 83
imp 107 138
imp 131 139
all 140
all 141
all 142
all 143
* 126 17
+ 145 1
* 111 5
= 146 147
imp 148 83
all 149
imp 150 83
imp 107 151
imp 131 152
all 153
all 154
all 155
all 156
+ 134 1
= 158 18
imp 159 83
all 160
imp 161 83
imp 162 116
all 163
all 164
all 165
s 17
+ 167 1
= 168 6
imp 169 83
all 170
imp 171 83
imp 107 172
all 173
all 174
= 7 5
imp 176 83
all 177
imp 178 83
imp 179 83
all 180
= 168 5
imp 182 83
all 183
imp 184 83
imp 103 83
imp 185 186
all 187
all 188
= 1 0
imp 190 83
s 1
= 5 192
imp 193 83
all 194
imp 195 83
imp 191 196
all 197
imp 107 83
= 8 17
imp 200 83
all 201
imp 202 83
imp 199 203
all 204
all 205
imp 186 185
imp 107 207
all 208
all 209
imp 203 103
imp 107 211
all 212
all 213
+ 51 1
= 215 5
imp 216 83
all 217
imp 218 83
= 25 69
imp 220 83
all 221
imp 222 83
imp 219 223
all 224
all 225
= 70 5
imp 227 83
all 228
imp 229 83
imp 191 107
imp 230 231
all 232
all 233
= 8 0
imp 235 83
all 236
imp 237 83
imp 238 190
all 239
* 111 1
= 241 17
imp 242 83
all 243
imp 244 83
= 241 18
imp 246 83
all 247
imp 248 83
= 241 5
imp 250 83
all 251
imp 252 83
imp 249 253
imp 245 254
all 255
all 256
all 257
imp 249 245
imp 253 259
all 260
all 261
all 262
+ 17 147
+ 0 241
= 264 265
imp 266 83
all 267
imp 268 83
imp 269 83
all 270
imp 271 83
imp 272 230
all 273
all 274
+ 17 126
v n5
* 277 5
+ 276 278
+ 17 111
* 277 1
+ 280 281
= 279 282
imp 283 83
all 284
imp 285 83
imp 286 83
all 287
imp 288 83
+ 126 278
+ 111 281
= 290 291
imp 292 83
all 293
imp 294 83
imp 295 83
all 296
imp 297 83
imp 289 298
all 299
all 300
all 301
all 302
* 126 5
+ 111 304
* 126 1
+ 17 306
= 305 307
imp 308 83
all 309
imp 310 83
imp 311 83
all 312
imp 313 83
+ 17 304
+ 111 306
= 315 316
imp 317 83
all 318
imp 319 83
imp 320 83
all 321
imp 322 83
imp 314 323
all 324
all 325
all 326
imp 298 289
all 328
all 329
all 330
all 331
imp 230 272
all 333
all 334
+ 111 17
+ 336 306
= 305 337
imp 338 83
all 339
imp 340 83
imp 341 83
all 342
imp 343 83
imp 344 253
imp 253 344
imp 346 83
imp 345 347
imp 348 83
all 349
all 350
all 351
+ 280 1
= 353 5
imp 354 83
all 355
imp 356 83
imp 185 357
imp 314 358
all 359
all 360
all 361
+ 1 1
= 5 363
imp 364 83
all 365
imp 366 83
s 51
* 368 1
= 369 5
imp 370 83
all 371
imp 372 83
imp 367 373
imp 373 367
imp 375 83
imp 374 376
imp 377 83
all 378
+ 111 278
+ 17 281
= 380 381
imp 382 83
all 383
imp 384 83
imp 385 83
all 386
imp 387 83
= 290 381
imp 389 83
all 390
imp 391 83
imp 392 83
all 393
imp 394 83
imp 388 395
imp 298 396
all 397
all 398
all 399
all 400
imp 219 196
all 402
= 215 6
imp 404 83
all 405
imp 406 83
all 407
s 111
= 7 409
imp 410 83
all 411
imp 412 83
* 409 1
+ 414 5
= 415 17
imp 416 83
all 417
imp 418 83
imp 419 83
imp 413 420
imp 421 83
imp 422 83
all 423
imp 424 83
all 425
all 426
= 7 111
imp 428 83
all 429
imp 430 83
+ 69 1
= 432 111
imp 433 83
imp 431 434
imp 435 83
imp 436 83
all 437
imp 438 83
imp 439 83
all 440
imp 441 83
imp 219 442
all 443
all 444
= 17 0
= 1 111
imp 446 447
= 215 111
imp 449 83
all 450
imp 451 83
+ 241 5
= 453 126
imp 454 83
all 455
imp 456 83
imp 457 83
imp 431 458
imp 459 83
imp 452 460
imp 461 83
imp 448 462
imp 463 83
imp 436 464
all 465
all 466
all 467
all 468
= 5 0
= 1 17
imp 470 471
= 215 17
imp 473 83
all 474
imp 475 83
= 7 17
imp 477 83
all 478
imp 479 83
+ 70 5
= 481 111
imp 482 83
all 483
imp 484 83
imp 485 83
imp 480 486
imp 487 83
imp 476 488
imp 489 83
imp 472 490
imp 491 83
imp 492 83
all 493
imp 494 83
all 495
all 496
imp 172 107
all 498
all 499
= 368 0
= 1 5
imp 501 502
= 215 368
imp 504 83
all 505
imp 506 83
= 7 368
imp 508 83
all 509
imp 510 83
+ 369 5
= 512 17
imp 513 83
all 514
imp 515 83
imp 516 83
imp 511 517
imp 518 83
imp 507 519
imp 520 83
imp 503 521
imp 522 83
= 1 51
imp 191 524
imp 523 525
all 526
all 527
imp 446 470
= 7 126
imp 530 83
all 531
imp 532 83
* 111 17
+ 534 1
= 535 126
imp 536 83
imp 533 537
imp 538 83
imp 539 83
all 540
imp 541 83
imp 452 542
imp 543 83
imp 529 544
imp 545 83
imp 436 546
all 547
all 548
all 549
all 550
imp 470 190
imp 476 439
imp 553 83
imp 552 554
imp 555 83
imp 556 83
all 557
imp 558 83
all 559
all 560
imp 199 480
all 562
all 563
s 126
+ 565 1
s 277
= 566 567
imp 568 83
all 569
imp 570 83
* 565 5
+ 572 111
= 573 277
* 565 1
+ 575 17
= 576 277
imp 577 203
imp 574 578
imp 571 579
all 580
all 581
all 582
all 583
all 584
all 585
+ 409 1
= 587 277
imp 588 83
all 589
imp 590 83
* 126 111
+ 592 17
= 593 277
imp 594 83
imp 591 595
imp 596 83
= 7 277
imp 598 83
all 599
imp 600 83
+ 304 1
= 602 277
imp 603 83
imp 601 604
imp 605 83
= 111 5
= 17 1
imp 608 83
imp 607 609
imp 610 83
imp 606 611
imp 597 612
all 613
all 614
all 615
all 616
all 617
all 618
imp 464 436
imp 546 620
imp 452 621
all 622
all 623
all 624
all 625
imp 464 433
imp 546 627
all 628
all 629
all 630
all 631
+ 126 241
= 264 633
imp 634 83
all 635
imp 636 83
imp 637 83
all 638
imp 639 83
imp 492 640
all 641
all 642
all 643
+ 5 111
= 168 645
imp 646 83
all 647
imp 648 83
imp 649 107
imp 314 650
all 651
all 652
all 653
= 168 111
imp 655 83
all 656
imp 657 83
imp 431 103
imp 658 659
imp 314 660
all 661
all 662
all 663
+ 17 241
= 264 665
imp 666 83
all 667
imp 668 83
imp 669 83
all 670
imp 671 83
all 672
all 673
* 0 5
+ 111 675
+ 17 48
= 676 677
imp 678 83
all 679
imp 680 83
imp 681 83
all 682
imp 683 83
imp 684 103
imp 103 684
imp 686 83
imp 685 687
imp 688 83
all 689
all 690
= 126 0
= 5 111
imp 692 693
= 215 277
imp 695 83
all 696
imp 697 83
= 168 277
imp 699 83
all 700
imp 701 83
+ 281 17
= 703 126
imp 704 83
all 705
imp 706 83
imp 707 83
imp 702 708
imp 709 83
imp 698 710
imp 711 83
imp 694 712
imp 713 83
imp 692 471
+ 281 5
= 716 111
imp 717 83
all 718
imp 719 83
imp 720 83
imp 601 721
imp 722 83
imp 698 723
imp 724 83
imp 715 725
imp 726 83
v n6
* 728 5
+ 277 729
* 728 1
+ 126 731
= 730 732
imp 733 83
all 734
imp 735 83
imp 736 83
all 737
imp 738 83
imp 739 103
imp 103 739
imp 741 83
imp 740 742
imp 743 83
imp 727 744
imp 714 745
all 746
all 747
all 748
all 749
all 750
imp 446 693
+ 241 17
= 753 126
imp 754 83
all 755
imp 756 83
imp 757 83
imp 658 758
imp 759 83
imp 452 760
imp 761 83
imp 752 762
imp 763 83
imp 464 103
imp 764 765
all 766
all 767
all 768
all 769
= 481 0
imp 771 83
all 772
imp 773 83
imp 774 83
imp 480 775
imp 776 83
imp 476 777
imp 778 83
imp 552 779
imp 780 83
imp 781 190
all 782
all 783
= 70 111
imp 785 83
all 786
imp 787 83
imp 190 788
imp 788 190
imp 790 83
imp 789 791
imp 792 83
imp 492 793
all 794
all 795
all 796
+ 126 69
+ 111 70
= 798 799
imp 800 83
all 801
imp 802 83
imp 803 83
all 804
imp 805 83
imp 470 447
= 481 126
imp 808 83
all 809
imp 810 83
imp 811 83
imp 480 812
imp 813 83
imp 476 814
imp 815 83
imp 807 816
imp 817 83
imp 818 471
all 819
imp 185 820
imp 806 821
all 822
all 823
all 824
imp 523 190
all 826
imp 367 827
imp 827 367
imp 829 83
imp 828 830
imp 831 83
all 832
imp 367 83
imp 523 524
all 835
imp 834 836
imp 836 834
imp 838 83
imp 837 839
imp 840 83
all 841
* 368 5
+ 111 843
+ 17 369
= 844 845
imp 846 83
all 847
imp 848 83
imp 849 83
all 850
imp 851 83
= 17 363
imp 853 83
all 854
imp 855 83
imp 856 367
imp 367 856
imp 858 83
imp 857 859
imp 860 83
imp 852 861
imp 861 852
imp 863 83
imp 862 864
imp 865 83
all 866
all 867
= 8 111
imp 869 83
all 870
imp 871 83
+ 1 368
+ 1 51
s 874
+ 5 368
= 876 1
+ 51 215
+ 5 51
s 879
= 1 880
= 880 1
+ 215 51
+ 51 5
+ 884 51
= 885 1
+ 51 874
+ 51 879
= 888 215
hyp
spec 15 1 890
spec 14 51 891
refl 887
law 893
subst 889 874 215 892 894
+ 884 1
+ 51 8
= 896 897
all 898
spec 23 51 890
spec 899 1 900
spec 898 51 901
subst 886 887 878 895 902
s 215
= 1 885
+ 215 0
s 906
+ 884 0
s 908
= 909 192
add0 215
law 911
refl 907
law 913
subst 910 906 215 912 914
addS 215 0
law 916
subst 886 907 904 915 917
refl 883
law 919
subst 905 883 904 918 920
= 880 192
refl 875
law 923
subst 922 874 215 892 924
subst 882 904 883 921 925
subst 882 883 878 903 926
subst 881 875 878 927 924
+ 51 51
+ 1 929
+ 5 929
= 931 1
+ 5 215
= 933 897
spec 34 1 890
spec 33 51 935
spec 934 51 936
subst 932 887 878 895 937
= 876 8
= 1 929
= 929 1
+ 51 0
s 942
= 943 192
add0 51
law 945
refl 943
law 947
subst 944 942 51 946 948
addS 51 0
law 950
subst 941 943 368 949 951
refl 929
law 953
subst 940 929 368 952 954
refl 873
law 956
subst 939 368 929 955 957
subst 877 930 878 938 958
subst 877 878 875 928 959
+ 17 843
+ 111 369
= 961 962
imp 963 83
all 964
imp 965 83
imp 966 83
all 967
imp 968 83
+ 17 368
+ 970 1
= 971 5
imp 972 83
all 973
imp 974 83
imp 185 975
imp 852 976
all 977
spec 361 368 890
spec 978 1 979
spec 977 5 980
imp 857 83
imp 858 982
imp 983 83
imp 969 984
imp 984 969
imp 986 83
imp 985 987
spec 867 1 890
spec 866 5 989
mp 986 890 890
intro 991
intro 992
mp 988 990 993
intro 994
dne 995
intro 890
mp 858 890 997
mp 857 998 997
intro 999
mp 984 996 1000
mp 969 981 1001
mp 480 1002 890
subst 872 873 875 960 1003
intro 1004
intro 1005
intro 1006
gen 1007
gen 1008
intro 1009
spec 378 1 890
mp 375 890 890
intro 1012
intro 1013
mp 377 1011 1014
intro 1015
dne 1016
+ 0 369
= 961 1018
imp 1019 83
all 1020
imp 1021 83
imp 1022 83
all 1023
imp 1024 83
imp 1025 373
spec 274 368 890
spec 1026 1 1027
= 844 1018
imp 1029 83
all 1030
imp 1031 83
imp 1032 83
all 1033
imp 1034 83
+ 126 369
= 844 1036
imp 1037 83
all 1038
imp 1039 83
imp 1040 83
all 1041
imp 1042 83
+ 126 843
= 1044 845
imp 1045 83
all 1046
imp 1047 83
imp 1048 83
all 1049
imp 1050 83
imp 1051 852
imp 1043 1052
= 1044 962
imp 1054 83
all 1055
imp 1056 83
imp 1057 83
all 1058
imp 1059 83
imp 852 1051
imp 1060 1061
all 1062
all 1063
spec 400 368 890
spec 1064 1 1065
spec 1063 5 1066
spec 1053 0 1067
= 961 1036
imp 1069 83
all 1070
imp 1071 83
imp 1072 83
all 1073
imp 1074 83
imp 1051 1075
imp 852 969
all 1077
spec 326 368 890
spec 1078 5 1079
spec 1076 1 1080
mp 852 1081 890
mp 969 1068 1082
= 369 17
imp 1084 83
all 1085
imp 1086 83
imp 373 1025
spec 334 368 890
spec 1088 5 1089
imp 856 1087
imp 1087 856
imp 1092 83
imp 1091 1093
spec 378 5 890
mp 1091 890 890
intro 1096
intro 1097
mp 1094 1095 1098
intro 1099
dne 1100
mp 856 1101 890
mp 1087 1090 1102
mp 1035 1083 1103
mp 1025 1028 1104
mp 373 1017 1105
intro 1106
mp 857 890 1107
mp 1092 890 890
intro 1109
intro 1110
mp 1094 1095 1111
intro 1112
dne 1113
spec 1026 5 1027
+ 277 843
= 1116 962
imp 1117 83
all 1118
imp 1119 83
imp 1120 83
all 1121
imp 1122 83
= 1116 845
imp 1124 83
all 1125
imp 1126 83
imp 1127 83
all 1128
imp 1129 83
imp 852 1130
imp 1123 1131
all 1132
spec 1064 5 1065
spec 1133 1 1134
spec 1062 0 1135
spec 1078 1 1079
spec 1077 5 1137
mp 969 1138 1082
mp 852 1136 1139
spec 1088 1 1089
mp 374 890 890
intro 1142
intro 1143
mp 377 1011 1144
intro 1145
dne 1146
mp 367 1147 890
mp 373 1141 1148
mp 1025 1140 1149
mp 1035 1115 1150
mp 1087 1114 1151
intro 1152
mp 858 1108 1153
intro 1154
intro 1155
mp 862 890 1156
imp 856 83
+ 51 843
= 1159 845
imp 1160 83
all 1161
imp 1162 83
imp 1163 83
all 1164
imp 1165 83
+ 51 369
= 844 1167
imp 1168 83
all 1169
imp 1170 83
imp 1171 83
all 1172
imp 1173 83
= 1044 1167
imp 1175 83
all 1176
imp 1177 83
imp 1178 83
all 1179
imp 1180 83
imp 1166 1051
imp 1181 1182
spec 1133 51 1134
spec 1183 1 1184
imp 501 471
= 512 111
imp 1187 83
all 1188
imp 1189 83
imp 1190 83
imp 511 1191
imp 1192 83
imp 507 1193
imp 1194 83
imp 1186 1195
imp 1196 83
imp 1197 83
all 1198
imp 818 83
all 1200
imp 1201 83
spec 496 5 890
spec 1202 368 1203
imp 501 447
= 512 126
imp 1206 83
all 1207
imp 1208 83
imp 1209 83
imp 511 1210
imp 1211 83
imp 507 1212
imp 1213 83
imp 1205 1214
imp 1215 83
imp 1216 524
= 111 363
imp 1218 83
all 1219
imp 1220 83
imp 1221 83
all 1217
imp 1222 1223
imp 1223 1222
imp 1225 83
imp 1224 1226
spec 841 17 890
mp 1224 890 890
intro 1229
intro 1230
mp 1227 1228 1231
intro 1232
dne 1233
mp 1222 1234 890
spec 1217 1 1235
mp 1197 1236 890
spec 1077 17 1137
+ 277 369
= 961 1239
imp 1240 83
all 1241
imp 1242 83
imp 1243 83
all 1244
imp 1245 83
imp 1216 1246
= 1 126
imp 470 1248
= 481 277
imp 1250 83
all 1251
imp 1252 83
imp 1253 83
imp 480 1254
imp 1255 83
imp 476 1256
imp 1257 83
imp 1249 1258
imp 1259 83
+ 728 241
= 264 1261
imp 1262 83
all 1263
imp 1264 83
imp 1265 83
all 1266
imp 1267 83
imp 1260 1268
all 1269
spec 643 17 890
spec 1270 368 1271
spec 1247 1 1272
mp 1197 1273 890
mp 1075 1238 1274
subst 1130 1 51 1237 1275
mp 1181 890 1276
intro 1277
gen 1278
mp 1199 1204 1279
intro 1280
dne 1281
mp 1174 1185 1282
= 961 1167
imp 1284 83
all 1285
imp 1286 83
imp 1287 83
all 1288
imp 1289 83
spec 1077 51 1137
imp 523 83
all 1292
spec 496 1 890
spec 495 368 1294
imp 1197 524
all 1296
imp 1158 1297
imp 1297 1158
imp 1299 83
imp 1298 1300
spec 841 5 890
mp 1298 890 890
intro 1303
intro 1304
mp 1301 1302 1305
intro 1306
dne 1307
imp 1221 856
imp 856 1221
imp 1310 83
imp 1309 1311
mp 1310 890 890
intro 1313
intro 1314
mp 1312 890 1315
intro 1316
dne 1317
mp 856 1318 890
mp 1221 890 1319
intro 1320
mp 1158 1308 1321
spec 1296 1 1322
mp 523 1323 890
imp 1197 1075
+ 277 241
= 264 1326
imp 1327 83
all 1328
imp 1329 83
imp 1330 83
all 1331
imp 1332 83
imp 818 1333
all 1334
spec 643 5 890
spec 1335 368 1336
spec 1325 1 1337
mp 523 1338 890
mp 969 1138 1339
subst 1051 1 51 1324 1340
mp 1174 890 1341
intro 1342
gen 1343
mp 1293 1295 1344
intro 1345
dne 1346
mp 1290 1291 1347
mp 1166 1283 1348
mp 852 890 1349
intro 1350
+ 0 843
= 1352 845
imp 1353 83
all 1354
imp 1355 83
imp 1356 83
all 1357
imp 1358 83
= 1044 1018
imp 1360 83
all 1361
imp 1362 83
imp 1363 83
all 1364
imp 1365 83
imp 1359 1051
imp 1366 1367
spec 1133 0 1134
spec 1368 1 1369
mp 1035 1370 1103
spec 1077 0 1137
mp 857 890 890
intro 1373
intro 1374
mp 860 890 1375
intro 1376
dne 1377
mp 856 1378 890
mp 367 1147 1379
mp 373 1141 1380
mp 1025 1372 1381
mp 1359 1371 1382
mp 852 890 1383
intro 1384
mp 1158 1351 1385
intro 1386
dne 1387
intro 1388
mp 863 1157 1389
intro 1390
gen 1391
gen 1392
mp 868 1010 1393
intro 1394
imp 1197 525
spec 527 5 890
spec 1396 1 1397
mp 523 1398 890
imp 190 1087
imp 1087 190
imp 1401 83
imp 1400 1402
= 369 111
imp 1404 83
all 1405
imp 1406 83
imp 190 1407
imp 1407 190
imp 1409 83
imp 1408 1410
imp 1411 83
imp 1197 1412
= 70 126
imp 1414 83
all 1415
imp 1416 83
imp 190 1417
imp 1417 190
imp 1419 83
imp 1418 1420
imp 1421 83
imp 818 1422
all 1423
spec 796 5 890
spec 1424 368 1425
spec 1413 1 1426
mp 523 1427 890
mp 1400 890 890
intro 1429
intro 1430
mp 1403 1428 1431
intro 1432
dne 1433
mp 190 1434 890
mp 1087 1114 1435
mp 856 890 1436
intro 1437
mp 191 1399 1438
intro 1439
gen 1440
intro 1441
mp 837 890 1442
= 0 51
= 215 51
imp 1445 83
all 1446
imp 1447 83
= 0 1
imp 1449 83
imp 219 1450
spec 188 0 890
spec 1451 51 1452
spec 407 0 890
mp 1448 1453 1454
spec 1296 1 890
mp 523 1456 890
imp 1197 190
all 1458
imp 856 1459
imp 1459 856
imp 1461 83
imp 1460 1462
spec 832 5 890
mp 1460 890 890
intro 1465
intro 1466
mp 1463 1464 1467
intro 1468
dne 1469
mp 856 1470 890
spec 1458 1 1471
mp 523 1472 890
refl 1
law 1474
subst 502 1 0 1473 1475
subst 1449 1 51 1457 1476
mp 1444 1455 1477
mp 83 890 1478
intro 1479
gen 1480
mp 1293 1295 1481
intro 1482
dne 1483
intro 1484
intro 1485
mp 838 1443 1486
intro 1487
gen 1488
mp 842 1395 1489
intro 1490
+ 111 69
+ 0 70
= 1492 1493
imp 1494 83
all 1495
imp 1496 83
imp 1497 83
all 1498
imp 1499 83
imp 492 190
all 1501
imp 219 1502
imp 1500 1503
spec 824 1 890
spec 823 0 1505
spec 1504 368 1506
mp 1025 1507 1149
= 929 368
spec 505 51 890
= 1 368
refl 368
law 1512
subst 1511 368 929 955 1513
mp 1509 1510 1514
intro 1515
mp 507 1508 1516
intro 1517
mp 828 890 1518
spec 1458 1 890
mp 523 1520 890
subst 1051 1 0 1521 1340
mp 1035 890 1522
intro 1523
gen 1524
mp 1293 1295 1525
intro 1526
dne 1527
mp 1025 1028 1528
mp 373 1017 1529
intro 1530
mp 829 1519 1531
intro 1532
gen 1533
mp 833 1491 1534
intro 1535
= 587 17
imp 1537 83
all 1538
imp 1539 83
= 168 126
imp 1541 83
all 1542
imp 1543 83
imp 533 103
imp 1544 1545
imp 388 1546
all 1547
spec 663 5 890
spec 1548 1 1549
spec 661 17 1550
+ 277 147
= 1552 633
imp 1553 83
all 1554
imp 1555 83
imp 1556 83
all 1557
imp 1558 83
+ 728 306
= 305 1560
imp 1561 83
all 1562
imp 1563 83
imp 1564 83
all 1565
imp 1566 83
+ 728 304
= 1568 307
imp 1569 83
all 1570
imp 1571 83
imp 1572 83
all 1573
imp 1574 83
imp 1575 314
imp 1567 1576
+ 126 729
+ 111 731
= 1578 1579
imp 1580 83
all 1581
imp 1582 83
imp 1583 83
all 1584
imp 1585 83
+ 111 729
+ 17 731
= 1587 1588
imp 1589 83
all 1590
imp 1591 83
imp 1592 83
all 1593
imp 1594 83
= 1578 1588
imp 1596 83
all 1597
imp 1598 83
imp 1599 83
all 1600
imp 1601 83
imp 1595 1602
imp 1586 1603
all 1604
all 1605
spec 400 5 890
spec 1606 1 1607
spec 398 111 1608
spec 1577 17 1609
imp 446 1248
= 453 277
imp 1612 83
all 1613
imp 1614 83
imp 1615 83
imp 431 1616
imp 1617 83
imp 452 1618
imp 1619 83
imp 1611 1620
imp 1621 83
= 315 1560
imp 1623 83
all 1624
imp 1625 83
imp 1626 83
all 1627
imp 1628 83
imp 1622 1629
= 1 277
imp 470 1631
= 481 728
imp 1633 83
all 1634
imp 1635 83
imp 1636 83
imp 480 1637
imp 1638 83
imp 476 1639
imp 1640 83
imp 1632 1641
imp 1642 83
v n7
+ 1644 241
= 264 1645
imp 1646 83
all 1647
imp 1648 83
imp 1649 83
all 1650
imp 1651 83
imp 1643 1652
all 1653
spec 643 111 890
spec 1654 5 1655
spec 1630 1 1656
mp 818 1657 890
mp 1333 1610 1658
mp 1559 1659 890
mp 640 1551 1660
mp 815 890 890
intro 1662
intro 1663
mp 817 890 1664
intro 1665
dne 1666
= 215 409
imp 1668 83
all 1669
imp 1670 83
= 215 565
imp 1672 83
all 1673
imp 1674 83
= 566 5
imp 1676 83
all 1677
imp 1678 83
imp 1679 219
imp 1675 1680
imp 107 219
imp 476 1682
all 1683
spec 124 51 890
spec 1684 167 1685
spec 1681 5 1686
= 2 111
imp 1688 83
all 1689
imp 1690 83
imp 96 407
spec 174 0 890
spec 1692 17 1693
spec 96 17 890
mp 1691 1694 1695
mp 1671 1687 1696
mp 1540 1697 890
mp 476 1667 1698
mp 480 890 890
intro 1700
intro 1701
mp 813 1699 1702
intro 1703
dne 1704
mp 480 1661 1705
mp 1540 1706 890
intro 1707
gen 1708
intro 1709
intro 1710
gen 1711
gen 1712
gen 1713
mp 825 1536 1714
intro 1715
+ 126 147
= 1717 265
imp 1718 83
all 1719
imp 1720 83
imp 1721 83
all 1722
imp 1723 83
+ 0 306
= 315 1725
imp 1726 83
all 1727
imp 1728 83
imp 1729 83
all 1730
imp 1731 83
imp 1732 253
spec 274 5 890
spec 1733 17 1734
+ 277 304
= 1736 307
imp 1737 83
all 1738
imp 1739 83
imp 1740 83
all 1741
imp 1742 83
+ 17 278
= 1744 291
imp 1745 83
all 1746
imp 1747 83
imp 1748 83
all 1749
imp 1750 83
imp 388 1751
all 1752
spec 326 5 890
spec 1753 1 1754
spec 324 17 1755
+ 277 306
= 315 1757
imp 1758 83
all 1759
imp 1760 83
imp 1761 83
all 1762
imp 1763 83
imp 464 1764
spec 1270 5 1271
spec 1765 1 1766
mp 492 1767 890
mp 640 1756 1768
subst 1743 1 0 890 1769
mp 1724 1735 1770
intro 1771
mp 789 890 1772
imp 446 190
= 453 0
imp 1775 83
all 1776
imp 1777 83
imp 1778 83
imp 431 1779
imp 1780 83
imp 452 1781
imp 1782 83
imp 1774 1783
imp 1784 83
imp 1785 83
all 1786
imp 781 83
all 1788
imp 1789 83
spec 496 0 890
spec 1790 5 1791
= 111 0
imp 1793 190
= 215 126
imp 1795 83
all 1796
imp 1797 83
+ 306 5
= 1799 0
imp 1800 83
all 1801
imp 1802 83
imp 1803 83
imp 533 1804
imp 1805 83
imp 1798 1806
imp 1807 83
imp 1794 1808
imp 1809 83
imp 1810 190
spec 783 17 890
spec 1811 1 1812
mp 1785 1813 890
= 1736 1725
imp 1815 83
all 1816
imp 1817 83
imp 1818 83
all 1819
imp 1820 83
imp 1821 103
imp 103 1821
imp 1823 83
imp 1822 1824
= 17 126
imp 1793 1826
= 587 126
imp 1828 83
all 1829
imp 1830 83
+ 306 111
= 1832 277
imp 1833 83
all 1834
imp 1835 83
imp 1836 83
imp 1831 1837
imp 1838 83
imp 1798 1839
imp 1840 83
imp 1827 1841
imp 1842 83
+ 728 278
+ 0 281
= 1844 1845
imp 1846 83
all 1847
imp 1848 83
imp 1849 83
all 1850
imp 1851 83
imp 1852 608
imp 608 1852
imp 1854 83
imp 1853 1855
imp 1856 83
imp 1810 1857
imp 1843 1858
= 5 277
imp 692 1860
= 703 728
imp 1862 83
all 1863
imp 1864 83
imp 1865 83
imp 702 1866
imp 1867 83
imp 698 1868
imp 1869 83
imp 1861 1870
imp 1871 83
imp 692 190
= 716 0
imp 1874 83
all 1875
imp 1876 83
imp 1877 83
imp 601 1878
imp 1879 83
imp 698 1880
imp 1881 83
imp 1873 1882
imp 1883 83
+ 1644 729
+ 0 731
= 1885 1886
imp 1887 83
all 1888
imp 1889 83
imp 1890 83
all 1891
imp 1892 83
imp 1893 103
imp 103 1893
imp 1895 83
imp 1894 1896
imp 1897 83
imp 1884 1898
imp 1872 1899
all 1900
= 277 0
= 5 728
imp 1902 1903
= 215 728
imp 1905 83
all 1906
imp 1907 83
= 168 728
imp 1909 83
all 1910
imp 1911 83
+ 731 17
= 1913 1644
imp 1914 83
all 1915
imp 1916 83
imp 1917 83
imp 1912 1918
imp 1919 83
imp 1908 1920
imp 1921 83
imp 1904 1922
imp 1923 83
imp 1902 471
= 7 728
imp 1926 83
all 1927
imp 1928 83
+ 731 5
= 1930 111
imp 1931 83
all 1932
imp 1933 83
imp 1934 83
imp 1929 1935
imp 1936 83
imp 1908 1937
imp 1938 83
imp 1925 1939
imp 1940 83
v n8
* 1644 5
+ 1942 1943
* 1644 1
+ 126 1945
= 1944 1946
imp 1947 83
all 1948
imp 1949 83
imp 1950 83
all 1951
imp 1952 83
imp 1953 103
imp 103 1953
imp 1955 83
imp 1954 1956
imp 1957 83
imp 1941 1958
imp 1924 1959
all 1960
all 1961
= 728 0
imp 1963 693
= 215 1644
imp 1965 83
all 1966
imp 1967 83
= 168 1644
imp 1969 83
all 1970
imp 1971 83
+ 1945 17
= 1973 126
imp 1974 83
all 1975
imp 1976 83
imp 1977 83
imp 1972 1978
imp 1979 83
imp 1968 1980
imp 1981 83
imp 1964 1982
imp 1983 83
imp 1963 471
= 7 1644
imp 1986 83
all 1987
imp 1988 83
+ 1945 5
= 1990 111
imp 1991 83
all 1992
imp 1993 83
imp 1994 83
imp 1989 1995
imp 1996 83
imp 1968 1997
imp 1998 83
imp 1985 1999
imp 2000 83
* 1942 5
+ 277 2002
* 1942 1
+ 126 2004
= 2003 2005
imp 2006 83
all 2007
imp 2008 83
imp 2009 83
all 2010
imp 2011 83
imp 2012 103
imp 103 2012
imp 2014 83
imp 2013 2015
imp 2016 83
imp 2001 2017
imp 1984 2018
all 2019
all 2020
all 2021
spec 750 17 890
spec 2022 111 2023
spec 1962 0 2024
spec 1901 5 2025
spec 1859 1 2026
mp 764 2027 890
mp 1785 2028 890
mp 1822 890 890
intro 2030
intro 2031
mp 1825 2029 2032
intro 2033
dne 2034
= 241 126
imp 2036 83
all 2037
imp 2038 83
= 306 5
imp 2040 83
all 2041
imp 2042 83
= 1744 1845
imp 2044 83
all 2045
imp 2046 83
imp 2047 83
all 2048
imp 2049 83
imp 2043 2050
spec 334 17 890
spec 2051 111 2052
mp 2039 2053 890
mp 1821 2035 2054
subst 608 1 0 1814 2055
mp 470 890 2056
intro 2057
gen 2058
mp 1787 1792 2059
intro 2060
dne 2061
intro 2062
mp 790 1773 2063
intro 2064
intro 2065
gen 2066
gen 2067
gen 2068
mp 797 1716 2069
intro 2070
= 0 0
imp 470 2072
+ 70 0
= 2074 0
imp 2075 83
all 2076
imp 2077 83
imp 2078 83
imp 476 2079
imp 2080 83
imp 476 2081
imp 2082 83
imp 2073 2083
imp 2084 83
= 753 0
imp 2086 83
all 2087
imp 2088 83
imp 2089 83
imp 658 2090
imp 2091 83
imp 452 2092
imp 2093 83
imp 529 2094
imp 2095 83
imp 1785 103
imp 2096 2097
imp 1793 470
+ 306 17
= 2100 0
imp 2101 83
all 2102
imp 2103 83
imp 2104 83
imp 1544 2105
imp 2106 83
imp 1798 2107
imp 2108 83
imp 2099 2109
imp 2110 83
imp 1810 103
imp 2111 2112
all 2113
all 2098
all 2115
spec 769 0 890
spec 2116 5 2117
spec 2114 1 2118
spec 2098 0 2119
mp 781 2120 890
refl 0
law 2122
intro 2123
mp 2073 890 2124
mp 476 890 890
* 5 0
+ 2127 0
= 2128 0
spec 2076 0 890
* 17 0
+ 2131 0
= 2132 1
+ 0 0
add0 0
law 2135
+ 1 0
= 2132 2137
mul0 5
law 2139
refl 2128
law 2141
subst 2138 2127 0 2140 2142
subst 2133 2134 0 2136 2143
mp 2129 2130 2144
intro 2145
mp 2078 2126 2146
intro 2147
intro 2148
mp 2082 2125 2149
intro 2150
mp 2085 2121 2151
intro 2152
gen 2153
gen 2154
mp 784 2071 2155
intro 2156
imp 446 83
imp 1831 755
imp 2159 83
= 2100 277
imp 2161 83
all 2162
imp 2163 83
imp 2164 83
imp 1544 2165
imp 2166 83
= 111 17
imp 591 2162
imp 2169 83
imp 2168 83
imp 103 2171
= 566 277
imp 2173 83
all 2174
imp 2175 83
+ 304 111
= 2177 277
imp 2178 83
imp 2176 2179
imp 2180 83
+ 567 1
= 2182 728
imp 2183 83
all 2184
imp 2185 83
* 277 17
+ 2187 126
= 2188 728
imp 2189 83
imp 2186 2190
imp 2191 83
+ 278 1
= 2193 728
imp 2194 83
imp 1929 2195
imp 2196 83
= 126 1
imp 2198 83
imp 37 2199
imp 2200 83
imp 2197 2201
imp 2192 2202
s 728
+ 2204 1
= 2205 1644
imp 2206 83
all 2207
imp 2208 83
* 728 111
+ 2210 277
= 2211 1644
imp 2212 83
imp 2209 2213
imp 2214 83
+ 729 1
= 2216 1644
imp 2217 83
imp 1989 2218
imp 2219 83
= 277 1
imp 2221 83
imp 607 2222
imp 2223 83
imp 2220 2224
imp 2215 2225
all 2226
= 587 1942
imp 2228 83
all 2229
imp 2230 83
* 1644 126
+ 2232 17
= 2233 1942
imp 2234 83
imp 2231 2235
imp 2236 83
= 7 1942
imp 2238 83
all 2239
imp 2240 83
+ 1943 1
= 2242 1942
imp 2243 83
imp 2241 2244
imp 2245 83
= 126 5
imp 2247 609
imp 2248 83
imp 2246 2249
imp 2237 2250
all 2251
all 2252
v n9
= 587 2254
imp 2255 83
all 2256
imp 2257 83
* 1942 111
+ 2259 17
= 2260 2254
imp 2261 83
imp 2258 2262
imp 2263 83
= 7 2254
imp 2265 83
all 2266
imp 2267 83
+ 2002 1
= 2269 2254
imp 2270 83
imp 2268 2271
imp 2272 83
imp 2273 611
imp 2264 2274
all 2275
all 2276
all 2277
v n10
= 593 2279
imp 2280 83
imp 591 2281
imp 2282 83
= 602 2279
imp 2284 83
imp 601 2285
imp 2286 83
imp 2287 611
imp 2283 2288
all 2289
all 2290
all 2291
all 2292
spec 618 277 890
spec 2293 126 2294
spec 2278 5 2295
spec 2253 111 2296
spec 2227 1 2297
spec 2203 17 2298
mp 2181 2299 890
mp 2170 2300 890
mp 2168 890 890
intro 2302
intro 2303
mp 2172 2301 2304
intro 2305
dne 2306
intro 2307
mp 591 890 890
mp 2161 2309 890
intro 2310
mp 2170 2308 2311
mp 2168 890 2312
intro 2313
gen 2314
mp 2163 890 2315
intro 2316
dne 2317
intro 2318
mp 2164 890 890
intro 2320
intro 2321
mp 2166 890 2322
intro 2323
dne 2324
mp 2164 2319 2325
intro 2326
mp 1544 890 890
intro 2328
intro 2329
mp 2166 890 2330
intro 2331
dne 2332
mp 1544 2327 2333
intro 2334
= 5 126
imp 1793 2336
imp 1798 2167
imp 2338 83
imp 2337 2339
mp 2338 890 890
intro 2341
intro 2342
mp 2340 890 2343
intro 2344
dne 2345
= 0 111
imp 2347 83
= 2 126
imp 2349 83
all 2350
imp 2351 83
imp 1450 219
imp 96 2353
spec 209 0 890
spec 2354 111 2355
spec 96 111 890
mp 2352 2356 2357
subst 190 0 111 890 2123
mp 1793 890 2359
intro 2360
mp 2348 2358 2361
mp 1798 2346 2362
mp 2167 2335 2363
intro 2364
mp 1831 890 890
mp 754 2366 890
intro 2367
mp 2160 2365 2368
mp 37 890 2369
intro 2370
gen 2371
mp 756 890 2372
intro 2373
dne 2374
intro 2375
mp 757 890 890
intro 2377
intro 2378
mp 759 890 2379
intro 2380
dne 2381
mp 757 2376 2382
intro 2383
mp 658 890 890
intro 2385
intro 2386
mp 759 890 2387
intro 2388
dne 2389
mp 658 2384 2390
intro 2391
mp 761 890 890
intro 2393
intro 2394
mp 763 890 2395
intro 2396
dne 2397
= 0 17
imp 2399 83
spec 2354 17 2355
mp 1691 2401 1695
subst 190 0 17 890 2123
mp 446 890 2403
intro 2404
mp 2400 2402 2405
mp 452 2398 2406
mp 760 2392 2407
mp 103 890 2408
intro 2409
mp 448 890 890
intro 2411
intro 2412
mp 463 890 2413
intro 2414
dne 2415
mp 446 2416 890
subst 502 1 111 2417 1475
mp 752 890 890
intro 2419
intro 2420
mp 763 890 2421
intro 2422
dne 2423
mp 446 2424 890
subst 608 111 1 2418 2425
mp 103 890 2426
intro 2427
mp 2158 2410 2428
intro 2429
dne 2430
intro 2431
intro 2432
gen 2433
gen 2434
gen 2435
gen 2436
mp 770 2157 2437
intro 2438
imp 692 83
+ 126 1943
+ 17 1945
= 2441 2442
imp 2443 83
all 2444
imp 2445 83
imp 2446 83
all 2447
imp 2448 83
= 587 728
imp 2450 83
all 2451
imp 2452 83
imp 1929 608
imp 2453 2454
imp 2449 2455
+ 111 2002
+ 17 2004
= 2457 2458
imp 2459 83
all 2460
imp 2461 83
imp 2462 83
all 2463
imp 2464 83
imp 1989 103
imp 1972 2466
imp 2465 2467
all 2468
spec 663 126 890
spec 2469 5 2470
spec 2456 1 2471
= 730 1588
imp 2473 83
all 2474
imp 2475 83
imp 2476 83
all 2477
imp 2478 83
+ 277 731
= 1587 2480
imp 2481 83
all 2482
imp 2483 83
imp 2484 83
all 2485
imp 2486 83
+ 728 1945
= 2441 2488
imp 2489 83
all 2490
imp 2491 83
imp 2492 83
all 2493
imp 2494 83
+ 728 1943
= 2496 2442
imp 2497 83
all 2498
imp 2499 83
imp 2500 83
all 2501
imp 2502 83
imp 2503 2449
imp 2495 2504
+ 111 2004
= 2003 2506
imp 2507 83
all 2508
imp 2509 83
imp 2510 83
all 2511
imp 2512 83
= 2003 2458
imp 2514 83
all 2515
imp 2516 83
imp 2517 83
all 2518
imp 2519 83
imp 2465 2520
imp 2513 2521
all 2522
* 2254 5
+ 126 2524
* 2254 1
+ 111 2526
= 2525 2527
imp 2528 83
all 2529
imp 2530 83
imp 2531 83
all 2532
imp 2533 83
+ 111 2524
+ 17 2526
= 2535 2536
imp 2537 83
all 2538
imp 2539 83
imp 2540 83
all 2541
imp 2542 83
= 2525 2536
imp 2544 83
all 2545
imp 2546 83
imp 2547 83
all 2548
imp 2549 83
imp 2543 2550
imp 2534 2551
all 2552
all 2553
spec 400 126 890
spec 2554 5 2555
spec 2523 111 2556
spec 2505 1 2557
imp 1902 1248
= 1930 277
imp 2560 83
all 2561
imp 2562 83
imp 2563 83
imp 1929 2564
imp 2565 83
imp 1908 2566
imp 2567 83
imp 2559 2568
imp 2569 83
+ 17 1943
= 2571 2488
imp 2572 83
all 2573
imp 2574 83
imp 2575 83
all 2576
imp 2577 83
imp 2570 2578
spec 1654 126 1655
spec 2579 5 2580
mp 714 2581 890
mp 2487 2558 2582
+ 277 1945
= 2496 2584
imp 2585 83
all 2586
imp 2587 83
imp 2588 83
all 2589
imp 2590 83
+ 277 1943
= 2592 2442
imp 2593 83
all 2594
imp 2595 83
imp 2596 83
all 2597
imp 2598 83
imp 2599 2503
imp 2591 2600
+ 1644 2002
= 2602 2506
imp 2603 83
all 2604
imp 2605 83
imp 2606 83
all 2607
imp 2608 83
= 2602 2458
imp 2610 83
all 2611
imp 2612 83
imp 2613 83
all 2614
imp 2615 83
imp 2465 2616
imp 2609 2617
all 2618
spec 2554 111 2555
spec 2619 17 2620
spec 2601 1 2621
mp 739 2622 890
+ 17 729
= 2624 732
imp 2625 83
all 2626
imp 2627 83
imp 2628 83
all 2629
imp 2630 83
+ 111 1943
= 2632 2442
imp 2633 83
all 2634
imp 2635 83
imp 2636 83
all 2637
imp 2638 83
+ 111 1945
= 2571 2640
imp 2641 83
all 2642
imp 2643 83
imp 2644 83
all 2645
imp 2646 83
imp 2639 2647
+ 17 2002
= 2649 2506
imp 2650 83
all 2651
imp 2652 83
imp 2653 83
all 2654
imp 2655 83
imp 2465 2656
all 2657
spec 326 126 890
spec 2658 1 2659
spec 2648 17 2660
imp 1902 447
= 1930 126
imp 2663 83
all 2664
imp 2665 83
imp 2666 83
imp 1929 2667
imp 2668 83
imp 1908 2669
imp 2670 83
imp 2662 2671
imp 2672 83
= 2571 2584
imp 2674 83
all 2675
imp 2676 83
imp 2677 83
all 2678
imp 2679 83
imp 2673 2680
spec 1270 126 1271
spec 2681 1 2682
mp 727 2683 890
mp 2631 2661 2684
mp 1602 2623 2685
mp 2479 2583 2686
mp 1595 2472 2687
mp 711 890 890
intro 2689
intro 2690
mp 713 890 2691
intro 2692
dne 2693
= 0 126
imp 2695 83
= 2 277
imp 2697 83
all 2698
imp 2699 83
spec 2354 126 2355
spec 96 126 890
mp 2700 2701 2702
subst 190 0 126 890 2123
mp 692 890 2704
intro 2705
mp 2696 2703 2706
mp 698 2694 2707
mp 702 890 890
intro 2709
intro 2710
mp 709 2708 2711
intro 2712
dne 2713
mp 702 2688 2714
mp 724 890 890
intro 2716
intro 2717
mp 726 890 2718
intro 2719
dne 2720
mp 698 2721 2707
mp 601 890 890
intro 2723
intro 2724
mp 722 2722 2725
intro 2726
dne 2727
mp 601 2715 2728
mp 103 890 2729
intro 2730
mp 715 890 890
intro 2732
intro 2733
mp 726 890 2734
intro 2735
dne 2736
mp 692 2737 890
subst 502 1 17 2738 1475
+ 277 675
+ 126 48
= 2740 2741
imp 2742 83
all 2743
imp 2744 83
imp 2745 83
all 2746
imp 2747 83
imp 2748 2168
imp 2168 2748
imp 2750 83
imp 2749 2751
+ 728 675
= 2753 677
imp 2754 83
all 2755
imp 2756 83
imp 2757 83
all 2758
imp 2759 83
imp 2760 2198
imp 2198 2760
imp 2762 83
imp 2761 2763
imp 2764 83
spec 690 111 890
spec 2765 17 2766
mp 2749 890 890
intro 2768
intro 2769
mp 2752 2767 2770
intro 2771
dne 2772
+ 728 69
+ 277 70
= 2774 2775
imp 2776 83
all 2777
imp 2778 83
imp 2779 83
all 2780
imp 2781 83
subst 2782 126 0 890 890
mp 2748 2773 2783
subst 2198 17 1 2739 2784
mp 694 890 890
intro 2786
intro 2787
mp 713 890 2788
intro 2789
dne 2790
mp 692 2791 890
subst 608 111 1 2785 2792
mp 103 890 2793
intro 2794
mp 2440 2731 2795
intro 2796
dne 2797
intro 2798
mp 740 890 2799
= 1587 732
imp 2801 83
all 2802
imp 2803 83
imp 2804 83
all 2805
imp 2806 83
= 730 1579
imp 2808 83
all 2809
imp 2810 83
imp 2811 83
all 2812
imp 2813 83
= 2496 1946
imp 2815 83
all 2816
imp 2817 83
imp 2818 83
all 2819
imp 2820 83
imp 2449 2503
imp 2821 2822
spec 2619 5 2620
spec 2823 17 2824
= 2571 1946
imp 2826 83
all 2827
imp 2828 83
imp 2829 83
all 2830
imp 2831 83
imp 2449 2832
spec 2658 5 2659
spec 2833 111 2834
mp 2487 2835 2582
mp 2814 2825 2836
refl 5
law 2838
subst 471 5 1 890 2839
subst 2680 1 5 2840 2684
mp 2807 2837 2841
intro 2842
mp 741 2800 2843
intro 2844
intro 2845
intro 2846
gen 2847
gen 2848
gen 2849
gen 2850
gen 2851
mp 751 2439 2852
intro 2853
* 0 17
+ 126 2855
= 2856 1
= 676 1
+ 17 0
add0 17
law 2860
= 676 112
spec 49 1 890
refl 677
law 2864
subst 2862 48 0 2863 2865
subst 2858 2859 17 2861 2866
subst 2857 677 17 2867 890
= 1 2856
+ 111 0
add0 111
law 2871
= 2856 127
spec 49 5 890
refl 676
law 2875
subst 2873 675 0 2874 2876
subst 2857 2870 111 2872 2877
subst 2869 676 111 2878 2876
subst 2198 676 17 2868 2879
mp 2168 890 2880
intro 2881
gen 2882
mp 680 890 2883
intro 2884
dne 2885
mp 37 890 2886
intro 2887
gen 2888
mp 683 890 2889
intro 2890
dne 2891
intro 2892
mp 685 890 2893
+ 126 675
= 2895 677
imp 2896 83
all 2897
imp 2898 83
imp 2899 83
all 2900
imp 2901 83
+ 17 675
= 2903 677
imp 2904 83
all 2905
imp 2906 83
imp 2907 83
all 2908
imp 2909 83
spec 673 0 890
spec 2910 5 2911
subst 2902 5 1 890 2912
intro 2913
mp 686 2894 2914
intro 2915
gen 2916
gen 2917
mp 691 2854 2918
intro 2919
+ 5 2131
+ 5 70
= 2921 2922
imp 2923 83
all 2924
imp 2925 83
spec 670 0 890
+ 1 2127
= 2928 2928
spec 2924 0 890
refl 2928
law 2931
mp 2929 2930 2932
intro 2933
mp 2926 2927 2934
intro 2935
gen 2936
gen 2937
mp 674 2920 2938
intro 2939
imp 872 608
imp 120 2941
spec 213 5 890
spec 2942 1 2943
+ 5 126
= 587 2945
imp 2946 83
all 2947
imp 2948 83
imp 2949 120
imp 395 2950
+ 5 277
= 168 2952
imp 2953 83
all 2954
imp 2955 83
imp 2956 107
imp 1595 2957
all 2958
spec 653 17 890
spec 2959 5 2960
spec 2951 1 2961
mp 314 2962 890
= 112 645
imp 2964 83
all 2965
imp 2966 83
= 127 5
imp 2968 83
all 2969
imp 2970 83
= 587 5
imp 2972 83
all 2973
imp 2974 83
imp 2971 2975
imp 1831 2976
= 566 17
imp 2978 83
all 2979
imp 2980 83
imp 107 1679
imp 2981 2982
all 2983
spec 124 6 890
spec 2984 17 2985
spec 2977 42 2986
mp 658 2987 890
= 25 42
spec 2965 1 890
+ 1 111
= 112 2991
spec 15 17 890
spec 2992 1 2993
mp 2989 2990 2994
intro 2995
mp 2967 2988 2996
mp 649 2963 2997
mp 107 2944 2998
= 7 280
imp 3000 83
all 3001
imp 3002 83
= 168 2945
imp 3004 83
all 3005
imp 3006 83
imp 3007 107
imp 388 3008
spec 2959 1 2960
spec 3009 5 3010
+ 126 281
= 1744 3012
imp 3013 83
all 3014
imp 3015 83
imp 3016 83
all 3017
imp 3018 83
imp 395 3019
= 2624 1579
imp 3021 83
all 3022
imp 3023 83
imp 3024 83
all 3025
imp 3026 83
imp 1595 3027
all 3028
spec 326 17 890
spec 3029 5 3030
spec 3020 1 3031
mp 314 3032 890
mp 323 3011 3033
= 112 280
imp 3035 83
all 3036
imp 3037 83
imp 2971 185
imp 1544 3039
+ 5 17
imp 107 2975
imp 1540 3042
all 3043
spec 124 192 890
spec 3044 17 3045
spec 3040 3041 3046
mp 431 3047 890
= 18 3041
spec 3036 5 890
spec 2992 5 2993
mp 3049 3050 3051
intro 3052
mp 3038 3048 3053
mp 3003 3034 3054
mp 203 2999 3055
intro 3056
intro 3057
intro 3058
gen 3059
gen 3060
gen 3061
mp 664 2940 3062
intro 3063
= 168 17
imp 3065 83
all 3066
imp 3067 83
spec 180 5 890
+ 645 1
= 3070 17
imp 3071 83
all 3072
imp 3073 83
= 587 276
imp 3075 83
all 3076
imp 3077 83
+ 276 1
= 3079 5
imp 3080 83
all 3081
imp 3082 83
imp 3083 2975
imp 3078 3084
spec 2984 42 2985
spec 3085 5 3086
mp 649 3087 890
imp 185 3083
imp 388 3089
+ 17 277
+ 3091 1
= 3092 5
imp 3093 83
all 3094
imp 3095 83
imp 185 3096
imp 1595 3097
all 3098
spec 361 17 890
spec 3099 1 3100
spec 3090 5 3101
mp 323 3102 3033
imp 120 83
imp 3104 431
spec 563 5 890
spec 3105 1 3106
mp 199 3107 890
mp 480 3103 3108
mp 3074 3088 3109
mp 3068 3069 3110
intro 3111
dne 3112
intro 3113
intro 3114
gen 3115
gen 3116
gen 3117
mp 654 3064 3118
intro 3119
+ 147 1
= 3121 126
imp 3122 83
imp 533 3123
imp 3124 83
imp 3125 83
all 3126
imp 3127 83
imp 452 3128
imp 3129 83
imp 1774 3130
imp 3131 83
imp 3132 83
all 3133
= 432 277
imp 3135 83
imp 431 3136
imp 3137 83
imp 3138 83
all 3139
imp 3140 83
imp 476 3141
imp 3142 83
imp 552 3143
imp 3144 83
imp 3145 83
all 3146
imp 3147 83
spec 560 17 890
spec 3148 5 3149
= 305 1757
imp 3151 83
all 3152
imp 3153 83
imp 3154 83
all 3155
imp 3156 83
spec 3155 1 890
+ 111 2131
= 2922 3159
spec 635 0 890
= 264 1
+ 147 17
= 3163 1
* 111 0
+ 126 3165
= 1 3166
= 3166 1
= 3166 127
mul0 17
law 3170
refl 3159
law 3172
subst 3169 2131 0 3171 3173
subst 3168 2870 111 2872 3174
subst 3167 3159 111 3175 3173
= 146 277
imp 3177 83
imp 601 3178
imp 3179 83
imp 3180 83
all 3181
imp 3182 83
imp 1798 3183
imp 3184 83
imp 2099 3185
imp 3186 83
imp 1793 1248
= 1799 277
imp 3189 83
all 3190
imp 3191 83
imp 3192 83
imp 533 3193
imp 3194 83
imp 1798 3195
imp 3196 83
imp 3188 3197
imp 3198 83
imp 3199 3122
imp 3187 3200
imp 692 470
+ 2187 1
= 3203 728
imp 3204 83
imp 1929 3205
imp 3206 83
imp 3207 83
all 3208
imp 3209 83
imp 698 3210
imp 3211 83
imp 3202 3212
imp 3213 83
imp 692 1631
= 716 728
imp 3216 83
all 3217
imp 3218 83
imp 3219 83
imp 601 3220
imp 3221 83
imp 698 3222
imp 3223 83
imp 3215 3224
imp 3225 83
imp 3226 603
imp 3214 3227
all 3228
= 535 1644
imp 3230 83
imp 533 3231
imp 3232 83
imp 3233 83
all 3234
imp 3235 83
imp 452 3236
imp 3237 83
imp 529 3238
imp 3239 83
= 1 728
imp 446 3241
= 453 1644
imp 3243 83
all 3244
imp 3245 83
imp 3246 83
imp 431 3247
imp 3248 83
imp 452 3249
imp 3250 83
imp 3242 3251
imp 3252 83
= 432 728
imp 3253 3254
imp 3240 3255
all 3256
all 3257
spec 631 111 890
spec 3258 17 3259
spec 3229 1 3260
spec 3201 5 3261
mp 3132 3262 890
mp 764 3263 890
subst 3164 111 3159 3176 3264
* 1 17
+ 3266 5
= 1 3163
= 3163 42
* 1 111
= 241 3270
spec 66 17 890
spec 3271 1 3272
refl 481
law 3274
subst 3269 70 3266 3273 3275
subst 3268 481 3267 3276 3275
+ 5 3266
spec 15 5 890
spec 2989 3266 3279
= 264 25
refl 2922
law 3282
subst 3281 70 3266 3273 3283
subst 3162 3278 3267 3280 3284
subst 3162 3267 481 3277 3285
subst 3162 481 3159 3265 3286
mp 3160 3161 3287
intro 3288
mp 637 3158 3289
intro 3290
mp 3157 890 3291
intro 3292
gen 3293
mp 3134 3150 3294
intro 3295
dne 3296
intro 3297
gen 3298
gen 3299
gen 3300
mp 644 3120 3301
intro 3302
imp 1793 446
+ 592 1
= 3305 277
imp 3306 83
imp 601 3307
imp 3308 83
imp 3309 83
all 3310
imp 3311 83
imp 1798 3312
imp 3313 83
imp 3304 3314
imp 3315 83
imp 3199 539
imp 3316 3317
imp 1798 3318
imp 3226 606
imp 3214 3320
imp 698 3321
all 3322
imp 3254 83
imp 431 3324
imp 3325 83
imp 3253 3326
imp 3240 3327
imp 452 3328
all 3329
all 3330
spec 625 111 890
spec 3331 17 3332
spec 3323 5 3333
spec 3319 1 3334
mp 452 3335 2406
mp 546 3336 890
mp 464 3337 890
mp 433 890 890
intro 3339
intro 3340
mp 435 3338 3341
intro 3342
dne 3343
mp 433 890 3344
intro 3345
+ 534 5
= 3347 1
spec 3 1 890
= 3347 13
= 534 1
= 534 3266
refl 69
law 3353
subst 3352 17 0 890 3354
subst 3351 675 0 2874 3355
refl 432
law 3357
subst 3350 69 0 3356 3358
subst 3348 2 1 3349 3359
subst 3348 1 111 2417 3360
mp 433 890 3361
intro 3362
mp 2158 3346 3363
intro 3364
dne 3365
intro 3366
intro 3367
gen 3368
gen 3369
gen 3370
gen 3371
mp 632 3303 3372
intro 3373
mp 543 890 890
intro 3375
intro 3376
mp 545 890 3377
intro 3378
dne 3379
mp 452 3380 890
= 3347 126
imp 3382 83
imp 1544 3383
imp 3384 83
* 277 126
+ 3386 1
= 3387 728
imp 3388 83
imp 1929 3389
imp 3390 83
= 111 1
= 5 17
imp 3393 83
imp 3392 3394
+ 592 5
= 3396 277
imp 3397 83
imp 702 3398
imp 3399 83
+ 3386 17
= 3401 728
imp 3402 83
imp 2453 3403
imp 3404 83
imp 2197 2249
imp 3405 3406
= 566 1644
imp 3408 83
all 3409
imp 3410 83
* 728 277
+ 3412 111
= 3413 1644
imp 3414 83
imp 3411 3415
imp 3416 83
= 277 5
imp 3392 83
imp 3418 3419
imp 3420 83
imp 2220 3421
imp 3417 3422
all 3423
* 1644 728
+ 3425 17
= 3426 1942
imp 3427 83
imp 2231 3428
imp 3429 83
= 728 5
imp 3431 609
imp 3432 83
imp 2246 3433
imp 3430 3434
all 3435
all 3436
spec 2278 111 2295
spec 3437 5 3438
spec 3424 1 3439
spec 3407 17 3440
mp 3400 3441 890
mp 2170 3442 890
mp 3393 890 890
intro 3444
intro 3445
mp 3395 3443 3446
intro 3447
dne 3448
subst 3391 5 17 3449 890
intro 3450
mp 2170 3451 2311
mp 597 890 3452
intro 3453
gen 3454
mp 2163 890 3455
intro 3456
dne 3457
intro 3458
mp 2164 3459 2325
intro 3460
mp 1544 3461 2333
intro 3462
mp 1798 2346 890
mp 2167 3463 3464
intro 3465
mp 536 890 890
intro 3467
intro 3468
mp 538 890 3469
intro 3470
dne 3471
mp 536 3466 3472
intro 3473
mp 533 890 890
intro 3475
intro 3476
mp 538 890 3477
intro 3478
dne 3479
mp 533 3474 3480
intro 3481
mp 539 3482 890
mp 3385 890 3483
intro 3484
gen 3485
mp 541 3381 3486
intro 3487
dne 3488
intro 3489
intro 3490
intro 3491
gen 3492
gen 3493
gen 3494
gen 3495
mp 626 3374 3496
intro 3497
= 277 192
imp 3499 83
all 3500
spec 402 126 890
spec 1681 126 1686
mp 1671 3503 1696
intro 2309
intro 3505
mp 596 890 3506
intro 3507
dne 3508
mp 591 3504 3509
mp 698 3502 3510
= 126 17
imp 607 83
imp 3512 3513
imp 3514 83
= 566 6
imp 3516 83
all 3517
imp 3518 83
* 192 126
+ 3520 111
= 3521 728
imp 3522 83
imp 3519 3523
imp 3524 83
* 192 17
+ 3526 5
= 3527 728
imp 3528 83
imp 172 3529
imp 3530 83
= 112 277
imp 3532 83
all 3533
imp 3534 83
+ 277 1
= 3536 111
imp 3537 83
all 3538
imp 3539 83
+ 728 1
= 3541 5
imp 3542 83
all 3543
imp 3544 83
= 8 728
imp 3546 83
all 3547
imp 3548 83
imp 3549 2221
imp 3545 3550
spec 213 126 890
spec 3551 17 3552
= 587 167
imp 3554 83
all 3555
imp 3556 83
* 6 111
+ 3558 17
= 3559 1644
+ 58 126
= 3561 1644
= 8 126
imp 3563 83
all 3564
imp 3565 83
imp 3562 3566
imp 3560 3567
imp 3557 3568
= 566 409
imp 3570 83
all 3571
imp 3572 83
* 167 5
+ 3574 111
= 3575 1942
* 167 1
+ 3577 277
= 3578 1942
imp 3579 203
imp 3576 3580
imp 3573 3581
all 3582
= 2182 565
imp 3584 83
all 3585
imp 3586 83
* 409 5
+ 3588 126
= 3589 2254
+ 414 17
= 3591 2254
imp 3592 203
imp 3590 3593
imp 3587 3594
all 3595
all 3596
= 573 2279
= 576 2279
imp 3599 203
imp 3598 3600
imp 571 3601
all 3602
all 3603
all 3604
v n11
= 573 3606
= 576 3606
imp 3608 203
imp 3607 3609
imp 571 3610
all 3611
all 3612
all 3613
all 3614
spec 585 728 890
spec 3615 1 3616
spec 3605 5 3617
spec 3597 111 3618
spec 3583 17 3619
spec 3569 126 3620
mp 172 3621 890
mp 3528 3622 890
mp 3522 3623 890
mp 3540 3553 3624
= 2182 167
imp 3626 83
all 3627
imp 3628 83
* 6 277
+ 3630 126
= 3631 1644
+ 58 17
= 3633 1644
imp 3634 3549
imp 3632 3635
imp 3629 3636
= 2205 409
imp 3638 83
all 3639
imp 3640 83
+ 3574 277
= 3642 1942
+ 3577 111
= 3644 1942
imp 3645 203
imp 3643 3646
imp 3641 3647
all 3648
s 1644
+ 3650 1
= 3651 565
imp 3652 83
all 3653
imp 3654 83
+ 3588 728
= 3656 2254
imp 3657 3593
imp 3655 3658
all 3659
all 3660
spec 3605 111 3617
spec 3661 5 3662
spec 3649 126 3663
spec 3637 17 3664
mp 3519 3665 890
mp 3522 3666 890
mp 3528 3667 890
mp 3535 3625 3668
mp 3512 890 3669
+ 3520 5
= 3521 3671
+ 1 126
= 3673 42
imp 3674 3512
+ 1 277
= 3676 13
imp 3677 3418
all 3678
spec 46 111 890
spec 3679 5 3680
spec 3675 3520 3681
= 3631 1
= 1644 1
= 3559 3633
refl 126
law 3686
subst 1631 126 17 3669 3687
refl 3527
law 3689
subst 3685 17 126 3688 3690
= 1 3559
subst 3692 3527 728 890 3690
subst 3684 3527 3671 3691 3693
subst 3683 728 3671 3694 890
mp 3672 3682 3695
mp 607 3670 3696
intro 3697
intro 3698
mp 3528 890 890
intro 3700
intro 3701
mp 3530 890 3702
intro 3703
dne 3704
mp 3528 3699 3705
intro 3706
mp 172 890 890
intro 3708
intro 3709
mp 3530 890 3710
intro 3711
dne 3712
mp 172 3707 3713
intro 3714
+ 3270 17
= 3716 1644
imp 3717 83
imp 2975 3718
imp 3719 83
subst 3720 277 192 890 890
mp 3531 3715 3721
intro 3722
mp 3522 890 890
intro 3724
intro 3725
mp 3524 890 3726
intro 3727
dne 3728
mp 3522 3723 3729
intro 3730
mp 3519 890 890
intro 3732
intro 3733
mp 3524 890 3734
intro 3735
dne 3736
mp 3519 3731 3737
intro 3738
= 2182 5
imp 3740 83
all 3741
imp 3742 83
* 1 277
+ 3744 126
= 3745 1644
imp 3746 83
imp 3743 3747
imp 3748 83
subst 3749 277 192 890 890
mp 3525 3739 3750
mp 3515 890 3751
intro 3752
gen 3753
mp 3501 3511 3754
intro 3755
dne 3756
intro 3757
intro 3758
gen 3759
gen 3760
gen 3761
gen 3762
gen 3763
gen 3764
mp 619 3498 3765
intro 3766
* 567 17
+ 3768 126
s 3769
+ 3770 1
= 3771 3769
imp 3772 83
all 3773
imp 3774 83
spec 180 573 890
* 567 5
+ 3777 111
+ 3778 1
= 3779 3769
imp 3780 83
all 3781
imp 3782 83
= 3771 3778
imp 3784 83
all 3785
imp 3786 83
* 2204 111
+ 3788 277
s 3789
+ 3790 1
* 2204 17
+ 3792 126
= 3791 3793
imp 3794 83
all 3795
imp 3796 83
+ 3793 1
= 3798 5
imp 3799 83
all 3800
imp 3801 83
= 3791 5
imp 3803 83
all 3804
imp 3805 83
imp 3802 3806
imp 3797 3807
* 3650 126
+ 3809 728
s 3810
+ 3811 1
= 3812 17
imp 3813 83
all 3814
imp 3815 83
= 3812 5
imp 3817 83
all 3818
imp 3819 83
imp 107 3820
imp 3816 3821
all 3822
s 573
spec 124 3824 890
spec 3823 576 3825
spec 3808 573 3826
+ 3768 567
+ 3828 1
= 3829 3778
imp 3830 83
all 3831
imp 3832 83
= 3771 3828
imp 3834 83
all 3835
imp 3836 83
+ 3788 2204
= 3791 3838
imp 3839 83
all 3840
imp 3841 83
+ 3838 1
= 3843 5
imp 3844 83
all 3845
imp 3846 83
imp 3847 3806
imp 3842 3848
+ 572 565
spec 3823 3850 3825
spec 3849 576 3851
+ 3768 565
+ 3853 1
= 3854 3828
imp 3855 83
all 3856
imp 3857 83
= 3771 3853
imp 3859 83
all 3860
imp 3861 83
+ 3788 567
= 3791 3863
imp 3864 83
all 3865
imp 3866 83
+ 3863 1
= 3868 5
imp 3869 83
all 3870
imp 3871 83
imp 3872 3806
imp 3867 3873
+ 572 409
spec 3823 3875 3825
spec 3874 3850 3876
= 3824 3875
= 3770 1
imp 3879 3806
spec 109 3824 890
spec 3880 3875 3881
= 1 3853
addS 572 111
law 3884
refl 3875
law 3886
subst 3883 3875 3824 3885 3887
mp 3878 3882 3888
mp 3862 3877 3889
+ 3768 1
= 3891 3768
imp 3892 83
all 3893
imp 3894 83
+ 3788 1
= 3896 3788
imp 3897 83
all 3898
imp 3899 83
+ 3788 5
= 3868 3901
imp 3902 83
all 3903
imp 3904 83
imp 3743 3905
imp 3900 3906
+ 3809 1
= 3908 3809
imp 3909 83
all 3910
imp 3911 83
+ 3809 17
+ 3913 1
+ 3809 5
= 3914 3915
imp 3916 83
all 3917
imp 3918 83
imp 107 3919
imp 3912 3920
all 3921
s 1942
* 3923 277
+ 3924 1
= 3925 111
imp 3926 83
all 3927
imp 3928 83
+ 3924 17
+ 3930 1
= 3931 134
imp 3932 83
all 3933
imp 3934 83
imp 107 3935
imp 3929 3936
all 3937
all 3938
spec 143 572 890
spec 3939 572 3940
spec 3922 409 3941
spec 3907 565 3942
spec 91 572 890
mp 3895 3943 3944
mp 571 3945 890
mp 3858 3890 3946
mp 3837 3852 3947
+ 3777 1
= 3949 3778
imp 3950 83
all 3951
imp 3952 83
= 3829 3777
imp 3954 83
all 3955
imp 3956 83
= 3843 3792
imp 3958 83
all 3959
imp 3960 83
+ 3792 1
= 3962 5
imp 3963 83
all 3964
imp 3965 83
imp 3966 3847
imp 3961 3967
+ 3809 3650
+ 3969 1
= 3970 17
imp 3971 83
all 3972
imp 3973 83
= 3970 5
imp 3975 83
all 3976
imp 3977 83
imp 107 3978
imp 3974 3979
all 3980
spec 124 3850 890
spec 3981 575 3982
spec 3968 576 3983
* 567 167
+ 3985 1
= 3986 3777
imp 3987 83
all 3988
imp 3989 83
= 3829 3985
imp 3991 83
all 3992
imp 3993 83
* 2204 409
= 3843 3995
imp 3996 83
all 3997
imp 3998 83
+ 3995 1
= 4000 5
imp 4001 83
all 4002
imp 4003 83
imp 4004 3847
imp 3999 4005
* 565 6
spec 3981 4007 3982
spec 4006 575 4008
= 3850 4007
= 3828 1
imp 4011 3847
spec 109 3850 890
spec 4012 4007 4013
= 1 3985
mulS 565 5
law 4016
refl 4007
law 4018
subst 4015 4007 3850 4017 4019
mp 4010 4014 4020
mp 3994 4009 4021
= 2182 567
imp 4023 83
all 4024
imp 4025 83
= 2205 2204
imp 4027 83
all 4028
imp 4029 83
* 2204 5
= 4000 4031
imp 4032 83
all 4033
imp 4034 83
imp 2975 4035
imp 4030 4036
= 3651 3650
imp 4038 83
all 4039
imp 4040 83
* 3650 17
+ 4042 1
* 3650 5
= 4043 4044
imp 4045 83
all 4046
imp 4047 83
imp 107 4048
imp 4041 4049
all 4050
+ 3923 1
= 4052 111
imp 4053 83
all 4054
imp 4055 83
* 3923 17
+ 4057 1
= 4058 147
imp 4059 83
all 4060
imp 4061 83
imp 107 4062
imp 4056 4063
all 4064
all 4065
spec 156 565 890
spec 4066 565 4067
spec 4051 6 4068
spec 4037 1 4069
spec 91 565 890
mp 4026 4070 4071
mp 185 4072 890
mp 3990 4022 4073
mp 3957 3984 4074
= 576 576
spec 3951 17 890
refl 576
law 4078
mp 4076 4077 4079
intro 4080
mp 3953 4075 4081
mp 3833 3948 4082
mp 3787 3827 4083
= 576 573
= 3778 1
imp 4086 3802
spec 109 576 890
spec 4087 573 4088
= 1 3769
refl 573
law 4091
subst 4090 573 277 890 4092
subst 4086 277 573 4093 890
mp 4085 4089 4094
mp 3783 4084 4095
mp 3775 3776 4096
intro 4097
imp 203 83
spec 563 1 890
spec 562 5 4100
mp 4099 4101 890
mp 185 4098 4102
intro 4103
dne 4104
intro 4105
intro 4106
intro 4107
gen 4108
gen 4109
gen 4110
gen 4111
gen 4112
gen 4113
mp 586 3767 4114
intro 4115
imp 502 83
spec 209 1 890
spec 208 5 4118
imp 3104 872
spec 205 5 890
spec 4120 1 4121
mp 199 4122 890
mp 203 4119 4123
imp 608 120
spec 109 5 890
spec 4125 1 4126
subst 502 1 5 890 1475
mp 103 4127 4128
mp 107 890 4129
intro 4130
mp 4117 4124 4131
intro 4132
gen 4133
gen 4134
mp 564 4116 4135
intro 4136
= 432 126
imp 4138 83
imp 431 4139
imp 4140 83
imp 4141 83
all 4142
imp 4143 83
imp 4144 83
all 4145
imp 4146 83
imp 219 4147
spec 444 5 890
spec 4148 1 4149
spec 2354 1 2355
spec 96 1 890
mp 96 4151 4152
subst 190 0 1 890 2123
mp 190 890 4154
intro 4155
mp 1450 4153 4156
mp 219 4150 4157
imp 3134 83
imp 606 83
all 4160
imp 4161 83
imp 1798 4162
imp 4163 83
imp 1794 4164
imp 4165 83
imp 4166 83
all 4167
imp 4168 83
spec 4167 5 890
imp 539 3316
imp 606 3214
all 4172
imp 3326 3240
all 4174
all 4175
spec 550 111 890
spec 4176 17 4177
spec 4173 5 4178
spec 4171 1 4179
mp 436 4180 890
mp 546 4170 4181
intro 4182
mp 4169 890 4183
intro 4184
gen 4185
mp 438 890 4186
intro 4187
dne 4188
mp 4159 890 4189
intro 4190
gen 4191
mp 441 4158 4192
intro 4193
dne 4194
mp 559 890 4195
intro 4196
imp 190 2072
+ 2127 1
= 4199 17
imp 4200 83
imp 480 4201
imp 4202 83
imp 4203 83
all 4204
imp 4205 83
imp 219 4206
imp 4207 83
imp 4198 4208
imp 4209 83
spec 557 0 890
mp 4198 890 2124
spec 1451 1 1452
mp 219 4213 890
subst 502 1 0 890 1475
mp 1449 4214 4215
intro 4216
dne 4217
intro 4218
mp 4207 4212 4219
intro 4220
mp 4210 4211 4221
intro 4222
mp 559 890 4223
intro 4224
mp 191 4197 4225
intro 4226
dne 4227
gen 4228
gen 4229
mp 561 4137 4230
intro 4231
spec 1451 17 1452
= 215 167
imp 4234 83
all 4235
imp 4236 83
imp 185 219
imp 4237 4238
spec 1684 192 1685
spec 4239 17 4240
spec 1692 1 1693
mp 96 4242 4152
mp 407 4241 4243
mp 431 890 890
intro 4245
intro 4246
mp 435 890 4247
intro 4248
dne 4249
mp 431 4244 4250
mp 452 4233 4251
refl 17
law 4253
subst 447 17 0 890 4254
mp 2399 4252 4255
intro 4256
dne 4257
intro 4258
mp 529 890 4259
spec 540 1 890
mp 436 4261 890
intro 4262
intro 4263
mp 543 4260 4264
intro 4265
intro 4266
gen 4267
gen 4268
gen 4269
gen 4270
mp 551 4232 4271
intro 4272
= 8 51
imp 4274 83
all 4275
imp 4276 83
spec 213 1 890
spec 212 51 4278
spec 499 1 890
spec 498 51 4280
mp 520 890 890
intro 4282
intro 4283
mp 522 890 4284
intro 4285
dne 4286
spec 407 51 890
mp 507 4287 4288
mp 511 890 890
intro 4290
intro 4291
mp 518 4289 4292
intro 4293
dne 4294
mp 511 4281 4295
mp 4277 4279 4296
mp 219 4297 4157
intro 4298
intro 4299
gen 4300
gen 4301
mp 528 4273 4302
intro 4303
+ 17 51
+ 4305 1
= 4306 879
imp 4307 83
all 4308
imp 4309 83
+ 126 5
+ 4311 1
= 4312 18
imp 4313 83
all 4314
imp 4315 83
= 127 17
imp 4317 83
all 4318
imp 4319 83
imp 4316 4320
all 4321
spec 165 5 890
spec 4322 1 4323
spec 163 51 4324
= 168 879
imp 4326 83
all 4327
imp 4328 83
= 4306 167
imp 4330 83
all 4331
imp 4332 83
+ 111 51
+ 4334 1
= 4335 409
imp 4336 83
all 4337
imp 4338 83
= 4335 5
imp 4340 83
all 4341
imp 4342 83
imp 2975 4343
imp 4339 4344
+ 126 51
+ 4346 1
= 4347 17
imp 4348 83
all 4349
imp 4350 83
= 4347 5
imp 4352 83
all 4353
imp 4354 83
imp 107 4355
imp 4351 4356
all 4357
spec 124 879 890
spec 4358 6 4359
spec 4345 874 4360
= 879 6
= 4305 1
imp 4363 4343
spec 109 879 890
spec 4364 6 4365
= 1 167
= 167 1
spec 2989 51 3279
= 1 4305
+ 5 0
s 4371
s 2859
= 4373 192
add0 5
law 4375
refl 4372
law 4377
subst 4374 4371 5 4376 4378
addS 5 0
law 4380
subst 4363 4372 6 4379 4381
refl 879
law 4383
subst 4370 879 6 4382 4384
subst 4368 879 884 4369 4385
refl 6
law 4387
subst 4367 6 884 4386 4388
subst 4363 884 6 4389 4369
mp 4362 4366 4390
mp 4333 4361 4391
= 7 879
imp 4393 83
all 4394
imp 4395 83
imp 185 2975
imp 3557 4397
spec 2984 192 2985
spec 4398 874 4399
mp 172 4400 890
= 192 874
= 6 1
imp 4403 185
spec 109 192 890
spec 4404 874 4405
= 1 879
refl 874
law 4408
subst 4407 874 215 892 4409
= 879 1
s 2137
= 4372 192
add0 1
law 4414
refl 4412
law 4416
subst 4413 2137 1 4415 4417
addS 1 0
law 4419
subst 4411 4412 192 4418 4420
subst 4407 874 192 4421 4409
subst 4403 874 215 892 4422
subst 4403 215 874 4410 4423
mp 4402 4406 4424
mp 4396 4401 4425
mp 4329 4392 4426
mp 4310 4325 4427
intro 4428
gen 4429
gen 4430
mp 500 4304 4431
intro 4432
imp 464 83
all 4434
imp 4435 83
imp 3199 83
all 4437
imp 4438 83
spec 4437 1 890
imp 539 3199
imp 606 3226
all 4442
imp 3326 3253
all 4444
all 4445
spec 468 111 890
spec 4446 17 4447
spec 4443 5 4448
spec 4441 1 4449
mp 436 4450 890
mp 464 4440 4451
intro 4452
mp 4439 890 4453
intro 4454
gen 4455
mp 438 890 4456
intro 4457
dne 4458
mp 4436 890 4459
intro 4460
gen 4461
mp 441 4158 4462
intro 4463
dne 4464
mp 495 890 4465
intro 4466
= 5 5
imp 190 4468
+ 59 17
= 4470 17
imp 4471 83
all 4472
imp 4473 83
imp 4474 83
imp 185 4475
imp 4476 83
imp 219 4477
imp 4478 83
imp 4469 4479
imp 4480 83
spec 493 5 890
intro 2839
mp 4469 890 4483
mp 4478 4484 4219
intro 4485
mp 4481 4482 4486
intro 4487
mp 495 890 4488
intro 4489
mp 191 4467 4490
intro 4491
dne 4492
gen 4493
gen 4494
mp 497 4433 4495
intro 4496
mp 448 890 4259
mp 431 890 4250
spec 455 5 890
mp 435 890 3341
intro 4501
dne 4502
mp 433 4500 4503
intro 4504
mp 457 4499 4505
intro 4506
intro 4507
mp 461 4498 4508
intro 4509
intro 4510
gen 4511
gen 4512
gen 4513
gen 4514
mp 469 4497 4515
intro 4516
spec 402 1 890
mp 219 4518 890
imp 3128 83
all 4520
imp 4521 83
imp 3141 83
all 4523
imp 4524 83
subst 471 5 192 890 2839
= 7 167
imp 4527 83
all 4528
imp 4529 83
+ 3577 5
= 4531 126
imp 4532 83
all 4533
imp 4534 83
imp 4535 83
imp 4530 4536
imp 4537 83
imp 4538 83
all 4539
spec 426 1 890
spec 425 17 4541
= 7 565
imp 4543 83
all 4544
imp 4545 83
+ 3588 1
= 4547 277
imp 4548 83
imp 4546 4549
imp 4550 83
imp 4551 83
all 4552
imp 4553 83
imp 4554 83
all 4555
imp 4556 83
= 7 567
imp 4558 83
all 4559
imp 4560 83
+ 572 1
= 4562 728
imp 4563 83
imp 4561 4564
imp 4565 83
imp 4566 83
all 4567
imp 4568 83
imp 4569 83
all 4570
imp 4571 83
spec 4570 1 890
= 168 409
imp 4574 83
all 4575
imp 4576 83
imp 4577 4533
imp 4578 83
spec 4552 5 890
mp 4577 890 890
mp 4532 4581 890
intro 4582
mp 4579 4580 4583
intro 4584
mp 4554 4573 4585
intro 4586
mp 4572 890 4587
intro 4588
gen 4589
mp 4534 890 4590
intro 4591
dne 4592
intro 4593
mp 4535 890 890
intro 4595
intro 4596
mp 4537 890 4597
intro 4598
dne 4599
mp 4535 4594 4600
intro 4601
mp 4530 890 890
intro 4603
intro 4604
mp 4537 890 4605
intro 4606
dne 4607
mp 4530 4602 4608
intro 4609
mp 4538 4610 890
mp 4557 890 4611
intro 4612
gen 4613
mp 4540 4542 4614
intro 4615
dne 4616
subst 4525 192 5 4526 4617
mp 4522 890 4618
intro 4619
gen 4620
mp 195 4519 4621
intro 4622
dne 4623
intro 4624
gen 4625
gen 4626
mp 445 4517 4627
intro 4628
= 415 167
imp 4630 83
all 4631
imp 4632 83
imp 4633 83
imp 413 4634
imp 4635 83
imp 4636 83
all 4637
imp 4638 83
imp 425 4639
all 4640
= 4531 0
imp 4642 83
all 4643
imp 4644 83
imp 4645 83
imp 4530 4646
imp 4647 83
imp 4648 83
all 4649
imp 4650 83
ind 425
+ 58 0
= 4653 0
imp 4654 83
all 4655
imp 4656 83
imp 4657 83
imp 407 4658
imp 4659 83
spec 4649 0 890
spec 407 1 890
mp 407 890 4662
* 192 0
+ 4664 0
= 4665 0
spec 4655 0 890
* 6 0
+ 4668 0
= 4669 1
mul0 192
law 4671
add0 4664
law 4673
subst 4670 4664 0 4672 4674
mp 4666 4667 4675
intro 4676
mp 4657 4663 4677
intro 4678
mp 4660 4661 4679
intro 4680
mp 4651 4652 4681
+ 575 5
= 4683 409
imp 4684 83
all 4685
imp 4686 83
imp 4687 83
imp 4546 4688
imp 4689 83
imp 4690 83
all 4691
imp 4692 83
mp 419 890 890
intro 4694
intro 4695
mp 421 890 4696
intro 4697
dne 4698
* 567 1
+ 4700 5
= 4701 565
imp 4702 83
all 4703
imp 4704 83
imp 4705 83
imp 4561 4706
imp 4707 83
imp 4708 83
all 4709
imp 4710 83
= 6 409
imp 4712 83
s 167
+ 4714 1
= 4715 565
imp 4716 83
all 4717
imp 4718 83
+ 575 167
= 4720 409
imp 4721 83
all 4722
imp 4723 83
imp 4724 83
imp 4719 4725
imp 4726 83
spec 4709 6 890
= 168 565
imp 4729 83
all 4730
imp 4731 83
imp 4368 83
s 409
+ 4734 1
= 4735 5
imp 4736 83
all 4737
imp 4738 83
imp 4733 4739
imp 2975 4740
spec 209 6 890
spec 4741 409 4742
mp 4732 4743 890
mp 4713 4744 890
mp 4719 890 4745
+ 414 6
= 4747 167
spec 4722 1 890
+ 572 167
= 4750 1
s 415
+ 572 17
s 4753
= 4754 192
refl 4752
law 4756
subst 4755 415 17 890 4757
addS 414 5
law 4759
subst 4751 4752 167 4758 4760
mp 4748 4749 4761
intro 4762
mp 4724 4746 4763
intro 4764
mp 4727 4728 4765
intro 4766
mp 4711 890 4767
intro 4768
+ 575 0
= 4770 409
imp 4771 83
all 4772
imp 4773 83
imp 4774 83
imp 1675 4775
imp 4776 83
spec 4709 0 890
spec 407 111 890
mp 1675 890 4779
* 409 192
+ 4781 0
= 4782 167
spec 4772 192 890
+ 4007 0
= 4785 1
+ 414 409
= 3850 1
+ 64 1
+ 64 167
= 4789 4790
= 1 565
subst 4367 6 409 890 4388
refl 409
law 4794
subst 4792 409 6 4793 4795
+ 58 6
refl 4797
law 4798
subst 4791 6 409 4796 4799
subst 4788 4747 167 4761 4800
mulS 409 1
law 4802
add0 4781
law 4804
subst 4786 4781 4787 4803 4805
subst 4786 4787 167 4801 4806
mp 4783 4784 4807
intro 4808
mp 4774 4780 4809
intro 4810
mp 4777 4778 4811
intro 4812
mp 4711 890 4813
intro 4814
mp 4713 4769 4815
intro 4816
dne 4817
mp 4711 890 4818
intro 4819
gen 4820
mp 418 4699 4821
intro 4822
dne 4823
intro 4824
mp 413 890 890
intro 4826
intro 4827
mp 421 890 4828
intro 4829
dne 4830
mp 413 4825 4831
mp 4693 890 4832
intro 4833
gen 4834
mp 424 890 4835
intro 4836
dne 4837
intro 4838
gen 4839
mp 4641 4682 4840
gen 4841
mp 427 4629 4842
intro 4843
gen 4243
mp 408 4844 4845
intro 4846
spec 197 1 890
mp 191 4848 4217
intro 4849
gen 4850
mp 403 4847 4851
intro 4852
= 2592 1946
imp 4854 83
all 4855
imp 4856 83
imp 4857 83
all 4858
+ 277 2004
= 2602 4860
imp 4861 83
all 4862
imp 4863 83
imp 4864 83
all 4865
imp 4866 83
+ 1942 2524
+ 728 2526
= 4868 4869
imp 4870 83
all 4871
imp 4872 83
imp 4873 83
all 4874
imp 4875 83
* 1942 132
+ 1644 4877
= 4878 4860
imp 4879 83
all 4880
imp 4881 83
spec 4874 134 890
* 1644 134
+ 728 4884
* 1644 25
+ 126 4886
= 4885 4887
spec 4880 25 890
= 4878 1
* 1644 111
+ 728 4891
+ 4892 1943
* 1942 126
+ 1644 4894
* 1942 17
+ 4895 4896
= 4897 1
* 1644 17
+ 277 4899
+ 4900 1943
+ 728 2259
+ 4902 4896
= 4903 1
+ 2592 4899
+ 728 4896
+ 4906 2259
= 4907 1
+ 1946 4899
+ 2003 2259
= 4910 1
* 1 1644
* 17 1644
+ 4913 126
+ 4912 4914
* 1942 134
+ 277 4916
= 1 4917
= 4917 1
+ 4912 4913
+ 126 4920
* 5 1942
* 111 1942
+ 4922 4923
+ 277 4924
= 4925 1
+ 126 4913
+ 4912 4927
+ 277 4923
+ 4922 4929
+ 4922 1
= 4930 4931
= 3536 3676
spec 15 126 890
spec 4933 4913 4934
refl 4928
law 4936
subst 4932 4927 4914 4935 4937
+ 277 4931
+ 4922 3536
= 4939 4940
+ 728 8
+ 5 3541
= 4942 4943
all 4944
spec 34 126 890
spec 4945 4912 4946
spec 4941 4913 4947
subst 4926 4928 4915 4938 4948
= 4917 3536
= 4916 1
* 1644 42
* 1942 645
= 4953 1
+ 1945 4899
+ 2002 2259
= 4956 1
+ 4912 4899
+ 4922 2259
= 4959 4931
* 1 1942
= 2004 4961
spec 66 1644 890
spec 4962 17 4963
refl 4958
law 4965
subst 4960 4899 4913 4964 4966
+ 1 2259
= 4956 4968
spec 4962 1 4963
refl 4955
law 4971
subst 4969 1945 4912 4970 4972
subst 4957 4958 4920 4967 4973
* 1942 8
+ 2002 2004
= 4975 4976
* 2254 8
+ 2524 2526
= 4978 4979
all 4980
spec 74 1644 890
spec 4981 1 4982
spec 4977 17 4983
subst 4954 4955 4920 4974 4984
= 4916 2004
refl 4886
law 4987
subst 4986 25 42 2994 4988
subst 4951 4952 4920 4985 4989
refl 4887
law 4991
subst 4950 4886 4920 4990 4992
subst 4919 4921 4915 4949 4993
subst 4918 4887 4915 4994 4992
+ 4912 126
+ 4996 4913
+ 4922 277
+ 4998 4923
= 4999 1
+ 4998 1
= 5001 4940
* 17 2254
+ 5003 5
+ 5004 1
+ 5003 8
= 5005 5006
all 5007
spec 23 4912 890
spec 5008 126 5009
spec 5002 4913 5010
subst 5000 4928 4915 4938 5011
+ 4996 4899
+ 4998 2259
= 5014 5001
refl 5013
law 5016
subst 5015 4899 4913 4964 5017
= 4910 4968
= 2003 1
+ 126 4912
spec 4933 4912 4934
= 2003 3536
refl 1946
law 5024
subst 5023 1945 4912 4970 5025
subst 5020 5021 4996 5022 5026
refl 4909
law 5028
subst 5019 1946 4996 5027 5029
subst 4911 5013 4997 5018 5030
subst 4911 4997 4915 5012 5031
subst 4911 4915 4887 4995 5032
= 4907 4968
refl 4905
law 5035
subst 5034 2592 1946 890 5036
subst 4908 4909 4887 5033 5037
* 5 1644
+ 4913 277
+ 5039 5040
= 1 4907
+ 5039 277
+ 5043 4913
* 17 1942
+ 5045 728
+ 5046 4923
= 5047 1
+ 277 4913
+ 5039 5049
+ 728 4923
+ 5045 5051
+ 5045 1
= 5052 5053
+ 1 728
= 3541 5055
spec 15 277 890
spec 5056 4913 5057
refl 5050
law 5059
subst 5054 5049 5040 5058 5060
+ 5046 1
+ 5045 3541
= 5062 5063
* 111 2254
+ 5065 5
+ 5066 1
+ 5065 8
= 5067 5068
all 5069
spec 23 5039 890
spec 5070 277 5071
spec 5064 4913 5072
subst 5048 5050 5041 5061 5073
+ 5043 4899
+ 5046 2259
= 5076 5062
refl 5075
law 5078
subst 5077 4899 4913 4964 5079
= 4906 1
+ 277 5039
spec 5056 5039 5057
= 4906 3541
spec 4962 5 4963
refl 2592
law 5086
subst 5084 1943 5039 5085 5087
subst 5081 5082 5043 5083 5088
subst 5034 2592 5043 5089 5036
subst 4908 5075 5044 5080 5090
subst 4908 5044 5041 5074 5091
subst 5042 4905 5041 5092 5036
+ 5040 5039
+ 4923 728
+ 5095 5045
= 5096 1
+ 4913 5043
+ 4923 5053
+ 4923 1
+ 5045 5100
= 5099 5101
* 126 2254
+ 5103 8
+ 5103 1
+ 5 5105
= 5104 5106
all 5107
spec 34 4913 890
spec 5108 5039 5109
spec 5102 277 5110
+ 4913 5082
+ 728 5045
+ 4923 5113
= 5114 5100
refl 5112
law 5116
subst 5115 5082 5043 5083 5117
+ 5095 1
+ 4923 3541
= 5119 5120
+ 5103 5
+ 5122 1
= 5123 5104
all 5124
spec 23 4913 890
spec 5125 277 5126
spec 5121 5039 5127
subst 5097 5112 5098 5118 5128
subst 5097 5098 5041 5111 5129
+ 5040 1943
+ 5095 4896
= 5132 5119
refl 5131
law 5134
subst 5133 1943 5039 5085 5135
+ 1 4896
= 4903 5137
= 4902 1
= 4902 3541
refl 4900
law 5141
subst 5140 4899 4913 4964 5142
subst 5139 5049 5040 5058 5143
refl 4901
law 5145
subst 5138 4900 5040 5144 5146
subst 4904 5131 5094 5136 5147
subst 4904 5094 5041 5130 5148
subst 4904 5041 4905 5093 5149
subst 4904 4905 4887 5038 5150
= 4897 5137
refl 4893
law 5153
subst 5152 4892 4900 890 5154
subst 4898 4901 4887 5151 5155
* 111 1644
+ 5157 728
+ 5039 5158
= 1 4897
+ 5158 5039
* 126 1942
+ 5162 1644
+ 5163 5045
= 5164 1
+ 5039 728
+ 5157 5166
+ 5162 5053
+ 5162 1
+ 5045 5169
= 5168 5170
* 277 2254
+ 5172 8
+ 5172 1
+ 5 5174
= 5173 5175
all 5176
spec 34 5157 890
spec 5177 5039 5178
spec 5171 728 5179
+ 728 5039
+ 5157 5181
+ 1644 5045
+ 5162 5183
= 5184 5169
+ 1644 1
+ 1 1644
= 5186 5187
spec 15 728 890
spec 5188 5039 5189
refl 5182
law 5191
subst 5185 5181 5166 5190 5192
+ 5163 1
+ 5162 5186
= 5194 5195
+ 5172 5
+ 5197 1
= 5198 5173
all 5199
spec 23 5157 890
spec 5200 728 5201
spec 5196 5039 5202
subst 5165 5182 5167 5193 5203
subst 5165 5167 5159 5180 5204
+ 5158 1943
+ 5163 4896
= 5207 5194
refl 5206
law 5209
subst 5208 1943 5039 5085 5210
= 4895 1
+ 728 5157
spec 5188 5157 5189
= 4895 5186
spec 4962 111 4963
refl 4892
law 5217
subst 5215 4891 5157 5216 5218
subst 5212 5213 5158 5214 5219
subst 5152 4892 5158 5220 5154
subst 4898 5206 5161 5211 5221
subst 4898 5161 5159 5205 5222
subst 5160 4893 5159 5223 5154
+ 5039 5157
+ 728 5225
+ 5045 5162
+ 1644 5227
= 5228 1
+ 5039 5213
+ 1644 5162
+ 5045 5231
= 5232 5053
refl 5230
law 5234
subst 5233 5213 5158 5214 5235
+ 1644 5053
+ 5045 5186
= 5237 5238
+ 1942 8
+ 1942 1
+ 5 5241
= 5240 5242
all 5243
spec 34 728 890
spec 5244 5039 5245
spec 5239 5157 5246
subst 5229 5230 5159 5236 5247
= 4878 5186
= 4877 1
* 1644 645
* 1942 276
= 5252 1
+ 1943 4891
+ 4896 4894
= 5255 1
+ 5039 4891
+ 5045 4894
= 5258 5053
refl 5257
law 5260
subst 5259 4891 5157 5216 5261
+ 1 4894
= 5255 5263
refl 5254
law 5265
subst 5264 1943 5039 5085 5266
subst 5256 5257 5225 5262 5267
* 1942 25
+ 4896 2004
= 5269 5270
spec 4981 5 4982
spec 5271 111 5272
subst 5253 5254 5225 5268 5273
= 4877 2004
= 127 3673
spec 15 111 890
spec 5276 5 5277
refl 4884
law 5279
subst 5275 134 645 5278 5280
subst 5250 5251 5225 5274 5281
refl 4885
law 5283
subst 5249 4884 5225 5282 5284
subst 4890 5226 5159 5248 5285
subst 4890 5159 4893 5224 5286
subst 4890 4893 4887 5156 5287
mp 4888 4889 5288
intro 5289
mp 4882 4883 5290
intro 5291
mp 4876 890 5292
intro 5293
gen 5294
mp 4856 890 5295
intro 5296
dne 5297
mp 4867 890 5298
intro 5299
gen 5300
mp 4859 890 5301
intro 5302
dne 5303
mp 2821 890 5304
intro 5305
gen 5306
mp 294 890 5307
intro 5308
dne 5309
mp 2814 890 5310
intro 5311
gen 5312
mp 297 890 5313
intro 5314
dne 5315
intro 5316
intro 5317
gen 5318
gen 5319
gen 5320
gen 5321
mp 401 4853 5322
intro 5323
spec 1085 1 890
= 843 1
subst 471 5 363 890 2839
* 929 1
* 929 5
= 5329 1
+ 55 55
* 51 5
+ 5332 5332
= 5333 1
+ 1 55
+ 5 5332
= 5336 8
spec 56 1 890
refl 5335
law 5339
subst 5337 55 1 5338 5340
+ 1 5332
= 5333 5342
refl 5331
law 5344
subst 5343 55 1 5338 5345
subst 5334 5335 363 5341 5346
= 5328 5331
* 884 1
+ 55 59
= 5349 5350
all 5351
spec 80 51 890
spec 5352 51 5353
spec 5348 1 5354
subst 5330 5331 363 5347 5355
= 843 64
refl 369
law 5358
subst 5357 368 929 955 5359
subst 5326 5328 363 5356 5360
subst 5326 363 5 5327 5361
mp 370 5325 5362
intro 5363
mp 1087 890 5364
intro 5365
gen 5366
mp 366 890 5367
intro 5368
dne 5369
intro 5370
mp 374 890 5371
spec 854 1 890
= 1 843
subst 5374 369 5 890 5359
subst 608 369 363 5361 5375
mp 364 5373 5376
intro 5377
mp 856 890 5378
intro 5379
gen 5380
mp 372 890 5381
intro 5382
dne 5383
intro 5384
mp 375 5372 5385
intro 5386
gen 5387
mp 379 5324 5388
intro 5389
= 25 167
imp 5391 83
all 5392
imp 5393 83
= 112 409
imp 5395 83
all 5396
imp 5397 83
imp 2975 120
imp 5398 5399
imp 107 2971
imp 4320 5401
all 5402
spec 124 5 890
spec 5403 6 5404
spec 5400 1 5405
spec 101 5 890
mp 5394 5406 5407
mp 185 5408 890
+ 111 126
+ 5410 1
= 5411 17
imp 5412 83
all 5413
imp 5414 83
= 158 17
imp 5416 83
all 5417
imp 5418 83
= 5411 134
imp 5420 83
all 5421
imp 5422 83
+ 126 277
+ 5424 1
= 5425 132
imp 5426 83
all 5427
imp 5428 83
= 133 5
imp 5430 83
all 5431
imp 5432 83
= 5425 5
imp 5434 83
all 5435
imp 5436 83
imp 5433 5437
imp 5429 5438
+ 277 728
+ 5440 1
= 5441 17
imp 5442 83
all 5443
imp 5444 83
= 5441 5
imp 5446 83
all 5447
imp 5448 83
imp 107 5449
imp 5445 5450
all 5451
spec 124 280 890
spec 5452 25 5453
spec 5439 5 5454
= 112 111
imp 5456 83
all 5457
imp 5458 83
= 127 126
imp 5460 83
all 5461
imp 5462 83
= 3536 5
imp 5464 83
all 5465
imp 5466 83
= 5425 4311
imp 5468 83
all 5469
imp 5470 83
imp 5467 5471
imp 5463 5472
= 3536 277
imp 5474 83
all 5475
imp 5476 83
+ 277 17
+ 5478 1
+ 277 5
= 5479 5480
imp 5481 83
all 5482
imp 5483 83
imp 107 5484
imp 5477 5485
all 5486
= 3541 111
imp 5488 83
all 5489
imp 5490 83
+ 728 17
+ 5492 1
= 5493 134
imp 5494 83
all 5495
imp 5496 83
imp 107 5497
imp 5491 5498
all 5499
all 5500
spec 143 17 890
spec 5501 17 5502
spec 5487 111 5503
spec 5473 1 5504
spec 91 17 890
mp 5459 5505 5506
= 281 5
imp 5508 83
all 5509
imp 5510 83
imp 191 5467
imp 5511 5512
spec 233 111 890
spec 5513 1 5514
+ 132 281
= 290 5516
imp 5517 83
all 5518
imp 5519 83
imp 5520 83
all 5521
imp 5522 83
imp 5523 2043
imp 2043 5523
imp 5525 83
imp 5524 5526
+ 5478 731
= 730 5528
imp 5529 83
all 5530
imp 5531 83
imp 5532 83
all 5533
imp 5534 83
imp 5535 5511
imp 5511 5535
imp 5537 83
imp 5536 5538
imp 5539 83
+ 336 1945
= 2632 5541
imp 5542 83
all 5543
imp 5544 83
imp 5545 83
all 5546
imp 5547 83
= 731 5
imp 5549 83
all 5550
imp 5551 83
imp 5548 5552
imp 5552 5548
imp 5554 83
imp 5553 5555
imp 5556 83
all 5557
spec 351 111 890
spec 5558 17 5559
spec 5540 1 5560
mp 5524 890 890
intro 5562
intro 5563
mp 5527 5561 5564
intro 5565
dne 5566
= 1 134
refl 25
law 5569
subst 5568 25 5 890 5570
subst 2479 5 25 5571 890
mp 5523 5567 5572
mp 2043 5515 5573
mp 191 5574 890
mp 2971 5507 5575
mp 5423 5455 5576
= 134 1
imp 5578 5433
spec 109 25 890
spec 5579 5 5580
mp 104 5581 890
mp 5419 5577 5582
intro 5583
imp 1679 3419
spec 188 17 890
spec 5585 5 5586
mp 1540 5587 890
= 2870 1
= 2870 112
refl 2859
law 5591
subst 5590 0 1 4215 5592
subst 5589 25 5 890 5593
= 1 2870
subst 5595 2859 17 2861 5592
subst 3392 2859 5 5594 5596
mp 37 5588 5597
intro 5598
mp 191 5584 5599
mp 5415 890 5600
intro 5601
gen 5602
mp 106 5409 5603
intro 5604
dne 5605
intro 5606
intro 5607
gen 5608
gen 5609
gen 5610
mp 362 5390 5611
intro 5612
imp 2050 2043
spec 274 17 890
spec 5614 1 5615
+ 336 304
+ 2870 306
= 5617 5618
imp 5619 83
all 5620
imp 5621 83
imp 5622 83
all 5623
imp 5624 83
+ 280 278
+ 2859 281
= 5626 5627
imp 5628 83
all 5629
imp 5630 83
imp 5631 83
all 5632
imp 5633 83
= 380 1845
imp 5635 83
all 5636
imp 5637 83
imp 5638 83
all 5639
imp 5640 83
imp 5634 5641
+ 276 729
+ 280 731
= 5643 5644
imp 5645 83
all 5646
imp 5647 83
imp 5648 83
all 5649
imp 5650 83
imp 5651 1586
all 5652
+ 276 1943
+ 280 1945
= 5654 5655
imp 5656 83
all 5657
imp 5658 83
imp 5659 83
all 5660
imp 5661 83
= 2441 2640
imp 5663 83
all 5664
imp 5665 83
imp 5666 83
all 5667
imp 5668 83
imp 5662 5669
all 5670
all 5671
spec 302 17 890
spec 5672 1 5673
spec 5653 0 5674
spec 5642 5 5675
+ 126 111
+ 5677 278
= 5678 381
imp 5679 83
all 5680
imp 5681 83
imp 5682 83
all 5683
imp 5684 83
= 1 2859
refl 4371
law 5687
subst 5686 4371 5 4376 5688
refl 8
law 5690
spec 3020 8 3031
mp 344 5692 890
subst 3019 8 8 5691 5693
subst 5685 5 4371 5689 5694
mp 5625 5676 5695
mp 1732 5616 5696
intro 5697
mp 345 890 5698
= 5617 316
imp 5700 83
all 5701
imp 5702 83
imp 5703 83
all 5704
imp 5705 83
+ 5677 281
= 1744 5707
imp 5708 83
all 5709
imp 5710 83
imp 5711 83
all 5712
imp 5713 83
imp 5685 5714
spec 3029 8 3030
spec 5715 5 5716
+ 126 0
+ 5718 281
= 1744 5719
imp 5720 83
all 5721
imp 5722 83
imp 5723 83
all 5724
imp 5725 83
imp 5641 5634
imp 1586 5651
all 5728
imp 5669 5662
all 5730
all 5731
spec 331 17 890
spec 5732 1 5733
spec 5729 0 5734
spec 5727 5 5735
spec 2051 1 2052
mp 253 5737 890
mp 1732 5736 5738
subst 5726 8 8 5691 5739
subst 5685 4371 5 4376 5740
mp 5706 5717 5741
intro 5742
mp 346 5699 5743
intro 5744
gen 5745
gen 5746
gen 5747
mp 352 5613 5748
intro 5749
= 305 1725
imp 5751 83
all 5752
imp 5753 83
imp 5754 83
all 5755
imp 5756 83
+ 17 3165
= 5758 265
imp 5759 83
all 5760
imp 5761 83
spec 5755 0 890
= 2921 1493
spec 5760 1 890
= 5758 1
= 147 1
+ 0 147
= 1 5768
= 5768 1
+ 0 3266
spec 3 3266 890
= 5768 2
refl 1493
law 5774
subst 5773 70 3266 3273 5775
subst 5770 5771 3266 5772 5776
subst 5769 1493 3266 5777 5775
subst 5767 3266 1493 5778 3273
= 1 147
refl 70
law 5781
subst 5780 70 5 890 5782
subst 608 70 1493 5779 5783
= 5758 25
refl 2921
law 5786
subst 5785 2131 0 3171 5787
subst 5766 4371 5 4376 5788
subst 5766 5 1493 5784 5789
mp 5764 5765 5790
intro 5791
mp 5762 5763 5792
intro 5793
mp 5757 890 5794
intro 5795
gen 5796
mp 229 890 5797
intro 5798
dne 5799
intro 5800
gen 5801
gen 5802
mp 335 5750 5803
intro 5804
+ 111 277
+ 5806 729
+ 5410 731
= 5807 5808
imp 5809 83
all 5810
imp 5811 83
imp 5812 83
all 5813
imp 5814 83
+ 126 728
+ 5816 1943
+ 5424 1945
= 5817 5818
imp 5819 83
all 5820
imp 5821 83
imp 5822 83
all 5823
imp 5824 83
* 728 17
+ 5806 5826
= 5827 5808
imp 5828 83
all 5829
imp 5830 83
spec 5823 5 890
spec 5829 1 890
= 5827 1
+ 17 290
+ 277 5826
+ 111 5836
= 5837 1
+ 17 291
+ 111 1578
= 5840 1
+ 3744 280
+ 5410 729
= 1 5843
= 5843 1
+ 280 3744
* 5 728
+ 5410 5847
= 5848 1
+ 3744 111
+ 17 5850
+ 5847 1
+ 111 5852
+ 5847 112
= 5853 5854
+ 126 8
+ 5 127
= 5856 5857
all 5858
spec 34 17 890
spec 5859 3744 5860
spec 5855 111 5861
+ 111 3744
+ 17 5863
+ 126 5847
+ 111 5865
= 5866 112
spec 5276 3744 5277
refl 5864
law 5869
subst 5867 5863 5850 5868 5870
+ 111 127
= 5411 5872
= 4312 5856
all 5874
spec 23 17 890
spec 5875 111 5876
spec 5873 3744 5877
subst 5849 5864 5851 5871 5878
subst 5849 5851 5842 5862 5879
= 5843 5411
* 1 728
= 731 5882
spec 66 277 890
spec 5883 1 5884
refl 282
law 5886
subst 5881 281 3744 5885 5887
subst 5845 5846 5842 5880 5888
subst 5844 282 5842 5889 5887
= 5840 112
= 1578 1
= 1578 127
refl 291
law 5894
subst 5893 281 3744 5885 5895
subst 5892 5863 5850 5868 5896
refl 5839
law 5898
subst 5891 291 5850 5897 5899
subst 5841 5851 5842 5862 5900
subst 5841 5842 282 5890 5901
= 5837 112
refl 5835
law 5904
subst 5903 290 291 890 5905
subst 5838 5839 282 5902 5906
* 5 277
+ 5908 276
= 1 5837
+ 5908 126
+ 17 5911
* 17 728
+ 5913 1
+ 111 5914
+ 5913 112
= 5915 5916
spec 5859 5908 5860
spec 5917 126 5918
= 5836 1
+ 126 5908
spec 4933 5908 4934
= 5836 3536
spec 5883 5 5884
refl 290
law 5925
subst 5923 278 5908 5924 5926
subst 5920 5921 5911 5922 5927
subst 5903 290 5911 5928 5905
subst 5838 5912 5909 5919 5929
subst 5910 5835 5909 5930 5905
+ 276 5908
+ 5806 5913
= 5933 1
+ 17 5921
+ 277 5913
+ 111 5936
= 5937 112
refl 5935
law 5939
subst 5938 5921 5911 5922 5940
+ 5806 1
+ 111 3536
= 5942 5943
spec 5875 126 5876
spec 5944 5908 5945
subst 5934 5935 5912 5941 5946
subst 5934 5912 5909 5919 5947
= 5827 5942
refl 279
law 5950
subst 5949 278 5908 5924 5951
subst 5834 5932 5909 5948 5952
subst 5834 5909 5835 5931 5953
subst 5834 5835 282 5907 5954
mp 283 5833 5955
intro 5956
mp 5831 5832 5957
intro 5958
mp 5825 890 5959
intro 5960
gen 5961
mp 294 890 5962
intro 5963
dne 5964
mp 5815 890 5965
intro 5966
gen 5967
mp 297 890 5968
intro 5969
dne 5970
intro 5971
gen 5972
gen 5973
gen 5974
gen 5975
mp 332 5805 5976
intro 5977
= 380 3012
imp 5979 83
all 5980
imp 5981 83
imp 5982 83
all 5983
imp 5984 83
= 1578 2480
imp 5986 83
all 5987
imp 5988 83
imp 5989 83
all 5990
imp 5991 83
spec 5990 1 890
= 307 305
spec 5980 5 890
+ 126 2187
= 1 5996
refl 305
law 5998
subst 5997 305 307 890 5999
mp 5994 5995 6000
intro 6001
mp 5982 5993 6002
intro 6003
mp 5992 890 6004
intro 6005
gen 6006
mp 310 890 6007
intro 6008
dne 6009
mp 5985 890 6010
intro 6011
gen 6012
mp 313 890 6013
intro 6014
dne 6015
intro 6016
gen 6017
gen 6018
gen 6019
mp 327 5978 6020
intro 6021
= 5836 732
imp 6023 83
all 6024
imp 6025 83
spec 2589 5 890
spec 6024 1 890
= 5835 5839
+ 1 5836
+ 1 1578
= 6030 6031
= 5836 1578
imp 6032 6033
+ 1 4892
= 6035 13
= 4892 5
imp 6036 6037
all 6038
spec 46 290 890
spec 6039 291 6040
spec 6034 17 6041
= 1 5840
subst 6043 5839 5842 5901 5899
subst 5845 5842 5839 6044 5889
subst 5834 282 5839 6045 890
= 1 5827
subst 6047 279 5909 5953 5951
subst 5838 5909 279 6048 5930
subst 5838 279 5839 6046 6049
mp 6029 6042 6050
mp 292 6028 6051
intro 6052
mp 6026 6027 6053
intro 6054
mp 2591 890 6055
intro 6056
gen 6057
mp 285 890 6058
intro 6059
dne 6060
mp 739 890 6061
intro 6062
gen 6063
mp 288 890 6064
intro 6065
dne 6066
intro 6067
gen 6068
gen 6069
gen 6070
gen 6071
mp 303 6022 6072
intro 6073
= 306 111
imp 6075 83
all 6076
imp 6077 83
+ 111 145
= 306 6079
imp 6080 83
all 6081
imp 6082 83
= 306 145
imp 6084 83
all 6085
imp 6086 83
= 281 4311
imp 6088 83
all 6089
imp 6090 83
= 281 126
imp 6092 83
all 6093
imp 6094 83
imp 6091 6095
imp 5511 6096
= 731 18
imp 6098 83
all 6099
imp 6100 83
= 731 17
imp 6102 83
all 6103
imp 6104 83
imp 6101 6105
imp 5552 6106
all 6107
spec 262 111 890
spec 6108 17 6109
spec 6097 147 6110
= 147 147
spec 6085 5 890
refl 147
law 6114
mp 6112 6113 6115
intro 6116
mp 6087 6111 6117
= 241 264
spec 6081 1 890
= 304 1
= 1 6079
refl 264
law 6123
subst 6122 264 265 890 6124
+ 0 304
= 1 6126
= 6126 1
+ 0 3270
spec 3 3270 890
= 6126 2
* 1 126
= 306 6132
spec 66 111 890
spec 6133 1 6134
refl 265
law 6136
subst 6131 241 3270 6135 6137
subst 6128 6129 3270 6130 6138
subst 6127 265 3270 6139 6137
subst 6121 3270 265 6140 6135
subst 6121 265 264 6125 6141
mp 6119 6120 6142
intro 6143
mp 6083 6118 6144
mp 6078 890 6145
intro 6146
gen 6147
mp 268 890 6148
intro 6149
dne 6150
mp 245 890 6151
intro 6152
gen 6153
mp 271 890 6154
intro 6155
dne 6156
intro 6157
gen 6158
gen 6159
mp 275 6074 6160
intro 6161
= 241 3041
imp 6163 83
all 6164
imp 6165 83
= 306 17
imp 6167 83
all 6168
imp 6169 83
= 306 18
imp 6171 83
all 6172
imp 6173 83
imp 6174 2043
imp 6170 6175
= 281 17
imp 6177 83
all 6178
imp 6179 83
= 281 18
imp 6181 83
all 6182
imp 6183 83
imp 6184 5511
imp 6180 6185
all 6186
spec 257 17 890
spec 6187 1 6188
spec 6176 5 6189
mp 253 6190 890
spec 2989 1 3279
subst 2043 8 13 6192 890
mp 6166 6191 6193
intro 6194
intro 6195
gen 6196
gen 6197
gen 6198
mp 263 6162 6199
intro 6200
= 306 336
imp 6202 83
all 6203
= 281 111
imp 6205 83
all 6206
imp 6207 83
+ 5677 1
= 6209 126
imp 6210 83
all 6211
imp 6212 83
spec 86 126 890
subst 5552 0 17 4255 6214
intro 6215
= 112 0
imp 6217 83
all 6218
imp 6219 83
spec 239 17 890
+ 0 126
= 5411 6222
imp 6223 83
all 6224
imp 6225 83
+ 0 5
= 4312 6227
imp 6228 83
all 6229
imp 6230 83
= 127 0
imp 6232 83
all 6233
imp 6234 83
imp 6231 6235
+ 5480 1
= 6237 18
imp 6238 83
all 6239
imp 6240 83
= 3536 17
imp 6242 83
all 6243
imp 6244 83
imp 6241 6245
all 6246
spec 165 17 890
spec 6247 0 6248
spec 6236 111 6249
= 6209 6222
imp 6251 83
all 6252
imp 6253 83
= 5411 5677
imp 6255 83
all 6256
imp 6257 83
+ 277 126
= 5425 6259
imp 6260 83
all 6261
imp 6262 83
+ 6259 1
= 6264 5
imp 6265 83
all 6266
imp 6267 83
imp 6268 5437
imp 6263 6269
+ 0 111
spec 5452 336 5453
spec 6270 6271 6272
= 280 336
= 5410 1
imp 6275 5437
spec 109 280 890
spec 6276 336 6277
= 1 5677
spec 5276 17 5277
refl 336
law 6281
subst 6279 336 280 6280 6282
mp 6274 6278 6283
mp 6258 6273 6284
= 127 6222
imp 6286 83
all 6287
imp 6288 83
= 6264 277
imp 6290 83
all 6291
imp 6292 83
imp 5467 6268
imp 6293 6294
+ 728 277
+ 6296 1
= 6297 17
imp 6298 83
all 6299
imp 6300 83
= 6297 5
imp 6302 83
all 6303
imp 6304 83
imp 107 6305
imp 6301 6306
all 6307
spec 124 336 890
spec 6308 111 6309
spec 6295 6271 6310
mp 6213 6311 890
= 111 6271
imp 2198 5467
spec 109 111 890
spec 6314 6271 6315
= 1 6222
spec 3 111 890
refl 6271
law 6319
subst 6317 6271 111 6318 6320
mp 6313 6316 6321
mp 6289 6312 6322
mp 6254 6285 6323
mp 6226 6250 6324
mp 6220 6221 6325
mp 446 6216 6326
intro 6327
= 2193 126
imp 6329 83
all 6330
imp 6331 83
= 6209 278
imp 6333 83
all 6334
imp 6335 83
= 6264 5826
imp 6337 83
all 6338
imp 6339 83
+ 5826 1
= 6341 5
imp 6342 83
all 6343
imp 6344 83
imp 6345 6268
imp 6340 6346
spec 6308 306 6309
spec 6347 111 6348
= 336 306
= 5677 1
imp 6351 6268
spec 109 336 890
spec 6352 306 6353
= 1 278
refl 306
law 6356
subst 6355 306 336 890 6357
mp 6350 6354 6358
mp 6336 6349 6359
= 3203 126
imp 6361 83
all 6362
imp 6363 83
= 2193 2187
imp 6365 83
all 6366
imp 6367 83
= 6341 2210
imp 6369 83
all 6370
imp 6371 83
+ 2210 1
= 6373 5
imp 6374 83
all 6375
imp 6376 83
imp 6377 6345
imp 6372 6378
+ 4891 1
= 6380 17
imp 6381 83
all 6382
imp 6383 83
= 6380 5
imp 6385 83
all 6386
imp 6387 83
imp 107 6388
imp 6384 6389
all 6390
spec 124 306 890
spec 6391 304 6392
spec 6379 111 6393
= 3541 728
imp 6395 83
all 6396
imp 6397 83
= 6341 729
imp 6399 83
all 6400
imp 6401 83
imp 107 6402
imp 6398 6403
= 5186 1644
imp 6405 83
all 6406
imp 6407 83
+ 4899 1
= 6409 1943
imp 6410 83
all 6411
imp 6412 83
imp 107 6413
imp 6408 6414
all 6415
= 5241 111
imp 6417 83
all 6418
imp 6419 83
+ 4896 1
= 6421 147
imp 6422 83
all 6423
imp 6424 83
imp 107 6425
imp 6420 6426
all 6427
all 6428
spec 156 126 890
spec 6429 126 6430
spec 6416 1 6431
spec 6404 5 6432
spec 91 126 890
mp 5477 6433 6434
mp 203 6435 4123
mp 6368 6394 6436
= 304 111
= 2187 1
imp 6439 6377
spec 109 304 890
spec 6440 111 6441
mp 6438 6442 890
mp 6364 6437 6443
mp 6332 6360 6444
mp 6213 6328 6445
mp 6208 890 6446
intro 6447
= 731 126
imp 6449 83
all 6450
imp 6451 83
spec 6450 1 890
= 3012 5677
+ 1 729
= 6455 3673
= 729 126
imp 6456 6457
+ 1 4899
= 6459 13
= 4899 5
imp 6460 6461
all 6462
spec 46 281 890
spec 6463 111 6464
spec 6458 126 6465
= 730 1
+ 2187 281
+ 2210 729
= 6469 1
* 277 25
* 728 134
= 6472 1
= 6472 731
refl 6471
law 6475
subst 6474 25 5 890 6476
subst 6473 278 5677 890 6477
= 1 6472
* 728 112
+ 2210 731
= 6480 6481
* 1644 8
+ 1943 1945
= 6483 6484
all 6485
spec 74 277 890
spec 6486 17 6487
spec 6482 1 6488
subst 6479 6471 6468 6489 6476
subst 6470 6471 5677 6478 6490
= 730 6455
= 1 2210
refl 2187
law 6494
subst 6493 2187 126 890 6495
refl 3012
law 6497
subst 6492 126 2187 6496 6498
subst 6467 6468 5677 6491 6499
mp 6454 6466 6500
mp 6205 6453 6501
intro 6502
mp 6452 890 6503
intro 6504
gen 6505
mp 106 890 6506
intro 6507
dne 6508
mp 6208 890 6509
intro 6510
mp 199 6448 6511
intro 6512
dne 6513
mp 6208 890 6514
intro 6515
gen 6516
mp 6204 890 6517
intro 6518
dne 6519
mp 6170 890 6520
intro 6521
gen 6522
mp 244 890 6523
intro 6524
dne 6525
intro 6526
intro 6527
gen 6528
gen 6529
gen 6530
mp 258 6201 6531
intro 6532
spec 212 0 4278
mp 238 6534 890
mp 96 6535 4152
intro 6536
gen 6537
mp 240 6533 6538
intro 6539
= 3121 17
imp 6541 83
all 6542
imp 6543 83
= 112 147
imp 6545 83
all 6546
imp 6547 83
= 127 145
imp 6549 83
all 6550
imp 6551 83
= 146 5
imp 6553 83
all 6554
imp 6555 83
imp 6556 2971
imp 6552 6557
imp 107 5467
imp 6245 6559
all 6560
spec 124 17 890
spec 6561 70 6562
spec 6558 5 6563
= 127 304
imp 6565 83
all 6566
imp 6567 83
imp 219 6568
spec 225 17 890
spec 6569 1 6570
mp 219 6571 4157
mp 6548 6564 6572
imp 5767 6556
spec 109 70 890
spec 6574 5 6575
mp 227 6576 890
mp 6544 6573 6577
intro 6578
= 147 241
subst 6580 1 0 890 5782
subst 5767 2131 0 3171 6581
subst 608 70 0 6582 5783
mp 470 890 6583
intro 6584
mp 191 6579 6585
mp 116 890 6586
intro 6587
gen 6588
mp 229 890 6589
intro 6590
dne 6591
intro 6592
intro 6593
gen 6594
gen 6595
mp 234 6540 6596
intro 6597
* 17 51
+ 6599 1
= 6600 69
imp 6601 83
all 6602
imp 6603 83
= 25 6599
imp 6605 83
all 6606
imp 6607 83
* 111 51
= 112 6609
imp 6610 83
all 6611
imp 6612 83
+ 6609 1
= 6614 5
imp 6615 83
all 6616
imp 6617 83
imp 6618 120
imp 6613 6619
* 5 51
spec 5403 6621 5404
spec 6620 59 6622
= 5 6621
spec 4125 6621 4126
= 1 6599
spec 53 5 890
refl 6621
law 6628
subst 6626 6621 5 6627 6629
mp 6624 6625 6630
mp 6608 6623 6631
= 25 17
imp 6633 83
all 6634
imp 6635 83
= 6614 147
imp 6637 83
all 6638
imp 6639 83
imp 219 6640
imp 5459 6641
= 146 304
imp 6643 83
all 6644
imp 6645 83
imp 107 6646
imp 5463 6647
all 6648
= 3203 147
imp 6650 83
all 6651
imp 6652 83
imp 107 6653
imp 3540 6654
all 6655
all 6656
spec 156 5 890
spec 6657 5 6658
spec 6649 51 6659
spec 6642 1 6660
spec 91 5 890
mp 6636 6661 6662
mp 219 6663 890
mp 6604 6632 6664
intro 6665
gen 6666
gen 6667
mp 226 6598 6668
intro 6669
spec 2984 1 2985
spec 3043 5 6671
imp 609 2975
imp 120 6673
spec 209 5 890
spec 6674 1 6675
mp 107 6676 890
mp 186 6677 890
mp 185 6672 6678
mp 203 6679 890
mp 3068 3069 6680
intro 6681
dne 6682
intro 6683
intro 6684
gen 6685
gen 6686
mp 214 6670 6687
intro 6688
mp 191 4848 890
= 566 111
imp 6691 83
all 6692
imp 6693 83
spec 6692 1 890
+ 565 5
= 6696 1
= 1 132
refl 134
law 6699
subst 6698 134 17 890 6700
subst 447 17 134 6701 4254
= 6696 127
+ 51 2991
+ 111 192
+ 126 6
= 1 6706
= 6706 1
+ 111 215
+ 126 884
= 6710 1
+ 51 112
+ 51 4311
= 6713 215
spec 5276 1 5277
refl 6712
law 6716
subst 6714 112 2991 6715 6717
+ 126 215
+ 51 127
= 6719 6720
+ 277 8
+ 5 3536
= 6722 6723
all 6724
spec 34 111 890
spec 6725 51 6726
spec 6721 1 6727
subst 6711 6712 6704 6718 6728
= 6706 127
refl 6705
law 6731
subst 6730 192 215 4423 6732
subst 6708 6709 6704 6729 6733
subst 6707 6705 6704 6734 6732
+ 51 111
+ 6736 1
+ 51 126
+ 6738 5
= 6739 1
+ 6738 1
= 6741 6720
spec 899 111 900
spec 6742 1 6743
subst 6740 6712 6704 6718 6744
= 6696 13
= 565 1
spec 5276 51 5277
= 1 4346
= 4346 1
s 2870
s 5718
= 6752 192
refl 6751
law 6754
subst 6753 2870 111 2872 6755
addS 111 0
law 6757
subst 6750 6751 409 6756 6758
refl 4334
law 6760
subst 6749 4334 409 6759 6761
subst 6747 4334 6736 6748 6762
refl 587
law 6764
subst 6746 409 6736 6763 6765
subst 6697 6737 6704 6745 6766
subst 6697 6704 6705 6735 6767
subst 6703 192 5 4526 6768
subst 6697 134 17 6702 6769
mp 1537 6695 6770
intro 6771
mp 6694 890 6772
intro 6773
gen 6774
mp 195 6690 6775
intro 6776
dne 6777
mp 1540 890 6778
intro 6779
= 111 112
subst 6781 0 1 4215 5596
subst 3392 25 5 890 6782
mp 37 890 6783
intro 6784
dne 6785
mp 1540 890 6786
intro 6787
mp 191 6780 6788
intro 6789
dne 6790
mp 1540 890 6791
intro 6792
gen 6793
mp 106 890 6794
intro 6795
dne 6796
intro 6797
intro 6798
gen 6799
gen 6800
mp 210 6689 6801
intro 6802
imp 185 83
= 8 167
imp 6805 83
all 6806
imp 6807 83
imp 6804 6808
all 6809
imp 205 6810
all 6811
imp 96 83
imp 6813 238
all 6814
ind 205
mp 96 890 4152
intro 6817
dne 6818
intro 6819
gen 6820
mp 6815 6816 6821
= 25 409
imp 6823 83
all 6824
imp 6825 83
= 8 565
imp 6827 83
all 6828
imp 6829 83
spec 174 1 890
spec 173 17 6831
imp 2971 83
imp 6833 3566
spec 6834 1 890
imp 2971 3519
spec 174 17 890
spec 6836 1 6837
mp 120 6838 890
subst 1679 192 5 4526 6839
mp 1540 890 6840
intro 6841
mp 3104 6835 6842
mp 872 6832 6843
subst 6830 192 5 4526 6844
mp 6826 890 6845
intro 6846
gen 6847
mp 195 6690 6848
intro 6849
dne 6850
mp 6808 890 6851
intro 6852
= 8 409
imp 6854 83
all 6855
imp 6856 83
spec 96 6 890
subst 6857 0 1 4215 6858
mp 6808 890 6859
intro 6860
mp 191 6853 6861
intro 6862
dne 6863
intro 6864
gen 6865
intro 6866
gen 6867
mp 6812 6822 6868
mp 206 6803 6869
intro 6870
= 192 0
imp 6872 83
= 6 192
imp 6874 83
all 6875
imp 6876 83
imp 6873 6877
imp 197 6878
all 6879
imp 2072 83
= 0 192
imp 6882 83
all 6883
imp 6884 83
imp 6881 6885
ind 197
mp 2072 890 2123
intro 6888
dne 6889
intro 6890
mp 6886 6887 6891
= 192 192
spec 6875 1 890
refl 192
law 6895
mp 6893 6894 6896
intro 6897
intro 6898
intro 6899
gen 6900
mp 6880 6892 6901
mp 198 6871 6902
intro 6903
mp 185 6672 890
spec 109 1 890
spec 108 5 6906
mp 502 6907 2840
mp 203 6905 6908
mp 3068 3069 6909
intro 6910
intro 6911
gen 6912
gen 6913
mp 189 6904 6914
intro 6915
nz 1
law 6917
+ 5 192
= 6919 4371
+ 1 6
= 6921 2137
= 6 0
imp 6922 6923
+ 1 167
= 6925 13
= 167 5
imp 6926 6927
all 6928
spec 46 192 890
spec 6929 0 6930
spec 6924 5 6931
+ 17 6
= 6933 1
+ 167 5
= 6935 1
subst 6936 5 4371 5689 890
+ 51 13
= 1 6935
+ 51 17
+ 6940 5
= 6941 1
+ 51 18
= 6943 215
refl 897
law 6945
subst 6944 8 13 6192 6946
+ 6940 1
+ 51 25
= 6948 6949
spec 899 5 900
spec 6950 1 6951
subst 6942 897 6938 6947 6952
= 6935 13
refl 7
law 6955
subst 6954 6 884 4386 6956
subst 6936 896 6938 6953 6957
subst 6939 7 6938 6958 6956
+ 17 884
= 6960 1
+ 17 215
= 6962 6949
+ 111 8
+ 5 112
= 6964 6965
all 6966
spec 34 5 890
spec 6967 51 6968
spec 6963 1 6969
subst 6961 897 6938 6947 6970
= 6933 25
refl 6919
law 6973
subst 6972 192 215 4423 6974
subst 6934 933 6938 6971 6975
subst 6934 6938 7 6959 6976
subst 6934 7 4371 6937 6977
mp 6920 6932 6978
mp 6872 6918 6979
mp 83 890 6980
intro 6981
gen 6982
mp 178 890 6983
intro 6984
dne 6985
intro 6986
gen 6987
mp 181 6916 6988
intro 6989
spec 3555 1 890
+ 409 5
= 6992 192
subst 471 5 25 5571 2839
= 6992 1
+ 51 42
s 25
s 134
= 1 6998
= 6998 1
+ 42 51
+ 645 51
= 7002 1
+ 1 6940
spec 934 17 936
+ 1 4305
+ 5 4334
= 7007 8
spec 2992 51 2993
refl 7006
law 7010
subst 7008 4305 6940 7009 7011
= 3070 6965
spec 23 1 890
spec 22 17 7014
spec 7013 51 7015
subst 7003 7006 7004 7012 7016
subst 7003 7004 6996 7005 7017
s 42
= 1 7002
+ 42 0
s 7021
+ 645 0
s 7023
= 7024 192
add0 42
law 7026
refl 7022
law 7028
subst 7025 7021 42 7027 7029
addS 42 0
law 7031
subst 7003 7022 7019 7030 7032
refl 7001
law 7034
subst 7020 7001 7019 7033 7035
= 6998 192
refl 6997
law 7038
subst 7037 25 42 2994 7039
subst 7000 7019 7001 7036 7040
subst 7000 7001 6996 7018 7041
subst 6999 6997 6996 7042 7039
+ 6736 5
= 7044 1
+ 51 134
= 7046 215
refl 6949
law 7048
subst 7047 25 42 2994 7049
= 6737 6712
spec 899 17 900
spec 7051 1 7052
subst 7045 6949 6996 7050 7053
= 6992 13
= 409 1
= 1 4334
= 4334 1
= 6751 192
refl 4373
law 7060
subst 7059 2859 17 2861 7061
addS 17 0
law 7063
subst 7058 4373 167 7062 7064
refl 4305
law 7066
subst 7057 4305 167 7065 7067
subst 7056 4305 6940 7009 7068
refl 168
law 7070
subst 7055 167 6940 7069 7071
subst 6995 6948 6996 7054 7072
subst 6995 6996 6997 7043 7073
subst 6993 25 5 6994 7074
mp 169 6991 7075
intro 7076
mp 3557 890 7077
intro 7078
gen 7079
mp 106 890 7080
intro 7081
dne 7082
intro 7083
gen 7084
gen 7085
mp 175 6990 7086
intro 7087
spec 129 1 890
+ 112 5
= 7090 18
= 4312 112
= 4311 111
imp 7092 7093
= 5479 8
= 5478 5
imp 7095 7096
all 7097
spec 40 112 890
spec 7098 17 7099
spec 7094 5 7100
+ 4311 17
= 7102 1
+ 1 645
+ 132 5
= 1 7105
= 7105 1
+ 276 5
= 7108 1
+ 5 2991
spec 6967 1 6968
spec 32 111 7111
+ 17 4311
= 7113 25
refl 6965
law 7115
subst 7114 112 2991 6715 7116
+ 17 127
= 3079 7118
= 158 6964
all 7120
spec 23 5 890
spec 7121 111 7122
spec 7119 1 7123
subst 7109 6965 7110 7117 7124
subst 7109 7110 7104 7112 7125
= 7105 13
refl 158
law 7128
subst 7127 134 645 5278 7129
subst 7107 3070 7104 7126 7130
subst 7106 158 7104 7131 7129
+ 2991 5
+ 2945 17
= 7134 1
+ 1 134
+ 5 132
= 7137 8
refl 7136
law 7139
subst 7138 134 645 5278 7140
+ 2945 1
= 7142 5857
spec 22 111 7014
spec 7143 5 7144
subst 7135 7136 7104 7141 7145
= 7102 42
refl 7090
law 7148
subst 7147 112 2991 6715 7149
subst 7103 7133 7104 7146 7150
subst 7103 7104 158 7132 7151
subst 7103 158 18 890 7152
mp 7091 7101 7153
mp 113 7089 7154
intro 7155
mp 131 890 7156
intro 7157
gen 7158
mp 161 890 7159
intro 7160
dne 7161
intro 7162
gen 7163
gen 7164
gen 7165
mp 166 7088 7166
intro 7167
* 277 111
+ 7169 1
= 7170 145
imp 7171 83
all 7172
imp 7173 83
* 728 126
+ 7175 1
= 7176 7169
imp 7177 83
all 7178
imp 7179 83
* 5 111
+ 7181 306
+ 7169 7182
= 7183 145
spec 7178 7182 890
* 17 126
+ 7186 64
+ 7175 7187
= 7188 3270
= 1 5492
refl 5480
law 7191
subst 7190 5480 126 890 7192
subst 1631 126 5480 7193 3687
* 5492 5
+ 7186 7195
+ 7175 7196
* 5492 1
= 7197 7198
= 1 4311
refl 112
law 7201
subst 7200 112 17 890 7202
subst 447 17 112 7203 4254
= 7197 1
* 111 277
+ 7181 7206
+ 3744 7207
+ 64 7208
* 5480 112
* 5492 4311
= 1 7211
= 7211 1
* 2952 2991
+ 17 728
* 7215 2945
= 7216 1
+ 64 7181
+ 3744 7206
+ 7218 7219
* 5 17
+ 7221 7186
* 126 728
+ 5847 7223
+ 7222 7224
= 7225 1
+ 7181 7219
+ 64 7227
+ 7186 7224
+ 7221 7229
+ 7221 1
= 7230 7231
+ 7186 5852
+ 7186 1
+ 5847 7234
= 7233 7235
+ 7206 8
+ 7206 1
+ 5 7238
= 7237 7239
all 7240
spec 34 7181 890
spec 7241 3744 7242
spec 7236 7206 7243
refl 7228
law 7245
subst 7232 7227 7208 7244 7246
+ 7222 1
+ 7221 7234
= 7248 7249
* 17 111
+ 7251 5
+ 7252 1
+ 7251 8
= 7253 7254
all 7255
spec 23 64 890
spec 7256 7181 7257
spec 7250 7219 7258
subst 7226 7228 7209 7247 7259
* 5 2991
* 277 2991
+ 7261 7262
* 17 2945
* 728 2945
+ 7264 7265
= 7266 1
+ 7218 7262
+ 7222 7265
= 7269 7248
= 7265 1
+ 281 7169
+ 729 7175
= 7273 1
+ 3744 7169
+ 5847 7175
= 7276 5852
spec 5883 111 5884
refl 7275
law 7279
subst 7277 7169 7206 7278 7280
+ 1 7175
= 7273 7282
refl 7272
law 7284
subst 7283 281 3744 5885 7285
subst 7274 7275 7219 7281 7286
* 728 8
+ 729 731
= 7288 7289
spec 6486 1 6487
spec 7290 111 7291
subst 7271 7272 7219 7287 7292
refl 7268
law 7294
subst 7270 7262 7219 7293 7295
+ 1 7265
= 7266 7297
= 7264 1
+ 59 7181
+ 69 7186
+ 1 7186
= 7301 7302
= 70 3266
spec 66 5 890
spec 7304 1 7305
refl 7300
law 7307
subst 7303 59 64 7306 7308
* 111 8
+ 147 241
= 7310 7311
all 7312
spec 74 5 890
spec 7313 1 7314
spec 72 111 7315
subst 7299 7300 7218 7309 7316
refl 7263
law 7318
subst 7298 7261 7218 7317 7319
subst 7267 7268 7220 7296 7320
* 7215 1
+ 70 731
= 7322 7323
* 134 1
+ 241 59
= 7325 7326
all 7327
spec 80 5 890
spec 7328 277 7329
spec 7324 2991 7330
subst 7217 7263 7220 7321 7331
subst 7217 7220 7209 7260 7332
* 2952 112
* 7215 4311
= 7335 7322
refl 7334
law 7337
subst 7336 112 2991 6715 7338
* 1 4311
= 7211 7340
spec 5056 5 5057
refl 7210
law 7343
subst 7341 5480 2952 7342 7344
subst 7213 7334 7214 7339 7345
subst 7213 7214 7209 7333 7346
subst 7212 7210 7209 7347 7344
+ 3744 7181
+ 64 7349
+ 7206 7350
+ 5847 7186
+ 7221 7352
+ 7223 7353
= 7354 1
+ 7206 7349
+ 64 7356
+ 7223 7352
+ 7221 7358
= 7359 7231
= 7358 1
+ 7206 7181
+ 3744 7362
+ 7223 7186
+ 5847 7364
= 7365 5852
+ 7223 1
+ 1 7223
= 7367 7368
spec 15 7206 890
spec 7369 7181 7370
refl 7363
law 7372
subst 7366 7362 7207 7371 7373
+ 7223 5852
+ 5847 7367
= 7375 7376
* 277 1644
+ 7378 8
+ 7378 1
+ 5 7380
= 7379 7381
all 7382
spec 34 7206 890
spec 7383 3744 7384
spec 7377 7181 7385
subst 7361 7363 7208 7374 7386
refl 7357
law 7388
subst 7360 7356 7208 7387 7389
+ 7223 7231
+ 7221 7367
= 7391 7392
spec 7383 64 7384
spec 7393 7349 7394
subst 7355 7357 7209 7390 7395
* 5480 1
+ 7181 7397
+ 7206 7398
+ 7223 7196
= 7400 7367
= 7196 1
+ 64 3744
+ 7181 7403
+ 7221 5847
+ 7186 7405
= 7406 1
+ 7181 3744
+ 64 7408
+ 7186 5847
+ 7221 7410
= 7411 7231
= 7234 7302
spec 15 7181 890
spec 7413 3744 7414
refl 7409
law 7416
subst 7412 7408 7349 7415 7417
+ 7186 7231
= 7419 7249
spec 7241 64 7242
spec 7420 3744 7421
subst 7407 7409 7350 7418 7422
= 7196 7234
= 7195 1
* 2952 1
* 7215 5
= 7427 1
+ 59 281
+ 69 729
= 7430 1
+ 64 281
+ 7221 729
= 7433 7231
refl 7432
law 7435
subst 7434 281 3744 5885 7436
= 7430 6455
refl 7429
law 7439
subst 7438 59 64 7306 7440
subst 7431 7432 7403 7437 7441
spec 7324 1 7330
subst 7428 7429 7403 7442 7443
= 7195 64
refl 7397
law 7446
subst 7445 5480 2952 7342 7447
subst 7425 7426 7403 7444 7448
refl 7398
law 7450
subst 7424 7397 7403 7449 7451
subst 7402 7404 7350 7423 7452
refl 7399
law 7454
subst 7401 7398 7350 7453 7455
+ 1 7196
= 7197 7457
+ 7169 7398
refl 7459
law 7460
subst 7458 7169 7206 7278 7461
subst 7205 7399 7351 7456 7462
subst 7205 7351 7209 7396 7463
subst 7205 7209 7210 7348 7464
subst 7199 112 17 7204 7465
subst 7189 5480 126 7194 7466
mp 7184 7185 7467
intro 7468
mp 7180 890 7469
intro 7470
gen 7471
mp 115 890 7472
intro 7473
dne 7474
mp 7174 890 7475
intro 7476
gen 7477
mp 130 890 7478
intro 7479
dne 7480
intro 7481
intro 7482
gen 7483
gen 7484
gen 7485
gen 7486
mp 157 7168 7487
intro 7488
+ 277 111
+ 7490 1
= 7491 132
imp 7492 83
all 7493
imp 7494 83
+ 728 126
+ 7496 1
= 7497 7490
imp 7498 83
all 7499
imp 7500 83
+ 7490 8
= 7502 132
spec 7499 8 890
+ 7496 18
= 7505 2991
= 7505 5493
= 7505 1
+ 5 5806
+ 1 7509
+ 5480 112
+ 5492 4311
= 1 7512
= 7512 1
+ 2952 2991
+ 7215 2945
= 7516 1
+ 1 5806
+ 5 7518
spec 32 5806 7111
+ 277 2991
+ 5 7521
+ 728 2945
+ 17 7523
= 7524 25
= 7523 1
+ 1 7490
+ 5 7496
= 7528 8
spec 5056 111 5057
refl 7527
law 7531
subst 7529 7490 5806 7530 7532
+ 1644 8
+ 5 5186
= 7534 7535
all 7536
spec 34 277 890
spec 7537 1 7538
spec 4944 111 7539
subst 7526 7527 7518 7533 7540
refl 7522
law 7542
subst 7525 7521 7518 7541 7543
+ 7215 1
+ 17 3541
= 7545 7546
spec 7121 277 7122
spec 7547 2991 7548
subst 7517 7522 7519 7544 7549
subst 7517 7519 7510 7520 7550
+ 2952 112
+ 7215 4311
= 7553 7545
refl 7552
law 7555
subst 7554 112 2991 6715 7556
+ 1 4311
= 7512 7558
refl 7511
law 7560
subst 7559 5480 2952 7342 7561
subst 7514 7552 7515 7557 7562
subst 7514 7515 7510 7551 7563
subst 7513 7511 7510 7564 7561
+ 5806 13
+ 5816 3041
= 7567 1
+ 1 2952
+ 111 7569
+ 5 7215
+ 126 7571
= 7572 1
+ 111 2952
+ 1 7574
+ 126 7215
+ 5 7576
= 7577 8
+ 126 25
= 7579 7118
spec 6725 5 6726
spec 7580 277 7581
refl 7575
law 7583
subst 7578 7574 7509 7582 7584
spec 6725 1 6726
spec 5858 2952 7586
subst 7573 7575 7510 7585 7587
+ 277 13
+ 111 7589
+ 728 3041
+ 126 7591
= 7592 127
= 7591 1
+ 1 5480
+ 5 5492
= 7596 8
refl 7595
law 7598
subst 7597 5480 2952 7342 7599
spec 4944 5 7539
subst 7594 7595 7569 7600 7601
refl 7590
law 7603
subst 7593 7589 7569 7602 7604
+ 5816 1
+ 126 3541
= 7606 7607
= 6237 6722
all 7609
spec 23 111 890
spec 7610 277 7611
spec 7608 13 7612
subst 7568 7590 7570 7605 7613
subst 7568 7570 7510 7588 7614
+ 5806 8
+ 5816 18
= 7617 7606
refl 7616
law 7619
subst 7618 8 13 6192 7620
+ 1 18
= 7505 7622
refl 7502
law 7624
subst 7623 7490 5806 7530 7625
subst 7508 7616 7566 7621 7626
subst 7508 7566 7510 7615 7627
subst 7508 7510 7511 7565 7628
subst 7507 112 17 7204 7629
subst 7506 5480 126 7194 7630
mp 7503 7504 7631
intro 7632
mp 7501 890 7633
intro 7634
gen 7635
mp 115 890 7636
intro 7637
dne 7638
mp 7495 890 7639
intro 7640
gen 7641
mp 130 890 7642
intro 7643
dne 7644
intro 7645
intro 7646
gen 7647
gen 7648
gen 7649
gen 7650
mp 144 7489 7651
intro 7652
= 5856 17
spec 3538 8 890
+ 277 18
= 7656 1
= 7656 13
= 1 5478
refl 4311
law 7660
subst 7659 4311 111 890 7661
refl 111
law 7663
subst 1248 111 4311 7662 7664
+ 1 2945
+ 5478 5
= 1 7667
= 7667 1
+ 3091 5
= 7670 1
+ 5 3673
spec 32 126 7111
+ 17 5480
= 7674 25
spec 4933 1 4934
refl 5857
law 7677
subst 7675 127 3673 7676 7678
+ 17 3536
= 3092 7680
spec 7121 126 7122
spec 7681 1 7682
subst 7671 5857 7672 7679 7683
subst 7671 7672 7666 7673 7684
= 7667 13
spec 4933 5 4934
refl 4312
law 7688
subst 7686 4311 2945 7687 7689
subst 7669 7142 7666 7685 7690
subst 7668 4312 7666 7691 7689
+ 126 13
+ 277 3041
= 7694 1
+ 5 5478
= 7696 8
refl 7558
law 7698
subst 7697 4311 2945 7687 7699
spec 4945 1 4946
spec 6724 5 7701
subst 7695 7558 7666 7700 7702
= 7656 3536
refl 5856
law 7705
subst 7704 8 13 6192 7706
subst 7657 7693 7666 7703 7707
subst 7657 7666 4312 7692 7708
subst 7658 4311 111 7665 7709
subst 7657 112 17 7204 7710
mp 7654 7655 7711
intro 7712
mp 3540 890 7713
intro 7714
gen 7715
mp 115 890 7716
intro 7717
dne 7718
mp 4320 890 7719
intro 7720
gen 7721
mp 115 890 7722
intro 7723
dne 7724
intro 7725
intro 7726
gen 7727
gen 7728
gen 7729
mp 125 7653 7730
intro 7731
= 4371 1
spec 105 0 890
= 2859 1
subst 7735 5 1 890 4376
mp 7733 7734 7736
intro 7737
intro 7738
gen 7739
gen 7740
mp 110 7732 7741
intro 7742
= 874 192
spec 99 51 890
= 1 6
subst 7746 192 215 4423 6896
subst 4411 215 192 7747 892
mp 7744 7745 7748
intro 7749
gen 7750
mp 102 7743 7751
intro 7752
spec 94 1 890
mp 3 7754 3349
intro 7755
gen 7756
mp 97 7753 7757
intro 7758
= 2137 1
spec 89 0 890
mp 7760 7761 4415
intro 7762
gen 7763
mp 92 7759 7764
intro 7765
* 1 0
= 7767 0
spec 84 0 890
mul0 1
law 7770
mp 7768 7769 7771
intro 7772
gen 7773
mp 87 7766 7774
intro 7775
* 336 5
= 7777 1
* 1 18
* 5 336
= 7780 1
+ 3266 64
+ 7181 7221
= 7783 1
+ 70 64
+ 147 7221
= 7786 3121
spec 66 1 890
spec 65 5 7788
refl 7785
law 7790
subst 7787 64 59 7789 7791
+ 1 7221
= 7783 7793
spec 65 17 7788
refl 7782
law 7796
subst 7794 3266 70 7795 7797
subst 7784 7785 77 7792 7798
* 5 112
+ 7181 59
= 7800 7801
spec 74 1 890
spec 73 17 7803
spec 7802 5 7804
subst 7781 7782 77 7799 7805
* 336 1
* 1 336
= 7807 7808
spec 66 18 890
spec 7809 1 7810
subst 7778 7779 77 7806 7811
gen 7812
gen 7813
gen 7814
mp 81 7776 7815
intro 7816
* 17 6919
* 17 192
+ 69 7819
= 7818 7820
imp 72 7821
all 7822
* 5 2137
+ 59 2127
= 7824 7825
ind 72
* 17 4371
= 7828 1
= 69 1
+ 59 0
+ 69 0
= 7832 432
= 1 2131
refl 2127
law 7835
subst 7834 2127 0 2140 7836
refl 7831
law 7838
subst 7833 0 2127 7837 7839
= 1 7832
add0 59
law 7842
subst 7841 7831 59 7843 7839
subst 7830 7831 7825 7840 7844
= 7828 70
refl 7824
law 7847
subst 7846 2137 1 4415 7848
subst 7829 59 7825 7845 7849
mp 7826 7827 7850
* 111 6933
= 7852 1
* 17 9
s 18
* 111 7855
= 7856 1
+ 68 17
* 111 18
+ 7859 111
= 7860 1
+ 71 17
+ 534 147
+ 7863 111
= 7864 1
+ 70 17
+ 69 7866
+ 147 111
+ 534 7868
= 7869 535
* 111 6
= 1 7871
mulS 17 1
law 7873
refl 7819
law 7875
subst 7872 7819 7866 7874 7876
refl 7867
law 7878
subst 7870 7866 7819 7877 7879
+ 7863 1
+ 534 3121
= 7881 7882
+ 3396 1
+ 592 8
= 7884 7885
all 7886
spec 23 69 890
spec 7887 70 7888
spec 7883 17 7889
subst 7865 7867 7820 7880 7890
= 7860 2991
refl 7858
law 7893
subst 7892 68 71 890 7894
subst 7861 7862 7820 7891 7895
mulS 17 8
law 7897
subst 7857 7858 7820 7896 7898
= 7852 241
addS 5 1
law 7901
refl 7818
law 7903
subst 7900 6919 9 7902 7904
subst 7853 7854 7820 7899 7905
intro 7906
gen 7907
mp 7823 7851 7908
gen 7909
gen 7910
mp 75 7817 7911
intro 7912
* 5 192
* 192 5
= 7914 7915
imp 65 7916
all 7917
= 7767 48
ind 65
= 2127 1
= 1 675
refl 48
law 7923
subst 7922 48 0 2863 7924
subst 7921 0 48 7925 7771
mp 7919 7920 7926
* 17 6
= 7928 1
+ 59 5
+ 69 17
= 7931 1
+ 64 5
* 6 17
= 1 7934
spec 62 1 890
spec 61 5 7936
refl 7915
law 7938
subst 7935 7915 7933 7937 7939
= 7931 42
refl 7930
law 7942
subst 7941 59 64 890 7943
subst 7932 7933 7915 7940 7944
mulS 5 1
law 7946
subst 7929 7930 7915 7945 7947
intro 7948
gen 7949
mp 7918 7927 7950
gen 7951
mp 67 7913 7952
intro 7953
* 6 192
+ 7914 192
= 7955 7956
imp 61 7957
all 7958
+ 7767 0
= 4664 7960
ind 61
= 4668 1
= 1 2128
add0 7767
law 7965
refl 7960
law 7967
subst 7964 7960 7767 7966 7968
= 1 2127
refl 7767
law 7971
subst 7970 7767 0 7771 7972
subst 1449 7767 7960 7969 7973
subst 7963 0 7960 7974 4672
mp 7961 7962 7975
* 167 6
= 7977 1
+ 3574 167
= 7979 1
+ 60 6
+ 69 5
+ 7982 167
= 7983 1
+ 60 5
s 7985
+ 7982 17
s 7987
= 7988 1
+ 7930 1
s 7990
+ 7931 5
s 7992
= 7993 1
+ 7930 192
+ 7931 6
= 7996 6921
= 1 7928
refl 7914
law 7999
subst 7998 7914 7930 7947 8000
refl 7995
law 8002
subst 7997 7930 7914 8001 8003
= 1 7996
addS 7930 1
law 8006
subst 8005 7995 7991 8007 8003
subst 7994 7995 7956 8004 8008
= 7988 192
+ 7982 1
+ 432 5
= 8011 8012
+ 3347 1
+ 535 5
= 8014 8015
all 8016
spec 29 59 890
spec 8017 1 8018
spec 8013 5 8019
refl 7986
law 8021
subst 8010 7985 7990 8020 8022
subst 7989 7991 7956 8009 8023
addS 60 5
law 8025
subst 7984 7986 7956 8024 8026
= 7979 6925
subst 8028 58 60 890 4799
subst 7980 7981 7956 8027 8029
mulS 6 1
law 8031
subst 7978 4797 7956 8030 8032
intro 8033
gen 8034
mp 7959 7976 8035
gen 8036
mp 63 7954 8037
intro 8038
* 51 192
= 8040 192
imp 56 8041
all 8042
* 51 0
= 8044 0
ind 56
mul0 51
law 8047
mp 8045 8046 8048
* 51 6
= 8050 1
+ 55 51
+ 5332 51
= 8053 1
+ 55 0
s 8055
+ 5332 0
s 8057
= 8058 1
s 55
s 5332
= 8061 192
refl 8060
law 8063
subst 8062 55 1 890 8064
= 8058 192
add0 55
law 8067
refl 8056
law 8069
subst 8066 8055 55 8068 8070
subst 8059 8060 192 8065 8071
addS 55 0
law 8073
subst 8054 8056 192 8072 8074
mulS 51 1
law 8076
subst 8051 8052 192 8075 8077
intro 8078
gen 8079
mp 8043 8049 8080
mp 57 8039 8081
intro 8082
= 6621 1
+ 7767 1
+ 2127 5
= 8086 1
= 8086 13
refl 8085
law 8089
subst 8088 7767 0 7771 8090
subst 8087 2 1 3349 8091
mulS 1 0
law 8093
subst 8084 8085 1 8092 8094
gen 8095
mp 54 8083 8096
intro 8097
* 0 192
= 8099 0
imp 49 8100
all 8101
* 0 0
= 8103 0
ind 49
mul0 0
law 8106
mp 8104 8105 8107
* 0 6
= 8109 1
+ 48 0
+ 675 0
= 8112 1
add0 48
law 8114
subst 8113 48 0 890 8115
mulS 0 1
law 8117
subst 8110 8111 0 8116 8118
intro 8119
gen 8120
mp 8102 8108 8121
mp 50 8098 8122
intro 8123
= 112 25
imp 8125 2168
= 127 8
imp 8127 2247
all 8128
spec 40 17 890
spec 8129 5 8130
spec 8126 1 8131
= 645 1
spec 14 5 891
subst 8133 13 8 8134 890
subst 5578 42 8 8135 2994
mp 36 8132 8136
intro 8137
gen 8138
gen 8139
gen 8140
mp 47 8124 8141
intro 8142
+ 17 192
= 8144 6919
imp 8145 37
imp 38 8146
all 8147
= 4371 2137
imp 8149 103
ind 38
subst 7735 2137 1 4415 890
subst 608 4371 1 8152 5689
intro 8153
mp 8150 8151 8154
= 6997 9
inj 25 8
law 8157
+ 111 6
= 8159 1
subst 8160 6919 9 7902 890
= 1 8159
addS 17 1
law 8163
refl 8144
law 8165
subst 8162 8144 6997 8164 8166
subst 7000 8144 9 8161 8167
mp 8156 8158 8168
mp 36 890 8169
intro 8170
intro 8171
gen 8172
mp 8148 8155 8173
gen 8174
gen 8175
mp 41 8143 8176
intro 8177
+ 111 18
= 8179 1
+ 336 5
= 8181 1
+ 3041 1
+ 17 112
= 353 8184
spec 7121 17 7122
spec 8185 1 8186
= 8181 13
refl 19
law 8189
subst 8188 18 3041 3051 8190
subst 8182 8183 31 8187 8191
= 1 8181
+ 336 1
+ 111 25
= 8194 8195
spec 5875 5 5876
spec 8196 1 8197
subst 8193 19 20 8198 8190
subst 8180 19 31 8192 8199
gen 8200
gen 8201
gen 8202
mp 35 8178 8203
intro 8204
+ 17 13
+ 134 17
= 1 8207
spec 5875 1 5876
spec 7120 5 8209
refl 26
law 8211
subst 8208 26 8206 8210 8212
= 8179 112
refl 20
law 8215
subst 8214 8 13 6192 8216
subst 8180 8206 26 8213 8217
subst 8182 20 26 8218 8198
gen 8219
gen 8220
gen 8221
mp 30 8205 8222
intro 8223
+ 18 192
+ 17 6919
= 8225 8226
imp 21 8227
all 8228
+ 8 0
+ 5 2137
= 8230 8231
ind 21
+ 18 0
= 8234 1
= 18 25
= 1 4371
refl 2137
law 8238
subst 8237 2137 1 4415 8239
subst 8236 1 2137 8240 5691
add0 8
law 8242
subst 8235 8 8231 8241 8243
mp 8232 8233 8244
+ 336 6
= 8246 1
s 19
s 8181
= 8249 1
s 20
s 8179
= 8252 1
+ 17 9
+ 111 7855
= 8255 112
= 1 6933
subst 8257 6919 9 7902 6974
refl 8254
law 8259
subst 8256 9 6919 8258 8260
= 1 8255
addS 17 8
law 8263
subst 8262 8254 8251 8264 8260
subst 8253 8254 8226 8261 8265
= 8249 192
refl 8248
law 8268
subst 8267 19 20 890 8269
subst 8250 8251 8226 8266 8270
addS 18 1
law 8272
subst 8247 8248 8226 8271 8273
intro 8274
gen 8275
mp 8229 8245 8276
gen 8277
gen 8278
mp 24 8224 8279
intro 8280
+ 192 5
= 6919 8282
imp 14 8283
all 8284
= 2137 2
ind 14
= 1 6227
refl 2
law 8289
subst 8288 2 1 3349 8290
subst 7733 1 2 8291 4415
mp 8286 8287 8292
= 7855 1
s 13
+ 6 17
= 1 8296
spec 11 1 890
spec 10 5 8298
refl 8282
law 8300
subst 8297 8282 8295 8299 8301
= 7855 192
refl 9
law 8304
subst 8303 8 13 890 8305
subst 8294 8295 8282 8302 8306
subst 6934 9 8282 8307 7902
intro 8308
gen 8309
mp 8285 8293 8310
gen 8311
mp 16 8281 8312
intro 8313
+ 6 192
s 6919
= 8315 8316
imp 10 8317
all 8318
+ 192 0
= 8320 4412
ind 10
+ 6 0
= 8323 1
subst 6874 1 2137 8240 6896
add0 192
law 8326
subst 8324 192 4412 8325 8327
mp 8321 8322 8328
+ 167 6
= 8330 1
s 7
s 6935
= 8333 1
s 9
s 7855
= 8336 192
refl 8335
law 8338
subst 8337 9 6919 8258 8339
= 8333 192
refl 8332
law 8342
subst 8341 7 9 890 8343
subst 8334 8335 8316 8340 8344
addS 6 1
law 8346
subst 8331 8332 8316 8345 8347
intro 8348
gen 8349
mp 8319 8329 8350
gen 8351
mp 12 8314 8352
intro 8353
+ 0 192
= 8355 192
imp 3 8356
all 8357
= 2134 0
ind 3
mp 8359 8360 2136
+ 0 6
= 8362 1
s 2
s 6227
= 8365 192
refl 8364
law 8367
subst 8366 2 1 890 8368
addS 0 1
law 8370
subst 8363 8364 192 8369 8371
intro 8372
gen 8373
mp 8358 8361 8374
mp 4 8354 8375"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 11
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 9
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 7
theorem result5 : part5.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part5.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 11 result3
    (link Peanis.Theory.pa target part3.rest 9 result4
    (link Peanis.Theory.pa target part4.rest 7 result5 bodyOk))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((n1 = (n2 + n2)) → False)) → False) → (((∀ n2 : Nat, ((n0 = (n2 + n2)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ (n1 + (Nat.succ 0))) + n2) = n0) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (n1 = (n2 + n2))) → ((∃ n2 : Nat, (n0 = (n2 + n2))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → (∃ n2 : Nat, (((Nat.succ (n1 + (Nat.succ 0))) + n2) = n0))))))) :=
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
