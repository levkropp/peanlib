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
  peanis_table% "v n4
s 0
v n0
+ 1 2
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
z
= 10 11
imp 9 12
+ 4 2
= 14 0
imp 15 6
all 16
imp 17 6
v n6
+ 19 4
v n7
= 20 21
s 11
s 23
+ 24 2
* 23 10
s 26
= 25 27
imp 28 6
all 29
imp 30 6
v n2
* 2 27
+ 33 23
= 32 34
imp 35 6
all 36
imp 37 6
imp 38 6
imp 31 39
imp 40 6
s 32
+ 42 2
v n12
= 43 44
imp 45 6
all 46
imp 47 6
s 10
+ 49 2
* 42 4
s 51
= 50 52
imp 53 6
all 54
imp 55 6
* 2 52
+ 57 10
= 0 58
imp 59 6
all 60
imp 61 6
imp 62 6
imp 56 63
imp 64 6
* 42 10
s 66
+ 67 2
s 42
* 69 4
s 70
= 68 71
imp 72 6
all 73
imp 74 6
* 2 71
+ 76 66
= 0 77
imp 78 6
all 79
imp 80 6
imp 81 6
imp 75 82
imp 83 6
imp 65 84
imp 48 85
all 86
all 87
v n5
s 89
+ 90 2
v n10
s 92
* 93 10
s 94
= 91 95
imp 96 6
all 97
imp 98 6
* 2 95
+ 100 89
= 32 101
imp 102 6
all 103
imp 104 6
imp 105 6
imp 99 106
imp 107 6
imp 108 6
imp 88 109
imp 110 6
imp 111 6
imp 41 112
imp 113 6
imp 114 6
all 115
imp 116 6
imp 117 6
all 118
imp 119 6
v n11
= 43 121
imp 122 6
all 123
imp 124 6
imp 125 85
all 126
all 127
v n9
s 129
* 130 10
s 131
= 3 132
imp 133 6
all 134
imp 135 6
* 2 132
+ 137 0
= 32 138
imp 139 6
all 140
imp 141 6
imp 142 6
imp 136 143
imp 144 6
imp 145 6
imp 128 146
imp 147 6
imp 148 6
imp 41 149
imp 150 6
imp 151 6
all 152
imp 153 6
imp 154 6
all 155
imp 156 6
v n8
= 43 158
imp 159 6
all 160
imp 161 6
imp 162 85
all 163
all 164
s 4
+ 166 2
s 19
* 168 10
s 169
= 167 170
imp 171 6
all 172
imp 173 6
* 2 170
+ 175 4
= 32 176
imp 177 6
all 178
imp 179 6
imp 180 6
imp 174 181
imp 182 6
imp 183 6
imp 165 184
imp 185 6
imp 186 6
imp 41 187
imp 188 6
imp 189 6
all 190
imp 191 6
imp 192 6
all 193
imp 194 6
* 10 2
* 196 89
= 197 32
imp 198 6
imp 195 199
imp 200 6
imp 201 6
imp 157 202
imp 203 6
imp 204 6
imp 120 205
imp 206 6
imp 207 6
imp 22 208
imp 209 6
imp 210 6
all 211
imp 212 6
imp 213 6
all 214
imp 215 6
imp 216 6
all 217
imp 218 6
imp 219 6
all 220
imp 221 6
imp 18 222
imp 223 6
imp 13 224
imp 225 6
+ 0 23
s 227
+ 228 2
+ 4 23
= 229 230
imp 231 6
all 232
imp 233 6
= 2 11
imp 234 235
+ 230 2
= 237 227
imp 238 6
all 239
imp 240 6
+ 19 23
+ 242 4
+ 21 23
= 243 244
+ 44 23
= 43 246
imp 247 6
all 248
imp 249 6
imp 250 85
all 251
all 252
+ 92 23
s 254
* 255 10
s 256
= 91 257
imp 258 6
all 259
imp 260 6
* 2 257
+ 262 89
= 32 263
imp 264 6
all 265
imp 266 6
imp 267 6
imp 261 268
imp 269 6
imp 270 6
imp 253 271
imp 272 6
imp 273 6
imp 41 274
imp 275 6
imp 276 6
all 277
imp 278 6
imp 279 6
all 280
imp 281 6
+ 121 23
= 43 283
imp 284 6
all 285
imp 286 6
imp 287 85
all 288
all 289
+ 129 23
s 291
* 292 10
s 293
= 3 294
imp 295 6
all 296
imp 297 6
* 2 294
+ 299 0
= 32 300
imp 301 6
all 302
imp 303 6
imp 304 6
imp 298 305
imp 306 6
imp 307 6
imp 290 308
imp 309 6
imp 310 6
imp 41 311
imp 312 6
imp 313 6
all 314
imp 315 6
imp 316 6
all 317
imp 318 6
* 196 0
= 320 32
imp 321 6
imp 195 322
imp 323 6
imp 324 6
imp 319 325
imp 326 6
imp 327 6
imp 282 328
imp 329 6
imp 330 6
imp 245 331
imp 332 6
imp 333 6
all 334
imp 335 6
imp 336 6
all 337
imp 338 6
imp 339 6
all 340
imp 341 6
imp 342 6
all 343
imp 344 6
imp 241 345
imp 346 6
imp 236 347
imp 348 6
* 230 10
+ 32 23
* 2 351
= 350 352
imp 349 353
imp 226 354
all 355
all 356
all 357
all 358"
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
* 69 1
* 17 59
= 82 83
all 84
all 85
all 86
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
= 8 0
imp 216 191
all 217
all 218
* 17 193
* 5 193
= 220 221
imp 222 37
imp 117 223
all 224
all 225
all 226
all 223
all 228
all 229
= 7 17
imp 231 89
all 232
imp 233 89
imp 200 234
all 235
all 236
imp 186 89
imp 238 204
all 239
all 240
s 51
+ 242 1
* 51 5
s 244
= 243 245
imp 246 89
all 247
imp 248 89
* 1 245
+ 250 51
= 17 251
imp 252 89
all 253
imp 254 89
imp 255 89
imp 249 256
imp 257 89
= 169 0
imp 259 89
all 260
imp 261 89
* 168 112
s 263
= 7 264
imp 265 89
all 266
imp 267 89
* 1 264
+ 269 5
= 127 270
imp 271 89
all 272
imp 273 89
imp 274 89
imp 268 275
imp 276 89
* 168 5
s 278
+ 279 1
s 168
* 281 112
s 282
= 280 283
imp 284 89
all 285
imp 286 89
* 1 283
+ 288 278
= 127 289
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 277 296
imp 262 297
all 298
all 299
imp 258 89
imp 300 301
imp 302 89
imp 303 89
imp 258 304
imp 305 89
imp 306 89
all 307
imp 308 89
imp 309 89
all 310
imp 311 89
+ 51 1
= 313 6
imp 314 89
all 315
imp 316 89
all 317
= 313 17
imp 319 89
all 320
imp 321 89
= 313 5
imp 323 89
all 324
imp 325 89
= 313 69
imp 327 89
all 328
imp 329 89
imp 326 330
imp 322 331
all 332
all 333
* 112 1
= 335 17
imp 336 89
all 337
imp 338 89
= 335 69
imp 340 89
all 341
imp 342 89
imp 339 343
all 344
all 345
all 346
imp 173 108
all 348
all 349
= 25 69
imp 351 89
all 352
imp 353 89
imp 326 354
all 355
all 356
= 8 112
imp 358 89
all 359
imp 360 89
= 59 17
imp 362 89
all 363
imp 364 89
imp 361 365
imp 326 366
all 367
imp 121 89
imp 368 369
imp 370 89
imp 371 89
imp 326 372
imp 373 89
imp 374 89
all 375
imp 376 89
all 377
all 378
s 112
= 7 380
imp 381 89
all 382
imp 383 89
* 380 1
+ 385 5
= 386 17
imp 387 89
all 388
imp 389 89
imp 390 89
imp 384 391
imp 392 89
imp 393 89
all 394
imp 395 89
all 396
all 397
* 264 1
+ 399 5
= 400 127
imp 401 89
all 402
imp 403 89
imp 404 89
imp 268 405
imp 406 89
imp 407 277
all 408
all 409
all 410
all 411
imp 277 89
all 413
imp 414 89
all 415
all 416
all 417
imp 326 197
all 419
* 5 5
* 5 421
s 422
= 58 423
imp 424 89
all 425
imp 426 89
imp 326 427
all 428
* 112 17
* 430 59
* 148 70
= 431 432
all 433
all 434
all 435
all 436
= 313 127
imp 438 89
all 439
imp 440 89
= 8 127
imp 442 89
all 443
imp 444 89
v n5
= 59 446
imp 447 89
all 448
imp 449 89
imp 445 450
imp 326 451
all 452
= 25 112
imp 454 89
all 455
imp 456 89
* 168 446
s 458
* 459 5
* 380 446
s 461
* 462 1
s 463
= 460 464
imp 465 89
all 466
imp 467 89
imp 468 89
all 469
imp 470 89
imp 234 471
imp 457 472
imp 453 473
imp 441 474
all 475
all 476
all 477
all 478
s 70
* 5 480
+ 481 1
* 17 482
s 483
s 69
* 485 480
= 484 486
all 487
all 488
all 489
= 59 112
imp 491 89
all 492
imp 493 89
imp 204 494
imp 326 495
all 496
= 7 112
imp 498 89
all 499
imp 500 89
* 6 127
s 502
* 503 1
* 380 127
s 505
* 506 17
s 507
= 504 508
imp 509 89
all 510
imp 511 89
imp 501 512
all 513
imp 514 89
all 515
imp 516 89
imp 497 517
imp 322 518
all 519
all 520
s 385
+ 430 5
* 522 523
+ 17 524
* 1 523
+ 526 17
* 527 380
+ 528 5
= 525 529
all 530
all 531
all 532
all 533
= 169 506
imp 535 89
all 536
imp 537 89
* 1 506
+ 539 17
= 446 540
imp 541 89
all 542
imp 543 89
imp 544 89
imp 538 545
imp 546 89
* 506 1
= 548 5
imp 549 89
all 550
imp 551 89
+ 446 5
= 553 540
imp 554 89
all 555
imp 556 89
imp 557 89
imp 538 558
imp 559 89
imp 552 560
imp 547 561
all 562
all 563
all 564
all 565
all 566
= 313 112
imp 568 89
all 569
imp 570 89
= 59 127
imp 572 89
all 573
imp 574 89
imp 361 575
imp 326 576
all 577
= 5 540
imp 579 89
all 580
imp 581 89
imp 582 89
imp 538 583
imp 584 89
= 169 446
imp 586 89
all 587
imp 588 89
v n6
* 168 590
s 591
= 7 592
imp 593 89
all 594
imp 595 89
v n7
* 1 592
+ 598 5
= 597 599
imp 600 89
all 601
imp 602 89
imp 603 89
imp 596 604
imp 605 89
= 112 599
imp 607 89
all 608
imp 609 89
imp 610 89
imp 596 611
imp 612 89
imp 606 613
imp 589 614
all 615
all 616
imp 617 89
imp 585 618
imp 619 89
imp 620 89
all 621
imp 622 89
imp 361 623
imp 578 624
imp 571 625
all 626
all 627
all 628
all 629
imp 277 445
all 631
all 632
all 633
all 634
s 127
+ 636 1
s 446
= 637 638
imp 639 89
all 640
imp 641 89
* 636 5
+ 643 112
= 644 446
* 636 1
+ 646 17
= 647 446
imp 648 204
imp 645 649
imp 642 650
all 651
all 652
all 653
all 654
all 655
all 656
= 169 380
imp 658 89
all 659
imp 660 89
+ 385 17
= 662 127
imp 663 89
all 664
imp 665 89
imp 666 89
imp 661 667
imp 668 89
= 386 127
imp 670 89
all 671
imp 672 89
imp 673 89
imp 384 674
imp 675 89
imp 676 104
imp 669 677
all 678
all 679
all 680
all 681
imp 277 407
all 683
all 684
all 685
all 686
= 7 506
imp 688 89
all 689
imp 690 89
+ 539 5
= 446 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 691 697
imp 698 89
imp 699 104
imp 547 700
all 701
all 702
all 703
all 704
all 705
= 128 5
imp 707 89
all 708
imp 709 89
* 168 127
s 711
= 7 712
imp 713 89
all 714
imp 715 89
* 1 712
+ 717 5
= 112 718
imp 719 89
all 720
imp 721 89
imp 722 89
imp 716 723
imp 724 89
imp 606 725
imp 589 726
all 727
all 728
imp 729 89
all 730
imp 731 89
imp 710 732
imp 368 733
imp 326 734
all 735
all 736
all 737
all 738
+ 380 1
s 643
= 740 741
imp 742 89
all 743
imp 744 89
* 1 741
+ 746 112
= 17 747
imp 748 89
all 749
imp 750 89
imp 751 89
imp 745 752
imp 753 89
= 169 590
imp 755 89
all 756
imp 757 89
* 168 597
s 759
= 7 760
imp 761 89
all 762
imp 763 89
v n8
* 1 760
+ 766 5
= 765 767
imp 768 89
all 769
imp 770 89
imp 771 89
imp 764 772
imp 773 89
imp 774 277
imp 758 775
all 776
all 777
imp 778 89
imp 754 779
imp 780 89
imp 781 89
all 782
imp 783 89
imp 784 89
all 785
imp 786 89
all 787
all 788
all 789
all 790
* 168 765
s 792
= 7 793
imp 794 89
all 795
imp 796 89
v n9
* 1 793
+ 799 5
= 798 800
imp 801 89
all 802
imp 803 89
imp 804 89
imp 797 805
imp 806 89
imp 807 606
imp 589 808
all 809
all 810
= 169 112
imp 812 89
all 813
imp 814 89
= 446 718
imp 816 89
all 817
imp 818 89
imp 819 89
imp 716 820
imp 821 89
imp 822 606
imp 815 823
imp 811 824
all 825
all 826
all 827
all 828
all 829
all 830
all 831
imp 758 297
all 833
all 834
imp 754 89
imp 835 836
imp 837 89
imp 838 89
imp 258 839
imp 840 89
imp 841 89
all 842
imp 843 89
imp 844 89
all 845
imp 846 89
s 590
= 169 848
imp 849 89
all 850
imp 851 89
imp 852 297
all 853
all 854
* 636 112
s 856
+ 857 1
s 636
* 859 5
s 860
= 858 861
imp 862 89
all 863
imp 864 89
* 1 861
+ 866 856
= 17 867
imp 868 89
all 869
imp 870 89
imp 871 89
imp 865 872
imp 873 89
imp 874 89
imp 855 875
imp 876 89
imp 877 89
imp 258 878
imp 879 89
imp 880 89
all 881
imp 882 89
imp 883 89
all 884
imp 885 89
imp 847 886
all 887
all 888
imp 847 89
all 890
imp 891 89
all 892
= 740 245
imp 894 89
all 895
imp 896 89
+ 250 112
= 17 898
imp 899 89
all 900
imp 901 89
imp 902 89
imp 897 903
imp 904 89
imp 905 89
imp 300 906
imp 907 89
imp 908 89
imp 258 909
imp 910 89
imp 911 89
all 912
imp 913 89
imp 914 89
all 915
imp 916 89
= 1 51
imp 917 918
all 919
= 740 861
imp 921 89
all 922
imp 923 89
+ 866 112
= 17 925
imp 926 89
all 927
imp 928 89
imp 929 89
imp 924 930
imp 931 89
imp 932 89
imp 855 933
imp 934 89
imp 935 89
imp 258 936
imp 937 89
imp 938 89
all 939
imp 940 89
imp 941 89
all 942
imp 943 89
= 169 597
imp 945 89
all 946
imp 947 89
imp 948 297
all 949
all 950
* 638 5
s 952
= 740 953
imp 954 89
all 955
imp 956 89
* 1 953
+ 958 112
= 17 959
imp 960 89
all 961
imp 962 89
imp 963 89
imp 957 964
imp 965 89
imp 966 89
imp 951 967
imp 968 89
imp 969 89
imp 258 970
imp 971 89
imp 972 89
all 973
imp 974 89
imp 975 89
all 976
imp 977 89
* 168 1
= 5 979
imp 980 89
imp 978 981
imp 982 89
imp 983 89
all 984
imp 985 89
imp 944 986
all 987
all 988
imp 847 326
all 990
all 991
= 637 953
imp 993 89
all 994
imp 995 89
+ 958 127
= 17 997
imp 998 89
all 999
imp 1000 89
imp 1001 89
imp 996 1002
imp 1003 89
imp 1004 89
imp 951 1005
imp 1006 89
imp 1007 89
imp 258 1008
imp 1009 89
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
all 1014
imp 1015 89
imp 978 104
imp 1016 1017
all 1018
all 1019
all 1020
s 597
+ 1022 1
= 1023 590
imp 1024 89
all 1025
imp 1026 89
= 127 0
imp 1027 1028
+ 590 1
= 1030 597
imp 1031 89
all 1032
imp 1033 89
+ 798 112
v n10
= 1035 1036
v n15
= 169 1038
imp 1039 89
all 1040
imp 1041 89
imp 1042 297
all 1043
all 1044
+ 638 1
v n13
s 1047
* 1048 5
s 1049
= 1046 1050
imp 1051 89
all 1052
imp 1053 89
* 1 1050
+ 1055 446
= 17 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1054 1061
imp 1062 89
imp 1063 89
imp 1045 1064
imp 1065 89
imp 1066 89
imp 258 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
v n14
= 169 1076
imp 1077 89
all 1078
imp 1079 89
imp 1080 297
all 1081
all 1082
v n12
s 1084
* 1085 5
s 1086
= 637 1087
imp 1088 89
all 1089
imp 1090 89
* 1 1087
+ 1092 127
= 17 1093
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
imp 1091 1098
imp 1099 89
imp 1100 89
imp 1083 1101
imp 1102 89
imp 1103 89
imp 258 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
= 169 765
imp 1113 89
all 1114
imp 1115 89
imp 1116 297
all 1117
all 1118
* 848 5
s 1120
= 740 1121
imp 1122 89
all 1123
imp 1124 89
* 1 1121
+ 1126 112
= 17 1127
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
imp 1125 1132
imp 1133 89
imp 1134 89
imp 1119 1135
imp 1136 89
imp 1137 89
imp 258 1138
imp 1139 89
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
* 59 765
= 1147 17
imp 1148 89
imp 1146 1149
imp 1150 89
imp 1151 89
imp 1112 1152
imp 1153 89
imp 1154 89
imp 1075 1155
imp 1156 89
imp 1157 89
imp 1037 1158
imp 1159 89
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
imp 1034 1172
imp 1173 89
imp 1029 1174
imp 1175 89
+ 446 112
= 1177 590
v n11
= 169 1179
imp 1180 89
all 1181
imp 1182 89
imp 1183 297
all 1184
all 1185
s 798
* 1187 5
s 1188
= 1046 1189
imp 1190 89
all 1191
imp 1192 89
* 1 1189
+ 1194 446
= 17 1195
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
imp 1193 1200
imp 1201 89
imp 1202 89
imp 1186 1203
imp 1204 89
imp 1205 89
imp 258 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
= 169 1036
imp 1215 89
all 1216
imp 1217 89
imp 1218 297
all 1219
all 1220
s 765
* 1222 5
s 1223
= 637 1224
imp 1225 89
all 1226
imp 1227 89
* 1 1224
+ 1229 127
= 17 1230
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
imp 1228 1235
imp 1236 89
imp 1237 89
imp 1221 1238
imp 1239 89
imp 1240 89
imp 258 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
* 59 127
= 1250 17
imp 1146 1251
imp 1249 1252
imp 1214 1253
imp 1178 1254
imp 1176 1255
all 1256
all 1257
all 1258
all 1259
all 1260
all 1261
all 1262
= 740 17
imp 1264 89
all 1265
imp 1266 89
imp 1267 191
imp 1251 89
imp 1146 1269
imp 1270 89
imp 1271 89
imp 1249 1272
imp 1273 89
imp 1274 89
imp 1214 1275
imp 1276 89
imp 1277 89
imp 1178 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
imp 457 1292
imp 1293 89
imp 1268 1294
imp 1295 89
imp 1296 191
imp 1267 1297
all 1298
all 1299
all 1300
= 637 112
imp 1302 89
all 1303
imp 1304 89
= 5 0
imp 1305 1306
= 113 127
imp 1308 89
all 1309
imp 1310 89
+ 590 112
= 1312 597
= 169 1084
imp 1314 89
all 1315
imp 1316 89
imp 1317 297
all 1318
all 1319
s 1036
* 1321 5
s 1322
= 1046 1323
imp 1324 89
all 1325
imp 1326 89
* 1 1323
+ 1328 446
= 17 1329
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
imp 1327 1334
imp 1335 89
imp 1336 89
imp 1320 1337
imp 1338 89
imp 1339 89
imp 258 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
= 637 1189
imp 1349 89
all 1350
imp 1351 89
+ 1194 127
= 17 1353
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
imp 1352 1358
imp 1359 89
imp 1360 89
imp 1186 1361
imp 1362 89
imp 1363 89
imp 258 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
* 59 446
= 1373 17
imp 1374 89
imp 1146 1375
imp 1376 89
imp 1377 89
imp 1372 1378
imp 1379 89
imp 1380 89
imp 1348 1381
imp 1382 89
imp 1383 89
imp 1313 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
imp 1311 1398
imp 1399 89
imp 1307 1400
imp 1401 89
+ 859 1
= 1403 380
imp 1404 89
all 1405
imp 1406 89
imp 1407 191
= 740 636
imp 1409 89
all 1410
imp 1411 89
+ 848 112
= 1413 1022
= 169 1085
imp 1415 89
all 1416
imp 1417 89
imp 1418 297
all 1419
all 1420
s 1321
* 1422 5
s 1423
= 1046 1424
imp 1425 89
all 1426
imp 1427 89
* 1 1424
+ 1429 446
= 17 1430
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
imp 1428 1435
imp 1436 89
imp 1437 89
imp 1421 1438
imp 1439 89
imp 1440 89
imp 258 1441
imp 1442 89
imp 1443 89
all 1444
imp 1445 89
imp 1446 89
all 1447
imp 1448 89
s 1179
= 169 1450
imp 1451 89
all 1452
imp 1453 89
imp 1454 297
all 1455
all 1456
s 1187
* 1458 5
s 1459
= 637 1460
imp 1461 89
all 1462
imp 1463 89
* 1 1460
+ 1465 127
= 17 1466
imp 1467 89
all 1468
imp 1469 89
imp 1470 89
imp 1464 1471
imp 1472 89
imp 1473 89
imp 1457 1474
imp 1475 89
imp 1476 89
imp 258 1477
imp 1478 89
imp 1479 89
all 1480
imp 1481 89
imp 1482 89
all 1483
imp 1484 89
imp 1485 1272
imp 1486 89
imp 1487 89
imp 1449 1488
imp 1489 89
imp 1490 89
imp 1414 1491
imp 1492 89
imp 1493 89
all 1494
imp 1495 89
imp 1496 89
all 1497
imp 1498 89
imp 1499 89
all 1500
imp 1501 89
imp 1502 89
all 1503
imp 1504 89
imp 1412 1505
imp 1506 89
imp 1408 1507
imp 1508 89
* 380 5
* 1 168
= 1510 1511
imp 1509 1512
imp 1402 1513
all 1514
all 1515
all 1516
all 1517
+ 127 51
* 1519 17
= 1520 1
+ 17 51
* 1 1522
* 636 17
= 1524 1
* 5 380
= 1526 1
* 1 17
+ 1 1528
+ 112 51
* 5 1530
= 1 1531
= 1531 1
+ 51 17
* 1 1534
+ 51 112
* 5 1536
= 1537 1
+ 52 1528
* 5 51
* 5 112
+ 1540 1541
+ 1 1541
= 1542 1543
hyp
spec 53 1 1545
refl 1539
law 1547
subst 1544 52 1 1546 1548
* 5 313
+ 1540 59
= 1550 1551
spec 74 1 1545
spec 73 51 1553
spec 1552 17 1554
subst 1538 1539 1529 1549 1555
= 1531 59
+ 1 112
= 113 1558
spec 15 17 1545
spec 1559 51 1560
refl 1523
law 1562
subst 1557 1522 1534 1561 1563
subst 1533 1535 1529 1556 1564
subst 1532 1523 1529 1565 1563
= 1526 59
= 380 1
= 1 1530
= 1530 1
+ 17 0
s 1571
+ 112 0
s 1573
= 1574 193
add0 17
law 1576
refl 1572
law 1578
subst 1575 1571 17 1577 1579
addS 17 0
law 1581
subst 1570 1572 168 1580 1582
refl 1522
law 1584
subst 1569 1522 168 1583 1585
subst 1568 1522 1534 1561 1586
refl 1511
law 1588
subst 1567 168 1534 1587 1589
subst 1527 1535 1529 1556 1590
subst 1527 1529 1523 1566 1591
= 1046 127
imp 1593 89
all 1594
imp 1595 89
= 17 0
imp 1596 1597
= 128 446
imp 1599 89
all 1600
imp 1601 89
+ 597 112
= 1603 765
= 169 1047
imp 1605 89
all 1606
imp 1607 89
imp 1608 297
all 1609
all 1610
* 1450 5
s 1612
= 1046 1613
imp 1614 89
all 1615
imp 1616 89
* 1 1613
+ 1618 446
= 17 1619
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
imp 1617 1624
imp 1625 89
imp 1626 89
imp 1611 1627
imp 1628 89
imp 1629 89
imp 258 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
= 637 1323
imp 1639 89
all 1640
imp 1641 89
+ 1328 127
= 17 1643
imp 1644 89
all 1645
imp 1646 89
imp 1647 89
imp 1642 1648
imp 1649 89
imp 1650 89
imp 1320 1651
imp 1652 89
imp 1653 89
imp 258 1654
imp 1655 89
imp 1656 89
all 1657
imp 1658 89
imp 1659 89
all 1660
imp 1661 89
* 59 590
= 1663 17
imp 1664 89
imp 1146 1665
imp 1666 89
imp 1667 89
imp 1662 1668
imp 1669 89
imp 1670 89
imp 1638 1671
imp 1672 89
imp 1673 89
imp 1604 1674
imp 1675 89
imp 1676 89
all 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
imp 1685 89
all 1686
imp 1687 89
imp 1602 1688
imp 1689 89
imp 1598 1690
imp 1691 89
s 638
+ 1693 1
= 1694 636
imp 1695 89
all 1696
imp 1697 89
imp 1698 191
+ 1022 112
= 1700 1222
= 169 1048
imp 1702 89
all 1703
imp 1704 89
imp 1705 297
all 1706
all 1707
s 1450
* 1709 5
s 1710
= 1046 1711
imp 1712 89
all 1713
imp 1714 89
* 1 1711
+ 1716 446
= 17 1717
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
imp 1715 1722
imp 1723 89
imp 1724 89
imp 1708 1725
imp 1726 89
imp 1727 89
imp 258 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
all 1734
imp 1735 89
= 637 1424
imp 1737 89
all 1738
imp 1739 89
+ 1429 127
= 17 1741
imp 1742 89
all 1743
imp 1744 89
imp 1745 89
imp 1740 1746
imp 1747 89
imp 1748 89
imp 1421 1749
imp 1750 89
imp 1751 89
imp 258 1752
imp 1753 89
imp 1754 89
all 1755
imp 1756 89
imp 1757 89
all 1758
imp 1759 89
imp 1760 1272
imp 1761 89
imp 1762 89
imp 1736 1763
imp 1764 89
imp 1765 89
imp 1701 1766
imp 1767 89
imp 1768 89
all 1769
imp 1770 89
imp 1771 89
all 1772
imp 1773 89
imp 1774 89
all 1775
imp 1776 89
imp 1777 89
all 1778
imp 1779 89
imp 642 1780
imp 1781 89
imp 1699 1782
imp 1783 89
* 1 380
= 1524 1785
imp 1784 1786
imp 1692 1787
+ 848 1
= 1789 446
imp 1790 89
all 1791
imp 1792 89
imp 1793 1306
+ 446 1
= 1795 590
imp 1796 89
all 1797
imp 1798 89
+ 765 112
= 1800 798
= 1046 1087
imp 1802 89
all 1803
imp 1804 89
+ 1092 446
= 17 1806
imp 1807 89
all 1808
imp 1809 89
imp 1810 89
imp 1805 1811
imp 1812 89
imp 1813 89
imp 1083 1814
imp 1815 89
imp 1816 89
imp 258 1817
imp 1818 89
imp 1819 89
all 1820
imp 1821 89
imp 1822 89
all 1823
imp 1824 89
= 637 1613
imp 1826 89
all 1827
imp 1828 89
+ 1618 127
= 17 1830
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
imp 1829 1835
imp 1836 89
imp 1837 89
imp 1611 1838
imp 1839 89
imp 1840 89
imp 258 1841
imp 1842 89
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
all 1847
imp 1848 89
imp 1849 1378
imp 1850 89
imp 1851 89
imp 1825 1852
imp 1853 89
imp 1854 89
imp 1801 1855
imp 1856 89
imp 1857 89
all 1858
imp 1859 89
imp 1860 89
all 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
imp 1799 1869
imp 1870 89
imp 1794 1871
imp 1872 89
s 848
+ 1874 1
= 1875 638
imp 1876 89
all 1877
imp 1878 89
imp 1879 191
= 1046 848
imp 1881 89
all 1882
imp 1883 89
+ 1222 112
= 1885 1187
s 1076
= 169 1887
imp 1888 89
all 1889
imp 1890 89
imp 1891 297
all 1892
all 1893
s 1085
* 1895 5
s 1896
= 1046 1897
imp 1898 89
all 1899
imp 1900 89
* 1 1897
+ 1902 446
= 17 1903
imp 1904 89
all 1905
imp 1906 89
imp 1907 89
imp 1901 1908
imp 1909 89
imp 1910 89
imp 1894 1911
imp 1912 89
imp 1913 89
imp 258 1914
imp 1915 89
imp 1916 89
all 1917
imp 1918 89
imp 1919 89
all 1920
imp 1921 89
= 637 1711
imp 1923 89
all 1924
imp 1925 89
+ 1716 127
= 17 1927
imp 1928 89
all 1929
imp 1930 89
imp 1931 89
imp 1926 1932
imp 1933 89
imp 1934 89
imp 1708 1935
imp 1936 89
imp 1937 89
imp 258 1938
imp 1939 89
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
all 1944
imp 1945 89
imp 1946 1272
imp 1947 89
imp 1948 89
imp 1922 1949
imp 1950 89
imp 1951 89
imp 1886 1952
imp 1953 89
imp 1954 89
all 1955
imp 1956 89
imp 1957 89
all 1958
imp 1959 89
imp 1960 89
all 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
imp 1884 1966
imp 1967 89
imp 1880 1968
imp 1969 89
* 1 636
= 952 1971
imp 1970 1972
imp 1873 1973
all 1974
= 1023 112
imp 1976 89
all 1977
imp 1978 89
imp 1979 1306
= 113 597
imp 1981 89
all 1982
imp 1983 89
= 1312 1036
imp 1075 1381
imp 1986 89
imp 1987 89
imp 1985 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
imp 1984 2002
imp 2003 89
imp 1980 2004
imp 2005 89
s 1022
+ 2007 1
= 2008 380
imp 2009 89
all 2010
imp 2011 89
imp 2012 191
= 740 1022
imp 2014 89
all 2015
imp 2016 89
= 1413 1321
s 1038
= 169 2019
imp 2020 89
all 2021
imp 2022 89
imp 2023 297
all 2024
all 2025
s 1048
* 2027 5
s 2028
= 1046 2029
imp 2030 89
all 2031
imp 2032 89
* 1 2029
+ 2034 446
= 17 2035
imp 2036 89
all 2037
imp 2038 89
imp 2039 89
imp 2033 2040
imp 2041 89
imp 2042 89
imp 2026 2043
imp 2044 89
imp 2045 89
imp 258 2046
imp 2047 89
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
imp 2054 1488
imp 2055 89
imp 2056 89
imp 2018 2057
imp 2058 89
imp 2059 89
all 2060
imp 2061 89
imp 2062 89
all 2063
imp 2064 89
imp 2065 89
all 2066
imp 2067 89
imp 2068 89
all 2069
imp 2070 89
imp 2017 2071
imp 2072 89
imp 2013 2073
imp 2074 89
= 1120 1511
imp 2075 2076
imp 2006 2077
all 2078
all 2079
spec 1517 112 1545
spec 2080 17 2081
spec 1975 5 2082
spec 1788 1 2083
mp 1402 2084 1545
= 1694 5
imp 2086 89
all 2087
imp 2088 89
imp 2089 1306
= 8 638
imp 2091 89
all 2092
imp 2093 89
+ 127 112
= 2095 1222
= 169 798
imp 2097 89
all 2098
imp 2099 89
imp 2100 297
all 2101
all 2102
* 1022 5
s 2104
= 637 2105
imp 2106 89
all 2107
imp 2108 89
* 1 2105
+ 2110 127
= 17 2111
imp 2112 89
all 2113
imp 2114 89
imp 2115 89
imp 2109 2116
imp 2117 89
imp 2118 89
imp 2103 2119
imp 2120 89
imp 2121 89
imp 258 2122
imp 2123 89
imp 2124 89
all 2125
imp 2126 89
imp 2127 89
all 2128
imp 2129 89
imp 2130 1378
imp 2131 89
imp 2132 89
imp 1736 2133
imp 2134 89
imp 2135 89
imp 2096 2136
imp 2137 89
imp 2138 89
all 2139
imp 2140 89
imp 2141 89
all 2142
imp 2143 89
imp 2144 89
all 2145
imp 2146 89
imp 2147 89
all 2148
imp 2149 89
imp 2094 2150
imp 2151 89
imp 2090 2152
imp 2153 89
= 1 380
refl 168
law 2156
subst 2155 168 1534 1587 2157
subst 1570 1534 168 2158 1561
= 7 1519
imp 2160 89
all 2161
imp 2162 89
imp 2163 1306
+ 1519 1
= 2165 5
imp 2166 89
all 2167
imp 2168 89
+ 597 51
+ 2170 112
= 2171 127
= 1046 2105
imp 2173 89
all 2174
imp 2175 89
+ 2110 446
= 17 2177
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
imp 2176 2182
imp 2183 89
imp 2184 89
imp 2103 2185
imp 2186 89
imp 2187 89
imp 258 2188
imp 2189 89
imp 2190 89
all 2191
imp 2192 89
imp 2193 89
all 2194
imp 2195 89
+ 1084 51
= 169 2197
imp 2198 89
all 2199
imp 2200 89
imp 2201 297
all 2202
all 2203
+ 1036 51
s 2205
* 2206 5
s 2207
= 637 2208
imp 2209 89
all 2210
imp 2211 89
* 1 2208
+ 2213 127
= 17 2214
imp 2215 89
all 2216
imp 2217 89
imp 2218 89
imp 2212 2219
imp 2220 89
imp 2221 89
imp 2204 2222
imp 2223 89
imp 2224 89
imp 258 2225
imp 2226 89
imp 2227 89
all 2228
imp 2229 89
imp 2230 89
all 2231
imp 2232 89
imp 2233 1378
imp 2234 89
imp 2235 89
imp 2196 2236
imp 2237 89
imp 2238 89
imp 2172 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
imp 2250 89
all 2251
imp 2252 89
imp 2169 2253
imp 2254 89
imp 2164 2255
imp 2256 89
= 1519 1
= 1 636
= 636 1
+ 1 127
= 128 2261
spec 15 112 1545
spec 2262 51 2263
= 1 1519
+ 127 0
s 2266
= 2267 193
add0 112
law 2269
refl 1574
law 2271
subst 2268 1573 112 2270 2272
addS 112 0
law 2274
subst 2258 1574 380 2273 2275
refl 1530
law 2277
subst 2265 1530 380 2276 2278
subst 2260 1530 1536 2264 2279
refl 380
law 2281
subst 2259 380 1536 2280 2282
subst 2258 1536 380 2283 2264
subst 2257 1530 380 2284 1545
subst 2154 1522 168 2159 2285
mp 1509 2085 2286
subst 1525 1511 1523 1592 2287
+ 5 1541
= 1 1524
* 1536 5
+ 51 127
* 2292 17
= 2293 1
+ 244 148
* 51 17
+ 2296 146
= 2297 1
+ 5 148
+ 17 146
= 2300 25
* 127 1
* 1 127
= 2302 2303
spec 66 112 1545
spec 2304 5 2305
refl 2299
law 2307
subst 2301 148 1541 2306 2308
+ 1 146
= 2297 2310
spec 56 5 1545
refl 2295
law 2313
subst 2311 244 5 2312 2314
subst 2298 2299 2289 2309 2315
* 2292 1
+ 55 2302
= 2317 2318
+ 51 5
* 2320 1
+ 55 59
= 2321 2322
all 2323
spec 80 51 1545
spec 2324 112 2325
spec 2319 5 2326
subst 2294 2295 2289 2316 2327
= 1524 1528
refl 1510
law 2330
subst 2329 380 1536 2280 2331
subst 1525 2291 2289 2328 2332
subst 2290 1510 2289 2333 2331
= 1520 1528
* 1530 5
refl 2336
law 2337
subst 2335 1530 1536 2264 2338
subst 1521 2291 2289 2328 2339
subst 1521 2289 1510 2334 2340
subst 1521 1510 1523 2288 2341
intro 2342
intro 2343
gen 2344
gen 2345
gen 2346
gen 2347
intro 2348
imp 1305 89
= 1046 5
imp 2351 89
all 2352
imp 2353 89
imp 2354 89
= 8 446
imp 2356 89
all 2357
imp 2358 89
imp 2355 2359
spec 240 112 1545
spec 2360 17 2361
mp 2350 2362 1545
= 1524 1526
= 740 1224
imp 2365 89
all 2366
imp 2367 89
+ 1229 112
= 17 2369
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
imp 2368 2374
imp 2375 89
imp 2376 89
imp 1221 2377
imp 2378 89
imp 2379 89
imp 258 2380
imp 2381 89
imp 2382 89
all 2383
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
imp 2388 89
all 2389
spec 892 127 1545
* 638 112
* 17 636
= 2392 2393
* 848 127
* 112 638
= 2395 2396
imp 1146 89
all 2398
spec 892 17 1545
* 1022 446
* 127 848
= 2401 2402
= 69 193
imp 2404 89
all 2405
= 59 0
imp 2407 89
spec 198 59 1545
= 0 59
= 0 1
imp 2411 89
imp 326 2412
spec 189 0 1545
spec 2413 59 2414
= 313 148
imp 2416 89
all 2417
imp 2418 89
imp 326 2419
imp 571 2420
spec 333 5 1545
spec 2421 1 2422
= 740 1323
imp 2424 89
all 2425
imp 2426 89
+ 1328 112
= 17 2428
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
imp 2427 2433
imp 2434 89
imp 2435 89
imp 1320 2436
imp 2437 89
imp 2438 89
imp 258 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
imp 2447 326
spec 991 590 1545
spec 2448 5 2449
mp 1372 2450 1545
mp 322 2423 2451
= 740 2105
imp 2453 89
all 2454
imp 2455 89
+ 2110 112
= 17 2457
imp 2458 89
all 2459
imp 2460 89
imp 2461 89
imp 2456 2462
imp 2463 89
imp 2464 89
imp 2103 2465
imp 2466 89
imp 2467 89
imp 258 2468
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
imp 2473 89
all 2474
imp 2475 89
imp 2476 326
spec 991 112 1545
spec 2477 1 2478
mp 1146 2479 1545
mp 326 2452 2480
mp 330 2415 2481
= 1 69
refl 59
law 2484
subst 2483 59 0 1545 2485
mp 2410 2482 2486
intro 2487
mp 2408 2409 2488
* 1222 590
* 446 1022
= 2490 2491
* 2490 193
* 2491 193
= 2493 2494
* 1187 597
* 2496 193
* 590 1222
* 2498 193
= 2497 2499
= 2496 2498
imp 2500 2501
* 1321 765
* 2503 193
= 2504 221
= 2503 5
imp 2505 2506
all 2507
spec 229 2490 1545
spec 2508 2491 2509
spec 2502 1 2510
* 2496 1
* 2498 1
= 2512 2513
* 2496 430
= 2515 1
* 69 590
* 1222 2517
* 2491 69
* 430 597
* 1187 2520
= 2521 1
* 1222 112
* 1187 127
= 2524 1
* 1022 17
* 2526 5
* 2527 446
* 2523 17
* 2529 590
= 2530 1
* 17 446
* 5 2532
* 446 597
* 17 2534
* 5 2535
+ 2533 2536
* 2498 430
= 1 2538
= 2538 1
+ 446 2534
* 5 17
* 2541 2542
* 590 765
+ 590 2544
* 17 112
* 2545 2546
= 2547 1
* 446 2542
* 2534 2542
+ 2549 2550
* 590 2546
* 2544 2546
+ 2552 2553
= 2554 1
+ 2533 2550
* 112 590
* 17 2557
+ 2558 2553
+ 2558 1
= 2559 2560
= 2553 1
* 17 597
* 5 2563
* 446 2564
* 112 765
* 17 2566
* 590 2567
= 2568 1
* 446 2563
* 5 2570
* 590 2566
* 17 2572
= 2573 70
= 2572 1
* 2532 597
* 2557 1
* 590 1
* 112 2578
= 2577 2579
* 127 5
* 2581 1
* 127 59
= 2582 2583
all 2584
spec 86 17 1545
spec 2585 446 2586
spec 2580 597 2587
* 446 17
* 2589 597
* 590 112
* 2591 765
* 1 765
= 2592 2593
* 1 590
= 2578 2595
spec 66 446 1545
spec 2596 17 2597
refl 2590
law 2599
subst 2594 2589 2532 2598 2600
= 1 2592
* 2591 1
* 590 335
= 2603 2604
* 597 5
* 2606 1
* 597 59
= 2607 2608
all 2609
spec 86 446 1545
spec 2610 17 2611
spec 2605 597 2612
subst 2602 2590 2570 2613 2600
subst 2575 2590 2576 2601 2614
subst 2575 2576 2535 2588 2615
refl 2571
law 2617
subst 2574 2570 2535 2616 2618
* 5 446
* 2620 2563
* 17 590
* 2622 1
* 17 2578
= 2623 2624
* 148 1
* 112 59
= 2626 2627
all 2628
spec 86 5 1545
spec 2629 446 2630
spec 2625 2563 2631
* 446 5
* 2633 2563
* 590 17
* 2635 2566
* 1 2566
= 2636 2637
spec 2596 5 2597
refl 2634
law 2640
subst 2638 2633 2620 2639 2641
= 1 2636
* 2635 1
* 590 70
= 2644 2645
spec 2610 5 2611
spec 2646 2563 2647
subst 2643 2634 2565 2648 2641
subst 2569 2634 2621 2642 2649
subst 2569 2621 2571 2632 2650
subst 2569 2571 2536 2619 2651
* 597 2542
* 446 2653
* 765 2546
* 590 2655
= 2656 2578
= 2655 1
* 597 17
* 5 2659
* 765 112
* 17 2661
= 2662 70
* 765 1
= 2664 2593
spec 66 597 1545
spec 2665 17 2666
refl 2660
law 2668
subst 2663 2659 2563 2667 2669
* 5 597
* 2671 17
* 17 765
* 2673 1
* 17 2664
= 2674 2675
spec 2629 597 2630
spec 2676 17 2677
* 2606 17
* 765 17
* 2680 112
* 1 112
= 2681 2682
spec 2665 5 2666
refl 2679
law 2685
subst 2683 2606 2671 2684 2686
= 1 2681
* 2680 1
* 765 70
= 2689 2690
* 798 5
* 2692 1
* 798 59
= 2693 2694
all 2695
spec 86 597 1545
spec 2696 5 2697
spec 2691 17 2698
subst 2688 2679 2653 2699 2686
subst 2658 2679 2672 2687 2700
subst 2658 2672 2660 2678 2701
subst 2658 2660 2564 2670 2702
refl 2654
law 2704
subst 2657 2653 2564 2703 2705
* 2544 1
* 590 2664
= 2707 2708
spec 2610 597 2611
spec 2709 2542 2710
subst 2562 2654 2565 2706 2711
subst 2562 2565 2536 2652 2712
refl 2556
law 2714
subst 2561 2550 2536 2713 2715
+ 1 2553
= 2554 2717
= 2552 1
* 5 2589
* 17 2591
= 2721 70
refl 2720
law 2723
subst 2722 2589 2532 2598 2724
* 2620 17
spec 2625 17 2631
* 2633 17
* 2635 112
= 2729 2682
refl 2728
law 2731
subst 2730 2633 2620 2639 2732
= 1 2729
spec 2646 17 2647
subst 2734 2728 2549 2735 2732
subst 2719 2728 2726 2733 2736
subst 2719 2726 2720 2727 2737
subst 2719 2720 2533 2725 2738
refl 2551
law 2740
subst 2718 2549 2533 2739 2741
subst 2555 2556 2537 2716 2742
* 2545 1
+ 2578 2707
= 2744 2745
+ 597 5
* 2747 1
* 597 1
+ 2749 59
= 2748 2750
all 2751
spec 80 446 1545
spec 2752 2534 2753
spec 2746 2542 2754
subst 2548 2551 2537 2743 2755
* 2541 69
* 2545 430
= 2758 2744
= 335 2682
spec 66 17 1545
spec 2760 5 2761
refl 2757
law 2763
subst 2759 69 2542 2762 2764
* 1 430
= 2538 2766
= 2498 1
+ 51 597
* 446 2769
+ 51 765
* 590 2771
= 2772 1
* 446 51
+ 2774 2534
* 590 51
+ 2776 2544
+ 1 2544
= 2777 2778
spec 53 446 1545
refl 2775
law 2781
subst 2779 2774 446 2780 2782
* 590 313
+ 2776 2578
= 2784 2785
* 597 8
+ 2606 2749
= 2787 2788
all 2789
spec 74 446 1545
spec 2790 51 2791
spec 2786 597 2792
subst 2773 2775 2541 2783 2793
= 2498 2578
= 1222 1
+ 765 1
+ 1 765
= 2797 2798
spec 15 597 1545
spec 2799 51 2800
+ 765 51
= 1 2802
= 2802 1
+ 597 0
s 2805
+ 765 0
s 2807
= 2808 193
add0 597
law 2810
refl 2806
law 2812
subst 2809 2805 597 2811 2813
addS 597 0
law 2815
subst 2804 2806 1022 2814 2816
refl 2170
law 2818
subst 2803 2170 1022 2817 2819
subst 2796 2170 2769 2801 2820
refl 2491
law 2822
subst 2795 1022 2769 2821 2823
subst 2768 2770 2541 2794 2824
refl 2519
law 2826
subst 2767 2491 2541 2825 2827
subst 2540 2757 2543 2765 2828
subst 2540 2543 2537 2756 2829
subst 2539 2519 2537 2830 2827
+ 2542 2564
* 2832 446
+ 2546 2567
* 2834 590
= 2835 1
* 2542 446
* 2564 446
+ 2837 2838
* 2546 590
* 2567 590
+ 2840 2841
= 2842 1
+ 2533 2838
+ 2558 2841
= 2845 2560
= 2841 1
* 2563 446
* 5 2848
* 2566 590
* 17 2850
= 2851 70
= 2850 1
* 597 446
* 17 2854
* 765 590
* 112 2856
= 2857 335
spec 2665 446 2666
refl 2855
law 2860
subst 2858 2854 2534 2859 2861
* 2566 1
* 112 2664
= 2863 2864
spec 2585 597 2586
spec 2865 446 2866
subst 2853 2855 2535 2862 2867
refl 2849
law 2869
subst 2852 2848 2535 2868 2870
* 2567 1
* 17 2863
= 2872 2873
spec 2629 2563 2630
spec 2874 446 2875
subst 2847 2849 2536 2871 2876
refl 2844
law 2878
subst 2846 2838 2536 2877 2879
+ 1 2841
= 2842 2881
* 2546 1
* 17 335
= 2883 2884
spec 2629 17 2630
spec 2885 446 2886
refl 2839
law 2888
subst 2882 2837 2533 2887 2889
subst 2843 2844 2537 2880 2890
* 2834 1
+ 2883 2872
= 2892 2893
* 112 127
+ 2895 5
* 2896 1
* 2895 1
+ 2898 59
= 2897 2899
all 2900
spec 80 2542 1545
spec 2901 2564 2902
spec 2894 446 2903
subst 2836 2839 2537 2891 2904
= 2530 2595
= 2529 1
+ 17 2563
* 2908 5
+ 112 2566
* 2910 17
= 2911 1
* 2563 5
+ 69 2913
* 2566 17
+ 430 2915
= 2916 1
+ 2542 2913
+ 2546 2915
+ 2546 1
= 2919 2920
= 2915 1
* 17 2671
* 112 2673
= 2924 1
* 2542 597
spec 2885 597 2886
* 69 597
* 430 765
= 2929 2593
refl 2928
law 2931
subst 2930 69 2542 2762 2932
= 1 2929
* 430 1
* 112 70
= 2935 2936
spec 2585 5 2586
spec 2937 597 2938
subst 2934 2928 2923 2939 2932
subst 2925 2928 2926 2933 2940
subst 2925 2926 2564 2927 2941
* 17 2606
* 112 2680
= 2944 335
refl 2943
law 2946
subst 2945 2606 2671 2684 2947
spec 2865 5 2866
subst 2922 2943 2923 2948 2949
subst 2922 2923 2564 2942 2950
refl 2918
law 2952
subst 2921 2913 2564 2951 2953
+ 1 2915
= 2916 2955
refl 2914
law 2957
subst 2956 69 2542 2762 2958
subst 2917 2918 2832 2954 2959
* 2910 1
+ 335 2863
= 2961 2962
+ 127 5
* 2964 1
+ 2302 59
= 2965 2966
all 2967
spec 80 17 1545
spec 2968 2563 2969
spec 2963 5 2970
subst 2912 2914 2832 2960 2971
= 2529 1528
= 2523 1
* 2769 17
* 2771 112
= 2976 1
+ 2296 2659
* 51 112
+ 2979 2661
= 2980 1
+ 17 2659
+ 112 2661
= 2983 113
refl 2982
law 2985
subst 2984 2659 2563 2667 2986
+ 1 2661
= 2980 2988
spec 56 17 1545
refl 2978
law 2991
subst 2989 2296 17 2990 2992
subst 2981 2982 2908 2987 2993
* 2771 1
+ 55 2664
= 2995 2996
spec 2324 597 2325
spec 2997 17 2998
subst 2977 2978 2908 2994 2999
= 2523 2682
refl 2526
law 3002
subst 3001 1022 2769 2821 3003
subst 2974 2975 2908 3000 3004
refl 2527
law 3006
subst 2973 2526 2908 3005 3007
subst 2907 2909 2832 2972 3008
refl 2528
law 3010
subst 2906 2527 2832 3009 3011
subst 2531 2833 2537 2905 3012
subst 2531 2537 2519 2831 3013
= 1 2530
* 1321 446
s 3016
+ 3017 1
= 3018 1424
imp 3019 89
all 3020
imp 3021 89
+ 1429 3016
= 17 3023
imp 3024 89
all 3025
imp 3026 89
imp 3027 89
imp 3022 3028
imp 3029 89
imp 3030 89
imp 1421 3031
imp 3032 89
imp 3033 89
imp 258 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
all 3040
imp 3041 89
* 1450 590
s 3043
+ 3044 1
= 3045 1711
imp 3046 89
all 3047
imp 3048 89
+ 1716 3043
= 17 3050
imp 3051 89
all 3052
imp 3053 89
imp 3054 89
imp 3049 3055
imp 3056 89
imp 3057 89
imp 1708 3058
imp 3059 89
imp 3060 89
imp 258 3061
imp 3062 89
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
all 3067
imp 3068 89
+ 1022 127
= 3070 1222
+ 1458 1
= 3072 1222
imp 3073 89
all 3074
imp 3075 89
= 446 0
imp 3076 3077
+ 1222 1
= 3079 1187
imp 3080 89
all 3081
imp 3082 89
+ 1450 112
= 3084 1085
v n17
s 3086
= 169 3087
imp 3088 89
all 3089
imp 3090 89
imp 3091 297
all 3092
all 3093
s 2019
* 3095 5
s 3096
= 1046 3097
imp 3098 89
all 3099
imp 3100 89
* 1 3097
+ 3102 446
= 17 3103
imp 3104 89
all 3105
imp 3106 89
imp 3107 89
imp 3101 3108
imp 3109 89
imp 3110 89
imp 3094 3111
imp 3112 89
imp 3113 89
imp 258 3114
imp 3115 89
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
all 3120
imp 3121 89
v n16
s 3123
= 169 3124
imp 3125 89
all 3126
imp 3127 89
imp 3128 297
all 3129
all 3130
s 1887
* 3132 5
s 3133
= 637 3134
imp 3135 89
all 3136
imp 3137 89
* 1 3134
+ 3139 127
= 17 3140
imp 3141 89
all 3142
imp 3143 89
imp 3144 89
imp 3138 3145
imp 3146 89
imp 3147 89
imp 3131 3148
imp 3149 89
imp 3150 89
imp 258 3151
imp 3152 89
imp 3153 89
all 3154
imp 3155 89
imp 3156 89
all 3157
imp 3158 89
* 59 798
= 3160 17
imp 3161 89
imp 1146 3162
imp 3163 89
imp 3164 89
imp 3159 3165
imp 3166 89
imp 3167 89
imp 3122 3168
imp 3169 89
imp 3170 89
imp 3085 3171
imp 3172 89
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
imp 3179 89
all 3180
imp 3181 89
imp 3182 89
all 3183
imp 3184 89
imp 3083 3185
imp 3186 89
imp 3078 3187
imp 3188 89
+ 1422 1
= 3190 1187
imp 3191 89
all 3192
imp 3193 89
= 590 0
imp 3194 3195
+ 1187 1
= 3197 1321
imp 3198 89
all 3199
imp 3200 89
+ 1085 112
= 3202 1048
v n18
s 3204
= 169 3205
imp 3206 89
all 3207
imp 3208 89
imp 3209 297
all 3210
all 3211
s 3124
* 3213 5
s 3214
= 1046 3215
imp 3216 89
all 3217
imp 3218 89
* 1 3215
+ 3220 446
= 17 3221
imp 3222 89
all 3223
imp 3224 89
imp 3225 89
imp 3219 3226
imp 3227 89
imp 3228 89
imp 3212 3229
imp 3230 89
imp 3231 89
imp 258 3232
imp 3233 89
imp 3234 89
all 3235
imp 3236 89
imp 3237 89
all 3238
imp 3239 89
= 637 3097
imp 3241 89
all 3242
imp 3243 89
+ 3102 127
= 17 3245
imp 3246 89
all 3247
imp 3248 89
imp 3249 89
imp 3244 3250
imp 3251 89
imp 3252 89
imp 3094 3253
imp 3254 89
imp 3255 89
imp 258 3256
imp 3257 89
imp 3258 89
all 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
* 59 1036
= 3265 17
imp 3266 89
imp 1146 3267
imp 3268 89
imp 3269 89
imp 3264 3270
imp 3271 89
imp 3272 89
imp 3240 3273
imp 3274 89
imp 3275 89
imp 3203 3276
imp 3277 89
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
all 3282
imp 3283 89
imp 3284 89
all 3285
imp 3286 89
imp 3287 89
all 3288
imp 3289 89
imp 3201 3290
imp 3291 89
imp 3196 3292
imp 3293 89
+ 1222 446
= 3295 1187
* 1085 597
s 3297
+ 3298 1
= 3299 1897
imp 3300 89
all 3301
imp 3302 89
+ 1902 3297
= 17 3304
imp 3305 89
all 3306
imp 3307 89
imp 3308 89
imp 3303 3309
imp 3310 89
imp 3311 89
imp 1894 3312
imp 3313 89
imp 3314 89
imp 258 3315
imp 3316 89
imp 3317 89
all 3318
imp 3319 89
imp 3320 89
all 3321
imp 3322 89
* 2523 1
* 3324 590
= 3325 2524
imp 2388 3326
imp 3069 3327
imp 3323 3328
imp 3296 3329
imp 3294 3330
+ 1709 1
= 3332 1321
imp 3333 89
all 3334
imp 3335 89
= 597 0
imp 3336 3337
+ 1321 1
= 3339 1450
imp 3340 89
all 3341
imp 3342 89
+ 1048 112
= 3344 1887
v n19
s 3346
= 169 3347
imp 3348 89
all 3349
imp 3350 89
imp 3351 297
all 3352
all 3353
s 3087
* 3355 5
s 3356
= 1046 3357
imp 3358 89
all 3359
imp 3360 89
* 1 3357
+ 3362 446
= 17 3363
imp 3364 89
all 3365
imp 3366 89
imp 3367 89
imp 3361 3368
imp 3369 89
imp 3370 89
imp 3354 3371
imp 3372 89
imp 3373 89
imp 258 3374
imp 3375 89
imp 3376 89
all 3377
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
= 637 3215
imp 3383 89
all 3384
imp 3385 89
+ 3220 127
= 17 3387
imp 3388 89
all 3389
imp 3390 89
imp 3391 89
imp 3386 3392
imp 3393 89
imp 3394 89
imp 3212 3395
imp 3396 89
imp 3397 89
imp 258 3398
imp 3399 89
imp 3400 89
all 3401
imp 3402 89
imp 3403 89
all 3404
imp 3405 89
* 59 1179
= 3407 17
imp 3408 89
imp 1146 3409
imp 3410 89
imp 3411 89
imp 3406 3412
imp 3413 89
imp 3414 89
imp 3382 3415
imp 3416 89
imp 3417 89
imp 3345 3418
imp 3419 89
imp 3420 89
all 3421
imp 3422 89
imp 3423 89
all 3424
imp 3425 89
imp 3426 89
all 3427
imp 3428 89
imp 3429 89
all 3430
imp 3431 89
imp 3343 3432
imp 3433 89
imp 3338 3434
imp 3435 89
+ 1187 590
= 3437 1321
* 1048 765
s 3439
+ 3440 1
= 3441 2029
imp 3442 89
all 3443
imp 3444 89
+ 2034 3439
= 17 3446
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
imp 3445 3451
imp 3452 89
imp 3453 89
imp 2026 3454
imp 3455 89
imp 3456 89
imp 258 3457
imp 3458 89
imp 3459 89
all 3460
imp 3461 89
imp 3462 89
all 3463
imp 3464 89
= 637 1897
imp 3466 89
all 3467
imp 3468 89
+ 1902 127
= 17 3470
imp 3471 89
all 3472
imp 3473 89
imp 3474 89
imp 3469 3475
imp 3476 89
imp 3477 89
imp 1894 3478
imp 3479 89
imp 3480 89
imp 258 3481
imp 3482 89
imp 3483 89
all 3484
imp 3485 89
imp 3486 89
all 3487
imp 3488 89
= 740 1189
imp 3490 89
all 3491
imp 3492 89
+ 1194 112
= 17 3494
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
imp 3493 3499
imp 3500 89
imp 3501 89
imp 1186 3502
imp 3503 89
imp 3504 89
imp 258 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
* 59 597
= 3514 3016
imp 3513 3515
imp 3489 3516
imp 3465 3517
imp 3438 3518
imp 3436 3519
all 3520
+ 1895 1
= 3522 1450
imp 3523 89
all 3524
imp 3525 89
= 765 0
imp 3526 3527
+ 1450 1
= 3529 1085
imp 3530 89
all 3531
imp 3532 89
+ 1887 112
= 3534 2019
v n20
s 3536
= 169 3537
imp 3538 89
all 3539
imp 3540 89
imp 3541 297
all 3542
all 3543
s 3205
* 3545 5
s 3546
= 1046 3547
imp 3548 89
all 3549
imp 3550 89
* 1 3547
+ 3552 446
= 17 3553
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
imp 3551 3558
imp 3559 89
imp 3560 89
imp 3544 3561
imp 3562 89
imp 3563 89
imp 258 3564
imp 3565 89
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
= 637 3357
imp 3573 89
all 3574
imp 3575 89
+ 3362 127
= 17 3577
imp 3578 89
all 3579
imp 3580 89
imp 3581 89
imp 3576 3582
imp 3583 89
imp 3584 89
imp 3354 3585
imp 3586 89
imp 3587 89
imp 258 3588
imp 3589 89
imp 3590 89
all 3591
imp 3592 89
imp 3593 89
all 3594
imp 3595 89
* 59 1084
= 3597 17
imp 3598 89
imp 1146 3599
imp 3600 89
imp 3601 89
imp 3596 3602
imp 3603 89
imp 3604 89
imp 3572 3605
imp 3606 89
imp 3607 89
imp 3535 3608
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
all 3617
imp 3618 89
imp 3619 89
all 3620
imp 3621 89
imp 3533 3622
imp 3623 89
imp 3528 3624
imp 3625 89
+ 1321 597
= 3627 1450
= 1046 3134
imp 3629 89
all 3630
imp 3631 89
+ 3139 446
= 17 3633
imp 3634 89
all 3635
imp 3636 89
imp 3637 89
imp 3632 3638
imp 3639 89
imp 3640 89
imp 3131 3641
imp 3642 89
imp 3643 89
imp 258 3644
imp 3645 89
imp 3646 89
all 3647
imp 3648 89
imp 3649 89
all 3650
imp 3651 89
= 637 2029
imp 3653 89
all 3654
imp 3655 89
+ 2034 127
= 17 3657
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
imp 3656 3662
imp 3663 89
imp 3664 89
imp 2026 3665
imp 3666 89
imp 3667 89
imp 258 3668
imp 3669 89
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
imp 2447 1148
imp 3676 3677
imp 3652 3678
imp 3628 3679
imp 3626 3680
all 3681
all 3682
+ 2027 1
= 3684 1085
imp 3685 89
all 3686
imp 3687 89
= 798 0
imp 3688 3689
+ 1085 1
= 3691 1048
imp 3692 89
all 3693
imp 3694 89
+ 2019 112
= 3696 3124
v n21
s 3698
= 169 3699
imp 3700 89
all 3701
imp 3702 89
imp 3703 297
all 3704
all 3705
s 3347
* 3707 5
s 3708
= 1046 3709
imp 3710 89
all 3711
imp 3712 89
* 1 3709
+ 3714 446
= 17 3715
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
imp 3713 3720
imp 3721 89
imp 3722 89
imp 3706 3723
imp 3724 89
imp 3725 89
imp 258 3726
imp 3727 89
imp 3728 89
all 3729
imp 3730 89
imp 3731 89
all 3732
imp 3733 89
= 637 3547
imp 3735 89
all 3736
imp 3737 89
+ 3552 127
= 17 3739
imp 3740 89
all 3741
imp 3742 89
imp 3743 89
imp 3738 3744
imp 3745 89
imp 3746 89
imp 3544 3747
imp 3748 89
imp 3749 89
imp 258 3750
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
* 59 1047
= 3759 17
imp 3760 89
imp 1146 3761
imp 3762 89
imp 3763 89
imp 3758 3764
imp 3765 89
imp 3766 89
imp 3734 3767
imp 3768 89
imp 3769 89
imp 3697 3770
imp 3771 89
imp 3772 89
all 3773
imp 3774 89
imp 3775 89
all 3776
imp 3777 89
imp 3778 89
all 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
imp 3695 3784
imp 3785 89
imp 3690 3786
imp 3787 89
imp 1146 3161
imp 3159 3789
imp 3122 3790
imp 3085 3791
imp 3788 3792
all 3793
all 3794
all 3795
+ 3132 1
= 3797 1048
imp 3798 89
all 3799
imp 3800 89
imp 3801 1028
+ 1048 1
= 3803 1887
imp 3804 89
all 3805
imp 3806 89
+ 3124 112
= 3808 3087
v n22
s 3810
= 169 3811
imp 3812 89
all 3813
imp 3814 89
imp 3815 297
all 3816
all 3817
s 3537
* 3819 5
s 3820
= 1046 3821
imp 3822 89
all 3823
imp 3824 89
* 1 3821
+ 3826 446
= 17 3827
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
imp 3825 3832
imp 3833 89
imp 3834 89
imp 3818 3835
imp 3836 89
imp 3837 89
imp 258 3838
imp 3839 89
imp 3840 89
all 3841
imp 3842 89
imp 3843 89
all 3844
imp 3845 89
= 637 3709
imp 3847 89
all 3848
imp 3849 89
+ 3714 127
= 17 3851
imp 3852 89
all 3853
imp 3854 89
imp 3855 89
imp 3850 3856
imp 3857 89
imp 3858 89
imp 3706 3859
imp 3860 89
imp 3861 89
imp 258 3862
imp 3863 89
imp 3864 89
all 3865
imp 3866 89
imp 3867 89
all 3868
imp 3869 89
imp 3870 1152
imp 3871 89
imp 3872 89
imp 3846 3873
imp 3874 89
imp 3875 89
imp 3809 3876
imp 3877 89
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
all 3882
imp 3883 89
imp 3884 89
all 3885
imp 3886 89
imp 3887 89
all 3888
imp 3889 89
imp 3807 3890
imp 3891 89
imp 3802 3892
imp 3893 89
imp 3264 1252
imp 3240 3895
imp 3203 3896
imp 3894 3897
all 3898
all 3899
all 3900
all 3901
+ 3095 1
= 3903 590
imp 3904 89
all 3905
imp 3906 89
imp 3907 1028
= 1030 2019
imp 3909 89
all 3910
imp 3911 89
= 1035 3205
v n23
s 3914
= 169 3915
imp 3916 89
all 3917
imp 3918 89
imp 3919 297
all 3920
all 3921
s 3699
* 3923 5
s 3924
= 1046 3925
imp 3926 89
all 3927
imp 3928 89
* 1 3925
+ 3930 446
= 17 3931
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
imp 3929 3936
imp 3937 89
imp 3938 89
imp 3922 3939
imp 3940 89
imp 3941 89
imp 258 3942
imp 3943 89
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
imp 3950 1155
imp 3951 89
imp 3952 89
imp 3913 3953
imp 3954 89
imp 3955 89
all 3956
imp 3957 89
imp 3958 89
all 3959
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
imp 3964 89
all 3965
imp 3966 89
imp 3912 3967
imp 3968 89
imp 3908 3969
imp 3970 89
= 1177 1887
imp 3382 1253
imp 3972 3973
imp 3971 3974
all 3975
all 3976
all 3977
all 3978
all 3979
spec 1262 1222 1545
spec 3980 1022 3981
spec 3902 446 3982
spec 3796 127 3983
spec 3683 2523 3984
spec 3521 2526 3985
spec 3331 5 3986
mp 3189 3987 1545
= 3295 1
+ 597 127
s 3990
+ 765 446
s 3992
= 3993 193
refl 3991
law 3995
subst 3994 3990 765 1545 3996
+ 127 597
+ 51 3998
= 1 3993
= 3993 1
+ 3998 51
+ 446 765
+ 4003 51
= 4004 1
+ 127 2769
+ 446 313
+ 51 1795
= 4007 4008
+ 590 8
+ 5 1030
= 4010 4011
all 4012
spec 34 127 1545
spec 4013 51 4014
spec 4009 597 4015
+ 127 2170
+ 446 2802
= 4018 1795
refl 4017
law 4020
subst 4019 2170 2769 2801 4021
+ 4003 1
+ 446 2797
= 4023 4024
+ 590 5
+ 4026 1
= 4027 4010
all 4028
spec 23 127 1545
spec 4029 597 4030
spec 4025 51 4031
subst 4005 4017 4006 4022 4032
subst 4005 4006 3999 4016 4033
s 3998
= 1 4004
+ 3998 0
s 4037
+ 4003 0
s 4039
= 4040 193
add0 3998
law 4042
refl 4038
law 4044
subst 4041 4037 3998 4043 4045
addS 3998 0
law 4047
subst 4005 4038 4035 4046 4048
refl 4002
law 4050
subst 4036 4002 4035 4049 4051
spec 2799 127 2800
subst 3994 3990 3998 4053 3996
subst 4001 4035 4002 4052 4054
subst 4001 4002 3999 4034 4055
subst 4000 3991 3999 4056 3996
+ 2769 127
+ 2771 446
= 4059 1
+ 51 3990
+ 51 3992
= 4062 313
refl 4061
law 4064
subst 4063 3990 3998 4053 4065
+ 2771 1
+ 51 2797
= 4067 4068
+ 2320 1
+ 51 8
= 4070 4071
all 4072
spec 23 51 1545
spec 4073 597 4074
spec 4069 127 4075
subst 4060 4061 3999 4066 4076
+ 1 446
= 3295 4078
refl 3070
law 4080
subst 4079 1022 2769 2821 4081
subst 3989 4058 3999 4077 4082
subst 3989 3999 3991 4057 4083
subst 3989 3991 1222 3997 4084
mp 3071 3988 4085
= 1789 1613
imp 4087 89
all 4088
imp 4089 89
+ 1618 590
= 17 4091
imp 4092 89
all 4093
imp 4094 89
imp 4095 89
imp 4090 4096
imp 4097 89
imp 4098 89
imp 1611 4099
imp 4100 89
imp 4101 89
imp 258 4102
imp 4103 89
imp 4104 89
all 4105
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
= 740 1087
imp 4111 89
all 4112
imp 4113 89
+ 1092 112
= 17 4115
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
imp 4114 4120
imp 4121 89
imp 4122 89
imp 1083 4123
imp 4124 89
imp 4125 89
imp 258 4126
imp 4127 89
imp 4128 89
all 4129
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
* 1085 112
s 4135
+ 4136 1
= 4137 1897
imp 4138 89
all 4139
imp 4140 89
+ 1902 4135
= 17 4142
imp 4143 89
all 4144
imp 4145 89
imp 4146 89
imp 4141 4147
imp 4148 89
imp 4149 89
imp 1894 4150
imp 4151 89
imp 4152 89
imp 258 4153
imp 4154 89
imp 4155 89
all 4156
imp 4157 89
imp 4158 89
all 4159
imp 4160 89
imp 4134 4161
spec 888 765 1545
spec 4162 112 4163
mp 4110 4164 1545
mp 3069 4086 4165
= 740 1613
imp 4167 89
all 4168
imp 4169 89
+ 1618 112
= 17 4171
imp 4172 89
all 4173
imp 4174 89
imp 4175 89
imp 4170 4176
imp 4177 89
imp 4178 89
imp 1611 4179
imp 4180 89
imp 4181 89
imp 258 4182
imp 4183 89
imp 4184 89
all 4185
imp 4186 89
imp 4187 89
all 4188
imp 4189 89
* 1450 112
s 4191
+ 4192 1
= 4193 1711
imp 4194 89
all 4195
imp 4196 89
+ 1716 4191
= 17 4198
imp 4199 89
all 4200
imp 4201 89
imp 4202 89
imp 4197 4203
imp 4204 89
imp 4205 89
imp 1708 4206
imp 4207 89
imp 4208 89
imp 258 4209
imp 4210 89
imp 4211 89
all 4212
imp 4213 89
imp 4214 89
all 4215
imp 4216 89
imp 4190 4217
spec 888 597 1545
spec 4218 17 4219
mp 1348 4220 1545
mp 3042 4166 4221
mp 2130 4222 1545
subst 3015 2528 2523 4223 3011
subst 2525 2528 2519 3014 4224
* 1187 1
= 2521 4226
= 3990 765
= 3197 765
imp 4229 89
all 4230
imp 4231 89
imp 4232 3195
= 2797 798
imp 4234 89
all 4235
imp 4236 89
+ 1179 112
= 4238 1084
= 169 3086
imp 4240 89
all 4241
imp 4242 89
imp 4243 297
all 4244
all 4245
* 2019 5
s 4247
= 1046 4248
imp 4249 89
all 4250
imp 4251 89
* 1 4248
+ 4253 446
= 17 4254
imp 4255 89
all 4256
imp 4257 89
imp 4258 89
imp 4252 4259
imp 4260 89
imp 4261 89
imp 4246 4262
imp 4263 89
imp 4264 89
imp 258 4265
imp 4266 89
imp 4267 89
all 4268
imp 4269 89
imp 4270 89
all 4271
imp 4272 89
= 169 3123
imp 4274 89
all 4275
imp 4276 89
imp 4277 297
all 4278
all 4279
* 1887 5
s 4281
= 637 4282
imp 4283 89
all 4284
imp 4285 89
* 1 4282
+ 4287 127
= 17 4288
imp 4289 89
all 4290
imp 4291 89
imp 4292 89
imp 4286 4293
imp 4294 89
imp 4295 89
imp 4280 4296
imp 4297 89
imp 4298 89
imp 258 4299
imp 4300 89
imp 4301 89
all 4302
imp 4303 89
imp 4304 89
all 4305
imp 4306 89
imp 4307 3270
imp 4308 89
imp 4309 89
imp 4273 4310
imp 4311 89
imp 4312 89
imp 4239 4313
imp 4314 89
imp 4315 89
all 4316
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
imp 4321 89
all 4322
imp 4323 89
imp 4324 89
all 4325
imp 4326 89
imp 4237 4327
imp 4328 89
imp 4233 4329
imp 4330 89
= 3339 798
imp 4332 89
all 4333
imp 4334 89
imp 4335 3337
+ 798 1
= 4337 1036
imp 4338 89
all 4339
imp 4340 89
+ 1084 112
= 4342 1047
= 169 3204
imp 4344 89
all 4345
imp 4346 89
imp 4347 297
all 4348
all 4349
* 3124 5
s 4351
= 1046 4352
imp 4353 89
all 4354
imp 4355 89
* 1 4352
+ 4357 446
= 17 4358
imp 4359 89
all 4360
imp 4361 89
imp 4362 89
imp 4356 4363
imp 4364 89
imp 4365 89
imp 4350 4366
imp 4367 89
imp 4368 89
imp 258 4369
imp 4370 89
imp 4371 89
all 4372
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
= 637 4248
imp 4378 89
all 4379
imp 4380 89
+ 4253 127
= 17 4382
imp 4383 89
all 4384
imp 4385 89
imp 4386 89
imp 4381 4387
imp 4388 89
imp 4389 89
imp 4246 4390
imp 4391 89
imp 4392 89
imp 258 4393
imp 4394 89
imp 4395 89
all 4396
imp 4397 89
imp 4398 89
all 4399
imp 4400 89
imp 4401 3412
imp 4402 89
imp 4403 89
imp 4377 4404
imp 4405 89
imp 4406 89
imp 4343 4407
imp 4408 89
imp 4409 89
all 4410
imp 4411 89
imp 4412 89
all 4413
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
imp 4418 89
all 4419
imp 4420 89
imp 4341 4421
imp 4422 89
imp 4336 4423
imp 4424 89
= 3992 798
= 1023 1087
imp 4427 89
all 4428
imp 4429 89
+ 1092 597
= 17 4431
imp 4432 89
all 4433
imp 4434 89
imp 4435 89
imp 4430 4436
imp 4437 89
imp 4438 89
imp 1083 4439
imp 4440 89
imp 4441 89
imp 258 4442
imp 4443 89
imp 4444 89
all 4445
imp 4446 89
imp 4447 89
all 4448
imp 4449 89
* 335 597
= 4451 127
imp 2388 4452
imp 4110 4453
imp 4450 4454
imp 4426 4455
imp 4425 4456
= 3529 1036
imp 4458 89
all 4459
imp 4460 89
imp 4461 3527
+ 1036 1
= 4463 1179
imp 4464 89
all 4465
imp 4466 89
+ 1047 112
= 4468 1076
= 169 3346
imp 4470 89
all 4471
imp 4472 89
imp 4473 297
all 4474
all 4475
* 3087 5
s 4477
= 1046 4478
imp 4479 89
all 4480
imp 4481 89
* 1 4478
+ 4483 446
= 17 4484
imp 4485 89
all 4486
imp 4487 89
imp 4488 89
imp 4482 4489
imp 4490 89
imp 4491 89
imp 4476 4492
imp 4493 89
imp 4494 89
imp 258 4495
imp 4496 89
imp 4497 89
all 4498
imp 4499 89
imp 4500 89
all 4501
imp 4502 89
= 637 4352
imp 4504 89
all 4505
imp 4506 89
+ 4357 127
= 17 4508
imp 4509 89
all 4510
imp 4511 89
imp 4512 89
imp 4507 4513
imp 4514 89
imp 4515 89
imp 4350 4516
imp 4517 89
imp 4518 89
imp 258 4519
imp 4520 89
imp 4521 89
all 4522
imp 4523 89
imp 4524 89
all 4525
imp 4526 89
imp 4527 3602
imp 4528 89
imp 4529 89
imp 4503 4530
imp 4531 89
imp 4532 89
imp 4469 4533
imp 4534 89
imp 4535 89
all 4536
imp 4537 89
imp 4538 89
all 4539
imp 4540 89
imp 4541 89
all 4542
imp 4543 89
imp 4544 89
all 4545
imp 4546 89
imp 4467 4547
imp 4548 89
imp 4462 4549
imp 4550 89
+ 798 590
= 4552 1036
= 3079 1050
imp 4554 89
all 4555
imp 4556 89
+ 1055 765
= 17 4558
imp 4559 89
all 4560
imp 4561 89
imp 4562 89
imp 4557 4563
imp 4564 89
imp 4565 89
imp 1045 4566
imp 4567 89
imp 4568 89
imp 258 4569
imp 4570 89
imp 4571 89
all 4572
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
= 1147 446
imp 3513 4578
imp 1112 4579
imp 4577 4580
imp 4553 4581
imp 4551 4582
all 4583
= 3691 1179
imp 4585 89
all 4586
imp 4587 89
imp 4588 3689
+ 1179 1
= 4590 1084
imp 4591 89
all 4592
imp 4593 89
+ 1076 112
= 4595 1038
= 169 3536
imp 4597 89
all 4598
imp 4599 89
imp 4600 297
all 4601
all 4602
* 3205 5
s 4604
= 1046 4605
imp 4606 89
all 4607
imp 4608 89
* 1 4605
+ 4610 446
= 17 4611
imp 4612 89
all 4613
imp 4614 89
imp 4615 89
imp 4609 4616
imp 4617 89
imp 4618 89
imp 4603 4619
imp 4620 89
imp 4621 89
imp 258 4622
imp 4623 89
imp 4624 89
all 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
= 637 4478
imp 4631 89
all 4632
imp 4633 89
+ 4483 127
= 17 4635
imp 4636 89
all 4637
imp 4638 89
imp 4639 89
imp 4634 4640
imp 4641 89
imp 4642 89
imp 4476 4643
imp 4644 89
imp 4645 89
imp 258 4646
imp 4647 89
imp 4648 89
all 4649
imp 4650 89
imp 4651 89
all 4652
imp 4653 89
imp 4654 3764
imp 4655 89
imp 4656 89
imp 4630 4657
imp 4658 89
imp 4659 89
imp 4596 4660
imp 4661 89
imp 4662 89
all 4663
imp 4664 89
imp 4665 89
all 4666
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
imp 4594 4674
imp 4675 89
imp 4589 4676
imp 4677 89
+ 1036 597
= 4679 1179
= 1046 4282
imp 4681 89
all 4682
imp 4683 89
+ 4287 446
= 17 4685
imp 4686 89
all 4687
imp 4688 89
imp 4689 89
imp 4684 4690
imp 4691 89
imp 4692 89
imp 4280 4693
imp 4694 89
imp 4695 89
imp 258 4696
imp 4697 89
imp 4698 89
all 4699
imp 4700 89
imp 4701 89
all 4702
imp 4703 89
= 637 1050
imp 4705 89
all 4706
imp 4707 89
+ 1055 127
= 17 4709
imp 4710 89
all 4711
imp 4712 89
imp 4713 89
imp 4708 4714
imp 4715 89
imp 4716 89
imp 1045 4717
imp 4718 89
imp 4719 89
imp 258 4720
imp 4721 89
imp 4722 89
all 4723
imp 4724 89
imp 4725 89
all 4726
imp 4727 89
imp 2447 3161
imp 4728 4729
imp 4704 4730
imp 4680 4731
imp 4678 4732
all 4733
all 4734
= 3803 1084
imp 4736 89
all 4737
imp 4738 89
= 1036 0
imp 4739 4740
+ 1084 1
= 4742 1047
imp 4743 89
all 4744
imp 4745 89
+ 1038 112
= 4747 3123
= 169 3698
imp 4749 89
all 4750
imp 4751 89
imp 4752 297
all 4753
all 4754
* 3347 5
s 4756
= 1046 4757
imp 4758 89
all 4759
imp 4760 89
* 1 4757
+ 4762 446
= 17 4763
imp 4764 89
all 4765
imp 4766 89
imp 4767 89
imp 4761 4768
imp 4769 89
imp 4770 89
imp 4755 4771
imp 4772 89
imp 4773 89
imp 258 4774
imp 4775 89
imp 4776 89
all 4777
imp 4778 89
imp 4779 89
all 4780
imp 4781 89
= 637 4605
imp 4783 89
all 4784
imp 4785 89
+ 4610 127
= 17 4787
imp 4788 89
all 4789
imp 4790 89
imp 4791 89
imp 4786 4792
imp 4793 89
imp 4794 89
imp 4603 4795
imp 4796 89
imp 4797 89
imp 258 4798
imp 4799 89
imp 4800 89
all 4801
imp 4802 89
imp 4803 89
all 4804
imp 4805 89
* 59 1076
= 4807 17
imp 4808 89
imp 1146 4809
imp 4810 89
imp 4811 89
imp 4806 4812
imp 4813 89
imp 4814 89
imp 4782 4815
imp 4816 89
imp 4817 89
imp 4748 4818
imp 4819 89
imp 4820 89
all 4821
imp 4822 89
imp 4823 89
all 4824
imp 4825 89
imp 4826 89
all 4827
imp 4828 89
imp 4829 89
all 4830
imp 4831 89
imp 4746 4832
imp 4833 89
imp 4741 4834
imp 4835 89
imp 1146 3266
imp 4307 4837
imp 4273 4838
imp 4239 4839
imp 4836 4840
all 4841
all 4842
all 4843
+ 1887 1
= 4845 1047
imp 4846 89
all 4847
imp 4848 89
imp 4849 1028
+ 1047 1
= 4851 1076
imp 4852 89
all 4853
imp 4854 89
+ 3123 112
= 4856 3086
= 169 3810
imp 4858 89
all 4859
imp 4860 89
imp 4861 297
all 4862
all 4863
* 3537 5
s 4865
= 1046 4866
imp 4867 89
all 4868
imp 4869 89
* 1 4866
+ 4871 446
= 17 4872
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
imp 4870 4877
imp 4878 89
imp 4879 89
imp 4864 4880
imp 4881 89
imp 4882 89
imp 258 4883
imp 4884 89
imp 4885 89
all 4886
imp 4887 89
imp 4888 89
all 4889
imp 4890 89
= 637 4757
imp 4892 89
all 4893
imp 4894 89
+ 4762 127
= 17 4896
imp 4897 89
all 4898
imp 4899 89
imp 4900 89
imp 4895 4901
imp 4902 89
imp 4903 89
imp 4755 4904
imp 4905 89
imp 4906 89
imp 258 4907
imp 4908 89
imp 4909 89
all 4910
imp 4911 89
imp 4912 89
all 4913
imp 4914 89
imp 4915 1152
imp 4916 89
imp 4917 89
imp 4891 4918
imp 4919 89
imp 4920 89
imp 4857 4921
imp 4922 89
imp 4923 89
all 4924
imp 4925 89
imp 4926 89
all 4927
imp 4928 89
imp 4929 89
all 4930
imp 4931 89
imp 4932 89
all 4933
imp 4934 89
imp 4855 4935
imp 4936 89
imp 4850 4937
imp 4938 89
imp 4401 1252
imp 4377 4940
imp 4343 4941
imp 4939 4942
all 4943
all 4944
all 4945
all 4946
+ 2019 1
= 4948 590
imp 4949 89
all 4950
imp 4951 89
imp 4952 1028
= 1030 1038
imp 4954 89
all 4955
imp 4956 89
= 1035 3204
= 169 3914
imp 4959 89
all 4960
imp 4961 89
imp 4962 297
all 4963
all 4964
* 3699 5
s 4966
= 1046 4967
imp 4968 89
all 4969
imp 4970 89
* 1 4967
+ 4972 446
= 17 4973
imp 4974 89
all 4975
imp 4976 89
imp 4977 89
imp 4971 4978
imp 4979 89
imp 4980 89
imp 4965 4981
imp 4982 89
imp 4983 89
imp 258 4984
imp 4985 89
imp 4986 89
all 4987
imp 4988 89
imp 4989 89
all 4990
imp 4991 89
imp 4992 1155
imp 4993 89
imp 4994 89
imp 4958 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
imp 5000 89
all 5001
imp 5002 89
imp 5003 89
all 5004
imp 5005 89
imp 5006 89
all 5007
imp 5008 89
imp 4957 5009
imp 5010 89
imp 4953 5011
imp 5012 89
= 1177 1076
imp 4503 1253
imp 5014 5015
imp 5013 5016
all 5017
all 5018
all 5019
all 5020
all 5021
spec 1262 765 1545
spec 5022 597 5023
spec 4947 590 5024
spec 4844 127 5025
spec 4735 112 5026
spec 4584 17 5027
spec 4457 5 5028
mp 4331 5029 1545
mp 4228 5030 1545
mp 4110 5031 1545
mp 1348 5032 1545
mp 2130 5033 1545
refl 2518
law 5035
subst 4227 2517 112 5034 5036
subst 2522 2523 2519 4225 5037
* 5 2622
* 17 2544
* 5 5040
+ 5039 5041
= 1 2521
* 2771 5039
+ 51 798
* 112 597
* 17 5046
* 5045 5047
= 5048 1
* 51 5039
* 765 5039
+ 5050 5051
* 51 5047
* 798 5047
+ 5053 5054
= 5055 1
+ 5039 5051
+ 5047 5054
+ 5047 1
= 5058 5059
= 5054 1
* 765 2622
* 5 5062
* 798 5046
* 17 5064
= 5065 70
= 5064 1
* 17 2856
* 798 597
* 112 5069
= 5070 335
* 798 1
* 1 798
= 5072 5073
spec 66 765 1545
spec 5074 590 5075
refl 5068
law 5077
subst 5071 2856 2544 5076 5078
* 2673 590
* 112 798
* 5081 1
* 112 5072
= 5082 5083
spec 2585 765 2586
spec 5084 590 5085
* 2680 590
* 798 112
* 5088 597
* 1 597
= 5089 5090
spec 5074 17 5075
refl 5087
law 5093
subst 5091 2680 2673 5092 5094
= 1 5089
* 5088 1
* 798 335
= 5097 5098
* 1036 5
* 5100 1
* 1036 59
= 5101 5102
all 5103
spec 86 765 1545
spec 5104 17 5105
spec 5099 590 5106
subst 5096 5087 5062 5107 5094
subst 5067 5087 5080 5095 5108
subst 5067 5080 5068 5086 5109
subst 5067 5068 5040 5079 5110
refl 5063
law 5112
subst 5066 5062 5040 5111 5113
* 5 765
* 5115 2622
* 17 798
* 5117 1
* 17 5072
= 5118 5119
spec 2629 765 2630
spec 5120 2622 5121
* 765 5
* 5123 2622
* 798 17
* 5125 5046
* 1 5046
= 5126 5127
spec 5074 5 5075
refl 5124
law 5130
subst 5128 5123 5115 5129 5131
= 1 5126
* 5125 1
* 798 70
= 5134 5135
spec 5104 5 5105
spec 5136 2622 5137
subst 5133 5124 5051 5138 5131
subst 5061 5124 5116 5132 5139
subst 5061 5116 5063 5122 5140
subst 5061 5063 5041 5114 5141
refl 5057
law 5143
subst 5060 5051 5041 5142 5144
+ 1 5054
= 5055 5146
spec 56 5039 1545
refl 5052
law 5149
subst 5147 5050 5039 5148 5150
subst 5056 5057 5042 5145 5151
* 5045 1
+ 55 5072
= 5153 5154
spec 2324 765 2325
spec 5155 5039 5156
subst 5049 5052 5042 5152 5157
* 2771 2517
* 5045 2520
= 5160 5153
= 2520 1
* 2542 590
spec 2885 590 2886
= 2520 5090
refl 2517
law 5166
subst 5165 69 2542 2762 5167
subst 5162 5163 5039 5164 5168
refl 5159
law 5170
subst 5161 2517 5039 5169 5171
* 1 2520
= 2521 5173
= 1187 1
+ 1 798
= 4337 5176
spec 15 765 1545
spec 5177 51 5178
+ 798 51
= 1 5180
= 5180 1
+ 798 0
s 5183
= 5184 193
add0 765
law 5186
refl 2808
law 5188
subst 5185 2807 765 5187 5189
addS 765 0
law 5191
subst 5182 2808 1222 5190 5192
refl 2802
law 5194
subst 5181 2802 1222 5193 5195
subst 5175 2802 2771 5179 5196
subst 5174 1222 2771 5197 5036
subst 2522 5159 5044 5172 5198
subst 2522 5044 5042 5158 5199
subst 5043 2518 5042 5200 5036
* 2545 2542
* 597 798
+ 597 5203
* 5204 2546
= 5205 1
* 590 2542
* 2544 2542
+ 5207 5208
* 597 2546
* 5203 2546
+ 5210 5211
= 5212 1
+ 5039 5208
+ 5047 5211
= 5215 5059
= 5211 1
* 5 2673
* 590 5218
* 17 5081
* 597 5220
= 5221 1
* 590 2673
* 5 5223
* 597 5081
* 17 5225
= 5226 70
= 5225 1
* 2622 765
* 5046 1
* 112 2749
= 5230 5231
spec 2585 590 2586
spec 5232 765 5233
* 2635 765
* 597 112
* 5236 798
= 5237 5073
= 2749 5090
spec 66 590 1545
spec 5239 17 5240
refl 5235
law 5242
subst 5238 2635 2622 5241 5243
= 1 5237
* 5236 1
* 597 335
= 5246 5247
* 5123 1
* 765 59
= 5249 5250
all 5251
spec 86 590 1545
spec 5252 17 5253
spec 5248 765 5254
subst 5245 5235 5223 5255 5243
subst 5228 5235 5229 5244 5256
subst 5228 5229 5040 5234 5257
refl 5224
law 5259
subst 5227 5223 5040 5258 5260
* 5 590
* 5262 2673
* 2563 1
* 17 2749
= 5264 5265
spec 2629 590 2630
spec 5266 2673 5267
* 590 5
* 5269 2673
* 2659 5081
* 1 5081
= 5271 5272
spec 5239 5 5240
refl 5270
law 5275
subst 5273 5269 5262 5274 5276
= 1 5271
* 2659 1
* 597 70
= 5279 5280
spec 5252 5 5253
spec 5281 2673 5282
subst 5278 5270 5219 5283 5276
subst 5222 5270 5263 5277 5284
subst 5222 5263 5224 5268 5285
subst 5222 5224 5041 5261 5286
* 765 2542
* 590 5288
* 798 2546
* 597 5290
= 5291 2749
= 5290 1
* 5 2680
* 17 5088
= 5295 70
refl 5294
law 5297
subst 5296 2680 2673 5092 5298
* 5115 17
spec 5120 17 5121
* 5123 17
* 5125 112
= 5303 2682
refl 5302
law 5305
subst 5304 5123 5115 5129 5306
= 1 5303
spec 5136 17 5137
subst 5308 5302 5288 5309 5306
subst 5293 5302 5300 5307 5310
subst 5293 5300 5294 5301 5311
subst 5293 5294 5218 5299 5312
refl 5289
law 5314
subst 5292 5288 5218 5313 5315
* 5203 1
* 597 5072
= 5317 5318
spec 5252 765 5253
spec 5319 2542 5320
subst 5217 5289 5219 5316 5321
subst 5217 5219 5041 5287 5322
refl 5214
law 5324
subst 5216 5208 5041 5323 5325
+ 1 5211
= 5212 5327
= 5210 1
* 5 2635
* 17 5236
= 5331 70
refl 5330
law 5333
subst 5332 2635 2622 5241 5334
* 5262 17
spec 5266 17 5267
* 5269 17
* 2659 112
= 5339 2682
refl 5338
law 5341
subst 5340 5269 5262 5274 5342
= 1 5339
spec 5281 17 5282
subst 5344 5338 5207 5345 5342
subst 5329 5338 5336 5343 5346
subst 5329 5336 5330 5337 5347
subst 5329 5330 5039 5335 5348
refl 5209
law 5350
subst 5328 5207 5039 5349 5351
subst 5213 5214 5042 5326 5352
* 5204 1
+ 2749 5317
= 5354 5355
+ 765 5
* 5357 1
+ 2664 59
= 5358 5359
all 5360
spec 80 590 1545
spec 5361 2544 5362
spec 5356 2542 5363
subst 5206 5209 5042 5353 5364
* 2545 69
* 5204 430
= 5367 5354
refl 5366
law 5369
subst 5368 69 2542 2762 5370
= 2515 2766
= 2496 1
* 2771 590
* 5045 597
= 5375 1
* 51 590
+ 5377 2856
* 51 597
+ 5379 5069
= 5380 1
+ 590 2856
+ 597 5069
+ 597 1
= 5383 5384
refl 5382
law 5386
subst 5385 2856 2544 5076 5387
+ 1 5069
= 5380 5389
spec 56 590 1545
refl 5378
law 5392
subst 5390 5377 590 5391 5393
subst 5381 5382 2545 5388 5394
spec 5155 590 5156
subst 5376 5378 2545 5395 5396
= 2496 5090
refl 2490
law 5399
subst 5398 1222 2771 5197 5400
subst 5373 5374 2545 5397 5401
* 2490 69
refl 5403
law 5404
subst 5372 2490 2545 5402 5405
subst 2516 5366 5202 5371 5406
subst 2516 5202 5042 5365 5407
subst 2516 5042 2518 5201 5408
subst 2516 2518 2519 5038 5409
subst 2514 69 193 1545 5410
mp 2495 2511 5411
mp 2492 1545 5412
intro 5413
gen 5414
mp 2406 2489 5415
intro 5416
dne 5417
mp 2403 1545 5418
intro 5419
gen 5420
mp 2399 2400 5421
intro 5422
dne 5423
mp 2397 1545 5424
intro 5425
gen 5426
mp 2390 2391 5427
intro 5428
dne 5429
mp 2394 1545 5430
intro 5431
gen 5432
mp 2390 2391 5433
intro 5434
dne 5435
mp 2364 1545 5436
intro 5437
gen 5438
mp 1310 2363 5439
intro 5440
dne 5441
mp 1512 1545 5442
intro 5443
= 646 1526
= 1 17
imp 1596 191
imp 1662 1272
imp 5448 89
imp 5449 89
imp 1638 5450
imp 5451 89
imp 5452 89
imp 1604 5453
imp 5454 89
imp 5455 89
all 5456
imp 5457 89
imp 5458 89
all 5459
imp 5460 89
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
all 5465
imp 5466 89
imp 1602 5467
imp 5468 89
imp 5447 5469
imp 5470 89
imp 5471 191
imp 1596 5472
= 1789 17
imp 5474 89
all 5475
imp 5476 89
imp 5477 191
= 25 590
imp 5479 89
all 5480
imp 5481 89
= 1177 798
imp 1825 1275
imp 5484 89
imp 5485 89
imp 5483 5486
imp 5487 89
imp 5488 89
all 5489
imp 5490 89
imp 5491 89
all 5492
imp 5493 89
imp 5494 89
all 5495
imp 5496 89
imp 5497 89
all 5498
imp 5499 89
imp 5482 5500
imp 5501 89
imp 5478 5502
imp 5503 89
imp 5504 191
imp 5477 5505
all 5506
spec 1300 112 1545
spec 5507 17 5508
spec 5473 5 5509
mp 1305 5510 1545
mp 1402 5511 1545
refl 5
law 5513
subst 5446 5 0 5512 5514
* 636 0
= 5516 1785
= 1 5
imp 1784 191
imp 1698 5519
= 1875 17
imp 5521 89
all 5522
imp 5523 89
imp 5524 191
= 25 848
imp 5526 89
all 5527
imp 5528 89
= 1177 1187
imp 1922 1275
imp 5531 89
imp 5532 89
imp 5530 5533
imp 5534 89
imp 5535 89
all 5536
imp 5537 89
imp 5538 89
all 5539
imp 5540 89
imp 5541 89
all 5542
imp 5543 89
imp 5544 89
all 5545
imp 5546 89
imp 5529 5547
imp 5548 89
imp 5525 5549
imp 5550 89
imp 5551 191
imp 5524 5552
all 5553
spec 1300 380 1545
spec 5554 168 5555
spec 5520 1 5556
= 1694 6
imp 5558 89
all 5559
imp 5560 89
imp 2354 5561
spec 175 380 1545
spec 5562 17 5563
mp 1305 5564 1545
mp 1407 5557 5565
mp 1509 5566 1545
refl 1
law 5568
subst 5518 1 0 5567 5569
= 5516 1
* 0 168
* 0 380
= 1 5573
= 5573 1
* 0 1534
spec 49 1534 1545
= 5573 48
refl 5572
law 5579
subst 5578 168 1534 1587 5580
subst 5575 5576 0 5577 5581
subst 5574 5572 0 5582 5580
* 1536 0
mul0 1536
law 5585
* 1 0
= 5516 5587
* 380 0
refl 5589
law 5590
subst 5588 380 1536 2280 5591
subst 5571 5584 0 5586 5592
subst 5571 0 5572 5583 5593
subst 5517 0 1 5570 5594
subst 5445 0 5 5515 5595
mp 1512 1545 5596
intro 5597
mp 2350 5444 5598
intro 5599
dne 5600
intro 5601
intro 5602
gen 5603
gen 5604
gen 5605
gen 5606
mp 1518 2349 5607
intro 5608
mp 1268 1545 1545
intro 5610
intro 5611
mp 1295 1545 5612
intro 5613
dne 5614
mp 1267 5615 1545
intro 5616
intro 5617
gen 5618
gen 5619
gen 5620
mp 1301 5609 5621
intro 5622
mp 1173 1545 1545
intro 5624
intro 5625
mp 1175 1545 5626
intro 5627
dne 5628
spec 1032 112 1545
mp 1178 5630 1545
intro 5631
mp 1034 5629 5632
* 69 446
= 5634 112
* 430 590
= 5636 127
* 127 112
* 5638 597
= 5639 446
* 446 127
* 5641 765
= 5642 590
* 590 446
* 5644 798
= 5645 1
= 1 597
= 3197 1050
imp 5648 89
all 5649
imp 5650 89
+ 1055 798
= 17 5652
imp 5653 89
all 5654
imp 5655 89
imp 5656 89
imp 5651 5657
imp 5658 89
imp 5659 89
imp 1045 5660
imp 5661 89
imp 5662 89
imp 258 5663
imp 5664 89
imp 5665 89
all 5666
imp 5667 89
imp 5668 89
all 5669
imp 5670 89
= 3339 4282
imp 5672 89
all 5673
imp 5674 89
+ 4287 1036
= 17 5676
imp 5677 89
all 5678
imp 5679 89
imp 5680 89
imp 5675 5681
imp 5682 89
imp 5683 89
imp 4280 5684
imp 5685 89
imp 5686 89
imp 258 5687
imp 5688 89
imp 5689 89
all 5690
imp 5691 89
imp 5692 89
all 5693
imp 5694 89
= 740 4282
imp 5696 89
all 5697
imp 5698 89
+ 4287 112
= 17 5700
imp 5701 89
all 5702
imp 5703 89
imp 5704 89
imp 5699 5705
imp 5706 89
imp 5707 89
imp 4280 5708
imp 5709 89
imp 5710 89
imp 258 5711
imp 5712 89
imp 5713 89
all 5714
imp 5715 89
imp 5716 89
all 5717
imp 5718 89
= 597 1
imp 5719 5720
imp 5695 5721
= 740 4248
imp 5723 89
all 5724
imp 5725 89
+ 4253 112
= 17 5727
imp 5728 89
all 5729
imp 5730 89
imp 5731 89
imp 5726 5732
imp 5733 89
imp 5734 89
imp 4246 5735
imp 5736 89
imp 5737 89
imp 258 5738
imp 5739 89
imp 5740 89
all 5741
imp 5742 89
imp 5743 89
all 5744
imp 5745 89
imp 5746 104
imp 4401 5747
all 5748
spec 1020 1036 1545
spec 5749 590 5750
spec 5722 17 5751
mp 5671 5752 1545
mp 1075 5753 1545
refl 590
law 5755
subst 5647 590 17 5754 5756
* 1 446
* 5758 798
= 5759 112
= 1 590
= 3079 1087
imp 5762 89
all 5763
imp 5764 89
+ 1092 765
= 17 5766
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
imp 5765 5771
imp 5772 89
imp 5773 89
imp 1083 5774
imp 5775 89
imp 5776 89
imp 258 5777
imp 5778 89
imp 5779 89
all 5780
imp 5781 89
imp 5782 89
all 5783
imp 5784 89
= 740 1050
imp 5786 89
all 5787
imp 5788 89
+ 1055 112
= 17 5790
imp 5791 89
all 5792
imp 5793 89
imp 5794 89
imp 5789 5795
imp 5796 89
imp 5797 89
imp 1045 5798
imp 5799 89
imp 5800 89
imp 258 5801
imp 5802 89
imp 5803 89
all 5804
imp 5805 89
imp 5806 89
all 5807
imp 5808 89
= 590 1
imp 5809 5810
imp 5671 5811
imp 5719 104
imp 4307 5813
all 5814
spec 1020 798 1545
spec 5815 446 5816
spec 5812 5 5817
mp 5785 5818 1545
mp 1112 5819 1545
refl 446
law 5821
subst 5761 446 5 5820 5822
* 70 798
= 5824 112
= 1 446
= 1023 1323
imp 5827 89
all 5828
imp 5829 89
+ 1328 597
= 17 5831
imp 5832 89
all 5833
imp 5834 89
imp 5835 89
imp 5830 5836
imp 5837 89
imp 5838 89
imp 1320 5839
imp 5840 89
imp 5841 89
imp 258 5842
imp 5843 89
imp 5844 89
all 5845
imp 5846 89
imp 5847 89
all 5848
imp 5849 89
= 3079 1613
imp 5851 89
all 5852
imp 5853 89
+ 1618 765
= 17 5855
imp 5856 89
all 5857
imp 5858 89
imp 5859 89
imp 5854 5860
imp 5861 89
imp 5862 89
imp 1611 5863
imp 5864 89
imp 5865 89
imp 258 5866
imp 5867 89
imp 5868 89
all 5869
imp 5870 89
imp 5871 89
all 5872
imp 5873 89
= 446 1
imp 4190 5875
imp 5874 5876
imp 4134 104
imp 1112 5878
all 5879
spec 1020 597 1545
spec 5880 127 5881
spec 5877 1 5882
mp 5850 5883 1545
imp 589 297
all 5885
all 5886
s 1510
= 637 5888
imp 5889 89
all 5890
imp 5891 89
* 1 5888
+ 5893 127
= 17 5894
imp 5895 89
all 5896
imp 5897 89
imp 5898 89
imp 5892 5899
imp 5900 89
imp 5901 89
imp 5887 5902
imp 5903 89
imp 5904 89
imp 258 5905
imp 5906 89
imp 5907 89
all 5908
imp 5909 89
imp 5910 89
all 5911
imp 5912 89
+ 798 597
= 1035 5914
= 2261 2798
= 127 765
imp 5916 5917
= 4078 13
= 446 5
imp 5919 5920
all 5921
spec 46 112 1545
spec 5922 597 5923
spec 5918 798 5924
+ 1036 127
= 5926 1
+ 1036 765
= 1 5928
refl 5914
law 5930
subst 5929 5914 1036 1545 5931
subst 5927 1036 5914 5932 1545
mp 5915 5925 5933
subst 5913 112 597 5934 1545
mp 2447 5884 5935
refl 127
law 5937
subst 5826 127 1 5936 5938
subst 5825 1 127 5939 1545
subst 5760 5 446 5823 5940
subst 5646 17 590 5757 5941
intro 5942
mp 1148 1545 1545
intro 5944
intro 5945
mp 1150 1545 5946
intro 5947
dne 5948
mp 1148 5943 5949
intro 5950
mp 1146 1545 1545
intro 5952
intro 5953
mp 1150 1545 5954
intro 5955
dne 5956
mp 1146 5951 5957
intro 5958
mp 1151 1545 1545
intro 5960
intro 5961
mp 1153 1545 5962
intro 5963
dne 5964
mp 1151 5959 5965
intro 5966
mp 1112 1545 1545
intro 5968
intro 5969
mp 1153 1545 5970
intro 5971
dne 5972
mp 1112 5967 5973
intro 5974
mp 1154 1545 1545
intro 5976
intro 5977
mp 1156 1545 5978
intro 5979
dne 5980
mp 1154 5975 5981
intro 5982
mp 1075 1545 1545
intro 5984
intro 5985
mp 1156 1545 5986
intro 5987
dne 5988
mp 1075 5983 5989
intro 5990
mp 1157 1545 1545
intro 5992
intro 5993
mp 1159 1545 5994
intro 5995
dne 5996
mp 1157 5991 5997
intro 5998
mp 1037 1545 1545
intro 6000
intro 6001
mp 1159 1545 6002
intro 6003
dne 6004
mp 1037 5999 6005
intro 6006
mp 1160 6007 1545
mp 5643 1545 6008
intro 6009
gen 6010
mp 1162 1545 6011
intro 6012
dne 6013
mp 5640 1545 6014
intro 6015
gen 6016
mp 1165 1545 6017
intro 6018
dne 6019
mp 5637 1545 6020
intro 6021
gen 6022
mp 1168 1545 6023
intro 6024
dne 6025
mp 5635 1545 6026
intro 6027
gen 6028
mp 1171 5633 6029
intro 6030
dne 6031
intro 6032
intro 6033
intro 6034
intro 6035
intro 6036
gen 6037
gen 6038
gen 6039
gen 6040
gen 6041
gen 6042
gen 6043
mp 1263 5623 6044
intro 6045
= 169 1022
imp 6047 89
all 6048
imp 6049 89
imp 6050 297
all 6051
all 6052
* 1693 5
s 6054
= 637 6055
imp 6056 89
all 6057
imp 6058 89
* 1 6055
+ 6060 127
= 17 6061
imp 6062 89
all 6063
imp 6064 89
imp 6065 89
imp 6059 6066
imp 6067 89
imp 6068 89
imp 6053 6069
imp 6070 89
imp 6071 89
imp 258 6072
imp 6073 89
imp 6074 89
all 6075
imp 6076 89
imp 6077 89
all 6078
imp 6079 89
= 740 6055
imp 6081 89
all 6082
imp 6083 89
+ 6060 112
= 17 6085
imp 6086 89
all 6087
imp 6088 89
imp 6089 89
imp 6084 6090
imp 6091 89
imp 6092 89
imp 6053 6093
imp 6094 89
imp 6095 89
imp 258 6096
imp 6097 89
imp 6098 89
all 6099
imp 6100 89
imp 6101 89
all 6102
imp 6103 89
imp 6104 104
imp 6080 6105
all 6106
all 6107
imp 1020 6108
all 6109
= 637 245
imp 6111 89
all 6112
imp 6113 89
+ 250 127
= 17 6115
imp 6116 89
all 6117
imp 6118 89
imp 6119 89
imp 6114 6120
imp 6121 89
imp 6122 89
imp 300 6123
imp 6124 89
imp 6125 89
imp 258 6126
imp 6127 89
imp 6128 89
all 6129
imp 6130 89
imp 6131 89
all 6132
imp 6133 89
imp 917 104
imp 6134 6135
all 6136
all 6137
ind 1020
= 17 1
spec 919 1 1545
mp 917 6141 1545
subst 5518 1 51 6142 5569
spec 919 5 1545
mp 6134 6144 1545
subst 6140 51 1 6143 6145
intro 6146
intro 6147
gen 6148
gen 6149
mp 6138 6139 6150
= 17 385
imp 6152 89
imp 1146 6153
imp 6154 89
imp 6155 89
all 6156
= 169 1222
imp 6158 89
all 6159
imp 6160 89
imp 6161 297
all 6162
all 6163
* 1874 5
s 6165
= 740 6166
imp 6167 89
all 6168
imp 6169 89
* 1 6166
+ 6171 112
= 17 6172
imp 6173 89
all 6174
imp 6175 89
imp 6176 89
imp 6170 6177
imp 6178 89
imp 6179 89
imp 6164 6180
imp 6181 89
imp 6182 89
imp 258 6183
imp 6184 89
imp 6185 89
all 6186
imp 6187 89
imp 6188 89
all 6189
imp 6190 89
= 5 646
imp 6192 89
imp 2476 6193
imp 6194 89
imp 6195 89
all 6196
imp 6197 89
imp 6191 6198
spec 988 17 1545
spec 6199 5 6200
mp 6080 6201 1545
= 17 646
imp 6203 89
imp 2476 6204
imp 6205 89
imp 6206 89
all 6207
= 637 6166
imp 6209 89
all 6210
imp 6211 89
+ 6171 127
= 17 6213
imp 6214 89
all 6215
imp 6216 89
imp 6217 89
imp 6212 6218
imp 6219 89
imp 6220 89
imp 6164 6221
imp 6222 89
imp 6223 89
imp 258 6224
imp 6225 89
imp 6226 89
all 6227
imp 6228 89
imp 6229 89
all 6230
imp 6231 89
= 169 1187
imp 6233 89
all 6234
imp 6235 89
imp 6236 297
all 6237
all 6238
* 2007 5
s 6240
= 740 6241
imp 6242 89
all 6243
imp 6244 89
* 1 6241
+ 6246 112
= 17 6247
imp 6248 89
all 6249
imp 6250 89
imp 6251 89
imp 6245 6252
imp 6253 89
imp 6254 89
imp 6239 6255
imp 6256 89
imp 6257 89
imp 258 6258
imp 6259 89
imp 6260 89
all 6261
imp 6262 89
imp 6263 89
all 6264
imp 6265 89
* 638 1
= 5 6267
imp 6268 89
imp 2388 6269
imp 6270 89
imp 6271 89
all 6272
imp 6273 89
imp 6266 6274
spec 988 112 1545
spec 6275 5 6276
mp 6232 6277 1545
= 112 17
= 127 1
* 638 17
= 6281 1
= 1 112
mp 6203 1545 1545
intro 6284
intro 6285
mp 6205 1545 6286
intro 6287
dne 6288
refl 17
law 6290
subst 6283 17 646 6289 6291
= 6281 6267
= 1046 1224
imp 6294 89
all 6295
imp 6296 89
+ 1229 446
= 17 6298
imp 6299 89
all 6300
imp 6301 89
imp 6302 89
imp 6297 6303
imp 6304 89
imp 6305 89
imp 1221 6306
imp 6307 89
imp 6308 89
imp 258 6309
imp 6310 89
imp 6311 89
all 6312
imp 6313 89
imp 6314 89
all 6315
imp 6316 89
imp 2388 6140
imp 6317 6318
imp 3513 104
imp 1372 6320
all 6321
spec 6322 5 1545
spec 6319 1 6323
= 112 643
imp 6325 89
imp 2130 6326
mp 2130 1545 1545
intro 6328
intro 6329
mp 6327 1545 6330
intro 6331
dne 6332
mp 2130 6324 6333
mp 2476 1545 1545
intro 6335
intro 6336
mp 6205 1545 6337
intro 6338
dne 6339
mp 2476 6334 6340
refl 643
law 6342
subst 6293 5 1 6341 6343
subst 6282 646 17 6292 6344
mp 6325 1545 1545
intro 6346
intro 6347
mp 6327 1545 6348
intro 6349
dne 6350
subst 6280 643 17 6345 6351
mp 6279 1545 6352
intro 6353
gen 6354
mp 6208 6278 6355
intro 6356
dne 6357
mp 37 1545 6358
intro 6359
gen 6360
mp 6157 6202 6361
intro 6362
dne 6363
intro 6364
intro 6365
gen 6366
gen 6367
intro 6368
gen 6369
mp 6110 6151 6370
mp 1021 6046 6371
intro 6372
imp 944 326
all 6374
imp 991 6375
all 6376
imp 917 326
all 6378
ind 991
spec 317 0 1545
subst 326 51 1 6143 6381
intro 6382
gen 6383
mp 6379 6380 6384
= 5 385
imp 6386 89
imp 1146 6387
imp 6388 89
imp 6389 89
all 6390
imp 6391 89
imp 6104 6392
spec 988 5 1545
spec 6393 1 6394
mp 944 6395 1545
subst 5446 5 979 1545 5514
= 313 380
imp 6398 89
all 6399
imp 6400 89
= 313 636
imp 6402 89
all 6403
imp 6404 89
= 313 643
imp 6406 89
all 6407
imp 6408 89
imp 326 6409
imp 6405 6410
spec 333 168 1545
spec 6411 1 6412
spec 317 17 1545
mp 6401 6413 6414
imp 1146 326
spec 6416 1 1545
mp 978 6417 1545
mp 326 6415 6418
subst 326 979 5 6397 6419
intro 6420
mp 980 1545 1545
intro 6422
intro 6423
mp 982 1545 6424
intro 6425
dne 6426
mp 980 6421 6427
intro 6428
mp 978 1545 1545
intro 6430
intro 6431
mp 982 1545 6432
intro 6433
dne 6434
mp 978 6429 6435
intro 6436
mp 983 6437 1545
mp 322 1545 6438
intro 6439
gen 6440
mp 985 6396 6441
intro 6442
dne 6443
intro 6444
gen 6445
intro 6446
gen 6447
mp 6377 6385 6448
mp 992 6373 6449
intro 6450
imp 6157 89
= 112 646
imp 6453 89
imp 2476 6454
imp 6455 89
imp 6456 89
all 6457
imp 6458 89
s 6281
= 7 6460
imp 6461 89
all 6462
imp 6463 89
* 1 6460
+ 6465 5
= 112 6466
imp 6467 89
all 6468
imp 6469 89
imp 6470 89
imp 6464 6471
imp 6472 89
imp 6473 89
all 6474
= 446 270
imp 6476 89
all 6477
imp 6478 89
imp 6479 89
imp 268 6480
imp 6481 89
imp 6482 89
all 6483
imp 6484 89
all 6485
spec 417 5 1545
spec 6486 1 6487
spec 415 112 6488
= 127 6267
imp 6490 89
imp 2388 6491
imp 6492 89
imp 6493 89
all 6494
imp 6495 89
spec 6494 1 1545
= 127 251
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
imp 249 6502
imp 6503 89
= 590 270
imp 6505 89
all 6506
imp 6507 89
imp 6508 89
imp 268 6509
imp 6510 89
= 590 289
imp 6512 89
all 6513
imp 6514 89
imp 6515 89
imp 287 6516
imp 6517 89
imp 6511 6518
imp 1116 6519
all 6520
all 6521
= 169 1121
imp 6523 89
all 6524
imp 6525 89
+ 1126 17
= 127 6527
imp 6528 89
all 6529
imp 6530 89
imp 6531 89
imp 6526 6532
imp 6533 89
imp 6534 89
imp 6522 6535
imp 6536 89
imp 6537 89
imp 6504 6538
imp 6539 89
imp 6540 89
all 6541
imp 6542 89
spec 2474 17 1545
s 2296
= 243 6545
imp 6546 89
all 6547
imp 6548 89
* 1 6545
+ 6550 51
= 112 6551
imp 6552 89
all 6553
imp 6554 89
imp 6555 89
imp 6549 6556
imp 6557 89
* 281 127
s 6559
= 280 6560
imp 6561 89
all 6562
imp 6563 89
* 1 6560
+ 6565 278
= 446 6566
imp 6567 89
all 6568
imp 6569 89
imp 6570 89
imp 6564 6571
imp 6572 89
imp 822 6573
imp 948 6574
all 6575
all 6576
imp 6577 6474
imp 6578 89
imp 6579 89
imp 6558 6580
imp 6581 89
spec 6541 5 1545
mp 6558 1545 1545
= 740 1222
imp 6585 89
all 6586
imp 6587 89
= 7 462
imp 6589 89
all 6590
imp 6591 89
* 1 462
+ 6593 5
= 590 6594
imp 6595 89
all 6596
imp 6597 89
imp 6598 89
imp 6592 6599
imp 6600 89
+ 5888 1
s 380
* 6603 446
s 6604
= 6602 6605
imp 6606 89
all 6607
imp 6608 89
* 1 6605
+ 6610 1510
= 590 6611
imp 6612 89
all 6613
imp 6614 89
imp 6615 89
imp 6609 6616
imp 6617 89
imp 6601 6618
imp 6588 6619
* 281 590
s 6621
= 280 6622
imp 6623 89
all 6624
imp 6625 89
* 1 6622
+ 6627 278
= 597 6628
imp 6629 89
all 6630
imp 6631 89
imp 6632 89
imp 6626 6633
imp 6634 89
imp 606 6635
imp 6236 6636
all 6637
spec 6638 5 1545
spec 6620 1 6639
= 5384 1022
imp 6641 89
all 6642
imp 6643 89
= 740 765
imp 6645 89
all 6646
imp 6647 89
= 2797 5
imp 6649 89
all 6650
imp 6651 89
= 740 5
imp 6653 89
all 6654
imp 6655 89
imp 6652 6656
imp 6648 6657
= 637 17
imp 6659 89
all 6660
imp 6661 89
= 637 5
imp 6663 89
all 6664
imp 6665 89
imp 108 6666
imp 6662 6667
all 6668
spec 125 6 1545
spec 6669 590 6670
spec 6658 848 6671
mp 948 6672 1545
spec 102 590 1545
mp 6644 6673 6674
mp 6050 6640 6675
mp 822 6676 1545
intro 6677
intro 6678
gen 6679
gen 6680
mp 6577 1545 6681
mp 6473 6682 1545
intro 6683
mp 6579 6584 6684
intro 6685
mp 6582 6583 6686
intro 6687
mp 6543 6544 6688
intro 6689
mp 2476 1545 6690
+ 953 1
* 1693 17
s 6693
= 6692 6694
imp 6695 89
all 6696
imp 6697 89
* 1 6694
+ 6699 952
= 112 6700
imp 6701 89
all 6702
imp 6703 89
imp 6704 89
imp 6698 6705
imp 6706 89
= 637 6694
imp 6708 89
all 6709
imp 6710 89
+ 6699 127
= 112 6712
imp 6713 89
all 6714
imp 6715 89
imp 6716 89
imp 6711 6717
imp 6718 89
* 1874 112
s 6720
= 1046 6721
imp 6722 89
all 6723
imp 6724 89
* 1 6721
+ 6726 446
= 127 6727
imp 6728 89
all 6729
imp 6730 89
imp 6731 89
imp 6725 6732
imp 6733 89
= 7 6721
imp 6735 89
all 6736
imp 6737 89
+ 6726 5
= 127 6739
imp 6740 89
all 6741
imp 6742 89
imp 6743 89
imp 6738 6744
imp 6745 89
imp 6746 6280
imp 6734 6747
* 2007 127
s 6749
= 169 6750
imp 6751 89
all 6752
imp 6753 89
* 1 6750
+ 6755 17
= 446 6756
imp 6757 89
all 6758
imp 6759 89
imp 6760 89
imp 6754 6761
imp 6762 89
= 7 6750
imp 6764 89
all 6765
imp 6766 89
+ 6755 5
= 446 6768
imp 6769 89
all 6770
imp 6771 89
imp 6772 89
imp 6767 6773
imp 6774 89
imp 6775 104
imp 6763 6776
all 6777
= 169 462
imp 6779 89
all 6780
imp 6781 89
+ 6593 17
= 590 6783
imp 6784 89
all 6785
imp 6786 89
imp 6787 89
imp 6782 6788
imp 6789 89
imp 6601 104
imp 6790 6791
all 6792
all 6793
= 597 540
imp 6795 89
all 6796
imp 6797 89
imp 6798 89
imp 538 6799
imp 6800 89
= 597 692
imp 6802 89
all 6803
imp 6804 89
imp 6805 89
imp 691 6806
imp 6807 89
imp 6808 104
imp 6801 6809
all 6810
all 6811
all 6812
spec 705 17 1545
spec 6813 5 6814
spec 6794 636 6815
spec 6778 112 6816
spec 6748 646 6817
mp 6719 6818 1545
= 1046 638
imp 6820 89
all 6821
imp 6822 89
= 1789 848
imp 6824 89
all 6825
imp 6826 89
* 848 112
s 6828
= 7 6829
imp 6830 89
all 6831
imp 6832 89
* 1 6829
+ 6834 5
= 127 6835
imp 6836 89
all 6837
imp 6838 89
imp 6839 89
imp 6833 6840
imp 6841 89
+ 1121 1
= 6843 6721
imp 6844 89
all 6845
imp 6846 89
+ 6726 1120
= 127 6848
imp 6849 89
all 6850
imp 6851 89
imp 6852 89
imp 6847 6853
imp 6854 89
imp 6842 6855
imp 6827 6856
imp 6050 6574
all 6858
spec 6859 127 1545
spec 6857 1 6860
spec 92 636 1545
mp 6823 6861 6862
mp 6473 6863 1545
mp 6707 6819 6864
mp 6453 6691 6865
intro 6866
mp 6456 6497 6867
intro 6868
mp 6496 1545 6869
intro 6870
gen 6871
mp 6475 6489 6872
intro 6873
dne 6874
intro 6875
mp 932 1545 1545
intro 6877
intro 6878
mp 934 1545 6879
intro 6880
dne 6881
mp 932 6876 6882
intro 6883
mp 855 1545 1545
intro 6885
intro 6886
mp 934 1545 6887
intro 6888
dne 6889
mp 855 6884 6890
intro 6891
mp 935 1545 1545
intro 6893
intro 6894
mp 937 1545 6895
intro 6896
dne 6897
mp 935 6892 6898
intro 6899
mp 258 1545 1545
intro 6901
intro 6902
mp 937 1545 6903
intro 6904
dne 6905
mp 258 6900 6906
intro 6907
mp 938 6908 1545
mp 6459 1545 6909
intro 6910
gen 6911
mp 940 1545 6912
intro 6913
dne 6914
mp 6452 1545 6915
intro 6916
gen 6917
mp 943 1545 6918
intro 6919
dne 6920
intro 6921
gen 6922
gen 6923
mp 989 6451 6924
intro 6925
= 5 51
= 17 51
= 637 6545
imp 6929 89
all 6930
imp 6931 89
+ 6550 127
= 112 6933
imp 6934 89
all 6935
imp 6936 89
imp 6937 89
imp 6932 6938
imp 6939 89
= 7 6545
imp 6941 89
all 6942
imp 6943 89
+ 6550 5
= 112 6945
imp 6946 89
all 6947
imp 6948 89
imp 6949 89
imp 6944 6950
imp 6951 89
= 112 1
imp 6952 6953
imp 6940 6954
s 2979
= 169 6956
imp 6957 89
all 6958
imp 6959 89
* 1 6956
+ 6961 17
= 127 6962
imp 6963 89
all 6964
imp 6965 89
imp 6966 89
imp 6960 6967
imp 6968 89
= 7 6956
imp 6970 89
all 6971
imp 6972 89
+ 6961 5
= 127 6974
imp 6975 89
all 6976
imp 6977 89
imp 6978 89
imp 6973 6979
imp 6980 89
imp 6981 104
imp 6969 6982
all 6983
= 590 540
imp 6985 89
all 6986
imp 6987 89
imp 6988 89
imp 538 6989
imp 6990 89
= 590 692
imp 6992 89
all 6993
imp 6994 89
imp 6995 89
imp 691 6996
imp 6997 89
imp 6998 104
imp 6991 6999
all 7000
all 7001
all 7002
spec 705 5 1545
spec 7003 1 7004
spec 703 0 7005
spec 6984 17 7006
spec 6955 51 7007
mp 905 7008 1545
mp 258 7009 1545
intro 7010
mp 905 1545 1545
intro 7012
intro 7013
mp 907 1545 7014
intro 7015
dne 7016
mp 905 7011 7017
intro 7018
mp 300 1545 1545
intro 7020
intro 7021
mp 907 1545 7022
intro 7023
dne 7024
mp 300 7019 7025
intro 7026
mp 908 1545 1545
intro 7028
intro 7029
mp 910 1545 7030
intro 7031
dne 7032
mp 908 7027 7033
intro 7034
mp 910 1545 6903
intro 7036
dne 7037
mp 258 7035 7038
intro 7039
mp 911 7040 1545
mp 6928 1545 7041
intro 7042
gen 7043
mp 913 1545 7044
intro 7045
dne 7046
mp 6927 1545 7047
intro 7048
gen 7049
mp 916 1545 7050
intro 7051
dne 7052
intro 7053
gen 7054
mp 920 6926 7055
intro 7056
imp 944 89
all 7058
imp 7059 89
imp 892 7060
all 7061
imp 917 89
all 7063
imp 7064 89
ind 892
spec 7063 51 1545
mp 312 7067 1545
intro 7068
mp 7065 7066 7069
imp 6104 89
all 7071
imp 7072 89
spec 7071 58 1545
s 2392
+ 7075 1
= 7076 6055
imp 7077 89
all 7078
imp 7079 89
+ 6060 2392
= 17 7081
imp 7082 89
all 7083
imp 7084 89
imp 7085 89
imp 7080 7086
imp 7087 89
imp 7088 89
imp 6053 7089
imp 7090 89
imp 7091 89
imp 258 7092
imp 7093 89
imp 7094 89
all 7095
imp 7096 89
imp 7097 89
all 7098
imp 7099 89
imp 978 7100
spec 888 5 1545
spec 7101 1 7102
mp 847 7103 1545
mp 886 7074 7104
intro 7105
mp 7073 1545 7106
intro 7107
gen 7108
mp 891 1545 7109
intro 7110
dne 7111
intro 7112
gen 7113
mp 7062 7070 7114
mp 893 7057 7115
intro 7116
* 638 127
s 7118
+ 7119 1
= 7120 6055
imp 7121 89
all 7122
imp 7123 89
+ 6060 7118
= 17 7125
imp 7126 89
all 7127
imp 7128 89
imp 7129 89
imp 7124 7130
imp 7131 89
imp 7132 89
imp 6053 7133
imp 7134 89
imp 7135 89
imp 258 7136
imp 7137 89
imp 7138 89
all 7139
imp 7140 89
imp 7141 89
all 7142
imp 7143 89
* 848 446
s 7145
+ 7146 1
= 7147 6166
imp 7148 89
all 7149
imp 7150 89
+ 6171 7145
= 17 7152
imp 7153 89
all 7154
imp 7155 89
imp 7156 89
imp 7151 7157
imp 7158 89
imp 7159 89
imp 6164 7160
imp 7161 89
imp 7162 89
imp 258 7163
imp 7164 89
imp 7165 89
all 7166
imp 7167 89
imp 7168 89
all 7169
imp 7170 89
= 7 459
imp 7172 89
all 7173
imp 7174 89
* 1 459
+ 7176 5
= 590 7177
imp 7178 89
all 7179
imp 7180 89
imp 7181 89
imp 7175 7182
imp 7183 89
imp 7184 277
imp 6161 7185
all 7186
all 7187
imp 7188 89
imp 7159 7189
imp 7190 89
imp 7191 89
all 7192
imp 7193 89
imp 7194 89
all 7195
imp 606 277
imp 6236 7197
all 7198
all 7199
imp 7200 89
imp 6254 7201
imp 7202 89
imp 7203 89
all 7204
imp 7205 89
imp 7206 89
all 7207
imp 7208 89
* 380 17
= 798 767
imp 7211 89
all 7212
imp 7213 89
imp 7214 89
imp 764 7215
imp 7216 89
imp 7217 277
imp 758 7218
all 7219
all 7220
imp 7221 89
imp 754 7222
imp 7223 89
imp 7224 89
all 7225
imp 7226 89
imp 7227 89
all 7228
imp 7229 89
all 7230
all 7231
spec 790 5 1545
spec 7232 1 7233
spec 788 380 7234
spec 7209 7210 7235
* 1022 590
s 7237
+ 7238 1
= 7239 6241
imp 7240 89
all 7241
imp 7242 89
+ 6246 7237
= 17 7244
imp 7245 89
all 7246
imp 7247 89
imp 7248 89
imp 7243 7249
imp 7250 89
imp 7251 89
imp 6239 7252
imp 7253 89
imp 7254 89
imp 258 7255
imp 7256 89
imp 7257 89
all 7258
imp 7259 89
imp 7260 89
all 7261
imp 7262 89
= 169 1321
imp 7264 89
all 7265
imp 7266 89
imp 7267 297
all 7268
all 7269
* 1222 597
s 7271
+ 7272 1
s 1222
* 7274 5
s 7275
= 7273 7276
imp 7277 89
all 7278
imp 7279 89
* 1 7276
+ 7281 7271
= 17 7282
imp 7283 89
all 7284
imp 7285 89
imp 7286 89
imp 7280 7287
imp 7288 89
imp 7289 89
imp 7270 7290
imp 7291 89
imp 7292 89
imp 258 7293
imp 7294 89
imp 7295 89
all 7296
imp 7297 89
imp 7298 89
all 7299
imp 7300 89
= 112 251
imp 7302 89
all 7303
imp 7304 89
imp 7305 89
imp 249 7306
imp 7307 89
= 446 289
imp 7309 89
all 7310
imp 7311 89
imp 7312 89
imp 287 7313
imp 7314 89
imp 6482 7315
imp 6236 7316
all 7317
all 7318
= 112 7244
imp 7320 89
all 7321
imp 7322 89
imp 7323 89
imp 7243 7324
imp 7325 89
imp 7326 89
imp 7319 7327
imp 7328 89
imp 7329 89
imp 7308 7330
imp 7331 89
imp 7332 89
all 7333
imp 7334 89
spec 7299 5 1545
spec 7333 1 1545
= 243 6956
imp 7338 89
all 7339
imp 7340 89
+ 6961 51
= 127 7342
imp 7343 89
all 7344
imp 7345 89
imp 7346 89
imp 7341 7347
imp 7348 89
= 313 848
imp 7350 89
all 7351
imp 7352 89
= 313 1022
imp 7354 89
all 7355
imp 7356 89
* 51 127
s 7358
= 7 7359
imp 7360 89
all 7361
imp 7362 89
* 1 7359
+ 7364 5
= 446 7365
imp 7366 89
all 7367
imp 7368 89
imp 7369 89
imp 7363 7370
imp 7371 89
imp 7372 6952
imp 7357 7373
spec 7187 0 1545
spec 7374 51 7375
spec 317 446 1545
mp 7353 7376 7377
mp 7349 7378 1545
mp 258 1545 7379
= 5 597
imp 7381 89
* 281 446
s 7383
= 280 7384
imp 7385 89
all 7386
imp 7387 89
* 1 7384
+ 7389 278
= 590 7390
imp 7391 89
all 7392
imp 7393 89
imp 7394 89
imp 7388 7395
imp 7396 89
+ 281 1
= 7398 1222
imp 7399 89
all 7400
imp 7401 89
+ 6603 1
= 7403 1187
imp 7404 89
all 7405
imp 7406 89
* 6603 590
s 7408
= 7 7409
imp 7410 89
all 7411
imp 7412 89
* 1 7409
+ 7414 5
= 597 7415
imp 7416 89
all 7417
imp 7418 89
imp 7419 89
imp 7413 7420
imp 7421 89
* 6603 127
s 7423
= 7 7424
imp 7425 89
all 7426
imp 7427 89
* 1 7424
+ 7429 5
= 446 7430
imp 7431 89
all 7432
imp 7433 89
imp 7434 89
imp 7428 7435
imp 7436 89
imp 7422 7437
imp 7407 7438
imp 774 7184
imp 7267 7440
all 7441
spec 7442 6 1545
spec 7439 58 7443
= 7403 6
imp 7445 89
all 7446
imp 7447 89
imp 6656 7448
spec 175 6 1545
spec 7449 597 7450
mp 1116 7451 1545
mp 7402 7444 7452
= 740 798
imp 7454 89
all 7455
imp 7456 89
* 380 590
s 7458
= 7 7459
imp 7460 89
all 7461
imp 7462 89
* 1 7459
+ 7464 5
= 597 7465
imp 7466 89
all 7467
imp 7468 89
imp 7469 89
imp 7463 7470
imp 7471 89
= 6602 7409
imp 7473 89
all 7474
imp 7475 89
+ 7414 1510
= 597 7477
imp 7478 89
all 7479
imp 7480 89
imp 7481 89
imp 7476 7482
imp 7483 89
imp 7472 7484
imp 7457 7485
* 281 597
s 7487
= 280 7488
imp 7489 89
all 7490
imp 7491 89
* 1 7488
+ 7493 278
= 765 7494
imp 7495 89
all 7496
imp 7497 89
imp 7498 89
imp 7492 7499
imp 7500 89
imp 774 7501
imp 1218 7502
all 7503
spec 7504 5 1545
spec 7486 1 7505
mp 1116 7506 1545
all 7442
imp 1454 808
all 7509
all 7510
= 740 1187
imp 7512 89
all 7513
imp 7514 89
imp 699 7472
imp 7515 7516
imp 7511 7517
* 168 798
s 7519
= 7 7520
imp 7521 89
all 7522
imp 7523 89
* 1 7520
+ 7525 5
= 1036 7526
imp 7527 89
all 7528
imp 7529 89
imp 7530 89
imp 7524 7531
imp 7532 89
imp 7533 774
imp 1418 7534
all 7535
all 7536
imp 7184 774
imp 7267 7538
imp 7537 7539
all 7540
* 168 1036
s 7542
= 7 7543
imp 7544 89
all 7545
imp 7546 89
* 1 7543
+ 7548 5
= 1179 7549
imp 7550 89
all 7551
imp 7552 89
imp 7553 89
imp 7547 7554
imp 7555 89
imp 7556 807
imp 589 7557
all 7558
all 7559
imp 606 807
imp 815 7561
imp 7560 7562
all 7563
all 7564
* 168 1179
s 7566
= 7 7567
imp 7568 89
all 7569
imp 7570 89
* 1 7567
+ 7572 5
= 1084 7573
imp 7574 89
all 7575
imp 7576 89
imp 7577 89
imp 7571 7578
imp 7579 89
= 1036 599
imp 7581 89
all 7582
imp 7583 89
imp 7584 89
imp 596 7585
imp 7586 89
imp 7580 7587
imp 589 7588
all 7589
all 7590
= 765 718
imp 7592 89
all 7593
imp 7594 89
imp 7595 89
imp 716 7596
imp 7597 89
imp 7598 7533
imp 815 7599
imp 7591 7600
all 7601
all 7602
all 7603
* 168 1084
s 7605
= 7 7606
imp 7607 89
all 7608
imp 7609 89
* 1 7606
+ 7611 5
= 1047 7612
imp 7613 89
all 7614
imp 7615 89
imp 7616 89
imp 7610 7617
imp 7618 89
imp 7619 606
imp 589 7620
all 7621
all 7622
imp 822 7556
imp 815 7624
imp 7623 7625
all 7626
all 7627
all 7628
all 7629
= 1076 800
imp 7631 89
all 7632
imp 7633 89
imp 7634 89
imp 797 7635
imp 7636 89
imp 7637 606
imp 589 7638
all 7639
all 7640
= 1084 599
imp 7642 89
all 7643
imp 7644 89
imp 7645 89
imp 596 7646
imp 7647 89
imp 822 7648
imp 815 7649
imp 7641 7650
all 7651
all 7652
all 7653
all 7654
all 7655
spec 831 446 1545
spec 7656 127 7657
spec 7630 112 7658
spec 7604 17 7659
spec 7565 1022 7660
spec 7541 5 7661
spec 7518 1 7662
mp 7508 7663 1545
mp 6161 7664 1545
mp 277 7665 1545
mp 7184 7507 7666
mp 7397 7453 7667
intro 7668
= 25 765
imp 7670 89
all 7671
imp 7672 89
imp 6140 89
imp 7674 6656
imp 121 7675
spec 210 5 1545
spec 7676 597 7677
= 740 6
imp 7679 89
all 7680
imp 7681 89
imp 7682 121
spec 349 5 1545
spec 7683 597 7684
mp 6161 7685 1545
mp 7673 7678 7686
mp 7382 7687 1545
mp 1116 7669 7688
mp 296 1545 7689
intro 7690
* 6 17
s 7692
+ 7693 1
s 6
* 7695 127
s 7696
= 7694 7697
imp 7698 89
all 7699
imp 7700 89
* 1 7697
+ 7702 7692
= 446 7703
imp 7704 89
all 7705
imp 7706 89
imp 7707 89
imp 7701 7708
imp 7709 89
subst 5446 5 597 1545 5514
+ 1189 1
* 1458 127
s 7713
= 7712 7714
imp 7715 89
all 7716
imp 7717 89
* 1 7714
+ 7719 1188
= 446 7720
imp 7721 89
all 7722
imp 7723 89
imp 7724 89
imp 7718 7725
imp 7726 89
s 2523
= 7 7728
imp 7729 89
all 7730
imp 7731 89
* 1 7728
+ 7733 5
= 127 7734
imp 7735 89
all 7736
imp 7737 89
imp 7738 89
imp 7732 7739
imp 7740 89
= 1023 7728
imp 7742 89
all 7743
imp 7744 89
+ 7733 597
= 127 7746
imp 7747 89
all 7748
imp 7749 89
imp 7750 89
imp 7745 7751
imp 7752 89
s 2524
= 3079 7754
imp 7755 89
all 7756
imp 7757 89
* 1 7754
+ 7759 765
= 446 7760
imp 7761 89
all 7762
imp 7763 89
imp 7764 89
imp 7758 7765
imp 7766 89
= 7 7754
imp 7768 89
all 7769
imp 7770 89
+ 7759 5
= 446 7772
imp 7773 89
all 7774
imp 7775 89
imp 7776 89
imp 7771 7777
imp 7778 89
imp 7779 5720
imp 7767 7780
= 169 3017
imp 7782 89
all 7783
imp 7784 89
* 1 3017
+ 7786 17
= 590 7787
imp 7788 89
all 7789
imp 7790 89
imp 7791 89
imp 7785 7792
imp 7793 89
= 7 3017
imp 7795 89
all 7796
imp 7797 89
+ 7786 5
= 590 7799
imp 7800 89
all 7801
imp 7802 89
imp 7803 89
imp 7798 7804
imp 7805 89
imp 7806 104
imp 7794 7807
all 7808
= 169 7459
imp 7810 89
all 7811
imp 7812 89
+ 7464 17
= 597 7814
imp 7815 89
all 7816
imp 7817 89
imp 7818 89
imp 7813 7819
imp 7820 89
imp 7472 104
imp 7821 7822
all 7823
all 7824
= 765 540
imp 7826 89
all 7827
imp 7828 89
imp 7829 89
imp 538 7830
imp 7831 89
= 765 692
imp 7833 89
all 7834
imp 7835 89
imp 7836 89
imp 691 7837
imp 7838 89
imp 7839 104
imp 7832 7840
all 7841
all 7842
all 7843
spec 705 112 1545
spec 7844 17 7845
spec 7825 597 7846
spec 7809 590 7847
spec 7781 1 7848
* 1222 446
s 7850
= 1023 7851
imp 7852 89
all 7853
imp 7854 89
* 1 7851
+ 7856 597
= 590 7857
imp 7858 89
all 7859
imp 7860 89
imp 7861 89
imp 7855 7862
imp 7863 89
= 3079 1222
imp 7865 89
all 7866
imp 7867 89
= 3197 1187
imp 7869 89
all 7870
imp 7871 89
* 1187 590
s 7873
= 7 7874
imp 7875 89
all 7876
imp 7877 89
* 1 7874
+ 7879 5
= 597 7880
imp 7881 89
all 7882
imp 7883 89
imp 7884 89
imp 7878 7885
imp 7886 89
imp 7887 7779
imp 7872 7888
spec 7442 597 1545
spec 7889 590 7890
spec 92 1022 1545
mp 7868 7891 7892
mp 7864 7893 1545
mp 7753 7849 7894
= 169 503
imp 7896 89
all 7897
imp 7898 89
* 1 503
+ 7900 17
= 446 7901
imp 7902 89
all 7903
imp 7904 89
imp 7905 89
imp 7899 7906
imp 7907 89
subst 7908 5 597 1545 1545
mp 7741 7895 7909
subst 7727 590 1 7910 1545
subst 7710 597 5 7711 7911
mp 296 1545 7912
intro 7913
mp 7382 7691 7914
intro 7915
dne 7916
intro 7917
intro 7918
gen 7919
gen 7920
mp 6164 1545 7921
mp 7159 7922 1545
intro 7923
mp 7162 7380 7924
intro 7925
mp 7165 7337 7926
intro 7927
mp 7335 7336 7928
intro 7929
intro 7930
mp 7188 1545 1545
intro 7932
intro 7933
mp 7190 1545 7934
intro 7935
dne 7936
mp 7188 7931 7937
intro 7938
mp 7159 1545 1545
intro 7940
intro 7941
mp 7190 1545 7942
intro 7943
dne 7944
mp 7159 7939 7945
intro 7946
mp 7191 7947 1545
mp 7301 1545 7948
intro 7949
gen 7950
mp 7193 1545 7951
intro 7952
dne 7953
mp 7263 1545 7954
intro 7955
gen 7956
mp 7196 7236 7957
intro 7958
dne 7959
intro 7960
mp 754 1545 1545
intro 7962
intro 7963
mp 837 1545 7964
intro 7965
dne 7966
mp 754 7961 7967
intro 7968
mp 835 1545 1545
intro 7970
intro 7971
mp 837 1545 7972
intro 7973
dne 7974
mp 835 7969 7975
intro 7976
mp 838 1545 1545
intro 7978
intro 7979
mp 840 1545 7980
intro 7981
dne 7982
mp 838 7977 7983
intro 7984
mp 840 1545 6903
intro 7986
dne 7987
mp 258 7985 7988
intro 7989
mp 841 7990 1545
mp 7171 1545 7991
intro 7992
gen 7993
mp 843 1545 7994
intro 7995
dne 7996
mp 7144 1545 7997
intro 7998
gen 7999
mp 846 1545 8000
intro 8001
dne 8002
intro 8003
gen 8004
gen 8005
mp 889 7117 8006
intro 8007
* 380 597
s 8009
= 7 8010
imp 8011 89
all 8012
imp 8013 89
* 1 8010
+ 8015 5
= 765 8016
imp 8017 89
all 8018
imp 8019 89
imp 8020 89
imp 8014 8021
imp 8022 89
imp 8023 89
all 8024
imp 807 89
all 8026
imp 8027 89
= 1036 270
imp 8029 89
all 8030
imp 8031 89
imp 8032 89
imp 268 8033
imp 8034 89
imp 8035 89
all 8036
imp 8037 89
all 8038
spec 417 590 1545
spec 8039 446 8040
spec 8028 5 8041
= 169 8010
imp 8043 89
all 8044
imp 8045 89
+ 8015 17
= 765 8047
imp 8048 89
all 8049
imp 8050 89
imp 8051 89
imp 8046 8052
imp 8053 89
* 636 765
s 8055
= 7 8056
imp 8057 89
all 8058
imp 8059 89
* 1 8056
+ 8061 5
= 798 8062
imp 8063 89
all 8064
imp 8065 89
imp 8066 89
imp 8060 8067
imp 8068 89
* 636 590
s 8070
= 169 8071
imp 8072 89
all 8073
imp 8074 89
* 1 8071
+ 8076 17
= 597 8077
imp 8078 89
all 8079
imp 8080 89
imp 8081 89
imp 8075 8082
imp 8083 89
= 7 8071
imp 8085 89
all 8086
imp 8087 89
+ 8076 5
= 597 8089
imp 8090 89
all 8091
imp 8092 89
imp 8093 89
imp 8088 8094
imp 8095 89
imp 8096 104
imp 8084 8097
* 638 597
s 8099
= 169 8100
imp 8101 89
all 8102
imp 8103 89
* 1 8100
+ 8105 17
= 765 8106
imp 8107 89
all 8108
imp 8109 89
imp 8110 89
imp 8104 8111
imp 8112 89
= 7 8100
imp 8114 89
all 8115
imp 8116 89
+ 8105 5
= 765 8118
imp 8119 89
all 8120
imp 8121 89
imp 8122 89
imp 8117 8123
imp 8124 89
imp 8125 104
imp 8113 8126
all 8127
* 380 765
s 8129
= 169 8130
imp 8131 89
all 8132
imp 8133 89
* 1 8130
+ 8135 17
= 798 8136
imp 8137 89
all 8138
imp 8139 89
imp 8140 89
imp 8134 8141
imp 8142 89
= 7 8130
imp 8144 89
all 8145
imp 8146 89
+ 8135 5
= 798 8148
imp 8149 89
all 8150
imp 8151 89
imp 8152 89
imp 8147 8153
imp 8154 89
imp 8155 104
imp 8143 8156
all 8157
all 8158
= 1036 540
imp 8160 89
all 8161
imp 8162 89
imp 8163 89
imp 538 8164
imp 8165 89
= 1036 692
imp 8167 89
all 8168
imp 8169 89
imp 8170 89
imp 691 8171
imp 8172 89
imp 8173 104
imp 8166 8174
all 8175
all 8176
all 8177
spec 705 446 1545
spec 8178 127 8179
spec 8159 17 8180
spec 8128 1 8181
spec 8098 5 8182
= 740 127
imp 8184 89
all 8185
imp 8186 89
= 637 446
imp 8188 89
all 8189
imp 8190 89
imp 8069 8096
imp 8191 8192
imp 758 7534
all 8194
spec 8195 17 1545
spec 8193 1 8196
mp 8187 8197 1545
mp 8023 8198 1545
mp 6601 8183 8199
mp 6790 8200 1545
subst 8069 1 5 8201 1545
mp 8054 1545 8202
intro 8203
gen 8204
mp 8025 8042 8205
intro 8206
dne 8207
intro 8208
intro 8209
intro 8210
gen 8211
gen 8212
gen 8213
gen 8214
gen 8215
gen 8216
gen 8217
mp 832 8008 8218
intro 8219
imp 445 365
imp 326 8221
all 8222
+ 446 17
+ 8224 1
= 8225 5
imp 8226 89
all 8227
imp 8228 89
imp 8229 89
imp 8223 8230
imp 8231 89
imp 8232 89
imp 326 8233
imp 8234 89
imp 8235 89
all 8236
+ 1312 1
= 8238 5
imp 8239 89
all 8240
imp 8241 89
imp 8242 89
imp 368 8243
imp 8244 89
imp 8245 89
imp 326 8246
imp 8247 89
imp 8248 89
all 8249
imp 8250 89
spec 378 113 1545
spec 8251 5 8252
imp 807 277
imp 948 8254
all 8255
all 8256
imp 8257 89
imp 1004 8258
imp 8259 89
imp 8260 89
all 8261
imp 8262 89
imp 8263 89
all 8264
imp 8265 89
imp 774 725
imp 758 8267
all 8268
all 8269
imp 8270 89
all 8271
= 1795 5
imp 8273 89
all 8274
imp 8275 89
imp 2359 365
imp 326 8277
all 8278
= 1030 5
imp 8280 89
all 8281
imp 8282 89
imp 807 725
imp 948 8284
all 8285
all 8286
imp 8287 89
all 8288
imp 8289 89
imp 8283 8290
imp 8279 8291
imp 326 8292
= 5384 5
imp 8294 89
all 8295
imp 8296 89
imp 7533 725
imp 589 8298
all 8299
all 8300
imp 8301 89
all 8302
imp 8303 89
imp 8297 8304
imp 368 8305
imp 326 8306
all 8307
= 1179 599
imp 8309 89
all 8310
imp 8311 89
imp 8312 89
imp 596 8313
imp 8314 89
imp 8315 725
imp 589 8316
all 8317
all 8318
imp 8319 89
all 8320
imp 8321 89
imp 6652 8322
imp 368 8323
imp 326 8324
all 8325
all 8326
spec 738 127 1545
spec 8327 112 8328
spec 8308 17 8329
spec 8293 1 8330
mp 326 8331 1545
mp 8223 8332 1545
= 1795 8224
imp 8334 89
all 8335
imp 8336 89
= 1030 1312
imp 8338 89
all 8339
imp 8340 89
imp 8242 8283
imp 8341 8342
= 5384 17
imp 8344 89
all 8345
imp 8346 89
imp 108 8297
imp 8347 8348
all 8349
spec 125 127 1545
spec 8350 2964 8351
spec 8343 1 8352
= 2964 2964
spec 8335 5 1545
refl 2964
law 8356
mp 8354 8355 8357
intro 8358
mp 8337 8353 8359
mp 8229 8360 1545
mp 8276 8333 8361
= 1046 1121
imp 8363 89
all 8364
imp 8365 89
+ 1126 446
= 17 8367
imp 8368 89
all 8369
imp 8370 89
imp 8371 89
imp 8366 8372
imp 8373 89
imp 7533 277
imp 1116 8375
all 8376
all 8377
imp 8378 89
imp 8374 8379
imp 8380 89
imp 8381 89
all 8382
imp 8383 89
imp 8384 89
all 8385
imp 8386 89
= 637 7075
imp 8388 89
all 8389
imp 8390 89
* 1 7075
+ 8392 127
= 5 8393
imp 8394 89
all 8395
imp 8396 89
imp 8397 89
imp 8391 8398
imp 8399 89
= 127 7177
imp 8401 89
all 8402
imp 8403 89
imp 8404 89
imp 7175 8405
imp 8406 89
= 112 7177
imp 8408 89
all 8409
imp 8410 89
imp 8411 89
imp 7175 8412
imp 8413 89
imp 8407 8414
imp 948 8415
all 8416
all 8417
imp 8418 89
imp 8400 8419
imp 8420 89
imp 8421 89
all 8422
imp 2359 494
imp 326 8424
all 8425
= 8 590
imp 8427 89
all 8428
imp 8429 89
imp 8430 575
imp 326 8431
all 8432
s 2395
= 169 8434
imp 8435 89
all 8436
imp 8437 89
* 1 8434
+ 8439 17
= 5 8440
imp 8441 89
all 8442
imp 8443 89
imp 8444 89
imp 8438 8445
imp 8446 89
= 446 599
imp 8448 89
all 8449
imp 8450 89
imp 8451 89
imp 596 8452
imp 8453 89
imp 8454 613
imp 1116 8455
all 8456
all 8457
imp 8458 89
imp 8447 8459
imp 8460 89
imp 8461 89
all 8462
imp 8463 89
imp 361 8464
imp 8433 8465
imp 571 8466
imp 361 450
imp 326 8468
all 8469
= 5 6783
imp 8471 89
all 8472
imp 8473 89
imp 8474 89
imp 6782 8475
imp 8476 89
= 590 767
imp 8478 89
all 8479
imp 8480 89
imp 8481 89
imp 764 8482
imp 8483 89
= 112 767
imp 8485 89
all 8486
imp 8487 89
imp 8488 89
imp 764 8489
imp 8490 89
imp 8484 8491
imp 589 8492
all 8493
all 8494
imp 8495 89
imp 8477 8496
imp 8497 89
imp 8498 89
all 8499
imp 8500 89
imp 445 8501
imp 8470 8502
imp 441 8503
all 8504
spec 629 1 1545
spec 628 5 8506
spec 8505 112 8507
spec 8467 17 8508
mp 322 8509 1545
mp 8426 8510 1545
= 8238 17
imp 8512 89
all 8513
imp 8514 89
= 113 1312
imp 8516 89
all 8517
imp 8518 89
= 128 3990
imp 8520 89
all 8521
imp 8522 89
+ 3990 1
= 8524 5
imp 8525 89
all 8526
imp 8527 89
imp 8528 710
imp 8523 8529
= 1795 17
imp 8531 89
all 8532
imp 8533 89
imp 108 8276
imp 8534 8535
all 8536
spec 125 17 1545
spec 8537 8224 8538
spec 8530 5 8539
+ 17 446
= 8541 8224
spec 8517 446 1545
spec 1559 446 1560
mp 8542 8543 8544
intro 8545
mp 8519 8540 8546
mp 8515 8547 1545
mp 117 8511 8548
= 1789 2105
imp 8550 89
all 8551
imp 8552 89
+ 2110 590
= 17 8554
imp 8555 89
all 8556
imp 8557 89
imp 8558 89
imp 8553 8559
imp 8560 89
imp 7556 277
imp 2100 8562
all 8563
all 8564
imp 8565 89
imp 8561 8566
imp 8567 89
imp 8568 89
all 8569
imp 8570 89
imp 8571 89
all 8572
imp 8573 89
spec 8572 1 1545
imp 807 8414
imp 948 8576
all 8577
all 8578
imp 8579 89
imp 8400 8580
imp 8581 89
spec 8382 17 1545
mp 8400 1545 1545
= 446 7465
imp 8585 89
all 8586
imp 8587 89
imp 8588 89
imp 7463 8589
imp 8590 89
= 127 7465
imp 8592 89
all 8593
imp 8594 89
imp 8595 89
imp 7463 8596
imp 8597 89
imp 8591 8598
imp 6648 8599
= 446 767
imp 8601 89
all 8602
imp 8603 89
imp 8604 89
imp 764 8605
imp 8606 89
imp 8484 8607
imp 2100 8608
all 8609
spec 8610 5 1545
spec 8600 1 8611
mp 948 8612 1545
* 380 798
s 8614
= 7 8615
imp 8616 89
all 8617
imp 8618 89
* 1 8615
+ 8620 5
= 1036 8621
imp 8622 89
all 8623
imp 8624 89
imp 8625 89
imp 8619 8626
imp 8627 89
imp 8628 8591
imp 6648 8629
imp 7556 8484
imp 2100 8631
all 8632
spec 8633 5 1545
spec 8630 1 8634
mp 948 8635 1545
mp 807 8636 1545
mp 8407 8613 8637
intro 8638
intro 8639
gen 8640
gen 8641
mp 8579 8584 8642
intro 8643
mp 8582 8583 8644
intro 8645
mp 8384 8575 8646
intro 8647
intro 8648
mp 8418 1545 1545
intro 8650
intro 8651
mp 8420 1545 8652
intro 8653
dne 8654
mp 8418 8649 8655
intro 8656
intro 8584
intro 8658
mp 8420 1545 8659
intro 8660
dne 8661
mp 8400 8657 8662
intro 8663
mp 8421 8664 1545
mp 8574 1545 8665
intro 8666
gen 8667
mp 8423 8549 8668
intro 8669
dne 8670
mp 8387 1545 8671
intro 8672
gen 8673
mp 8272 8362 8674
intro 8675
dne 8676
intro 8677
mp 8229 1545 1545
intro 8679
intro 8680
mp 8231 1545 8681
intro 8682
dne 8683
mp 8229 8678 8684
intro 8685
mp 8223 1545 1545
intro 8687
intro 8688
mp 8231 1545 8689
intro 8690
dne 8691
mp 8223 8686 8692
intro 8693
mp 8232 1545 1545
intro 8695
intro 8696
mp 8234 1545 8697
intro 8698
dne 8699
mp 8232 8694 8700
intro 8701
mp 326 1545 1545
intro 8703
intro 8704
mp 8234 1545 8705
intro 8706
dne 8707
mp 326 8702 8708
intro 8709
mp 8235 8710 1545
mp 8266 1545 8711
intro 8712
gen 8713
mp 8237 8253 8714
intro 8715
dne 8716
gen 8717
gen 8718
gen 8719
gen 8720
mp 791 8220 8721
intro 8722
= 169 127
imp 8724 89
all 8725
imp 8726 89
imp 774 8414
imp 8727 8728
all 8729
all 8730
imp 8731 89
all 8732
imp 8733 89
imp 361 8734
all 8735
= 25 17
imp 8737 89
all 8738
imp 8739 89
spec 8735 5 1545
spec 92 5 1545
mp 8740 8741 8742
intro 8743
= 169 636
imp 8745 89
all 8746
imp 8747 89
imp 8748 8728
all 8749
all 8750
imp 8751 89
all 8752
imp 8753 89
imp 501 8754
imp 8735 8755
all 8756
= 2 17
imp 8758 89
all 8759
imp 8760 89
imp 262 726
all 8762
all 8763
imp 8764 89
all 8765
imp 8766 89
imp 8761 8767
ind 8735
= 0 270
imp 8770 89
all 8771
imp 8772 89
imp 8773 89
imp 268 8774
imp 8775 89
imp 7184 8776
imp 262 8777
all 8778
all 8779
spec 8765 0 1545
= 169 17
imp 8782 89
all 8783
imp 8784 89
spec 181 5 1545
= 740 0
imp 8787 89
all 8788
imp 8789 89
imp 97 6656
imp 8790 8791
spec 6669 0 6670
spec 8792 5 8793
mp 262 8794 1545
spec 97 5 1545
mp 8761 8795 8796
mp 8785 8786 8797
intro 8798
dne 8799
intro 8800
intro 8801
gen 8802
gen 8803
mp 8780 8781 8804
intro 8805
intro 8806
mp 8768 8769 8807
mp 361 1545 1545
= 169 638
imp 8810 89
all 8811
imp 8812 89
imp 807 613
imp 8813 8814
all 8815
all 8816
imp 8817 89
all 8818
imp 8819 89
imp 7472 89
all 8821
imp 774 89
all 8823
imp 8824 89
= 798 270
imp 8826 89
all 8827
imp 8828 89
imp 8829 89
imp 268 8830
imp 8831 89
imp 8832 89
all 8833
imp 8834 89
all 8835
spec 417 446 1545
spec 8836 127 8837
spec 8825 5 8838
imp 7533 8491
imp 852 8840
all 8841
all 8842
imp 8843 89
all 8844
imp 8845 89
* 636 446
s 8847
= 169 8848
imp 8849 89
all 8850
imp 8851 89
* 1 8848
+ 8853 17
= 5 8854
imp 8855 89
all 8856
imp 8857 89
imp 8858 89
imp 8852 8859
imp 8860 89
imp 8607 8491
imp 758 8862
all 8863
all 8864
imp 8865 89
imp 8861 8866
imp 8867 89
imp 8868 89
all 8869
= 313 446
imp 8871 89
all 8872
imp 8873 89
= 59 590
imp 8875 89
all 8876
imp 8877 89
imp 2359 8878
imp 326 8879
all 8880
* 638 590
s 8882
= 169 8883
imp 8884 89
all 8885
imp 8886 89
* 1 8883
+ 8888 17
= 5 8889
imp 8890 89
all 8891
imp 8892 89
imp 8893 89
imp 8887 8894
imp 8895 89
= 590 800
imp 8897 89
all 8898
imp 8899 89
imp 8900 89
imp 797 8901
imp 8902 89
= 112 800
imp 8904 89
all 8905
imp 8906 89
imp 8907 89
imp 797 8908
imp 8909 89
imp 8903 8910
imp 948 8911
all 8912
all 8913
imp 8914 89
imp 8896 8915
imp 8916 89
imp 8917 89
all 8918
imp 8919 89
imp 2359 8920
imp 8881 8921
imp 8874 8922
= 313 590
imp 8924 89
all 8925
imp 8926 89
= 59 597
imp 8928 89
all 8929
imp 8930 89
imp 361 8931
imp 326 8932
all 8933
= 5 8047
imp 8935 89
all 8936
imp 8937 89
imp 8938 89
imp 8046 8939
imp 8940 89
= 597 7526
imp 8942 89
all 8943
imp 8944 89
imp 8945 89
imp 7524 8946
imp 8947 89
= 112 7526
imp 8949 89
all 8950
imp 8951 89
imp 8952 89
imp 7524 8953
imp 8954 89
imp 8948 8955
imp 589 8956
all 8957
all 8958
imp 8959 89
imp 8941 8960
imp 8961 89
imp 8962 89
all 8963
imp 8964 89
imp 8430 8965
imp 8934 8966
imp 8927 8967
all 8968
= 765 599
imp 8970 89
all 8971
imp 8972 89
imp 8973 89
imp 596 8974
imp 8975 89
imp 8976 613
imp 589 8977
all 8978
all 8979
imp 8980 89
imp 585 8981
imp 8982 89
imp 8983 89
all 8984
imp 8985 89
imp 361 8986
imp 578 8987
imp 571 8988
all 8989
all 8990
spec 629 5 1545
spec 8991 112 8992
spec 8969 17 8993
spec 8923 1 8994
mp 441 8995 1545
= 8 597
imp 8997 89
all 8998
imp 8999 89
imp 9000 8878
imp 326 9001
spec 9002 1 1545
mp 326 9003 1545
= 128 590
imp 9005 89
all 9006
imp 9007 89
= 25 446
imp 9009 89
all 9010
imp 9011 89
imp 8276 108
imp 9012 9013
spec 125 1 1545
spec 124 112 9015
spec 9014 446 9016
mp 445 9017 1545
mp 9008 9018 1545
mp 8430 9004 9019
intro 9020
intro 9021
gen 9022
mp 453 8996 9023
= 5384 127
imp 9025 89
all 9026
imp 9027 89
imp 6652 108
imp 7673 9029
spec 124 590 9015
spec 9030 112 9031
* 636 597
s 9033
= 7 9034
imp 9035 89
all 9036
imp 9037 89
* 1 9034
+ 9039 5
= 765 9040
imp 9041 89
all 9042
imp 9043 89
imp 9044 89
imp 9038 9045
imp 9046 89
= 8 765
imp 9048 89
all 9049
imp 9050 89
imp 9047 9051
= 8 798
imp 9053 89
all 9054
imp 9055 89
imp 807 9056
all 9057
= 8 1036
imp 9059 89
all 9060
imp 9061 89
imp 8035 9062
all 9063
all 9064
spec 634 590 1545
spec 9065 446 9066
spec 9058 17 9067
spec 9052 1 9068
mp 7472 9069 1545
mp 9000 9032 9070
mp 9028 9071 1545
mp 445 9024 9072
imp 7556 8910
imp 6050 9074
all 9075
all 9076
imp 9077 89
all 9078
imp 9079 89
spec 9078 1 1545
= 5 446
imp 9082 89
= 740 597
imp 9084 89
all 9085
imp 9086 89
= 590 8148
imp 9088 89
all 9089
imp 9090 89
imp 9091 89
imp 8147 9092
imp 9093 89
= 127 8148
imp 9095 89
all 9096
imp 9097 89
imp 9098 89
imp 8147 9099
imp 9100 89
imp 9094 9101
imp 9087 9102
= 446 7526
imp 9104 89
all 9105
imp 9106 89
imp 9107 89
imp 7524 9108
imp 9109 89
imp 8948 9110
imp 1116 9111
all 9112
spec 9113 5 1545
spec 9103 1 9114
mp 758 9115 1545
* 380 1036
s 9117
= 7 9118
imp 9119 89
all 9120
imp 9121 89
* 1 9118
+ 9123 5
= 1179 9124
imp 9125 89
all 9126
imp 9127 89
imp 9128 89
imp 9122 9129
imp 9130 89
imp 9131 9094
imp 9087 9132
imp 7580 8948
imp 1116 9134
all 9135
spec 9136 5 1545
spec 9133 1 9137
mp 758 9138 1545
mp 7533 9139 1545
mp 8607 9116 9140
intro 9141
spec 7676 446 7677
spec 7683 446 7684
mp 852 9144 1545
mp 5482 9143 9145
mp 9083 9146 1545
mp 758 9142 9147
mp 8491 1545 9148
intro 9149
* 6 765
s 9151
= 169 9152
imp 9153 89
all 9154
imp 9155 89
* 1 9152
+ 9157 17
= 127 9158
imp 9159 89
all 9160
imp 9161 89
imp 9162 89
imp 9156 9163
imp 9164 89
subst 5446 5 446 1545 5514
* 848 798
s 9167
= 7 9168
imp 9169 89
all 9170
imp 9171 89
* 1 9168
+ 9173 5
= 1036 9174
imp 9175 89
all 9176
imp 9177 89
imp 9178 89
imp 9172 9179
imp 9180 89
* 1022 765
s 9182
= 7 9183
imp 9184 89
all 9185
imp 9186 89
* 1 9183
+ 9188 5
= 127 9189
imp 9190 89
all 9191
imp 9192 89
imp 9193 89
imp 9187 9194
imp 9195 89
= 637 9168
imp 9197 89
all 9198
imp 9199 89
+ 9173 127
= 1036 9201
imp 9202 89
all 9203
imp 9204 89
imp 9205 89
imp 9200 9206
imp 9207 89
* 1022 1036
s 9209
= 1046 9210
imp 9211 89
all 9212
imp 9213 89
* 1 9210
+ 9215 446
= 1179 9216
imp 9217 89
all 9218
imp 9219 89
imp 9220 89
imp 9214 9221
imp 9222 89
= 7 9210
imp 9224 89
all 9225
imp 9226 89
+ 9215 5
= 1179 9228
imp 9229 89
all 9230
imp 9231 89
imp 9232 89
imp 9227 9233
imp 9234 89
imp 9235 6280
imp 9223 9236
* 1222 1179
s 9238
= 169 9239
imp 9240 89
all 9241
imp 9242 89
* 1 9239
+ 9244 17
= 1084 9245
imp 9246 89
all 9247
imp 9248 89
imp 9249 89
imp 9243 9250
imp 9251 89
= 7 9239
imp 9253 89
all 9254
imp 9255 89
+ 9244 5
= 1084 9257
imp 9258 89
all 9259
imp 9260 89
imp 9261 89
imp 9256 9262
imp 9263 89
imp 9264 104
imp 9252 9265
all 9266
* 380 1084
s 9268
= 169 9269
imp 9270 89
all 9271
imp 9272 89
* 1 9269
+ 9274 17
= 1047 9275
imp 9276 89
all 9277
imp 9278 89
imp 9279 89
imp 9273 9280
imp 9281 89
= 7 9269
imp 9283 89
all 9284
imp 9285 89
+ 9274 5
= 1047 9287
imp 9288 89
all 9289
imp 9290 89
imp 9291 89
imp 9286 9292
imp 9293 89
imp 9294 104
imp 9282 9295
all 9296
all 9297
= 1076 540
imp 9299 89
all 9300
imp 9301 89
imp 9302 89
imp 538 9303
imp 9304 89
= 1076 692
imp 9306 89
all 9307
imp 9308 89
imp 9309 89
imp 691 9310
imp 9311 89
imp 9312 104
imp 9305 9313
all 9314
all 9315
all 9316
spec 705 798 1545
spec 9317 765 9318
spec 9298 446 9319
spec 9267 112 9320
spec 9237 1 9321
mp 9208 9322 1545
mp 9181 9323 1545
subst 9196 112 1 9324 1545
intro 9325
* 6 1036
s 9327
= 169 9328
imp 9329 89
all 9330
imp 9331 89
* 1 9328
+ 9333 17
= 1179 9334
imp 9335 89
all 9336
imp 9337 89
imp 9338 89
imp 9332 9339
imp 9340 89
subst 5761 446 5 9166 5822
subst 9341 5 446 9342 1545
mp 9181 9326 9343
subst 9165 446 5 9166 9344
mp 8491 1545 9345
intro 9346
mp 9083 9150 9347
intro 9348
dne 9349
intro 9350
intro 9351
gen 9352
gen 9353
mp 8843 9081 9354
intro 9355
intro 9356
mp 8865 1545 1545
intro 9358
intro 9359
mp 8867 1545 9360
intro 9361
dne 9362
mp 8865 9357 9363
intro 9364
mp 8861 1545 1545
intro 9366
intro 9367
mp 8867 1545 9368
intro 9369
dne 9370
mp 8861 9365 9371
intro 9372
mp 8868 9373 1545
mp 9080 1545 9374
intro 9375
gen 9376
mp 8870 9073 9377
intro 9378
dne 9379
mp 8846 1545 9380
intro 9381
gen 9382
mp 8822 8839 9383
intro 9384
dne 9385
mp 8820 1545 9386
intro 9387
gen 9388
mp 8733 8809 9389
intro 9390
dne 9391
intro 9392
= 25 168
imp 9394 89
all 9395
imp 9396 89
imp 186 108
imp 9397 9398
spec 124 193 9015
spec 9399 17 9400
spec 102 1 1545
mp 102 9401 9402
mp 501 9403 1545
mp 361 9393 9404
intro 9405
intro 9406
gen 9407
mp 8757 8808 9408
mp 8736 8744 9409
intro 9410
intro 9411
intro 9412
gen 9413
gen 9414
gen 9415
gen 9416
mp 739 8723 9417
intro 9418
+ 548 5
= 9420 446
imp 9421 89
all 9422
imp 9423 89
imp 9424 89
imp 691 9425
imp 9426 89
+ 548 17
= 9428 446
imp 9429 89
all 9430
imp 9431 89
imp 9432 89
imp 538 9433
imp 9434 89
= 740 8848
imp 9436 89
all 9437
imp 9438 89
* 8848 1
+ 9440 112
= 9441 590
imp 9442 89
all 9443
imp 9444 89
imp 9445 89
imp 9439 9446
imp 9447 89
= 7 8848
imp 9449 89
all 9450
imp 9451 89
+ 9440 5
= 9453 590
imp 9454 89
all 9455
imp 9456 89
imp 9457 89
imp 9452 9458
imp 9459 89
imp 9460 6140
imp 9448 9461
* 8883 1
+ 9463 17
= 9464 597
imp 9465 89
all 9466
imp 9467 89
imp 9468 89
imp 8887 9469
imp 9470 89
= 7 8883
imp 9472 89
all 9473
imp 9474 89
+ 9463 5
= 9476 597
imp 9477 89
all 9478
imp 9479 89
imp 9480 89
imp 9475 9481
imp 9482 89
imp 9483 104
imp 9471 9484
all 9485
= 662 765
imp 9487 89
all 9488
imp 9489 89
imp 9490 89
imp 661 9491
imp 9492 89
= 386 765
imp 9494 89
all 9495
imp 9496 89
imp 9497 89
imp 384 9498
imp 9499 89
imp 9500 104
imp 9493 9501
all 9502
all 9503
spec 681 127 1545
spec 9504 263 9505
spec 9486 5 9506
spec 9462 1 9507
+ 8853 5
= 590 9509
imp 9510 89
all 9511
imp 9512 89
imp 9513 89
imp 9452 9514
imp 9515 89
imp 9516 9460
* 592 1
+ 9518 5
= 9519 597
imp 9520 89
all 9521
imp 9522 89
imp 9523 89
imp 596 9524
imp 9525 89
imp 606 9526
all 9527
= 765 270
imp 9529 89
all 9530
imp 9531 89
imp 9532 89
imp 268 9533
imp 9534 89
= 400 765
imp 9536 89
all 9537
imp 9538 89
imp 9539 89
imp 268 9540
imp 9541 89
imp 9535 9542
all 9543
all 9544
spec 686 127 1545
spec 9545 112 9546
spec 9528 17 9547
spec 9517 5 9548
mp 547 9549 1545
mp 9435 9508 9550
spec 9517 1 9548
mp 699 9552 1545
mp 9427 9551 9553
intro 9554
intro 9555
gen 9556
gen 9557
gen 9558
gen 9559
gen 9560
mp 706 9419 9561
intro 9562
mp 268 1545 1545
intro 9564
intro 9565
mp 276 1545 9566
intro 9567
dne 9568
mp 268 1545 9569
mp 274 1545 1545
intro 9571
intro 9572
mp 276 1545 9573
intro 9574
dne 9575
spec 9430 1 1545
* 506 5
+ 9578 17
= 9579 1
subst 5826 127 270 1545 5938
= 9579 42
= 548 539
spec 66 264 1545
spec 9583 1 9584
refl 400
law 9586
subst 9582 399 269 9585 9587
subst 9580 270 127 9581 9588
mp 401 9577 9589
intro 9590
mp 9432 1545 9591
intro 9592
gen 9593
mp 273 9576 9594
intro 9595
dne 9596
mp 404 9570 9597
intro 9598
intro 9599
gen 9600
gen 9601
gen 9602
gen 9603
mp 687 9563 9604
intro 9605
imp 648 89
all 9607
+ 643 17
= 644 9609
= 2261 1558
= 127 112
imp 9611 9612
spec 5922 17 5923
spec 9613 643 9614
+ 6281 127
= 9616 1
+ 6267 112
+ 6281 112
= 9618 9619
imp 361 6140
imp 121 9621
spec 214 5 1545
spec 9622 1 9623
= 740 638
imp 9625 89
all 9626
imp 9627 89
= 637 848
imp 9629 89
all 9630
imp 9631 89
+ 952 112
= 9633 590
+ 6267 127
= 9635 590
imp 9636 204
imp 9634 9637
imp 9632 9638
= 1046 1022
imp 9640 89
all 9641
imp 9642 89
+ 1120 127
= 9644 597
* 848 1
+ 9646 446
= 9647 597
imp 9648 204
imp 9645 9649
imp 9643 9650
all 9651
= 1789 1222
imp 9653 89
all 9654
imp 9655 89
+ 2104 446
= 9657 765
* 1022 1
+ 9659 17
= 9660 765
imp 9661 204
imp 9658 9662
imp 9656 9663
all 9664
all 9665
= 637 1187
imp 9667 89
all 9668
imp 9669 89
+ 1223 112
= 9671 798
* 1222 1
+ 9673 17
= 9674 798
imp 9675 204
imp 9672 9676
imp 9670 9677
all 9678
all 9679
all 9680
= 644 1036
= 647 1036
imp 9683 204
imp 9682 9684
imp 642 9685
all 9686
all 9687
all 9688
all 9689
spec 656 446 1545
spec 9690 127 9691
spec 9681 17 9692
spec 9666 112 9693
spec 9652 1 9694
spec 9639 5 9695
mp 9628 9696 1545
mp 648 9697 1545
mp 645 9698 1545
mp 108 9624 9699
= 9616 590
= 9618 590
imp 9702 361
imp 9701 9703
imp 1884 9704
= 1789 1022
imp 9706 89
all 9707
imp 9708 89
+ 1120 446
= 9710 597
+ 9646 127
= 9712 597
imp 9713 204
imp 9711 9714
imp 9709 9715
all 9716
= 1023 1222
imp 9718 89
all 9719
imp 9720 89
+ 2104 590
= 9722 765
imp 9723 9662
imp 9721 9724
all 9725
all 9726
spec 9681 112 9692
spec 9727 17 9728
spec 9717 5 9729
spec 9705 1 9730
mp 642 9731 1545
mp 645 9732 1545
mp 648 9733 1545
mp 204 9700 9734
subst 5446 5 1 9735 5514
subst 5518 1 5 9736 5569
refl 9609
law 9738
subst 9620 5 1 9737 9739
= 1 9633
refl 647
law 9742
subst 9741 647 446 1545 9743
subst 5810 647 9609 9740 9744
subst 9617 446 9609 9745 1545
mp 9610 9615 9746
mp 6279 1545 9747
intro 9748
gen 9749
mp 9608 1545 9750
intro 9751
dne 9752
mp 37 1545 9753
intro 9754
gen 9755
mp 665 1545 9756
intro 9757
dne 9758
intro 9759
mp 673 1545 1545
intro 9761
intro 9762
mp 675 1545 9763
intro 9764
dne 9765
mp 673 9760 9766
intro 9767
mp 384 1545 1545
intro 9769
intro 9770
mp 675 1545 9771
intro 9772
dne 9773
mp 384 9768 9774
intro 9775
mp 676 9776 1545
intro 9777
mp 666 1545 1545
intro 9779
intro 9780
mp 668 1545 9781
intro 9782
dne 9783
mp 666 9778 9784
intro 9785
mp 661 1545 1545
intro 9787
intro 9788
mp 668 1545 9789
intro 9790
dne 9791
mp 661 9786 9792
intro 9793
mp 669 9794 1545
intro 9795
intro 9796
gen 9797
gen 9798
gen 9799
gen 9800
mp 682 9606 9801
intro 9802
s 9616
+ 9804 1
= 9805 9616
imp 9806 89
all 9807
imp 9808 89
spec 181 644 1545
+ 9633 1
= 9811 9616
imp 9812 89
all 9813
imp 9814 89
= 9805 9633
imp 9816 89
all 9817
imp 9818 89
+ 6828 446
s 9820
+ 9821 1
* 848 17
+ 9823 127
= 9822 9824
imp 9825 89
all 9826
imp 9827 89
+ 9824 1
= 9829 5
imp 9830 89
all 9831
imp 9832 89
= 9822 5
imp 9834 89
all 9835
imp 9836 89
imp 9833 9837
imp 9828 9838
* 1022 127
+ 9840 590
s 9841
+ 9842 1
= 9843 17
imp 9844 89
all 9845
imp 9846 89
= 9843 5
imp 9848 89
all 9849
imp 9850 89
imp 108 9851
imp 9847 9852
all 9853
s 644
spec 125 9855 1545
spec 9854 647 9856
spec 9839 644 9857
+ 6281 638
+ 9859 1
= 9860 9633
imp 9861 89
all 9862
imp 9863 89
= 9805 9859
imp 9865 89
all 9866
imp 9867 89
+ 6828 848
= 9822 9869
imp 9870 89
all 9871
imp 9872 89
+ 9869 1
= 9874 5
imp 9875 89
all 9876
imp 9877 89
imp 9878 9837
imp 9873 9879
+ 643 636
spec 9854 9881 9856
spec 9880 647 9882
+ 6281 636
+ 9884 1
= 9885 9859
imp 9886 89
all 9887
imp 9888 89
= 9805 9884
imp 9890 89
all 9891
imp 9892 89
+ 6828 638
= 9822 9894
imp 9895 89
all 9896
imp 9897 89
+ 9894 1
= 9899 5
imp 9900 89
all 9901
imp 9902 89
imp 9903 9837
imp 9898 9904
+ 643 380
spec 9854 9906 9856
spec 9905 9881 9907
= 9855 9906
= 9804 1
imp 9910 9837
spec 110 9855 1545
spec 9911 9906 9912
= 1 9884
addS 643 112
law 9915
refl 9906
law 9917
subst 9914 9906 9855 9916 9918
mp 9909 9913 9919
mp 9893 9908 9920
+ 6281 1
= 9922 6281
imp 9923 89
all 9924
imp 9925 89
+ 6828 1
= 9927 6828
imp 9928 89
all 9929
imp 9930 89
+ 6828 5
= 9899 9932
imp 9933 89
all 9934
imp 9935 89
imp 2354 9936
imp 9931 9937
+ 9840 1
= 9939 9840
imp 9940 89
all 9941
imp 9942 89
+ 9840 17
+ 9944 1
+ 9840 5
= 9945 9946
imp 9947 89
all 9948
imp 9949 89
imp 108 9950
imp 9943 9951
all 9952
+ 7850 1
= 9954 112
imp 9955 89
all 9956
imp 9957 89
+ 7850 17
+ 9959 1
= 9960 135
imp 9961 89
all 9962
imp 9963 89
imp 108 9964
imp 9958 9965
all 9966
all 9967
spec 144 643 1545
spec 9968 643 9969
spec 9953 380 9970
spec 9938 636 9971
spec 92 643 1545
mp 9926 9972 9973
mp 642 9974 1545
mp 9889 9921 9975
mp 9868 9883 9976
+ 952 1
= 9978 9633
imp 9979 89
all 9980
imp 9981 89
= 9860 952
imp 9983 89
all 9984
imp 9985 89
= 9874 9823
imp 9987 89
all 9988
imp 9989 89
+ 9823 1
= 9991 5
imp 9992 89
all 9993
imp 9994 89
imp 9995 9878
imp 9990 9996
+ 9840 1022
+ 9998 1
= 9999 17
imp 10000 89
all 10001
imp 10002 89
= 9999 5
imp 10004 89
all 10005
imp 10006 89
imp 108 10007
imp 10003 10008
all 10009
spec 125 9881 1545
spec 10010 646 10011
spec 9997 647 10012
* 638 168
+ 10014 1
= 10015 952
imp 10016 89
all 10017
imp 10018 89
= 9860 10014
imp 10020 89
all 10021
imp 10022 89
* 848 380
= 9874 10024
imp 10025 89
all 10026
imp 10027 89
+ 10024 1
= 10029 5
imp 10030 89
all 10031
imp 10032 89
imp 10033 9878
imp 10028 10034
* 636 6
spec 10010 10036 10011
spec 10035 646 10037
= 9881 10036
= 9859 1
imp 10040 9878
spec 110 9881 1545
spec 10041 10036 10042
= 1 10014
mulS 636 5
law 10045
refl 10036
law 10047
subst 10044 10036 9881 10046 10048
mp 10039 10043 10049
mp 10023 10038 10050
= 10029 1120
imp 10052 89
all 10053
imp 10054 89
imp 6656 10055
imp 6827 10056
= 1023 1022
imp 10058 89
all 10059
imp 10060 89
+ 2526 1
= 10062 2104
imp 10063 89
all 10064
imp 10065 89
imp 108 10066
imp 10061 10067
all 10068
= 3079 112
imp 10070 89
all 10071
imp 10072 89
* 1222 17
+ 10074 1
= 10075 148
imp 10076 89
all 10077
imp 10078 89
imp 108 10079
imp 10073 10080
all 10081
all 10082
spec 157 636 1545
spec 10083 636 10084
spec 10069 6 10085
spec 10057 1 10086
mp 6823 10087 6862
mp 186 10088 1545
mp 10019 10051 10089
mp 9986 10013 10090
= 647 647
spec 9980 17 1545
mp 10092 10093 9743
intro 10094
mp 9982 10091 10095
mp 9864 9977 10096
mp 9819 9858 10097
= 647 644
= 9633 1
imp 10100 9833
spec 110 647 1545
spec 10101 644 10102
= 1 9616
refl 644
law 10105
subst 10104 644 446 1545 10106
subst 10100 446 644 10107 1545
mp 10099 10103 10108
mp 9815 10098 10109
mp 9809 9810 10110
intro 10111
imp 204 89
spec 236 1 1545
spec 235 5 10114
mp 10113 10115 1545
mp 186 10112 10116
intro 10117
dne 10118
intro 10119
intro 10120
intro 10121
gen 10122
gen 10123
gen 10124
gen 10125
gen 10126
gen 10127
mp 657 9803 10128
intro 10129
+ 5 269
= 10131 127
spec 9010 269 1545
* 5 506
+ 17 10134
= 10135 1
= 25 42
spec 15 5 1545
spec 10137 269 10138
subst 10136 270 127 9581 10139
mp 10132 10133 10140
intro 10141
mp 9012 1545 10142
intro 10143
gen 10144
mp 273 9576 10145
intro 10146
dne 10147
intro 10148
gen 10149
gen 10150
gen 10151
gen 10152
mp 635 10130 10153
intro 10154
= 7 127
imp 10156 89
all 10157
imp 10158 89
* 6 446
s 10160
* 10161 1
* 8848 17
s 10163
= 10162 10164
imp 10165 89
all 10166
imp 10167 89
imp 10159 10168
all 10169
imp 10170 89
all 10171
imp 204 450
imp 326 10173
all 10174
* 6 590
s 10176
* 10177 1
* 7459 17
s 10179
= 10178 10180
imp 10181 89
all 10182
imp 10183 89
imp 501 10184
all 10185
imp 10186 89
all 10187
imp 10188 89
imp 10175 10189
imp 441 10190
spec 520 17 1545
spec 10191 5 10192
mp 571 10193 1545
mp 578 10194 1545
+ 8853 112
= 5 10196
imp 10197 89
all 10198
imp 10199 89
imp 10200 89
imp 9439 10201
imp 10202 89
imp 774 8491
imp 758 10204
all 10205
all 10206
imp 10207 89
imp 10203 10208
imp 10209 89
imp 10210 89
all 10211
imp 10212 89
s 9578
* 505 446
+ 10215 17
* 10214 10216
+ 446 10217
= 10218 540
imp 10219 89
all 10220
imp 10221 89
imp 10222 89
imp 538 10223
imp 10224 89
* 8883 112
s 10226
* 8882 597
+ 10228 127
* 10227 10229
+ 597 10230
= 10231 599
imp 10232 89
all 10233
imp 10234 89
imp 10235 89
imp 596 10236
imp 10237 89
imp 606 10238
imp 589 10239
all 10240
all 10241
imp 10242 89
imp 10225 10243
imp 10244 89
s 399
* 263 127
+ 10247 5
* 10246 10248
+ 127 10249
spec 10211 10250 1545
= 25 505
imp 10252 89
all 10253
imp 10254 89
imp 121 7682
spec 175 5 1545
spec 10256 263 10257
= 128 505
imp 10259 89
all 10260
imp 10261 89
= 25 127
imp 10263 89
all 10264
imp 10265 89
= 113 446
imp 10267 89
all 10268
imp 10269 89
imp 8276 121
imp 10270 10271
= 128 17
imp 10273 89
all 10274
imp 10275 89
imp 108 710
imp 10276 10277
all 10278
spec 125 5 1545
spec 10279 112 10280
spec 10272 263 10281
mp 10266 10282 1545
+ 7358 1
= 10284 505
imp 10285 89
all 10286
imp 10287 89
= 128 7358
imp 10289 89
all 10290
imp 10291 89
* 51 446
= 1795 10293
imp 10294 89
all 10295
imp 10296 89
+ 10293 1
= 10298 5
imp 10299 89
all 10300
imp 10301 89
imp 10302 8276
imp 10297 10303
= 1030 17
imp 10305 89
all 10306
imp 10307 89
imp 108 8283
imp 10308 10309
all 10310
spec 125 112 1545
spec 10311 2979 10312
spec 10304 263 10313
= 112 2979
imp 6280 8276
spec 110 112 1545
spec 10316 2979 10317
= 1 7358
spec 56 112 1545
refl 2979
law 10321
subst 10319 2979 112 10320 10322
mp 10315 10318 10323
mp 10292 10314 10324
= 128 127
imp 10326 89
all 10327
imp 10328 89
= 10298 643
imp 10330 89
all 10331
imp 10332 89
imp 8276 10333
imp 6405 10334
= 313 638
imp 10336 89
all 10337
imp 10338 89
+ 2296 1
= 10340 952
imp 10341 89
all 10342
imp 10343 89
imp 108 10344
imp 10339 10345
all 10346
= 10340 148
imp 10348 89
all 10349
imp 10350 89
imp 108 10351
imp 571 10352
all 10353
all 10354
spec 157 51 1545
spec 10355 168 10356
spec 10347 112 10357
spec 10335 112 10358
mp 6401 10359 6414
spec 92 112 1545
mp 10329 10360 10361
mp 10288 10325 10362
mp 10262 10283 10363
mp 10255 10258 10364
mp 538 1545 10365
* 1 10248
+ 10367 127
* 10368 264
+ 10369 5
= 10250 10370
spec 10220 10368 1545
s 548
* 10373 10216
+ 446 10374
* 1 10216
+ 10376 446
* 10377 506
+ 10378 17
= 10375 10379
s 9440
* 8847 590
+ 10382 5
* 10381 10383
+ 590 10384
* 1 10383
+ 10386 590
* 10387 8848
+ 10388 5
= 10385 10389
all 10390
s 9463
* 8882 17
+ 10393 5
* 10392 10394
+ 17 10395
* 1 10394
+ 10397 17
* 10398 8883
+ 10399 5
= 10396 10400
all 10401
all 10402
spec 533 263 1545
spec 10403 127 10404
spec 10391 5 10405
spec 10380 1 10406
mp 10371 10372 10407
intro 10408
mp 10222 10366 10409
intro 10410
mp 10225 1545 10411
= 9518 10230
imp 10413 89
all 10414
imp 10415 89
* 8010 1
= 10417 5
imp 10418 89
all 10419
imp 10420 89
= 5357 8047
imp 10422 89
all 10423
imp 10424 89
imp 10425 89
imp 8046 10426
imp 10427 89
imp 10421 10428
imp 8054 10429
+ 10382 112
* 10164 10431
= 169 8056
imp 10433 89
all 10434
imp 10435 89
+ 8061 17
= 798 10437
imp 10438 89
all 10439
imp 10440 89
imp 10441 89
imp 10436 10442
imp 10443 89
* 8056 1
= 10445 5
imp 10446 89
all 10447
imp 10448 89
+ 798 5
= 10450 10437
imp 10451 89
all 10452
imp 10453 89
imp 10454 89
imp 10436 10455
imp 10456 89
imp 10449 10457
imp 10444 10458
all 10459
= 169 8615
imp 10461 89
all 10462
imp 10463 89
+ 8620 17
= 1036 10465
imp 10466 89
all 10467
imp 10468 89
imp 10469 89
imp 10464 10470
imp 10471 89
* 8615 1
= 10473 5
imp 10474 89
all 10475
imp 10476 89
+ 1036 5
= 10478 10465
imp 10479 89
all 10480
imp 10481 89
imp 10482 89
imp 10464 10483
imp 10484 89
imp 10477 10485
imp 10472 10486
all 10487
all 10488
= 1179 540
imp 10490 89
all 10491
imp 10492 89
imp 10493 89
imp 538 10494
imp 10495 89
+ 1179 5
= 10497 540
imp 10498 89
all 10499
imp 10500 89
imp 10501 89
imp 538 10502
imp 10503 89
imp 552 10504
imp 10496 10505
all 10506
all 10507
all 10508
spec 566 590 1545
spec 10509 446 10510
spec 10489 5 10511
spec 10460 1 10512
spec 10430 10432 10513
mp 606 10514 1545
= 9518 10227
imp 10516 89
all 10517
imp 10518 89
* 848 597
s 10520
* 10521 127
s 10522
= 10417 10523
imp 10524 89
all 10525
imp 10526 89
* 10523 5
= 10417 10528
imp 10529 89
all 10530
imp 10531 89
imp 10527 10532
= 10445 17
imp 10534 89
all 10535
imp 10536 89
= 10445 69
imp 10538 89
all 10539
imp 10540 89
imp 10537 10541
all 10542
spec 346 10161 1545
spec 10543 10164 10544
spec 10533 10431 10545
= 7 590
imp 10547 89
all 10548
imp 10549 89
* 6 597
s 10551
* 10552 1
= 10553 10523
imp 10554 89
all 10555
imp 10556 89
imp 10550 10557
spec 10558 5 1545
mp 589 10559 1545
mp 10519 10546 10560
mp 10416 10515 10561
intro 10562
intro 10563
gen 10564
gen 10565
mp 10242 10412 10566
intro 10567
mp 10245 10251 10568
intro 10569
mp 10213 1545 10570
intro 10571
gen 10572
mp 10172 10195 10573
intro 10574
dne 10575
intro 10576
intro 10577
intro 10578
gen 10579
gen 10580
gen 10581
gen 10582
mp 630 10155 10583
intro 10584
mp 538 1545 1545
intro 10586
intro 10587
mp 546 1545 10588
intro 10589
dne 10590
mp 538 1545 10591
mp 544 1545 1545
intro 10593
intro 10594
mp 546 1545 10595
intro 10596
dne 10597
+ 590 17
= 10599 10196
imp 10600 89
all 10601
imp 10602 89
= 9440 17
imp 10604 89
all 10605
+ 8888 127
= 1603 10607
imp 10608 89
all 10609
imp 10610 89
* 8 8848
+ 10612 112
= 10599 10613
spec 10609 8 1545
* 18 8883
+ 10616 127
= 1558 10617
* 5 8848
+ 10619 112
subst 5647 590 10620 1545 5756
* 17 8883
+ 10622 127
+ 10623 1
= 10624 10617
* 8883 5
= 1 10626
refl 9440
law 10628
subst 10627 9440 17 1545 10629
subst 6283 17 9440 10630 6291
+ 10623 10626
= 10632 1
* 127 446
* 1 10634
* 5 10634
+ 2620 112
+ 10636 10637
+ 5 10638
+ 5758 10639
+ 10635 10640
+ 1 10641
= 1 10617
= 10617 1
+ 10636 2620
+ 5 10645
+ 5758 10646
+ 10635 10647
+ 1 10648
+ 10649 112
* 446 590
* 5 10651
* 17 10651
+ 10653 2622
+ 17 10654
+ 5262 10655
+ 10652 10656
+ 5 10657
+ 10658 127
= 10659 1
+ 10648 112
+ 1 10661
+ 10657 127
+ 5 10663
= 10664 8
= 10663 1
+ 10647 112
+ 10635 10667
+ 10656 127
+ 10652 10669
+ 10652 1
= 10670 10671
= 10669 1
+ 10646 112
+ 5758 10674
+ 10655 127
+ 5262 10676
+ 5262 1
= 10677 10678
= 10676 1
+ 10645 112
+ 5 10681
+ 10654 127
+ 17 10683
= 10684 25
+ 10654 1
+ 2622 1
+ 10653 10687
= 10686 10688
* 590 597
* 112 10690
+ 10691 5
+ 10692 1
+ 10691 8
= 10693 10694
all 10695
spec 23 10636 1545
spec 10696 2620 10697
spec 10689 112 10698
refl 10682
law 10700
subst 10685 10681 10638 10699 10701
+ 10655 1
+ 17 10686
= 10703 10704
+ 112 8
= 159 10706
all 10707
spec 23 5 1545
spec 10708 10645 10709
spec 10705 112 10710
subst 10680 10682 10639 10702 10711
refl 10675
law 10713
subst 10679 10674 10639 10712 10714
+ 10656 1
+ 5262 10703
= 10716 10717
+ 2563 5
+ 10719 1
+ 2563 8
= 10720 10721
all 10722
spec 23 5758 1545
spec 10723 10646 10724
spec 10718 112 10725
subst 10673 10675 10640 10715 10726
refl 10668
law 10728
subst 10672 10667 10640 10727 10729
+ 10657 1
+ 10652 10716
= 10731 10732
* 17 10690
+ 10734 5
+ 10735 1
+ 10734 8
= 10736 10737
all 10738
spec 23 10635 1545
spec 10739 10647 10740
spec 10733 112 10741
subst 10666 10668 10641 10730 10742
refl 10662
law 10744
subst 10665 10661 10641 10743 10745
+ 10658 1
+ 5 10731
= 10747 10748
spec 23 1 1545
spec 22 10648 10750
spec 10749 112 10751
subst 10660 10662 10642 10746 10752
= 10617 2261
= 10616 1
+ 10634 446
+ 51 10756
* 13 10757
+ 5 17
+ 10651 590
+ 51 10760
* 10759 10761
= 10762 1
+ 10635 5758
+ 1 10764
+ 10765 10646
+ 10652 5262
+ 5 10767
+ 10768 10655
= 10769 1
+ 10764 10646
+ 1 10771
+ 10767 10655
+ 5 10773
= 10774 8
+ 10767 1
+ 10652 10678
= 10776 10777
spec 10739 5758 10740
spec 10778 10646 10779
refl 10772
law 10781
subst 10775 10771 10648 10780 10782
+ 10768 1
+ 5 10776
= 10784 10785
spec 22 10764 10750
spec 10786 10646 10787
subst 10770 10772 10649 10783 10788
* 1 10757
* 5 10757
+ 10790 10791
* 5 10761
* 17 10761
+ 10793 10794
= 10795 1
+ 10765 10791
+ 10768 10794
= 10798 10784
= 10794 1
* 5 10756
+ 1540 10801
* 17 51
* 17 10760
+ 10803 10804
= 10805 1
+ 5 10801
+ 17 10804
= 10808 25
+ 10651 1
* 17 10810
+ 10653 70
= 10811 10812
* 112 8
+ 148 335
= 10814 10815
all 10816
spec 74 5 1545
spec 10817 10634 10818
spec 10813 446 10819
refl 10807
law 10821
subst 10809 10801 10645 10820 10822
+ 1 10804
= 10805 10824
spec 53 5 1545
refl 10802
law 10827
subst 10825 1540 5 10826 10828
subst 10806 10807 10646 10823 10829
* 17 313
+ 10803 70
= 10831 10832
spec 10817 51 10818
spec 10833 10756 10834
subst 10800 10802 10646 10830 10835
refl 10797
law 10837
subst 10799 10791 10646 10836 10838
+ 1 10794
= 10795 10840
= 10793 1
* 1 10756
+ 52 10843
* 5 10760
+ 1540 10845
= 10846 1
+ 1 10843
+ 5 10845
= 10849 8
* 5 10810
+ 10652 59
= 10851 10852
spec 73 10634 1553
spec 10853 446 10854
refl 10848
law 10856
subst 10850 10843 10764 10855 10857
+ 1 10845
= 10846 10859
refl 10844
law 10861
subst 10860 52 1 1546 10862
subst 10847 10848 10765 10858 10863
spec 1552 10756 1554
subst 10842 10844 10765 10864 10865
refl 10792
law 10867
subst 10841 10790 10765 10866 10868
subst 10796 10797 10766 10839 10869
* 10759 1
+ 59 70
= 10871 10872
spec 80 1 1545
spec 79 5 10874
spec 10873 10757 10875
subst 10763 10792 10766 10870 10876
subst 10763 10766 10649 10789 10877
* 13 8848
* 10759 8883
= 10880 10871
= 8883 1
+ 10756 51
+ 10760 51
= 10884 1
+ 51 446
+ 10634 10886
+ 10651 313
+ 51 10810
= 10888 10889
+ 10690 8
+ 10690 1
+ 5 10892
= 10891 10893
all 10894
spec 34 10634 1545
spec 10895 51 10896
spec 10890 446 10897
+ 446 51
+ 10634 10899
+ 590 51
+ 10651 10901
= 10902 10810
+ 1 590
= 1030 10904
spec 15 446 1545
spec 10905 51 10906
refl 10900
law 10908
subst 10903 10899 10886 10907 10909
+ 10760 1
+ 10651 1030
= 10911 10912
+ 10690 5
+ 10914 1
= 10915 10891
all 10916
spec 23 10634 1545
spec 10917 446 10918
spec 10913 51 10919
subst 10885 10900 10887 10910 10920
subst 10885 10887 10757 10898 10921
s 10756
= 1 10884
+ 10756 0
s 10925
+ 10760 0
s 10927
= 10928 193
add0 10756
law 10930
refl 10926
law 10932
subst 10929 10925 10756 10931 10933
addS 10756 0
law 10935
subst 10885 10926 10923 10934 10936
refl 10883
law 10938
subst 10924 10883 10923 10937 10939
= 8883 193
= 8882 1
* 2292 446
* 10886 590
= 10944 1
+ 446 10634
spec 10905 10634 10906
+ 10293 10634
+ 5377 10651
+ 1 10651
= 10949 10950
spec 56 446 1545
refl 10948
law 10953
subst 10951 10293 446 10952 10954
* 10886 1
* 446 1
+ 55 10957
= 10956 10958
spec 2324 127 2325
spec 10959 446 10960
subst 10945 10948 10946 10955 10961
subst 10945 10946 10756 10947 10962
= 8882 2595
= 638 1
= 1795 4078
spec 15 127 1545
spec 10966 51 10967
= 1 10899
= 10899 1
+ 446 0
s 10971
= 10972 193
add0 127
law 10974
refl 2267
law 10976
subst 10973 2266 127 10975 10977
addS 127 0
law 10979
subst 10970 2267 636 10978 10980
refl 1519
law 10982
subst 10969 1519 636 10981 10983
subst 10965 1519 2292 10968 10984
refl 8847
law 10986
subst 10964 636 2292 10985 10987
subst 10942 10943 10756 10963 10988
refl 8848
law 10990
subst 10941 8847 10756 10989 10991
subst 10882 10923 10883 10940 10992
subst 10882 10883 10757 10922 10993
refl 10879
law 10995
subst 10881 8848 10757 10994 10996
= 10616 8888
spec 10137 1 10138
refl 10612
law 11000
subst 10998 8 13 10999 11001
subst 10755 10879 10758 10997 11002
subst 10755 10758 10649 10878 11003
refl 10613
law 11005
subst 10754 10612 10649 11004 11006
subst 10644 10650 10642 10753 11007
subst 10643 10613 10642 11008 11006
+ 10639 10765
+ 2622 127
+ 10653 11011
+ 17 11012
+ 11013 10768
= 11014 1
+ 5758 10638
+ 10635 11016
+ 1 11017
+ 5 11018
+ 5262 11012
+ 10652 11020
+ 5 11021
+ 17 11022
= 11023 1
+ 5 11017
+ 1 11025
+ 17 11021
+ 5 11027
= 11028 8
= 11027 1
+ 5 11016
+ 10635 11031
+ 17 11020
+ 10652 11033
= 11034 10671
+ 17 10678
+ 5262 25
= 11036 11037
+ 5 113
= 10706 11039
all 11040
spec 34 5 1545
spec 11041 5758 11042
spec 11038 10638 11043
refl 11032
law 11045
subst 11035 11031 10640 11044 11046
+ 17 10671
+ 10652 25
= 11048 11049
spec 11041 10635 11042
spec 11050 11016 11051
subst 11030 11032 10641 11047 11052
refl 11026
law 11054
subst 11029 11025 10641 11053 11055
spec 11041 1 11042
spec 32 11017 11057
subst 11024 11026 10642 11056 11058
+ 10638 10765
+ 5 11060
+ 11012 10768
+ 17 11062
= 11063 25
= 11062 1
+ 5758 10637
+ 10635 11066
+ 1 11067
+ 10636 11068
+ 5262 11011
+ 10652 11070
+ 5 11071
+ 10653 11072
= 11073 1
+ 10636 11067
+ 1 11075
+ 10653 11071
+ 5 11077
= 11078 8
= 11077 1
+ 10636 11066
+ 10635 11081
+ 10653 11070
+ 10652 11083
= 11084 10671
+ 10653 10678
+ 10653 1
+ 5262 11087
= 11086 11088
+ 10691 1
+ 5 11090
= 10694 11091
all 11092
spec 34 10636 1545
spec 11093 5758 11094
spec 11089 10637 11095
refl 11082
law 11097
subst 11085 11081 11016 11096 11098
+ 10653 10671
+ 10652 11087
= 11100 11101
spec 11093 10635 11094
spec 11102 11066 11103
subst 11080 11082 11017 11099 11104
refl 11076
law 11106
subst 11079 11075 11017 11105 11107
+ 10653 8
+ 5 11087
= 11109 11110
spec 11093 1 11094
spec 11111 11067 11112
subst 11074 11076 11018 11108 11113
+ 10637 10765
+ 10636 11115
+ 11011 10768
+ 10653 11117
= 11118 11087
= 11117 1
+ 5758 112
+ 10635 11121
+ 1 11122
+ 2620 11123
+ 5262 127
+ 10652 11125
+ 5 11126
+ 2622 11127
= 11128 1
+ 2620 11122
+ 1 11130
+ 2622 11126
+ 5 11132
= 11133 8
= 11132 1
+ 2620 11121
+ 10635 11136
+ 2622 11125
+ 10652 11138
= 11139 10671
+ 2622 10678
+ 5262 10687
= 11141 11142
+ 5046 8
+ 5046 1
+ 5 11145
= 11144 11146
all 11147
spec 34 2620 1545
spec 11148 5758 11149
spec 11143 112 11150
refl 11137
law 11152
subst 11140 11136 11066 11151 11153
+ 2622 10671
+ 10652 10687
= 11155 11156
spec 11148 10635 11149
spec 11157 11121 11158
subst 11135 11137 11067 11154 11159
refl 11131
law 11161
subst 11134 11130 11067 11160 11162
+ 2622 8
+ 5 10687
= 11164 11165
spec 11148 1 11149
spec 11166 11122 11167
subst 11129 11131 11068 11163 11168
+ 112 10765
+ 2620 11170
+ 127 10768
+ 2622 11172
= 11173 10687
= 11172 1
+ 112 10764
+ 1 11176
+ 127 10767
+ 5 11178
= 11179 8
= 11178 1
+ 112 5758
+ 10635 11182
+ 127 5262
+ 10652 11184
= 11185 10671
spec 2262 5758 2263
refl 11183
law 11188
subst 11186 11182 11121 11187 11189
+ 127 10671
+ 10652 128
= 11191 11192
+ 446 8
+ 5 1795
= 11194 11195
all 11196
spec 34 112 1545
spec 11197 10635 11198
spec 11193 5758 11199
subst 11181 11183 11122 11190 11200
refl 11177
law 11202
subst 11180 11176 11122 11201 11203
+ 127 8
+ 5 128
= 11205 11206
spec 11197 1 11198
spec 11207 10764 11208
subst 11175 11177 11123 11204 11209
refl 11171
law 11211
subst 11174 11170 11123 11210 11212
+ 11011 1
+ 2622 128
= 11214 11215
+ 5046 5
+ 11217 1
= 11218 11144
all 11219
spec 23 2620 1545
spec 11220 112 11221
spec 11216 10765 11222
subst 11120 11171 11124 11213 11223
subst 11120 11124 11068 11169 11224
refl 11116
law 11226
subst 11119 11115 11068 11225 11227
+ 11012 1
+ 10653 11214
= 11229 11230
spec 10696 10637 10697
spec 11231 10765 11232
subst 11065 11116 11069 11228 11233
subst 11065 11069 11018 11114 11234
refl 11061
law 11236
subst 11064 11060 11018 11235 11237
+ 11013 1
+ 17 11229
= 11239 11240
spec 10708 10638 10709
spec 11241 10765 11242
subst 11015 11061 11019 11238 11243
subst 11015 11019 10642 11059 11244
+ 10639 9440
+ 11013 10626
= 11247 11239
= 10626 1
* 10757 1
* 10761 5
= 11251 1
* 10756 1
+ 55 11253
* 10760 5
+ 244 11255
= 11256 1
+ 1 11253
+ 5 11255
= 11259 8
= 11255 1
* 10634 1
+ 11262 10957
* 10651 5
+ 11264 5269
= 11265 1
+ 10635 10957
+ 10652 5269
= 11268 10671
spec 2596 1 2597
refl 11267
law 11271
subst 11269 10957 5758 11270 11272
+ 1 5269
= 11265 11274
= 11264 1
* 127 5758
* 446 5262
= 11278 1
* 2303 446
* 2620 1
* 5 10957
= 11281 11282
spec 86 1 1545
spec 85 127 11284
spec 11283 446 11285
* 2302 446
* 2633 590
= 11288 2595
= 10957 5758
spec 66 127 1545
spec 11290 1 11291
refl 11287
law 11293
subst 11289 2302 2303 11292 11294
= 1 11288
* 2633 1
* 446 59
= 11297 11298
* 5269 1
* 590 59
= 11300 11301
all 11302
spec 86 127 1545
spec 11303 1 11304
spec 11299 446 11305
subst 11296 11287 11277 11306 11294
subst 11279 11287 11280 11295 11307
subst 11279 11280 10635 11286 11308
* 127 10957
* 446 5269
= 11311 10957
refl 11310
law 11313
subst 11312 10957 5758 11270 11314
* 10651 1
* 446 2578
= 11316 11317
spec 11303 446 11304
spec 11318 1 11319
subst 11276 11310 11277 11315 11320
subst 11276 11277 10635 11309 11321
refl 11263
law 11323
subst 11275 11262 10635 11322 11324
subst 11266 11267 10764 11273 11325
* 10760 1
+ 11316 2578
= 11327 11328
* 10914 1
* 10690 1
+ 11331 59
= 11330 11332
all 11333
spec 80 10634 1545
spec 11334 446 11335
spec 11329 1 11336
subst 11261 11263 10764 11326 11337
refl 11258
law 11339
subst 11260 11253 10764 11338 11340
+ 1 11255
= 11256 11342
spec 56 1 1545
refl 11254
law 11345
subst 11343 55 1 11344 11346
subst 11257 11258 10765 11341 11347
* 10761 1
+ 55 11327
= 11349 11350
spec 2324 10756 2325
spec 11351 1 11352
subst 11252 11254 10765 11348 11353
= 10626 64
subst 11355 8848 10757 10994 10629
subst 11249 11250 10765 11354 11356
refl 11246
law 11358
subst 11248 9440 10765 11357 11359
+ 1 10626
= 10632 11361
= 10623 1
= 10623 2261
= 10622 1
= 10622 70
refl 10619
law 11367
subst 11366 8848 10757 10994 11368
subst 11365 10791 10646 10836 11369
refl 10620
law 11371
subst 11364 10619 10646 11370 11372
subst 11363 10674 10639 10712 11373
+ 10620 9440
refl 11375
law 11376
subst 11362 10620 10639 11374 11377
subst 10633 11246 11010 11360 11378
subst 10633 11010 10642 11245 11379
subst 10633 10642 10613 11009 11380
subst 10625 9440 17 10631 11381
subst 10618 10620 590 10621 11382
mp 10614 10615 11383
intro 11384
mp 10611 1545 11385
intro 11386
gen 11387
mp 10606 1545 11388
intro 11389
dne 11390
mp 10603 1545 11391
intro 11392
gen 11393
mp 543 10598 11394
intro 11395
dne 11396
mp 557 10592 11397
intro 11398
intro 11399
intro 11400
gen 11401
gen 11402
gen 11403
gen 11404
gen 11405
mp 567 10585 11406
intro 11407
+ 5638 17
* 741 11409
+ 112 11410
= 11411 1
* 1 1541
* 1 2546
* 112 112
* 17 11415
* 1 11416
+ 17 2546
+ 5 11418
+ 11417 11419
+ 11414 11420
+ 11413 11421
+ 64 11422
* 5 11409
+ 11424 112
* 11425 636
+ 11426 17
= 1 11427
= 11427 1
+ 11417 11418
+ 11414 11430
+ 11413 11431
+ 64 11432
+ 11433 5
* 17 127
* 5 11435
* 5 2895
* 127 127
* 112 11438
* 5 11439
+ 112 2895
+ 11440 11441
+ 11437 11442
+ 11436 11443
+ 2542 11444
+ 11445 17
= 11446 1
+ 11432 5
+ 64 11448
+ 11444 17
+ 2542 11450
+ 2542 1
= 11451 11452
= 11450 1
+ 11431 5
+ 11413 11455
+ 11443 17
+ 11436 11457
+ 11436 1
= 11458 11459
= 11457 1
+ 11430 5
+ 11414 11462
+ 11442 17
+ 11437 11464
+ 11437 1
= 11465 11466
= 11464 1
+ 11418 5
+ 11417 11469
+ 11441 17
+ 11440 11471
+ 11440 1
= 11472 11473
= 11471 1
+ 5 2546
+ 17 11476
+ 112 25
+ 17 113
= 11478 11479
all 11207
spec 34 17 1545
spec 11481 5 11482
spec 11480 2546 11483
+ 2546 5
+ 17 11485
+ 2895 17
+ 112 11487
= 11488 113
+ 2895 1
+ 1 2895
= 11490 11491
spec 15 2546 1545
spec 11492 5 11493
refl 11486
law 11495
subst 11489 11485 11476 11494 11496
+ 11441 1
+ 112 11490
= 11498 11499
+ 2964 1
= 11501 11205
all 11502
spec 23 17 1545
spec 11503 2546 11504
spec 11500 5 11505
subst 11475 11486 11477 11497 11506
subst 11475 11477 11419 11484 11507
refl 11470
law 11509
subst 11474 11469 11419 11508 11510
+ 11442 1
+ 11440 11498
= 11512 11513
* 446 446
* 127 11515
* 17 11516
+ 11517 5
+ 11518 1
+ 11517 8
= 11519 11520
all 11521
spec 23 11417 1545
spec 11522 11418 11523
spec 11514 5 11524
subst 11468 11470 11420 11511 11525
refl 11463
law 11527
subst 11467 11462 11420 11526 11528
+ 11443 1
+ 11437 11512
= 11530 11531
* 17 10634
+ 11533 5
+ 11534 1
+ 11533 8
= 11535 11536
all 11537
spec 23 11414 1545
spec 11538 11430 11539
spec 11532 5 11540
subst 11461 11463 11421 11529 11541
refl 11456
law 11543
subst 11460 11455 11421 11542 11544
+ 11444 1
+ 11436 11530
= 11546 11547
* 112 446
* 17 11549
+ 11550 5
+ 11551 1
+ 11550 8
= 11552 11553
all 11554
spec 23 11413 1545
spec 11555 11431 11556
spec 11548 5 11557
subst 11454 11456 11422 11545 11558
refl 11449
law 11560
subst 11453 11448 11422 11559 11561
+ 11445 1
+ 2542 11546
= 11563 11564
+ 11485 1
+ 2546 8
= 11566 11567
all 11568
spec 23 64 1545
spec 11569 11432 11570
spec 11565 5 11571
subst 11447 11449 11423 11562 11572
= 11427 42
= 11426 1
+ 11414 17
+ 64 11576
* 11577 1536
+ 11437 112
+ 2542 11579
* 11580 2292
= 11581 1
+ 64 11413
+ 11583 11431
+ 2542 11436
+ 11585 1
+ 2542 11459
= 11586 11587
spec 11569 11413 11570
spec 11588 11431 11589
* 64 1536
* 11576 1536
+ 11591 11592
* 2542 2292
* 11579 2292
+ 11594 11595
= 11596 1
+ 11583 11592
+ 11585 11595
= 11599 11586
= 11595 1
+ 11414 11417
+ 11602 11418
+ 11437 11440
+ 11604 1
+ 11437 11473
= 11605 11606
spec 11538 11417 11539
spec 11607 11418 11608
* 11414 1536
* 17 1536
+ 11610 11611
* 11437 2292
* 112 2292
+ 11613 11614
= 11615 1
+ 11602 11611
+ 11604 11614
= 11618 11605
= 11614 1
+ 10803 2546
* 112 51
+ 11622 2895
= 11623 11491
spec 53 17 1545
refl 11621
law 11626
subst 11624 10803 17 11625 11627
* 112 313
+ 11622 335
= 11629 11630
* 127 8
+ 2581 2302
= 11632 11633
all 11634
spec 74 17 1545
spec 11635 51 11636
spec 11631 112 11637
subst 11620 11621 11418 11628 11638
refl 11617
law 11640
subst 11619 11611 11418 11639 11641
+ 1 11614
= 11615 11643
= 11613 1
* 11414 51
* 11414 112
+ 11646 11647
* 11437 51
* 11437 127
+ 11649 11650
= 11651 1
+ 11414 11647
+ 11437 11650
= 11654 11466
= 11650 1
* 2546 112
* 1 11657
* 2895 127
* 5 11659
= 11660 59
* 112 2302
= 2898 11662
spec 2585 112 2586
spec 11663 112 11664
refl 11658
law 11666
subst 11661 11657 11416 11665 11667
* 11437 1
* 5 2898
= 11669 11670
spec 85 2546 11284
spec 11671 112 11672
subst 11656 11658 11417 11668 11673
refl 11653
law 11675
subst 11655 11647 11417 11674 11676
+ 1 11650
= 11651 11678
spec 53 11414 1545
refl 11648
law 11681
subst 11679 11646 11414 11680 11682
subst 11652 11653 11602 11677 11683
* 11437 313
+ 11649 11669
= 11685 11686
* 11533 8
* 11533 5
* 11533 1
+ 11689 11690
= 11688 11691
all 11692
spec 74 11414 1545
spec 11693 51 11694
spec 11687 112 11695
subst 11645 11648 11602 11684 11696
refl 11612
law 11698
subst 11644 11610 11602 11697 11699
subst 11616 11617 11603 11642 11700
* 11579 1
+ 11669 335
= 11702 11703
* 11534 1
+ 11690 59
= 11705 11706
all 11707
spec 80 11414 1545
spec 11708 17 11709
spec 11704 1536 11710
subst 11601 11612 11603 11701 11711
subst 11601 11603 11431 11609 11712
refl 11598
law 11714
subst 11600 11592 11431 11713 11715
+ 1 11595
= 11596 11717
= 11594 1
* 64 51
* 64 112
+ 11720 11721
* 2542 51
* 2542 127
+ 11723 11724
= 11725 1
+ 64 11721
+ 2542 11724
= 11728 11452
* 2542 1
* 5 70
= 11730 11731
spec 85 5 11284
spec 11732 112 11733
refl 11727
law 11735
subst 11729 11721 11413 11734 11736
+ 1 11724
= 11725 11738
spec 53 64 1545
refl 11722
law 11741
subst 11739 11720 64 11740 11742
subst 11726 11727 11583 11737 11743
* 2542 313
+ 11723 11730
= 11745 11746
* 2546 8
* 2546 5
+ 11749 2883
= 11748 11750
all 11751
spec 74 64 1545
spec 11752 51 11753
spec 11747 112 11754
subst 11719 11722 11583 11744 11755
refl 11593
law 11757
subst 11718 11591 11583 11756 11758
subst 11597 11598 11584 11716 11759
* 11580 1
+ 11730 11702
= 11761 11762
* 11485 1
+ 2883 59
= 11764 11765
all 11766
spec 80 64 1545
spec 11767 11576 11768
spec 11763 1536 11769
subst 11582 11593 11584 11760 11770
subst 11582 11584 11433 11590 11771
* 11577 380
* 11580 636
= 11774 11761
refl 11773
law 11776
subst 11775 380 1536 2280 11777
= 11426 1971
= 11425 1
+ 64 11414
+ 11781 17
+ 2542 11437
+ 11783 1
+ 2542 11466
= 11784 11785
spec 11569 11414 11570
spec 11786 17 11787
= 11425 1558
= 11424 1
* 1 11476
* 5 25
+ 2542 59
= 11792 11793
spec 73 5 1553
spec 11794 2546 11795
= 11424 59
= 11409 1
= 11409 42
spec 2304 17 2305
refl 523
law 11801
subst 11799 430 2546 11800 11802
subst 11798 11485 11476 11494 11803
refl 526
law 11805
subst 11797 523 11476 11804 11806
subst 11790 11791 11781 11796 11807
refl 527
law 11809
subst 11789 526 11781 11808 11810
subst 11780 11782 11577 11788 11811
refl 528
law 11813
subst 11779 527 11577 11812 11814
subst 11575 11773 11578 11778 11815
subst 11575 11578 11433 11772 11816
refl 529
law 11818
subst 11574 528 11433 11817 11819
subst 11429 11434 11423 11573 11820
subst 11428 529 11423 11821 11819
+ 11417 11476
+ 11414 11823
+ 11413 11824
+ 64 11825
+ 17 11826
+ 17 2895
+ 11440 11828
+ 11437 11829
+ 11436 11830
+ 2542 11831
+ 112 11832
= 11833 1
+ 17 11825
+ 64 11835
+ 112 11831
+ 2542 11837
= 11838 11452
= 11837 1
+ 17 11824
+ 11413 11841
+ 112 11830
+ 11436 11843
= 11844 11459
= 11843 1
+ 17 11823
+ 11414 11847
+ 112 11829
+ 11437 11849
= 11850 11466
= 11849 1
+ 11417 11477
+ 112 11828
+ 11440 11854
= 11855 11473
refl 11853
law 11857
subst 11856 11477 11419 11484 11858
+ 112 11473
+ 11440 113
= 11860 11861
spec 11481 11417 11482
spec 11862 11476 11863
subst 11852 11853 11420 11859 11864
refl 11848
law 11866
subst 11851 11847 11420 11865 11867
+ 112 11466
+ 11437 113
= 11869 11870
spec 11481 11414 11482
spec 11871 11823 11872
subst 11846 11848 11421 11868 11873
refl 11842
law 11875
subst 11845 11841 11421 11874 11876
+ 112 11459
+ 11436 113
= 11878 11879
spec 11481 11413 11482
spec 11880 11824 11881
subst 11840 11842 11422 11877 11882
refl 11836
law 11884
subst 11839 11835 11422 11883 11885
+ 112 11452
+ 2542 113
= 11887 11888
spec 11481 64 11482
spec 11889 11825 11890
subst 11834 11836 11423 11886 11891
= 11411 113
= 11410 1
+ 1 2682
+ 51 11895
* 11896 11476
* 5 127
+ 5 11898
+ 51 11899
* 11900 11828
= 11901 1
+ 11413 11602
+ 64 11903
+ 11476 11904
+ 11436 11604
+ 2542 11906
+ 11828 11907
= 11908 1
+ 11417 2546
+ 11414 11910
+ 11413 11911
+ 64 11912
+ 5 11913
+ 11440 2895
+ 11437 11915
+ 11436 11916
+ 2542 11917
+ 17 11918
= 11919 1
+ 5 11912
+ 64 11921
+ 17 11917
+ 2542 11923
= 11924 11452
= 11923 1
+ 5 11911
+ 11413 11927
+ 17 11916
+ 11436 11929
= 11930 11459
= 11929 1
+ 5 11910
+ 11414 11933
+ 17 11915
+ 11437 11935
= 11936 11466
+ 17 11473
+ 11440 25
= 11938 11939
spec 11041 11417 11042
spec 11940 2546 11941
refl 11934
law 11943
subst 11937 11933 11823 11942 11944
+ 17 11466
+ 11437 25
= 11946 11947
spec 11041 11414 11042
spec 11948 11910 11949
subst 11932 11934 11824 11945 11950
refl 11928
law 11952
subst 11931 11927 11824 11951 11953
+ 17 11459
+ 11436 25
= 11955 11956
spec 11041 11413 11042
spec 11957 11911 11958
subst 11926 11928 11825 11954 11959
refl 11922
law 11961
subst 11925 11921 11825 11960 11962
+ 17 11452
+ 2542 25
= 11964 11965
spec 11041 64 11042
spec 11966 11912 11967
subst 11920 11922 11826 11963 11968
+ 2546 11904
+ 5 11970
+ 2895 11907
+ 17 11972
= 11973 25
= 11972 1
+ 2546 11903
+ 64 11976
+ 2895 11906
+ 2542 11978
= 11979 11452
= 11978 1
+ 2546 11602
+ 11413 11982
+ 2895 11604
+ 11436 11984
= 11985 11459
= 11984 1
+ 2546 11417
+ 11414 11988
+ 2895 11440
+ 11437 11990
= 11991 11466
spec 11492 11417 11493
refl 11989
law 11994
subst 11992 11988 11910 11993 11995
+ 2895 11466
+ 11437 11490
= 11997 11998
+ 10634 8
+ 10634 1
+ 5 12001
= 12000 12002
all 12003
spec 34 2546 1545
spec 12004 11414 12005
spec 11999 11417 12006
subst 11987 11989 11911 11996 12007
refl 11983
law 12009
subst 11986 11982 11911 12008 12010
+ 2895 11459
+ 11436 11490
= 12012 12013
spec 12004 11413 12005
spec 12014 11602 12015
subst 11981 11983 11912 12011 12016
refl 11977
law 12018
subst 11980 11976 11912 12017 12019
+ 2895 11452
+ 2542 11490
= 12021 12022
spec 12004 64 12005
spec 12023 11903 12024
subst 11975 11977 11913 12020 12025
refl 11971
law 12027
subst 11974 11970 11913 12026 12028
+ 11828 1
+ 17 11490
= 12030 12031
spec 10708 2546 10709
spec 12032 11904 12033
subst 11909 11971 11914 12029 12034
subst 11909 11914 11826 11969 12035
* 51 11476
* 11895 11476
+ 12037 12038
* 51 11828
* 11899 11828
+ 12040 12041
= 12042 1
+ 11476 12038
+ 11828 12041
= 12045 12030
= 12041 1
+ 11413 11417
+ 11781 12048
+ 11436 11440
+ 11783 12050
= 12051 1
+ 11414 12048
+ 64 12053
+ 11437 12050
+ 2542 12055
= 12056 11452
+ 11437 11459
+ 11436 11466
= 12058 12059
+ 11533 1
+ 5 12061
= 11536 12062
all 12063
spec 34 11414 1545
spec 12064 11413 12065
spec 12060 11417 12066
refl 12054
law 12068
subst 12057 12053 11903 12067 12069
spec 11786 12048 11787
subst 12052 12054 11904 12070 12071
* 2682 11476
+ 11791 12073
* 5 11828
* 11898 11828
+ 12075 12076
= 12077 1
+ 11781 12073
+ 11783 12076
= 12080 11784
= 12076 1
* 2682 5
* 2682 2546
+ 12083 12084
* 11898 17
* 11898 2895
+ 12086 12087
= 12088 1
+ 11413 12084
+ 11436 12087
= 12091 11459
= 12087 1
* 112 2546
* 1 12094
* 127 2895
* 5 12096
= 12097 59
= 12096 1
* 430 112
* 5638 127
= 12101 2303
refl 12100
law 12103
subst 12102 430 2546 11800 12104
= 1 12101
* 5638 1
* 127 335
= 12107 12108
all 11299
spec 86 112 1545
spec 12110 17 12111
spec 12109 112 12112
subst 12106 12100 12094 12113 12104
subst 12099 12100 11657 12105 12114
subst 12099 11657 11416 11665 12115
refl 12095
law 12117
subst 12098 12094 11416 12116 12118
* 11898 1
* 5 2302
= 12120 12121
spec 85 112 11284
spec 12122 2546 12123
subst 12093 12095 11417 12119 12124
refl 12090
law 12126
subst 12092 12084 11417 12125 12127
+ 1 12087
= 12088 12129
= 12086 1
* 1 148
* 5 146
= 12133 59
refl 12132
law 12135
subst 12134 148 1541 2306 12136
spec 12122 5 12123
subst 12131 12132 11413 12137 12138
refl 12085
law 12140
subst 12130 12083 11413 12139 12141
subst 12089 12090 12048 12128 12142
* 11898 25
+ 12086 12120
= 12144 12145
* 2532 8
* 2532 5
* 2532 1
+ 12148 12149
= 12147 12150
all 12151
spec 74 2682 1545
spec 12152 5 12153
spec 12146 2546 12154
subst 12082 12085 12048 12143 12155
refl 12079
law 12157
subst 12081 12073 12048 12156 12158
+ 1 12076
= 12077 12160
refl 12074
law 12162
subst 12161 11791 11781 11796 12163
subst 12078 12079 12049 12159 12164
* 11899 1
+ 59 12120
= 12166 12167
spec 79 2682 10874
spec 12168 11476 12169
subst 12047 12074 12049 12165 12170
subst 12047 12049 11904 12072 12171
refl 12044
law 12173
subst 12046 12038 11904 12172 12174
+ 1 12041
= 12042 12176
= 12040 1
* 51 2546
+ 244 12179
* 51 2895
+ 2296 12181
= 12182 1
+ 5 12179
+ 17 12181
= 12185 25
spec 56 2546 1545
refl 12184
law 12188
subst 12186 12179 2546 12187 12189
+ 1 12181
= 12182 12191
refl 12180
law 12193
subst 12192 244 5 2312 12194
subst 12183 12184 11476 12190 12195
* 51 25
+ 2296 55
= 12197 12198
* 51 8
+ 244 55
= 12200 12201
all 12202
spec 74 51 1545
spec 12203 5 12204
spec 12199 2546 12205
subst 12178 12180 11476 12196 12206
refl 12039
law 12208
subst 12177 12037 11476 12207 12209
subst 12043 12044 11905 12175 12210
* 11900 1
+ 55 12166
= 12212 12213
spec 2324 11895 2325
spec 12214 11476 12215
subst 11902 12039 11905 12211 12216
subst 11902 11905 11826 12036 12217
* 11896 523
* 11900 11409
= 12220 12212
refl 12219
law 12222
subst 12221 523 11476 11804 12223
* 1 11409
= 11410 12225
= 741 1
+ 11895 51
+ 11899 51
= 12229 1
+ 51 2682
+ 1 12231
+ 5 313
= 12233 4071
spec 34 1 1545
spec 33 51 12235
spec 12234 2682 12236
+ 2682 51
+ 1 12238
+ 11898 51
+ 5 12240
= 12241 8
+ 11898 1
+ 1 11898
= 12243 12244
spec 15 2682 1545
spec 12245 51 12246
refl 12239
law 12248
subst 12242 12238 12231 12247 12249
+ 11899 1
+ 5 12243
= 12251 12252
spec 22 2682 10750
spec 12253 51 12254
subst 12230 12239 12232 12250 12255
subst 12230 12232 11896 12237 12256
s 11895
= 1 12229
+ 11895 0
s 12260
+ 11899 0
s 12262
= 12263 193
add0 11895
law 12265
refl 12261
law 12267
subst 12264 12260 11895 12266 12268
addS 11895 0
law 12270
subst 12230 12261 12258 12269 12271
refl 12228
law 12273
subst 12259 12228 12258 12272 12274
= 741 193
= 643 1
* 1536 1
* 2292 5
= 12279 1
+ 55 335
+ 244 2581
= 12282 1
+ 1 335
+ 5 2581
= 12285 8
spec 2304 1 2305
refl 12284
law 12288
subst 12286 335 2682 12287 12289
+ 1 2581
= 12282 12291
refl 12281
law 12293
subst 12292 55 1 11344 12294
subst 12283 12284 11895 12290 12295
spec 2319 1 2326
subst 12280 12281 11895 12296 12297
= 643 64
refl 385
law 12300
subst 12299 380 1536 2280 12301
subst 12277 12278 11895 12298 12302
refl 522
law 12304
subst 12276 385 11895 12303 12305
subst 12227 12258 12228 12275 12306
subst 12227 12228 11896 12257 12307
refl 524
law 12309
subst 12226 522 11896 12308 12310
subst 11894 12219 11897 12224 12311
subst 11894 11897 11826 12218 12312
refl 525
law 12314
subst 11893 524 11826 12313 12315
subst 11412 11827 11423 11892 12316
subst 11412 11423 529 11822 12317
gen 12318
gen 12319
gen 12320
gen 12321
mp 534 11408 12322
intro 12323
imp 501 10168
all 12325
imp 12326 89
all 12327
imp 12328 89
imp 204 12329
all 12330
spec 12330 1 1545
spec 92 1 1545
mp 92 12332 12333
intro 12334
imp 384 10168
all 12336
imp 12337 89
all 12338
imp 12339 89
imp 234 12340
imp 12330 12341
all 12342
= 7 0
imp 12344 89
all 12345
imp 12346 89
imp 12347 512
all 12348
imp 12349 89
all 12350
imp 12351 89
imp 97 12352
ind 12330
* 6 112
s 12355
* 12356 1
* 264 0
s 12358
= 12357 12359
imp 12360 89
all 12361
imp 12362 89
imp 12347 12363
all 12364
spec 12350 0 1545
spec 181 1 1545
imp 97 186
imp 262 12368
imp 108 6656
imp 1267 12370
all 12371
spec 125 193 1545
spec 12372 0 12373
spec 12369 1 12374
mp 12347 12375 1545
spec 97 1 1545
mp 97 12376 12377
mp 180 12367 12378
intro 12379
dne 12380
intro 12381
gen 12382
mp 12365 12366 12383
intro 12384
intro 12385
mp 12353 12354 12386
spec 9399 5 9400
mp 102 12388 9402
mp 234 12389 1545
mp 204 1545 12390
= 7 636
imp 12392 89
all 12393
imp 12394 89
* 8883 17
s 12396
= 10178 12397
imp 12398 89
all 12399
imp 12400 89
imp 12395 12401
all 12402
imp 12403 89
all 12404
imp 12405 89
* 462 5
= 12407 10381
imp 12408 89
all 12409
imp 12410 89
imp 12411 89
all 12412
= 113 112
imp 12414 89
all 12415
imp 12416 89
* 592 5
= 12418 10392
imp 12419 89
all 12420
imp 12421 89
imp 12422 89
all 12423
imp 12424 89
imp 10159 12425
imp 10329 12426
imp 8881 12427
imp 8874 12428
imp 8430 8931
imp 326 12430
all 12431
* 760 5
s 10417
= 12433 12434
imp 12435 89
all 12436
imp 12437 89
imp 12438 89
all 12439
imp 12440 89
imp 234 12441
imp 9012 12442
imp 12432 12443
imp 8927 12444
all 12445
= 313 597
imp 12447 89
all 12448
imp 12449 89
= 59 765
imp 12451 89
all 12452
imp 12453 89
imp 445 12454
imp 326 12455
all 12456
* 793 5
* 8130 1
s 12459
= 12458 12460
imp 12461 89
all 12462
imp 12463 89
imp 12464 89
all 12465
imp 12466 89
imp 234 12467
imp 457 12468
imp 12457 12469
imp 12450 12470
all 12471
all 12472
spec 478 112 1545
spec 12473 17 12474
spec 12446 17 12475
spec 12429 5 12476
mp 441 12477 1545
mp 453 12478 1545
spec 92 17 1545
mp 12417 12479 12480
mp 815 12481 1545
= 7 638
imp 12483 89
all 12484
imp 12485 89
* 10521 17
s 12487
= 10553 12488
imp 12489 89
all 12490
imp 12491 89
imp 12486 12492
all 12493
imp 12494 89
all 12495
imp 12496 89
= 7 848
imp 12498 89
all 12499
imp 12500 89
* 9152 1
* 9183 17
s 12503
= 12502 12504
imp 12505 89
all 12506
imp 12507 89
imp 12501 12508
all 12509
imp 12510 89
all 12511
imp 12512 89
* 127 12488
+ 12514 17
* 10521 12515
s 12516
= 10553 12517
imp 12518 89
all 12519
imp 12520 89
imp 12486 12521
all 12522
* 17 10381
+ 12524 1
spec 12511 12525 1545
* 793 1
= 12527 5
imp 12528 89
all 12529
imp 12530 89
s 10626
* 10227 12532
* 112 12532
+ 12534 5
* 8883 12535
s 12536
= 1 12517
* 10521 1
s 12539
* 127 12540
+ 12541 1
* 10521 12542
s 12543
* 10523 12540
= 12544 12545
* 9183 1
s 12547
* 5 12548
+ 12549 1
* 9183 12550
s 12551
* 9183 5
s 12553
* 12554 12548
= 12552 12555
all 12556
spec 489 8883 1545
spec 12557 112 12558
spec 12546 5 12559
refl 12537
law 12561
subst 12538 12537 12533 12560 12562
= 1 127
imp 12564 89
* 10523 12488
= 10553 12566
imp 12567 89
all 12568
imp 12569 89
* 9183 446
s 12571
= 12527 12572
imp 12573 89
all 12574
imp 12575 89
* 12572 5
= 12527 12577
imp 12578 89
all 12579
imp 12580 89
imp 12576 12581
= 10473 17
imp 12583 89
all 12584
imp 12585 89
= 10473 69
imp 12587 89
all 12588
imp 12589 89
imp 12586 12590
all 12591
* 193 590
s 12593
spec 346 12594 1545
spec 12592 10227 12595
spec 12582 12532 12596
= 7 446
imp 12598 89
all 12599
imp 12600 89
= 12502 12572
imp 12602 89
all 12603
imp 12604 89
imp 10550 12605
spec 12606 1 1545
spec 210 1 1545
spec 209 127 12608
spec 349 1 1545
spec 348 127 12610
mp 12486 12611 1545
mp 2359 12609 12612
mp 12565 12613 1545
mp 12601 12607 12614
mp 10557 12597 12615
mp 12570 1545 12616
intro 12617
* 9183 112
s 12619
* 12572 12620
= 12502 12621
imp 12622 89
all 12623
imp 12624 89
subst 5518 1 127 1545 5569
* 848 765
s 12627
* 12628 1
= 12629 5
imp 12630 89
all 12631
imp 12632 89
* 12532 10227
= 1 12566
* 10523 1
* 1 10523
= 12636 12637
spec 66 10227 1545
spec 12638 12532 12639
refl 12533
law 12641
subst 12635 12533 12634 12640 12642
* 8100 1
= 12644 12488
imp 12645 89
all 12646
imp 12647 89
= 12629 12620
imp 12649 89
all 12650
imp 12651 89
* 12620 5
= 12629 12653
imp 12654 89
all 12655
imp 12656 89
imp 12652 12657
* 1022 798
s 12659
* 12660 1
= 12661 17
imp 12662 89
all 12663
imp 12664 89
= 12661 69
imp 12666 89
all 12667
imp 12668 89
imp 12665 12669
all 12670
spec 346 8071 1545
spec 12671 12532 12672
spec 12658 10227 12673
* 8071 17
= 12675 12532
spec 12646 17 1545
mp 12676 12677 1545
intro 12678
mp 12648 12674 12679
subst 12633 12634 12533 12643 12680
subst 12625 127 1 12626 12681
mp 12570 1545 12682
intro 12683
mp 12565 12618 12684
intro 12685
dne 12686
subst 12531 12533 12537 12563 12687
intro 12688
gen 12689
mp 12523 12526 12690
intro 12691
mp 12513 1545 12692
intro 12693
gen 12694
mp 12410 1545 12695
intro 12696
dne 12697
mp 12497 1545 12698
intro 12699
gen 12700
mp 12413 12482 12701
intro 12702
dne 12703
mp 12406 1545 12704
intro 12705
gen 12706
mp 12328 12391 12707
intro 12708
dne 12709
intro 12710
intro 12711
gen 12712
mp 12343 12387 12713
mp 12331 12335 12714
intro 12715
intro 12716
gen 12717
gen 12718
mp 521 12324 12719
intro 12720
s 148
* 17 12722
+ 12723 5
* 112 12724
s 12725
= 12726 1
* 17 17
* 5 12728
* 1 12729
+ 1528 2542
+ 12730 12731
+ 51 12732
s 430
* 12734 12722
= 1 12735
= 12735 1
+ 51 2542
+ 51 1528
* 12738 12739
+ 51 2546
+ 51 1541
* 12741 12742
= 12743 1
+ 12730 2542
+ 12739 12745
* 5 11416
+ 12747 2546
+ 12742 12748
= 12749 1
+ 1528 12745
+ 51 12751
+ 1541 12748
+ 51 12753
= 12754 313
+ 12747 1
+ 1541 12756
+ 1541 1
+ 12747 12758
= 12757 12759
+ 11435 8
+ 11435 1
+ 5 12762
= 12761 12763
all 12764
spec 34 1528 1545
spec 12765 12730 12766
spec 12760 2542 12767
refl 12752
law 12769
subst 12755 12751 12732 12768 12770
+ 12742 1
+ 51 12758
= 12772 12773
spec 4073 1528 4074
spec 12774 12745 12775
subst 12750 12752 12733 12771 12776
* 51 12739
* 2542 12739
+ 12778 12779
* 51 12742
* 2546 12742
+ 12781 12782
= 12783 1
+ 12739 12779
+ 12742 12782
= 12786 12772
= 12782 1
+ 2542 12730
+ 1 2546
= 2920 12790
spec 15 2542 1545
spec 12791 12730 12792
* 2542 1528
+ 11723 12794
* 2546 51
* 2546 1541
+ 12796 12797
= 12798 1
+ 2542 12794
+ 2546 12797
= 12801 2920
= 12797 1
* 1 12728
* 5 12804
* 5 11415
* 17 12806
= 12807 1
* 64 12728
spec 11732 12728 11733
* 59 12728
* 69 11415
* 1 11415
= 12812 12813
= 70 1528
spec 66 5 1545
spec 12815 1 12816
refl 12811
law 12818
subst 12814 59 64 12817 12819
= 1 12812
spec 2629 1 2630
spec 84 12728 12822
subst 12821 12811 12805 12823 12819
subst 12808 12811 12809 12820 12824
subst 12808 12809 12730 12810 12825
* 17 1528
* 5 12827
* 112 1541
* 17 12829
= 12830 70
= 12829 1
* 1528 17
* 1541 1
* 5 335
= 12834 12835
spec 85 17 11284
spec 12836 17 12837
* 70 17
* 148 112
= 12840 2682
spec 2760 1 2761
refl 12839
law 12843
subst 12841 70 1528 12842 12844
= 1 12840
spec 2585 1 2586
spec 2628 17 12847
subst 12846 12839 12827 12848 12844
subst 12832 12839 12833 12845 12849
subst 12832 12833 12804 12838 12850
refl 12828
law 12852
subst 12831 12827 12804 12851 12853
spec 2885 1528 2886
subst 12803 12828 12805 12854 12855
subst 12803 12805 12730 12826 12856
refl 12800
law 12858
subst 12802 12794 12730 12857 12859
+ 1 12797
= 12798 12861
spec 53 2542 1545
refl 12795
law 12864
subst 12862 11723 2542 12863 12865
subst 12799 12800 12789 12860 12866
* 2546 313
+ 12796 2883
= 12868 12869
* 2895 8
* 2895 5
+ 12872 2898
= 12871 12873
all 12874
spec 74 2542 1545
spec 12875 51 12876
spec 12870 1528 12877
subst 12788 12795 12789 12867 12878
subst 12788 12789 12745 12793 12879
refl 12785
law 12881
subst 12787 12779 12745 12880 12882
+ 1 12782
= 12783 12884
= 12781 1
* 51 51
* 51 1528
+ 12887 12888
* 51 1541
+ 12887 12890
= 12891 1
+ 51 12888
+ 51 12890
= 12894 313
spec 56 1528 1545
refl 12893
law 12897
subst 12895 12888 1528 12896 12898
+ 1 12890
= 12891 12900
spec 56 51 1545
refl 12889
law 12903
subst 12901 12887 51 12902 12904
subst 12892 12893 12739 12899 12905
* 51 313
+ 12887 55
= 12907 12908
spec 12203 51 12204
spec 12909 1528 12910
subst 12886 12889 12739 12906 12911
refl 12780
law 12913
subst 12885 12778 12739 12912 12914
subst 12784 12785 12746 12883 12915
* 12741 1
+ 55 2883
= 12917 12918
spec 2324 2542 2325
spec 12919 12739 12920
subst 12744 12780 12746 12916 12921
subst 12744 12746 12733 12777 12922
* 12738 480
* 12741 12722
= 12925 12917
= 12722 1
+ 1528 51
= 12758 1543
spec 15 1528 1545
spec 12929 51 12930
s 1528
+ 1541 51
= 1 12933
= 12933 1
+ 1528 0
s 12936
+ 1541 0
s 12938
= 12939 193
add0 1528
law 12941
refl 12937
law 12943
subst 12940 12936 1528 12942 12944
addS 1528 0
law 12946
subst 12935 12937 12932 12945 12947
refl 12928
law 12949
subst 12934 12928 12932 12948 12950
= 12722 193
refl 480
law 12953
subst 12952 70 1528 12842 12954
subst 12927 12932 12928 12951 12955
subst 12927 12928 12739 12931 12956
refl 12924
law 12958
subst 12926 480 12739 12957 12959
* 1 12722
= 12735 12961
= 12734 1
+ 2542 51
spec 12791 51 12792
s 2542
+ 2546 51
= 1 12967
= 12967 1
+ 2542 0
s 12970
+ 2546 0
s 12972
= 12973 193
add0 2542
law 12975
refl 12971
law 12977
subst 12974 12970 2542 12976 12978
addS 2542 0
law 12980
subst 12969 12971 12966 12979 12981
refl 12964
law 12983
subst 12968 12964 12966 12982 12984
= 12734 193
refl 485
law 12987
subst 12986 69 2542 2762 12988
subst 12963 12966 12964 12985 12989
subst 12963 12964 12738 12965 12990
refl 486
law 12992
subst 12962 485 12738 12991 12993
subst 12737 12924 12740 12960 12994
subst 12737 12740 12733 12923 12995
subst 12736 486 12733 12996 12993
+ 12732 51
+ 1541 2546
+ 12747 12999
+ 13000 51
= 13001 1
+ 51 12731
+ 12730 13003
+ 12747 313
+ 51 12756
= 13005 13006
* 17 11439
+ 13008 8
+ 13008 1
+ 5 13010
= 13009 13011
all 13012
spec 34 12730 1545
spec 13013 51 13014
spec 13007 12731 13015
+ 12731 51
+ 12730 13017
+ 12999 51
+ 12747 13019
= 13020 12756
= 13019 1
+ 1528 12738
+ 1541 313
= 13024 12773
spec 12765 51 12766
spec 13025 2542 13026
+ 1528 12964
+ 1541 12967
= 13029 12758
refl 13028
law 13031
subst 13030 12964 12738 12965 13032
+ 12999 1
+ 1541 2920
= 13034 13035
+ 11435 5
+ 13037 1
= 13038 12761
all 13039
spec 23 1528 1545
spec 13040 2542 13041
spec 13036 51 13042
subst 13022 13028 13023 13033 13043
subst 13022 13023 13003 13027 13044
refl 13018
law 13046
subst 13021 13017 13003 13045 13047
+ 13000 1
+ 12747 13034
= 13049 13050
+ 13008 5
+ 13052 1
= 13053 13009
all 13054
spec 23 12730 1545
spec 13055 12731 13056
spec 13051 51 13057
subst 13002 13018 13004 13048 13058
subst 13002 13004 12733 13016 13059
s 12732
= 1 13001
+ 12732 0
s 13063
+ 13000 0
s 13065
= 13066 193
add0 12732
law 13068
refl 13064
law 13070
subst 13067 13063 12732 13069 13071
addS 12732 0
law 13073
subst 13002 13064 13061 13072 13074
refl 12998
law 13076
subst 13062 12998 13061 13075 13077
= 12726 193
= 12725 1
* 1 2542
+ 13081 5
+ 1 13082
* 17 13083
* 5 2546
+ 13085 17
+ 5 13086
* 112 13087
= 13088 1
* 17 13082
+ 70 13090
* 112 13086
+ 148 13092
= 13093 1
+ 1528 13090
+ 1541 13092
= 13096 12758
= 13092 1
* 17 13081
+ 13099 69
* 112 13085
+ 13101 430
= 13102 1
+ 12730 69
+ 12747 430
= 13105 12756
refl 13104
law 13107
subst 13106 69 2542 2762 13108
+ 1 430
= 13102 13110
= 13101 1
* 17 2542
* 1 13113
* 5 12094
= 13115 59
= 12094 1
* 2542 17
spec 2885 17 2886
* 69 17
= 12100 2682
refl 13120
law 13122
subst 13121 69 2542 2762 13123
= 1 12100
spec 2937 17 2938
subst 13125 13120 13113 13126 13123
subst 13117 13120 13118 13124 13127
subst 13117 13118 12729 13119 13128
refl 13114
law 13130
subst 13116 13113 12729 13129 13131
* 1528 2542
spec 12836 2542 12837
* 70 2542
* 148 2546
= 13136 11414
refl 13135
law 13138
subst 13137 70 1528 12842 13139
= 1 13136
spec 2628 2542 12847
subst 13141 13135 13099 13142 13139
subst 13112 13135 13133 13140 13143
subst 13112 13133 13114 13134 13144
subst 13112 13114 12730 13132 13145
refl 13100
law 13147
subst 13111 13099 12730 13146 13148
subst 13103 13104 12745 13109 13149
+ 13085 1
* 112 13151
+ 13101 335
= 13152 13153
spec 11635 13081 11636
spec 13154 5 13155
subst 13098 13100 12745 13150 13156
refl 13095
law 13158
subst 13097 13090 12745 13157 13159
+ 1 13092
= 13093 13161
refl 13091
law 13163
subst 13162 70 1528 12842 13164
subst 13094 13095 12751 13160 13165
spec 11635 1 11636
spec 10816 13082 13167
subst 13089 13091 12751 13166 13168
subst 13089 12751 12732 12768 13169
= 12725 335
= 12724 1
+ 13082 1
+ 13086 5
= 13174 1
+ 13081 13
+ 13085 8
+ 5 13151
= 13177 13178
* 17 2895
+ 13180 8
+ 13180 1
+ 5 13182
= 13181 13183
all 13184
spec 34 13081 1545
spec 13185 1 13186
spec 13179 5 13187
+ 13081 8
+ 13085 18
= 13190 13151
refl 13189
law 13192
subst 13191 8 13 10999 13193
+ 13086 1
+ 13085 25
= 13195 13196
+ 13180 5
+ 13198 1
= 13199 13181
all 13200
spec 23 13081 1545
spec 13201 5 13202
spec 13197 1 13203
subst 13175 13189 13176 13194 13204
subst 13175 13176 13083 13188 13205
= 12724 13
= 12723 1
* 5 12739
* 17 12742
= 13210 1
+ 5 13081
spec 10137 13081 10138
* 5 1528
+ 1540 13214
* 17 1541
+ 10803 13216
= 13217 1
+ 5 13214
+ 17 13216
= 13220 25
= 13216 1
* 64 17
spec 11732 17 11733
* 59 17
* 69 112
= 13226 2682
refl 13225
law 13228
subst 13227 59 64 12817 13229
= 1 13226
spec 84 17 12822
subst 13231 13225 13214 13232 13229
subst 13222 13225 13223 13230 13233
subst 13222 13223 13081 13224 13234
refl 13219
law 13236
subst 13221 13214 13081 13235 13237
+ 1 13216
= 13217 13239
refl 13215
law 13241
subst 13240 1540 5 10826 13242
subst 13218 13219 13212 13238 13243
spec 10833 1528 10834
subst 13211 13215 13212 13244 13245
subst 13211 13212 13082 13213 13246
= 12723 70
refl 481
law 13249
subst 13248 480 12739 12957 13250
subst 13208 13209 13082 13247 13251
refl 482
law 13253
subst 13207 481 13082 13252 13254
subst 13172 13173 13083 13206 13255
refl 483
law 13257
subst 13171 482 13083 13256 13258
subst 13080 13084 12732 13170 13259
refl 484
law 13261
subst 13079 483 12732 13260 13262
subst 12727 13061 12998 13078 13263
subst 12727 12998 12733 13060 13264
subst 12727 12733 486 12997 13265
gen 13266
gen 13267
gen 13268
mp 490 12721 13269
intro 13270
* 7459 5
* 8071 1
s 13273
= 13272 13274
imp 13275 89
all 13276
imp 13277 89
imp 13278 89
all 13279
imp 13280 89
= 58 446
imp 13282 89
all 13283
spec 8880 193 1545
spec 317 1 1545
mp 317 13285 13286
imp 710 186
imp 8727 13288
spec 12372 17 12373
spec 13289 112 13290
+ 193 5
= 13292 17
spec 499 5 1545
+ 6 17
= 13295 1
+ 51 13
+ 168 5
= 1 13298
= 13298 1
+ 1534 5
= 13301 1
+ 51 18
= 13303 313
refl 4071
law 13305
subst 13304 8 13 10999 13306
+ 1534 1
+ 51 25
= 13308 13309
spec 4073 5 4074
spec 13310 1 13311
subst 13302 4071 13297 13307 13312
= 13298 13
= 168 1
+ 5 51
spec 10137 51 10138
= 1 1522
= 1522 1
+ 5 0
s 13320
= 1572 193
add0 5
law 13323
refl 13321
law 13325
subst 13322 13320 5 13324 13326
addS 5 0
law 13328
subst 13319 13321 6 13327 13329
refl 13316
law 13331
subst 13318 13316 6 13330 13332
subst 13315 13316 2320 13317 13333
refl 7
law 13335
subst 13314 6 2320 13334 13336
subst 13300 4070 13297 13313 13337
subst 13299 7 13297 13338 13336
+ 313 5
spec 4073 1 4074
spec 4072 5 13341
= 13295 42
= 6 1
+ 1 51
spec 15 1 1545
spec 14 51 13346
= 1 13316
= 13316 1
+ 1 0
s 13350
= 13321 193
add0 1
law 13353
refl 13351
law 13355
subst 13352 13350 1 13354 13356
addS 1 0
law 13358
subst 13349 13351 193 13357 13359
refl 13345
law 13361
subst 13348 13345 193 13360 13362
subst 13344 13345 313 13347 13363
refl 13292
law 13365
subst 13343 193 313 13364 13366
subst 13296 13340 13297 13342 13367
subst 13296 13297 7 13339 13368
subst 13296 7 17 1545 13369
mp 13293 13294 13370
intro 13371
mp 501 13291 13372
mp 1311 13373 1545
mp 10159 13287 13374
* 9034 5
s 12644
= 13376 13377
imp 13378 89
all 13379
imp 13380 89
imp 13381 89
all 13382
imp 13383 89
* 7459 1
* 7458 7458
* 7458 13386
s 13387
= 13385 13388
imp 13389 89
all 13390
= 313 7458
imp 13392 89
all 13393
imp 13394 89
spec 428 458 1545
spec 6411 446 6412
mp 6401 13397 6414
mp 8927 13398 1545
mp 13395 13396 13399
* 638 765
s 13401
* 13402 5
s 12629
= 13403 13404
imp 13405 89
all 13406
imp 13407 89
imp 13408 89
all 13409
imp 13410 89
* 636 9033
* 1524 13412
+ 13413 5
* 9034 13414
= 13415 13377
imp 13416 89
all 13417
imp 13418 89
* 380 7458
* 1510 13420
+ 13421 1
spec 13409 13422 1545
* 7459 13422
* 8071 13421
s 13425
= 13424 13426
spec 13417 13421 1545
= 13415 1
* 7459 13421
+ 13430 13385
* 9034 13413
+ 13432 13376
= 13433 1
+ 13430 13388
* 9033 9033
* 9033 13436
s 13437
+ 13432 13438
= 13439 1
* 591 13421
s 13441
+ 13430 13442
* 8009 13413
s 13444
+ 13432 13445
= 13446 1
+ 7459 591
* 13448 13421
s 13449
+ 9034 8009
* 13451 13413
s 13452
* 1 13413
s 13454
= 13453 13455
= 1 8100
= 8100 1
+ 380 168
* 13459 590
s 13460
+ 636 380
* 13462 597
s 13463
= 13464 1
+ 7458 591
s 13466
= 1 13451
+ 9034 1
+ 9033 1
s 13470
= 13469 13471
spec 11 7458 1545
spec 13472 591 13473
refl 13448
law 13475
subst 13468 13448 13467 13474 13476
= 13464 193
* 13462 1
+ 646 385
= 13479 13480
+ 638 5
* 13482 1
+ 6267 59
= 13483 13484
all 13485
spec 80 380 1545
spec 13486 168 13487
spec 13481 590 13488
refl 13461
law 13490
subst 13478 13460 13466 13489 13491
subst 13465 13467 13448 13477 13492
s 5090
= 8100 13494
+ 380 17
s 13496
= 1 13462
addS 380 17
law 13499
refl 13459
law 13501
subst 13498 13459 13497 13500 13502
= 638 193
+ 636 112
= 1 13505
refl 13496
law 13507
subst 13506 13496 127 1545 13508
refl 636
law 13510
subst 13504 127 13496 13509 13511
subst 10965 13497 13459 13503 13512
refl 8071
law 13514
subst 13495 636 13459 13513 13515
subst 13458 13461 13448 13493 13516
subst 13457 8071 13448 13517 13515
refl 13450
law 13519
subst 13456 13448 8071 13518 13520
+ 13430 13441
s 13522
+ 13432 13444
s 13524
= 13525 193
= 1 13452
* 13451 1
* 9034 1
* 8009 1
+ 13529 13530
= 13528 13531
+ 13402 5
* 13533 1
* 13402 1
+ 13535 59
= 13534 13536
all 13537
spec 80 7459 1545
spec 13538 591 13539
spec 13532 13421 13540
refl 13449
law 13542
subst 13527 13449 13522 13541 13543
refl 13523
law 13545
subst 13526 13522 13449 13544 13546
addS 13430 13441
law 13548
subst 13447 13523 13450 13547 13549
subst 13447 13450 13426 13521 13550
+ 13432 193
= 13439 13552
= 1 13444
= 13444 1
* 168 1510
* 590 13420
* 13556 13557
* 597 13412
* 1 13559
= 13560 13437
* 380 1524
= 1 13562
= 13562 1
* 380 278
* 636 7210
= 13566 646
refl 13565
law 13568
subst 13567 278 590 1545 13569
+ 13085 1541
+ 2542 13571
+ 5 13572
= 1 13566
= 13566 1
+ 5 2542
* 1536 13576
* 2292 11418
= 13578 1
+ 13576 13571
+ 11418 1
+ 17 2920
= 13581 13582
spec 10708 2542 10709
spec 13583 13571 13584
* 51 13576
* 112 13576
+ 13586 13587
* 51 11418
* 127 11418
+ 13589 13590
= 13591 1
+ 13576 13587
+ 11418 13590
= 13594 13581
= 13590 1
+ 1541 13085
+ 1 11435
= 12762 13598
spec 15 1541 1545
spec 13599 13085 13600
* 112 2542
+ 148 13602
* 127 2546
+ 146 13604
= 13605 1
+ 1541 13602
+ 11435 13604
= 13608 12762
= 13604 1
* 5 430
* 17 5638
= 13612 70
refl 13611
law 13614
subst 13613 430 2546 11800 13615
* 1541 17
* 11435 1
* 17 2302
= 13618 13619
spec 2629 112 2630
spec 13620 17 13621
* 148 17
* 146 112
= 13624 2682
refl 13623
law 13626
subst 13625 148 1541 2306 13627
= 1 13624
* 146 1
* 127 70
= 13630 13631
spec 12110 5 12111
spec 13632 17 13633
subst 13629 13623 13602 13634 13627
subst 13610 13623 13617 13628 13635
subst 13610 13617 13611 13622 13636
subst 13610 13611 13085 13616 13637
refl 13607
law 13639
subst 13609 13602 13085 13638 13640
+ 1 13604
= 13605 13642
refl 13603
law 13644
subst 13643 148 1541 2306 13645
subst 13606 13607 13597 13641 13646
* 127 25
+ 146 2302
= 13648 13649
* 446 8
+ 2633 10957
= 13651 13652
all 13653
spec 74 112 1545
spec 13654 5 13655
spec 13650 2542 13656
subst 13596 13603 13597 13647 13657
subst 13596 13597 13571 13601 13658
refl 13593
law 13660
subst 13595 13587 13571 13659 13661
+ 1 13590
= 13591 13663
= 13589 1
* 51 2542
+ 244 13666
+ 2296 12179
= 13668 1
+ 5 13666
+ 17 12179
= 13671 25
spec 56 2542 1545
refl 13670
law 13674
subst 13672 13666 2542 13673 13675
+ 1 12179
= 13668 13677
refl 13667
law 13679
subst 13678 244 5 2312 13680
subst 13669 13670 13576 13676 13681
spec 12199 2542 12205
subst 13665 13667 13576 13682 13683
refl 13588
law 13685
subst 13664 13586 13576 13684 13686
subst 13592 13593 13580 13662 13687
spec 2319 13576 2326
subst 13579 13588 13580 13688 13689
subst 13579 13580 13573 13585 13690
* 1536 278
* 2292 7210
= 13693 2317
= 7210 1
* 1534 5
* 1536 17
= 13697 1
+ 244 69
+ 2296 430
= 13700 1
+ 5 69
+ 17 430
= 13703 25
refl 13702
law 13705
subst 13704 69 2542 2762 13706
= 13700 13110
refl 13699
law 13709
subst 13708 244 5 2312 13710
subst 13701 13702 13576 13707 13711
= 12278 12281
spec 2324 17 2325
spec 13713 5 13714
subst 13698 13699 13576 13712 13715
= 7210 1528
refl 278
law 13718
subst 13717 168 1534 1587 13719
subst 13695 13696 13576 13716 13720
refl 13692
law 13722
subst 13694 278 13576 13721 13723
* 1 7210
= 13566 13725
subst 13726 380 1536 2280 13569
subst 13575 13692 13577 13724 13727
subst 13575 13577 13573 13691 13728
subst 13574 13565 13573 13729 13569
* 1534 2289
+ 17 11435
* 1536 13732
= 13733 1
+ 2542 13085
+ 2289 13735
+ 2546 13180
+ 13732 13737
= 13738 1
+ 1541 13735
+ 5 13740
+ 11435 13737
+ 17 13742
= 13743 25
= 13742 1
+ 2542 13597
+ 11435 13180
+ 2546 13747
= 13748 2920
refl 13746
law 13750
subst 13749 13597 13571 13601 13751
+ 11435 2920
+ 2546 12762
= 13753 13754
+ 11549 8
+ 11549 1
+ 5 13757
= 13756 13758
all 13759
spec 34 1541 1545
spec 13760 2542 13761
spec 13755 13085 13762
subst 13745 13746 13572 13752 13763
refl 13741
law 13765
subst 13744 13740 13572 13764 13766
+ 13732 1
+ 17 12762
= 13768 13769
spec 10708 1541 10709
spec 13770 13735 13771
subst 13739 13741 13573 13767 13772
* 51 2289
* 17 2289
+ 13774 13775
* 51 13732
* 112 13732
+ 13777 13778
= 13779 1
+ 2289 13775
+ 13732 13778
= 13782 13768
= 13778 1
+ 69 13216
* 112 11435
+ 430 13786
= 13787 1
+ 2542 13216
+ 2546 13786
= 13790 2920
= 13786 1
* 2542 112
spec 2885 112 2886
* 430 127
= 13795 2303
refl 13226
law 13797
subst 13796 69 2542 2762 13798
= 1 13795
spec 2937 112 2938
subst 13800 13226 13216 13801 13798
subst 13792 13226 13793 13799 13802
subst 13792 13793 13085 13794 13803
refl 13789
law 13805
subst 13791 13216 13085 13804 13806
+ 1 13786
= 13787 13808
refl 13785
law 13810
subst 13809 69 2542 2762 13811
subst 13788 13789 13735 13807 13812
* 112 25
+ 430 335
= 13814 13815
spec 11635 5 11636
spec 13816 1541 13817
subst 13784 13785 13735 13813 13818
refl 13781
law 13820
subst 13783 13775 13735 13819 13821
+ 1 13778
= 13779 13823
= 13777 1
+ 244 12890
* 51 11435
+ 2296 13827
= 13828 1
+ 5 12890
+ 17 13827
= 13831 25
spec 56 1541 1545
refl 13830
law 13834
subst 13832 12890 1541 13833 13835
+ 1 13827
= 13828 13837
refl 13826
law 13839
subst 13838 244 5 2312 13840
subst 13829 13830 2289 13836 13841
spec 12199 1541 12205
subst 13825 13826 2289 13842 13843
refl 13776
law 13845
subst 13824 13774 2289 13844 13846
subst 13780 13781 13736 13822 13847
spec 13713 2289 13714
subst 13734 13776 13736 13848 13849
subst 13734 13736 13573 13773 13850
* 1534 1510
* 1536 1524
= 13853 12278
refl 13852
law 13855
subst 13854 1510 2289 2333 13856
* 1 1524
= 13562 13858
refl 13556
law 13860
subst 13859 168 1534 1587 13861
subst 13564 13852 13731 13857 13862
subst 13564 13731 13573 13851 13863
subst 13564 13573 13565 13730 13864
subst 13564 13565 7458 13570 13865
subst 13563 13556 7458 13866 13861
* 9033 1
= 13868 13437
= 1 13559
= 13559 1
* 590 380
* 13872 7458
* 597 636
* 13874 9033
* 1 9033
= 13875 13876
spec 5239 380 5240
refl 13873
law 13879
subst 13877 13872 7458 13878 13880
= 1 13875
* 13874 1
* 597 646
= 13883 13884
spec 5252 380 5253
spec 13885 7458 13886
subst 13882 13873 13557 13887 13880
subst 13871 13873 13386 13881 13888
refl 13557
law 13890
subst 13870 13557 13386 13889 13891
refl 13387
law 13893
subst 13869 13386 13557 13892 13894
subst 13561 7458 13556 13867 13895
* 1524 1
* 8009 13897
* 13562 2749
= 13898 13899
* 8055 59
* 643 2664
= 13901 13902
all 13903
* 6281 59
* 952 70
= 13905 13906
all 13907
all 13908
spec 436 168 1545
spec 13909 590 13910
spec 13904 1510 13911
spec 13900 13420 13912
subst 13555 13558 13387 13896 13913
refl 13441
law 13915
subst 13554 13441 13387 13914 13916
refl 13435
law 13918
subst 13553 13387 13441 13917 13919
subst 13440 13443 13426 13551 13920
+ 13432 1
= 13433 13922
refl 13431
law 13924
subst 13923 13385 13388 1545 13925
subst 13434 13435 13426 13921 13926
+ 13413 1
* 9034 13928
+ 13432 13529
= 13929 13930
* 13402 8
+ 13403 13535
= 13932 13933
all 13934
spec 74 7459 1545
spec 13935 13421 13936
spec 13931 1 13937
subst 13429 13431 13426 13927 13938
mp 13427 13428 13939
intro 13940
mp 13419 13423 13941
intro 13942
mp 13411 1545 13943
intro 13944
gen 13945
mp 13391 13400 13946
intro 13947
dne 13948
mp 13384 1545 13949
intro 13950
gen 13951
mp 13284 13375 13952
intro 13953
dne 13954
mp 13281 1545 13955
intro 13956
gen 13957
mp 233 1545 13958
intro 13959
dne 13960
intro 13961
intro 13962
intro 13963
intro 13964
gen 13965
gen 13966
gen 13967
gen 13968
mp 479 13271 13969
intro 13970
* 5638 69
= 13972 1
* 112 83
* 112 69
* 127 13975
= 13976 1
* 112 11731
* 146 148
= 1 13979
spec 13632 70 13633
refl 432
law 13982
subst 13980 432 13978 13981 13983
= 13976 2302
= 13975 1
* 17 148
= 1 13987
= 13987 1
= 13987 70
refl 11731
law 13991
subst 13990 70 1528 12842 13992
subst 13989 13214 13081 13235 13993
subst 13988 11731 13081 13994 13992
* 17 64
= 13602 1
* 1 69
= 13611 59
refl 13998
law 14000
subst 13999 69 2542 2762 14001
* 1528 5
spec 12836 5 12837
* 70 5
= 13623 1528
refl 14005
law 14007
subst 14006 70 1528 12842 14008
= 1 13623
spec 2628 5 12847
subst 14010 14005 13996 14011 14008
subst 13997 14005 14003 14009 14012
subst 13997 14003 13998 14004 14013
subst 13997 13998 13081 14002 14014
= 13975 335
refl 83
law 14017
subst 14016 59 64 12817 14018
subst 13986 13996 13081 14015 14019
subst 13986 13081 11731 13995 14020
refl 13974
law 14022
subst 13985 83 11731 14021 14023
subst 13977 13978 432 13984 14024
spec 12109 59 12112
subst 13973 13974 432 14025 14026
gen 14027
gen 14028
gen 14029
gen 14030
mp 437 13971 14031
intro 14032
spec 419 1 1545
mp 326 14034 1545
* 17 12728
s 14036
= 979 14037
imp 14038 89
all 14039
imp 14040 89
s 59
* 6 14042
= 14043 423
spec 14039 14042 1545
s 64
* 193 14046
* 1 1
* 1 14048
s 14049
= 14047 14050
subst 5446 5 193 1545 5514
* 6 5
s 14053
* 7695 14054
= 14055 1
+ 14048 14049
+ 14048 14057
+ 14048 14058
+ 1 14059
+ 1 14060
+ 1 14061
+ 51 14062
+ 51 14063
* 193 193
* 193 14065
s 14066
* 6 6
* 6 14068
s 14069
= 1 14070
= 14070 1
+ 14063 51
+ 421 422
+ 421 14074
+ 421 14075
+ 5 14076
+ 5 14077
+ 5 14078
+ 51 14079
+ 14080 51
= 14081 1
+ 14062 51
+ 51 14083
+ 14079 51
+ 51 14085
= 14086 313
= 14085 1
+ 51 14061
+ 1 14089
spec 12234 14061 12236
+ 14061 51
+ 1 14092
+ 14078 51
+ 5 14094
= 14095 8
= 14094 1
+ 51 14060
+ 1 14098
spec 12234 14060 12236
+ 14060 51
+ 1 14101
+ 14077 51
+ 5 14103
= 14104 8
= 14103 1
+ 51 14059
+ 1 14107
spec 12234 14059 12236
+ 14059 51
+ 1 14110
+ 14076 51
+ 5 14112
= 14113 8
= 14112 1
+ 51 14058
+ 14048 14116
+ 421 313
+ 421 1
+ 51 14119
= 14118 14120
+ 12728 8
+ 12728 1
+ 5 14123
= 14122 14124
all 14125
spec 34 14048 1545
spec 14126 51 14127
spec 14121 14058 14128
+ 14058 51
+ 14048 14130
+ 14075 51
+ 421 14132
= 14133 14119
= 14132 1
+ 51 14057
+ 14048 14136
spec 14121 14057 14128
+ 14057 51
+ 14048 14139
+ 14074 51
+ 421 14141
= 14142 14119
= 14141 1
+ 51 14049
+ 14048 14145
spec 14121 14049 14128
+ 14049 51
+ 14048 14148
+ 422 51
+ 421 14150
= 14151 14119
+ 422 1
+ 1 422
= 14153 14154
spec 15 14049 1545
spec 14155 51 14156
refl 14149
law 14158
subst 14152 14148 14145 14157 14159
+ 14074 1
+ 421 14153
= 14161 14162
+ 12728 5
+ 14164 1
= 14165 14122
all 14166
spec 23 14048 1545
spec 14167 14049 14168
spec 14163 51 14169
subst 14144 14149 14146 14160 14170
subst 14144 14146 14136 14147 14171
refl 14140
law 14173
subst 14143 14139 14136 14172 14174
+ 14075 1
+ 421 14161
= 14176 14177
spec 14167 14057 14168
spec 14178 51 14179
subst 14135 14140 14137 14175 14180
subst 14135 14137 14116 14138 14181
refl 14131
law 14183
subst 14134 14130 14116 14182 14184
+ 14076 1
+ 421 14176
= 14186 14187
spec 14167 14058 14168
spec 14188 51 14189
subst 14115 14131 14117 14185 14190
subst 14115 14117 14107 14129 14191
refl 14111
law 14193
subst 14114 14110 14107 14192 14194
+ 14077 1
+ 5 14186
= 14196 14197
spec 22 14059 10750
spec 14198 51 14199
subst 14106 14111 14108 14195 14200
subst 14106 14108 14098 14109 14201
refl 14102
law 14203
subst 14105 14101 14098 14202 14204
+ 14078 1
+ 5 14196
= 14206 14207
spec 22 14060 10750
spec 14208 51 14209
subst 14097 14102 14099 14205 14210
subst 14097 14099 14089 14100 14211
refl 14093
law 14213
subst 14096 14092 14089 14212 14214
+ 14079 1
+ 5 14206
= 14216 14217
spec 22 14061 10750
spec 14218 51 14219
subst 14088 14093 14090 14215 14220
subst 14088 14090 14063 14091 14221
refl 14084
law 14223
subst 14087 14083 14063 14222 14224
+ 14080 1
+ 51 14216
= 14226 14227
spec 4073 14062 4074
spec 14228 51 14229
subst 14082 14084 14064 14225 14230
s 14063
= 1 14081
+ 14063 0
s 14234
+ 14080 0
s 14236
= 14237 193
add0 14063
law 14239
refl 14235
law 14241
subst 14238 14234 14063 14240 14242
addS 14063 0
law 14244
subst 14082 14235 14232 14243 14245
refl 14073
law 14247
subst 14233 14073 14232 14246 14248
= 14070 193
= 14069 1
+ 1 14048
+ 1 14252
+ 51 14253
* 313 14254
+ 5 421
+ 5 14256
+ 51 14257
* 2320 14258
= 14259 1
+ 1 14058
+ 14254 14261
+ 5 14075
+ 14258 14263
= 14264 1
+ 14253 14261
+ 51 14266
+ 14257 14263
+ 51 14268
= 14269 313
= 14268 1
+ 14252 14261
+ 1 14272
+ 14256 14263
+ 5 14274
= 14275 8
= 14274 1
+ 14048 14261
+ 1 14278
+ 421 14263
+ 5 14280
= 14281 8
+ 421 8
+ 5 14119
= 14283 14284
spec 14126 1 14127
spec 14285 14058 14286
refl 14279
law 14288
subst 14282 14278 14060 14287 14289
+ 14256 1
= 14291 14284
spec 22 14048 10750
spec 14292 14261 14293
subst 14277 14279 14061 14290 14294
refl 14273
law 14296
subst 14276 14272 14061 14295 14297
+ 14257 1
+ 5 14291
= 14299 14300
spec 22 14252 10750
spec 14301 14261 14302
subst 14271 14273 14062 14298 14303
refl 14267
law 14305
subst 14270 14266 14062 14304 14306
+ 14258 1
+ 51 14299
= 14308 14309
spec 4073 14253 4074
spec 14310 14261 14311
subst 14265 14267 14063 14307 14312
* 51 14254
* 1 14254
+ 14314 14315
* 51 14258
* 5 14258
+ 14317 14318
= 14319 1
+ 14254 14315
+ 14258 14318
= 14322 14308
= 14318 1
* 1 14253
+ 52 14325
* 5 14257
+ 1540 14327
= 14328 1
+ 1 14325
+ 5 14327
= 14331 8
= 14327 1
* 1 14252
+ 14048 14334
* 5 14256
+ 421 14336
= 14337 14119
* 5 8
+ 421 59
= 14339 14340
spec 73 1 1553
spec 14341 14048 14342
refl 14335
law 14344
subst 14338 14334 14057 14343 14345
spec 14341 14252 14342
subst 14333 14335 14058 14346 14347
refl 14330
law 14349
subst 14332 14325 14058 14348 14350
+ 1 14327
= 14328 14352
refl 14326
law 14354
subst 14353 52 1 1546 14355
subst 14329 14330 14261 14351 14356
spec 1552 14253 1554
subst 14324 14326 14261 14357 14358
refl 14321
law 14360
subst 14323 14315 14261 14359 14361
+ 1 14318
= 14319 14363
= 14317 1
* 51 14253
+ 12887 14366
* 51 14257
+ 12887 14368
= 14369 1
+ 51 14366
+ 51 14368
= 14372 313
= 14368 1
* 51 14252
+ 55 14375
* 51 14256
+ 244 14377
= 14378 1
+ 1 14375
+ 5 14377
= 14381 8
= 14377 1
* 51 14048
+ 55 14384
* 51 421
+ 244 14386
= 14387 1
+ 1 14384
+ 5 14386
= 14390 8
spec 56 14048 1545
refl 14389
law 14393
subst 14391 14384 14048 14392 14394
+ 1 14386
= 14387 14396
refl 14385
law 14398
subst 14397 55 1 11344 14399
subst 14388 14389 14252 14395 14400
spec 12203 1 12204
spec 12202 14048 14402
subst 14383 14385 14252 14401 14403
refl 14380
law 14405
subst 14382 14375 14252 14404 14406
+ 1 14377
= 14378 14408
refl 14376
law 14410
subst 14409 55 1 11344 14411
subst 14379 14380 14253 14407 14412
spec 12202 14252 14402
subst 14374 14376 14253 14413 14414
refl 14371
law 14416
subst 14373 14366 14253 14415 14417
+ 1 14368
= 14369 14419
refl 14367
law 14421
subst 14420 12887 51 12902 14422
subst 14370 14371 14254 14418 14423
spec 12909 14253 12910
subst 14365 14367 14254 14424 14425
refl 14316
law 14427
subst 14364 14314 14254 14426 14428
subst 14320 14321 14262 14362 14429
spec 2324 1 2325
spec 2323 14254 14431
subst 14260 14316 14262 14430 14432
subst 14260 14262 14063 14313 14433
* 313 14065
* 2320 14068
= 14436 2321
= 14068 1
* 313 313
* 2320 2320
= 14440 1
+ 313 14252
spec 4072 14252 13341
* 1 313
+ 12907 14444
* 51 2320
* 5 2320
+ 14446 14447
= 14448 1
+ 313 14444
+ 2320 14447
= 14451 4070
= 14447 1
+ 52 14048
+ 1540 421
+ 1 421
= 14455 14456
refl 14454
law 14458
subst 14457 52 1 1546 14459
spec 1552 1 1554
subst 14453 14454 14252 14460 14461
refl 14450
law 14463
subst 14452 14444 14252 14462 14464
+ 1 14447
= 14448 14466
= 14446 1
+ 12887 244
= 14469 1
+ 51 55
+ 51 244
= 14472 313
refl 14471
law 14474
subst 14473 55 1 11344 14475
+ 1 244
= 14469 14477
refl 12908
law 14479
subst 14478 12887 51 12902 14480
subst 14470 14471 313 14476 14481
spec 12909 1 12910
subst 14468 12908 313 14482 14483
refl 14445
law 14485
subst 14467 12907 313 14484 14486
subst 14449 14450 14442 14465 14487
spec 2323 313 14431
subst 14441 14445 14442 14488 14489
subst 14441 14442 14254 14443 14490
* 313 193
* 2320 6
= 14493 2321
refl 14492
law 14495
subst 14494 193 313 13364 14496
* 1 6
= 14068 14498
refl 14065
law 14500
subst 14499 193 313 13364 14501
subst 14438 14492 14439 14497 14502
subst 14438 14439 14254 14491 14503
refl 14435
law 14505
subst 14437 14065 14254 14504 14506
* 1 14068
= 14069 14508
refl 14066
law 14510
subst 14509 193 313 13364 14511
subst 14251 14435 14255 14507 14512
subst 14251 14255 14063 14434 14513
refl 14067
law 14515
subst 14250 14066 14063 14514 14516
subst 14072 14232 14073 14249 14517
subst 14072 14073 14064 14231 14518
subst 14071 14067 14064 14519 14516
+ 51 313
+ 51 14252
* 14521 14522
+ 51 2320
+ 51 14256
* 14524 14525
= 14526 1
+ 1 14261
+ 51 14528
+ 14522 14529
+ 5 14263
+ 51 14531
+ 14525 14532
= 14533 1
+ 14252 14529
+ 51 14535
+ 14256 14532
+ 51 14537
= 14538 313
= 14537 1
+ 14048 14529
+ 1 14541
+ 421 14532
+ 5 14543
= 14544 8
= 14543 1
+ 14048 14528
+ 51 14547
+ 421 14531
+ 51 14549
= 14550 313
= 14549 1
spec 14285 14261 14286
subst 14552 14279 14061 14290 14553
refl 14548
law 14555
subst 14551 14547 14061 14554 14556
spec 14121 14528 14128
subst 14546 14548 14089 14557 14558
refl 14542
law 14560
subst 14545 14541 14089 14559 14561
spec 14292 14529 14293
subst 14540 14542 14090 14562 14563
subst 14540 14090 14063 14091 14564
refl 14536
law 14566
subst 14539 14535 14063 14565 14567
+ 14525 1
+ 51 14291
= 14569 14570
spec 4073 14252 4074
spec 14571 14529 14572
subst 14534 14536 14064 14568 14573
* 51 14522
* 313 14522
+ 14575 14576
* 51 14525
* 2320 14525
+ 14578 14579
= 14580 1
+ 14522 14576
+ 14525 14579
= 14583 14569
= 14579 1
+ 1 14057
+ 14522 14586
+ 5 14074
+ 14525 14588
= 14589 1
+ 14252 14586
+ 51 14591
+ 14256 14588
+ 51 14593
= 14594 313
= 14593 1
+ 14048 14586
+ 1 14597
+ 421 14588
+ 5 14599
= 14600 8
spec 14285 14057 14286
refl 14598
law 14603
subst 14601 14597 14261 14602 14604
spec 14292 14586 14293
subst 14596 14598 14528 14605 14606
refl 14592
law 14608
subst 14595 14591 14528 14607 14609
spec 14571 14586 14572
subst 14590 14592 14529 14610 14611
* 1 14522
+ 14575 14613
* 5 14525
+ 14578 14615
= 14616 1
+ 14522 14613
+ 14525 14615
= 14619 14569
= 14615 1
+ 52 14334
+ 1540 14336
= 14623 1
+ 1 14334
+ 5 14336
= 14626 8
refl 14625
law 14628
subst 14627 14334 14057 14343 14629
+ 1 14336
= 14623 14631
refl 14622
law 14633
subst 14632 52 1 1546 14634
subst 14624 14625 14586 14630 14635
spec 1552 14252 1554
subst 14621 14622 14586 14636 14637
refl 14618
law 14639
subst 14620 14613 14586 14638 14640
+ 1 14615
= 14616 14642
= 14578 1
+ 12887 14375
+ 12887 14377
= 14646 1
+ 51 14375
+ 51 14377
= 14649 313
refl 14648
law 14651
subst 14650 14375 14252 14404 14652
= 14646 14408
refl 14645
law 14655
subst 14654 12887 51 12902 14656
subst 14647 14648 14522 14653 14657
spec 12909 14252 12910
subst 14644 14645 14522 14658 14659
refl 14614
law 14661
subst 14643 14575 14522 14660 14662
subst 14617 14618 14587 14641 14663
spec 2323 14522 14431
subst 14585 14614 14587 14664 14665
subst 14585 14587 14529 14612 14666
refl 14582
law 14668
subst 14584 14576 14529 14667 14669
+ 1 14579
= 14580 14671
refl 14577
law 14673
subst 14672 14575 14522 14660 14674
subst 14581 14582 14530 14670 14675
* 14524 1
+ 55 2321
= 14677 14678
spec 2324 313 2325
spec 14679 14522 14680
subst 14527 14577 14530 14676 14681
subst 14527 14530 14064 14574 14682
* 193 1
s 14684
* 14521 14685
* 14524 14054
= 14687 14677
= 14054 1
+ 14252 51
+ 14256 51
= 14691 1
+ 51 14048
+ 1 14693
spec 12234 14048 12236
+ 14048 51
+ 1 14696
+ 421 51
+ 5 14698
= 14699 8
= 14119 14456
spec 15 14048 1545
spec 14701 51 14702
refl 14697
law 14704
subst 14700 14696 14693 14703 14705
spec 14292 51 14293
subst 14692 14697 14694 14706 14707
subst 14692 14694 14522 14695 14708
s 14252
= 1 14691
+ 14252 0
s 14712
+ 14256 0
s 14714
= 14715 193
add0 14252
law 14717
refl 14713
law 14719
subst 14716 14712 14252 14718 14720
addS 14252 0
law 14722
subst 14692 14713 14710 14721 14723
refl 14690
law 14725
subst 14711 14690 14710 14724 14726
= 14054 193
= 14053 1
* 313 1
* 2320 5
= 14731 1
+ 55 14048
+ 244 421
= 14734 14456
refl 14733
law 14736
subst 14735 55 1 11344 14737
spec 2323 1 14431
subst 14732 14733 14252 14738 14739
= 14053 64
refl 14684
law 14742
subst 14741 193 313 13364 14743
subst 14729 14730 14252 14740 14744
refl 14685
law 14746
subst 14728 14684 14252 14745 14747
subst 14689 14710 14690 14727 14748
subst 14689 14690 14522 14709 14749
refl 14686
law 14751
subst 14688 14685 14522 14750 14752
* 1 14054
= 14055 14754
s 193
= 7695 1
+ 313 51
+ 2320 51
= 14759 1
+ 51 13345
+ 51 13316
= 14762 313
refl 14761
law 14764
subst 14763 13345 313 13347 14765
spec 4072 51 13341
subst 14760 14761 14521 14766 14767
s 313
= 1 14759
+ 313 0
s 14771
+ 2320 0
s 14773
= 14774 193
add0 313
law 14776
refl 14772
law 14778
subst 14775 14771 313 14777 14779
addS 313 0
law 14781
subst 14760 14772 14769 14780 14782
refl 14758
law 14784
subst 14770 14758 14769 14783 14785
= 7695 193
refl 14756
law 14788
subst 14787 193 313 13364 14789
subst 14757 14769 14758 14786 14790
subst 14757 14758 14521 14768 14791
* 14756 14685
refl 14793
law 14794
subst 14755 14756 14521 14792 14795
subst 14056 14686 14523 14753 14796
subst 14056 14523 14064 14683 14797
subst 14056 14064 14067 14520 14798
subst 14051 193 5 14052 14799
mp 14044 14045 14800
intro 14801
mp 14041 1545 14802
intro 14803
gen 14804
mp 196 14035 14805
intro 14806
dne 14807
intro 14808
gen 14809
mp 429 14033 14810
intro 14811
spec 198 1 1545
spec 2413 1 2414
mp 326 14814 1545
subst 5518 1 0 1545 5569
mp 2411 14815 14816
intro 14817
mp 192 14813 14818
intro 14819
gen 14820
mp 420 14812 14821
intro 14822
imp 407 89
all 14824
= 9420 17
imp 14826 89
all 14827
imp 14828 89
imp 14829 89
imp 691 14830
imp 14831 89
imp 14832 89
all 14833
imp 14834 89
* 193 5
spec 397 14836 1545
spec 14835 17 14837
imp 699 89
all 14839
imp 14840 89
spec 14839 1 1545
imp 9427 699
* 459 1
+ 14844 5
= 14845 590
imp 14846 89
all 14847
imp 14848 89
imp 14849 89
imp 7175 14850
imp 14851 89
imp 14852 7184
all 14853
= 400 597
imp 14855 89
all 14856
imp 14857 89
imp 14858 89
imp 268 14859
imp 14860 89
= 597 270
imp 14862 89
all 14863
imp 14864 89
imp 14865 89
imp 268 14866
imp 14867 89
imp 14861 14868
all 14869
all 14870
spec 411 112 1545
spec 14871 17 14872
spec 14854 5 14873
spec 14843 1 14874
mp 407 14875 1545
mp 277 14842 14876
intro 14877
mp 14841 1545 14878
intro 14879
gen 14880
mp 14825 14838 14881
intro 14882
dne 14883
gen 14884
gen 14885
gen 14886
mp 418 14823 14887
intro 14888
mp 406 1545 9566
intro 14890
dne 14891
mp 268 1545 14892
mp 404 1545 1545
intro 14894
intro 14895
mp 406 1545 14896
intro 14897
dne 14898
spec 542 1 1545
= 1 9579
subst 14901 400 127 1545 9587
subst 5875 400 270 9588 14902
mp 271 14900 14903
intro 14904
mp 544 1545 14905
intro 14906
gen 14907
mp 403 14899 14908
intro 14909
dne 14910
mp 274 14893 14911
intro 14912
intro 14913
gen 14914
gen 14915
gen 14916
gen 14917
mp 412 14889 14918
intro 14919
= 386 168
imp 14921 89
all 14922
imp 14923 89
imp 14924 89
imp 384 14925
imp 14926 89
imp 14927 89
all 14928
imp 14929 89
imp 396 14930
all 14931
= 7 168
imp 14933 89
all 14934
imp 14935 89
+ 979 5
= 14937 0
imp 14938 89
all 14939
imp 14940 89
imp 14941 89
imp 14936 14942
imp 14943 89
imp 14944 89
all 14945
imp 14946 89
ind 396
+ 58 0
= 14949 0
imp 14950 89
all 14951
imp 14952 89
imp 14953 89
imp 317 14954
imp 14955 89
spec 14945 0 1545
mp 317 1545 13286
* 193 0
+ 14959 0
= 14960 0
spec 14951 0 1545
* 6 0
+ 14963 0
= 14964 1
mul0 193
law 14966
add0 14959
law 14968
subst 14965 14959 0 14967 14969
mp 14961 14962 14970
intro 14971
mp 14953 14958 14972
intro 14973
mp 14956 14957 14974
intro 14975
mp 14947 14948 14976
+ 646 5
= 14978 380
imp 14979 89
all 14980
imp 14981 89
imp 14982 89
imp 12395 14983
imp 14984 89
imp 14985 89
all 14986
imp 14987 89
mp 390 1545 1545
intro 14989
intro 14990
mp 392 1545 14991
intro 14992
dne 14993
+ 6267 5
= 14995 636
imp 14996 89
all 14997
imp 14998 89
imp 14999 89
imp 12486 15000
imp 15001 89
imp 15002 89
all 15003
imp 15004 89
= 6 380
imp 15006 89
= 7398 636
imp 15008 89
all 15009
imp 15010 89
+ 646 168
= 15012 380
imp 15013 89
all 15014
imp 15015 89
imp 15016 89
imp 15011 15017
imp 15018 89
spec 15003 6 1545
imp 13315 89
= 7403 5
imp 15022 89
all 15023
imp 15024 89
imp 15021 15025
imp 6656 15026
spec 210 6 1545
spec 15027 380 15028
mp 8748 15029 1545
mp 15007 15030 1545
mp 15011 1545 15031
+ 385 6
= 15033 168
spec 15014 1 1545
+ 643 168
= 15036 1
s 386
s 9609
= 15039 193
refl 15038
law 15041
subst 15040 386 17 1545 15042
addS 385 5
law 15044
subst 15037 15038 168 15043 15045
mp 15034 15035 15046
intro 15047
mp 15016 15032 15048
intro 15049
mp 15019 15020 15050
intro 15051
mp 15005 1545 15052
intro 15053
+ 646 0
= 15055 380
imp 15056 89
all 15057
imp 15058 89
imp 15059 89
imp 6405 15060
imp 15061 89
spec 15003 0 1545
spec 317 112 1545
mp 6405 1545 15064
* 380 193
+ 15066 0
= 15067 168
spec 15057 193 1545
+ 10036 0
= 15070 1
+ 385 380
= 9881 1
+ 64 1
+ 64 168
= 15074 15075
= 1 168
refl 6
law 15078
subst 15077 6 380 1545 15079
subst 2259 380 6 15080 2282
+ 58 6
refl 15082
law 15083
subst 15076 6 380 15081 15084
subst 15073 15033 168 15046 15085
mulS 380 1
law 15087
add0 15066
law 15089
subst 15071 15066 15072 15088 15090
subst 15071 15072 168 15086 15091
mp 15068 15069 15092
intro 15093
mp 15059 15065 15094
intro 15095
mp 15062 15063 15096
intro 15097
mp 15005 1545 15098
intro 15099
mp 15007 15054 15100
intro 15101
dne 15102
mp 15005 1545 15103
intro 15104
gen 15105
mp 389 14994 15106
intro 15107
dne 15108
intro 15109
mp 392 1545 9771
intro 15111
dne 15112
mp 384 15110 15113
mp 14988 1545 15114
intro 15115
gen 15116
mp 395 1545 15117
intro 15118
dne 15119
intro 15120
gen 15121
mp 14932 14977 15122
gen 15123
mp 398 14920 15124
intro 15125
= 8 380
imp 15127 89
all 15128
imp 15129 89
imp 15130 365
imp 326 15131
all 15132
imp 15133 369
imp 15134 89
imp 15135 89
imp 326 15136
imp 15137 89
imp 15138 89
all 15139
imp 15140 89
imp 377 15141
all 15142
imp 216 89
all 15144
imp 15145 89
imp 15146 365
imp 326 15147
all 15148
imp 15149 200
imp 15150 89
imp 15151 89
imp 326 15152
imp 15153 89
imp 15154 89
all 15155
imp 15156 89
ind 377
= 59 168
imp 15159 89
all 15160
imp 15161 89
imp 15146 15162
imp 326 15163
all 15164
imp 102 89
imp 15165 15166
imp 15167 89
imp 15168 89
imp 317 15169
imp 15170 89
spec 15155 193 1545
= 313 0
imp 15173 89
all 15174
imp 15175 89
spec 181 0 1545
imp 108 326
imp 322 15178
all 15179
spec 125 51 1545
spec 15180 1 15181
spec 15179 0 15182
mp 326 15183 1545
mp 15146 15184 1545
mp 15176 15177 15185
intro 15186
dne 15187
intro 15188
intro 15189
gen 15190
mp 15165 1545 15191
mp 102 15192 9402
intro 15193
mp 15168 14958 15194
intro 15195
mp 15171 15172 15196
intro 15197
mp 15157 15158 15198
= 8 636
imp 15200 89
all 15201
imp 15202 89
imp 15203 365
imp 326 15204
all 15205
imp 710 89
imp 15206 15207
imp 15208 89
imp 15209 89
imp 326 15210
imp 15211 89
imp 15212 89
all 15213
imp 15214 89
* 5 168
= 313 15216
imp 15217 89
all 15218
imp 15219 89
* 17 380
= 59 15221
imp 15222 89
all 15223
imp 15224 89
imp 15130 15225
imp 326 15226
all 15227
= 113 15216
imp 15229 89
all 15230
imp 15231 89
imp 15232 89
imp 15228 15233
imp 15234 89
imp 15235 89
imp 15220 15236
imp 15237 89
spec 15213 14498 1545
= 313 168
imp 15240 89
all 15241
imp 15242 89
spec 333 1 1545
spec 332 6 15244
mp 326 15245 1545
spec 317 5 1545
mp 15243 15246 15247
mp 15220 1545 15248
imp 15077 89
= 70 112
imp 15251 89
all 15252
imp 15253 89
= 70 148
imp 15255 89
all 15256
imp 15257 89
imp 15254 15258
spec 346 1 1545
spec 345 5 15260
spec 15259 168 15261
imp 445 494
imp 326 15263
spec 15264 1 1545
mp 326 15265 1545
spec 348 17 12610
spec 209 168 12608
mp 15130 15268 1545
mp 15250 15269 1545
mp 384 15267 15270
mp 361 15266 15271
mp 365 15262 15272
mp 15225 1545 15273
intro 15274
= 64 15216
spec 15223 5 1545
= 1528 15221
subst 5518 1 168 1545 5569
= 385 1785
spec 66 168 1545
spec 15280 5 15281
subst 15278 168 1 15279 15282
mp 15276 15277 15283
intro 15284
mp 15225 1545 15285
intro 15286
mp 15250 15275 15287
intro 15288
dne 15289
intro 15290
intro 15291
gen 15292
mp 15228 1545 15293
= 8 15216
imp 15295 89
all 15296
imp 15297 89
spec 8537 1 8538
spec 10278 14498 15299
mp 121 15300 1545
spec 356 1 1545
spec 355 6 15302
mp 15243 15303 15247
mp 15298 15301 15304
mp 15232 15294 15305
intro 15306
mp 15235 15249 15307
intro 15308
mp 15238 15239 15309
intro 15310
intro 15311
mp 121 1545 1545
intro 15313
intro 15314
mp 370 1545 15315
intro 15316
dne 15317
mp 121 15312 15318
intro 15319
mp 368 1545 1545
intro 15321
intro 15322
mp 370 1545 15323
intro 15324
dne 15325
mp 368 15320 15326
intro 15327
mp 371 1545 1545
intro 15329
intro 15330
mp 373 1545 15331
intro 15332
dne 15333
mp 371 15328 15334
intro 15335
mp 373 1545 8705
intro 15337
dne 15338
mp 326 15336 15339
intro 15340
mp 374 15341 1545
mp 15215 1545 15342
intro 15343
gen 15344
mp 376 1545 15345
intro 15346
dne 15347
intro 15348
gen 15349
mp 15143 15199 15350
gen 15351
mp 379 15126 15352
intro 15353
+ 10803 1
= 15355 69
imp 15356 89
all 15357
imp 15358 89
= 25 10803
imp 15360 89
all 15361
imp 15362 89
= 113 11622
imp 15364 89
all 15365
imp 15366 89
+ 11622 1
= 15368 5
imp 15369 89
all 15370
imp 15371 89
imp 15372 121
imp 15367 15373
spec 10279 1540 10280
spec 15374 59 15375
= 5 1540
imp 6140 121
spec 110 5 1545
spec 15378 1540 15379
= 1 10803
refl 1540
law 15382
subst 15381 1540 5 10826 15383
mp 15377 15380 15384
mp 15363 15376 15385
= 15368 148
imp 15387 89
all 15388
imp 15389 89
imp 326 15390
imp 12417 15391
= 147 2581
imp 15393 89
all 15394
imp 15395 89
imp 108 15396
imp 10329 15397
all 15398
= 1795 112
imp 15400 89
all 15401
imp 15402 89
+ 2589 1
= 15404 148
imp 15405 89
all 15406
imp 15407 89
imp 108 15408
imp 15403 15409
all 15410
all 15411
spec 157 5 1545
spec 15412 5 15413
spec 15399 51 15414
spec 15392 1 15415
mp 8740 15416 8742
mp 326 15417 1545
mp 15359 15386 15418
intro 15419
gen 15420
gen 15421
mp 357 15354 15422
intro 15423
+ 1522 1
= 15425 13316
imp 15426 89
all 15427
imp 15428 89
= 11501 18
imp 15430 89
all 15431
imp 15432 89
imp 15433 10276
all 15434
spec 166 5 1545
spec 15435 1 15436
spec 164 51 15437
= 169 13316
imp 15439 89
all 15440
imp 15441 89
= 15425 168
imp 15443 89
all 15444
imp 15445 89
+ 1530 1
= 15447 380
imp 15448 89
all 15449
imp 15450 89
= 15447 5
imp 15452 89
all 15453
imp 15454 89
imp 6656 15455
imp 15451 15456
= 2165 17
imp 15458 89
all 15459
imp 15460 89
imp 108 2169
imp 15461 15462
all 15463
spec 125 13316 1545
spec 15464 6 15465
spec 15457 13345 15466
= 13316 6
imp 13319 15455
spec 110 13316 1545
spec 15469 6 15470
subst 15077 6 2320 13334 15079
subst 13319 2320 6 15472 13317
mp 15468 15471 15473
mp 15446 15467 15474
= 7 13316
imp 15476 89
all 15477
imp 15478 89
= 740 168
imp 15480 89
all 15481
imp 15482 89
imp 186 6656
imp 15483 15484
spec 6669 193 6670
spec 15485 13345 15486
mp 173 15487 1545
= 193 13345
imp 13344 186
spec 110 193 1545
spec 15490 13345 15491
subst 13348 13345 313 13347 13362
subst 13344 313 13345 15493 13364
mp 15489 15492 15494
mp 15479 15488 15495
mp 15442 15475 15496
mp 15429 15438 15497
intro 15498
gen 15499
gen 15500
mp 350 15424 15501
intro 15502
= 2302 430
imp 15504 89
all 15505
imp 15506 89
* 112 64
= 15508 69
spec 15505 64 1545
* 127 2542
= 15511 1
* 335 5
* 2581 17
= 15514 1528
refl 15513
law 15516
subst 15515 335 17 1545 15517
= 1 15514
spec 12110 1 12111
spec 2584 5 15520
subst 15519 15513 15508 15521 15517
subst 15512 15513 69 15518 15522
mp 15509 15510 15523
intro 15524
mp 15507 1545 15525
intro 15526
gen 15527
mp 338 1545 15528
intro 15529
dne 15530
intro 15531
gen 15532
gen 15533
gen 15534
mp 347 15503 15535
intro 15536
+ 12887 1
= 15538 69
imp 15539 89
all 15540
imp 15541 89
= 313 12887
imp 15543 89
all 15544
imp 15545 89
= 15538 5
imp 15547 89
all 15548
imp 15549 89
imp 15550 326
imp 15546 15551
spec 15180 12887 15181
spec 15552 59 15553
= 51 12887
= 51 1
imp 15556 326
spec 110 51 1545
spec 15557 12887 15558
= 1 12887
refl 12887
law 15561
subst 15560 12887 51 12902 15562
mp 15555 15559 15563
mp 15546 15554 15564
= 15538 148
imp 15566 89
all 15567
imp 15568 89
imp 326 15569
imp 571 15570
= 10340 2581
imp 15572 89
all 15573
imp 15574 89
imp 108 15575
imp 441 15576
all 15577
spec 10355 5 10356
spec 15578 51 15579
spec 15571 1 15580
mp 322 15581 1545
mp 326 15582 1545
mp 15542 15565 15583
intro 15584
intro 15585
gen 15586
gen 15587
mp 334 15537 15588
intro 15589
imp 97 317
spec 175 0 1545
spec 15591 1 15592
mp 97 15593 12377
gen 15594
mp 318 15590 15595
intro 15596
= 51 251
imp 15598 89
all 15599
imp 15600 89
imp 15601 89
imp 249 15602
imp 15603 89
= 51 270
imp 15605 89
all 15606
imp 15607 89
imp 15608 89
imp 268 15609
imp 15610 89
= 51 289
imp 15612 89
all 15613
imp 15614 89
imp 15615 89
imp 287 15616
imp 15617 89
imp 15611 15618
imp 262 15619
all 15620
all 15621
imp 15604 89
imp 15622 15623
imp 15624 89
imp 15625 89
imp 15604 15626
imp 15627 89
imp 15628 89
all 15629
imp 15630 89
spec 310 51 1545
s 12887
= 243 15633
imp 15634 89
all 15635
imp 15636 89
* 1 15633
+ 15638 51
= 51 15639
imp 15640 89
all 15641
imp 15642 89
imp 15643 89
imp 15637 15644
imp 15645 89
* 168 51
s 15647
= 7 15648
imp 15649 89
all 15650
imp 15651 89
* 1 15648
+ 15653 5
= 51 15654
imp 15655 89
all 15656
imp 15657 89
imp 15658 89
imp 15652 15659
imp 15660 89
* 281 51
s 15662
= 280 15663
imp 15664 89
all 15665
imp 15666 89
* 1 15663
+ 15668 278
= 51 15669
imp 15670 89
all 15671
imp 15672 89
imp 15673 89
imp 15667 15674
imp 15675 89
imp 15661 15676
imp 262 15677
all 15678
all 15679
imp 15646 89
imp 15680 15681
imp 15682 89
imp 15683 89
imp 15646 15684
imp 15685 89
spec 15629 51 1545
+ 242 0
= 15688 15633
spec 15635 0 1545
= 15688 1
+ 51 51
= 1 15633
= 15633 1
= 1 15692
= 15692 1
+ 51 0
s 15697
= 15698 193
add0 51
law 15700
refl 15698
law 15702
subst 15699 15697 51 15701 15703
addS 51 0
law 15705
subst 15696 15698 242 15704 15706
refl 15692
law 15708
subst 15695 15692 242 15707 15709
= 15633 193
refl 15633
law 15712
subst 15711 12887 51 12902 15713
subst 15694 242 15692 15710 15714
subst 15693 15633 15692 15715 15713
+ 15692 0
add0 15692
law 15718
= 15688 13350
refl 15688
law 15721
subst 15720 242 15692 15710 15722
subst 15691 15717 15692 15719 15723
subst 15691 15692 15633 15716 15724
mp 15689 15690 15725
intro 15726
mp 15637 1545 15727
* 0 15633
+ 15729 51
= 51 15730
spec 15641 0 1545
= 1 15730
= 15730 1
+ 0 51
spec 3 51 1545
= 15730 13345
= 15729 1
* 0 15692
spec 49 15692 1545
= 15729 48
refl 15729
law 15742
subst 15741 15633 15692 15715 15743
subst 15738 15739 0 15740 15744
refl 15730
law 15746
subst 15737 15729 0 15745 15747
subst 15734 15735 51 15736 15748
subst 15733 15730 51 15749 15747
mp 15731 15732 15750
intro 15751
mp 15643 15728 15752
intro 15753
mp 15646 1545 15754
mp 15680 1545 8804
mp 15646 15756 15754
intro 15757
mp 15683 15755 15758
intro 15759
mp 15686 15687 15760
intro 15761
mp 15631 15632 15762
intro 15763
mp 312 15597 15764
intro 15765
mp 186 1545 10116
intro 15767
dne 15768
intro 15769
gen 15770
gen 15771
mp 241 15766 15772
intro 15773
imp 5518 89
spec 209 5 12608
imp 369 361
spec 206 5 1545
spec 15777 1 15778
mp 200 15779 1545
mp 204 15776 15780
spec 15378 1 15379
subst 5518 1 5 1545 5569
mp 104 15782 15783
mp 108 1545 15784
intro 15785
mp 15775 15781 15786
intro 15787
gen 15788
gen 15789
mp 237 15774 15790
intro 15791
imp 117 89
= 221 220
* 112 193
= 220 15795
= 17 112
imp 15796 15797
imp 1311 15798
= 15795 221
= 112 5
imp 15800 15801
imp 10276 15802
all 15803
spec 226 5 1545
spec 15804 17 15805
spec 15799 1 15806
imp 15207 445
spec 206 17 1545
spec 15808 5 15809
mp 15793 15810 1545
mp 457 15807 15811
* 112 6
= 1 15813
refl 220
law 15815
subst 15814 220 221 1545 15816
mp 15794 15812 15817
subst 5446 5 17 15818 5514
mp 37 1545 15819
intro 15820
= 15795 220
imp 15822 6279
imp 132 15823
* 127 193
= 15825 221
= 127 5
imp 15826 15827
imp 8534 15828
all 15829
spec 226 17 1545
spec 15830 5 15831
spec 15824 1 15832
mp 117 15833 1545
mp 222 15834 1545
mp 37 1545 15835
intro 15836
mp 15793 15821 15837
intro 15838
dne 15839
intro 15840
gen 15841
gen 15842
gen 15843
mp 230 15792 15844
intro 15845
= 14498 0
= 127 128
= 1 2266
refl 1573
law 15850
subst 15849 1573 112 2270 15851
subst 15848 0 1 14816 15852
subst 6280 113 17 1545 15853
intro 15854
= 15074 0
= 11452 0
imp 15857 191
spec 218 64 1545
spec 15858 1 15859
+ 2542 5
= 15861 1
= 1 15216
mulS 1 5
law 15864
refl 14498
law 15866
subst 15863 14498 15074 15865 15867
subst 15862 14498 0 1545 15868
mp 15856 15860 15869
mp 191 15855 15870
intro 15871
+ 15813 14498
+ 15813 0
= 15873 15874
+ 1 15216
= 15876 13350
= 15216 0
imp 15877 15878
+ 1 15221
= 15880 13
= 15221 5
imp 15881 15882
all 15883
spec 46 14498 1545
spec 15884 0 15885
spec 15879 15813 15886
* 127 168
+ 15888 15216
= 15889 1
* 113 6
* 2964 168
= 15892 1
* 17 6
* 112 168
= 15895 1
+ 15888 0
= 1 15897
add0 15813
law 15899
refl 15874
law 15901
subst 15898 15874 15813 15900 15902
= 1 15888
refl 15813
law 15905
subst 15904 15813 15894 1545 15906
subst 15896 15813 15874 15903 15907
= 15892 1511
refl 15891
law 15910
subst 15909 113 17 1545 15911
subst 15893 15894 15874 15908 15912
+ 1541 112
+ 64 15914
+ 1 15915
= 1 15892
* 1558 2320
+ 5 127
* 15919 1534
= 15920 1
+ 1 64
+ 15922 15914
+ 13576 1
+ 5 11452
= 15924 15925
spec 22 64 10750
spec 15926 15914 15927
* 1 2320
* 112 2320
+ 15929 15930
* 5 1534
* 127 1534
+ 15932 15933
= 15934 1
+ 15922 15930
+ 13576 15933
= 15937 15924
= 15933 1
+ 112 1541
spec 2262 1541 2263
+ 11622 148
* 127 51
+ 15943 146
= 15944 1
+ 112 148
+ 127 146
= 15947 128
refl 15946
law 15949
subst 15948 148 1541 2306 15950
= 15944 2310
spec 53 112 1545
refl 15942
law 15954
subst 15952 11622 112 15953 15955
subst 15945 15946 15940 15951 15956
* 127 313
+ 15943 2302
= 15958 15959
spec 13654 51 13655
spec 15960 5 15961
subst 15939 15942 15940 15957 15962
subst 15939 15940 15914 15941 15963
refl 15936
law 15965
subst 15938 15930 15914 15964 15966
+ 1 15933
= 15934 15968
= 15932 1
+ 52 64
+ 1540 2542
+ 1 2542
= 15972 15973
refl 15971
law 15975
subst 15974 52 1 1546 15976
spec 1552 5 1554
subst 15970 15971 15922 15977 15978
refl 15931
law 15980
subst 15969 15929 15922 15979 15981
subst 15935 15936 15923 15967 15982
* 15919 1
+ 59 2302
= 15984 15985
spec 79 112 10874
spec 15986 2320 15987
subst 15921 15931 15923 15983 15988
subst 15921 15923 15916 15928 15989
* 1558 6
* 15919 168
= 15992 15984
refl 15991
law 15994
subst 15993 6 2320 13334 15995
spec 2262 1 2263
subst 15909 113 1558 15997 15911
subst 15893 15991 15918 15996 15998
subst 15893 15918 15916 15990 15999
subst 15917 15891 15916 16000 15911
+ 15914 15922
+ 11435 127
+ 16003 13576
= 16004 1
+ 64 112
+ 1 16006
+ 1541 16007
+ 2542 127
+ 5 16009
+ 11435 16010
= 16011 1
+ 1541 16006
+ 1 16013
+ 11435 16009
+ 5 16015
= 16016 8
+ 11435 11452
+ 2542 12762
= 16018 16019
spec 13760 64 13761
spec 16020 112 16021
refl 16014
law 16023
subst 16017 16013 15915 16022 16024
spec 13760 1 13761
spec 12764 16006 16026
subst 16012 16014 15916 16025 16027
+ 112 15922
+ 1541 16029
+ 127 13576
+ 11435 16031
= 16032 12762
= 16031 1
+ 112 64
+ 1 16035
+ 127 2542
+ 5 16037
= 16038 8
spec 2262 64 2263
refl 16036
law 16041
subst 16039 16035 16006 16040 16042
spec 11207 64 11208
subst 16034 16036 16007 16043 16044
refl 16030
law 16046
subst 16033 16029 16007 16045 16047
+ 16003 1
+ 11435 128
= 16049 16050
+ 11549 5
+ 16052 1
= 16053 13756
all 16054
spec 23 1541 1545
spec 16055 112 16056
spec 16051 15922 16057
subst 16005 16030 16008 16048 16058
subst 16005 16008 15916 16028 16059
+ 15914 14498
+ 16003 15216
= 16062 16049
= 15216 1
= 15216 59
subst 16065 6 2320 13334 15867
subst 16064 15929 15922 15979 16066
refl 16061
law 16068
subst 16063 14498 15922 16067 16069
= 15889 15876
= 15888 1
= 15888 2302
subst 16073 6 2320 13334 15906
subst 16072 15930 15914 15964 16074
refl 15873
law 16076
subst 16071 15813 15914 16075 16077
subst 15890 16061 16002 16070 16078
subst 15890 16002 15916 16060 16079
subst 15890 15916 15891 16001 16080
subst 15890 15891 15874 15913 16081
mp 15875 15887 16082
mp 15847 15872 16083
mp 6279 1545 16084
intro 16085
gen 16086
mp 116 1545 16087
intro 16088
dne 16089
intro 16090
intro 16091
gen 16092
gen 16093
gen 16094
mp 227 15846 16095
intro 16096
+ 5 193
= 16098 0
= 193 0
imp 16099 16100
imp 217 16101
all 16102
= 13350 0
= 0 0
imp 16104 16105
ind 217
refl 0
law 16108
intro 16109
mp 16106 16107 16110
= 9 0
nz 8
law 16113
s 18
= 16115 1
+ 17 6
= 1 16117
addS 5 1
law 16119
refl 16098
law 16121
subst 16118 16098 9 16120 16122
subst 16116 16098 0 1545 16123
mp 16112 16114 16124
intro 16125
dne 16126
intro 16127
intro 16128
gen 16129
mp 16103 16111 16130
gen 16131
mp 219 16097 16132
intro 16133
spec 6669 1 6670
spec 12371 5 16135
spec 7676 1 7677
mp 108 16137 1545
mp 187 16138 1545
mp 186 16136 16139
mp 204 16140 1545
mp 8785 8786 16141
intro 16142
dne 16143
intro 16144
intro 16145
gen 16146
gen 16147
mp 215 16134 16148
intro 16149
mp 192 14813 1545
spec 1303 1 1545
+ 636 5
= 16153 1
= 1 133
refl 135
law 16156
subst 16155 135 17 1545 16157
subst 6283 17 135 16158 6291
= 16153 128
+ 51 1558
+ 112 193
+ 127 6
= 1 16163
= 16163 1
+ 112 313
+ 127 2320
= 16167 1
+ 51 113
+ 51 2964
= 16170 313
refl 16169
law 16172
subst 16171 113 1558 15997 16173
+ 127 313
+ 51 128
= 16175 16176
spec 11197 51 11198
spec 16177 1 16178
subst 16168 16169 16161 16174 16179
= 16163 128
refl 16162
law 16182
subst 16181 193 313 13364 16183
subst 16165 16166 16161 16180 16184
subst 16164 16162 16161 16185 16183
+ 1536 1
+ 2292 5
= 16188 1
+ 2292 1
= 16190 16176
spec 4073 112 4074
spec 16191 1 16192
subst 16189 16169 16161 16174 16193
= 16153 13
refl 740
law 16196
subst 16195 380 1536 2280 16197
subst 16154 16187 16161 16194 16198
subst 16154 16161 16162 16186 16199
subst 16160 193 5 14052 16200
subst 16154 135 17 16159 16201
mp 1264 16152 16202
intro 16203
mp 1305 1545 16204
intro 16205
gen 16206
mp 196 16151 16207
intro 16208
dne 16209
mp 1267 1545 16210
intro 16211
= 112 113
= 1 1573
refl 1571
law 16215
subst 16214 1571 17 1577 16216
subst 16213 0 1 14816 16217
subst 6953 25 5 1545 16218
mp 37 1545 16219
intro 16220
dne 16221
mp 1267 1545 16222
intro 16223
mp 192 16212 16224
intro 16225
dne 16226
mp 1267 1545 16227
intro 16228
gen 16229
mp 107 1545 16230
intro 16231
dne 16232
intro 16233
intro 16234
gen 16235
gen 16236
mp 211 16150 16237
intro 16238
= 8 168
imp 16240 89
all 16241
imp 16242 89
imp 238 16243
all 16244
imp 206 16245
all 16246
imp 97 89
imp 16248 15146
all 16249
ind 206
mp 97 1545 12377
intro 16252
dne 16253
intro 16254
gen 16255
mp 16250 16251 16256
= 25 380
imp 16258 89
all 16259
imp 16260 89
spec 175 1 1545
spec 174 17 16262
spec 15808 1 1545
= 637 6
imp 16265 89
all 16266
imp 16267 89
imp 710 16268
spec 175 17 1545
spec 16269 1 16270
mp 121 16271 1545
subst 6666 193 5 14052 16272
mp 1267 1545 16273
intro 16274
mp 369 16264 16275
mp 361 16263 16276
subst 15203 193 5 14052 16277
mp 16261 1545 16278
intro 16279
gen 16280
mp 196 16151 16281
intro 16282
dne 16283
mp 16243 1545 16284
intro 16285
spec 97 6 1545
subst 15130 0 1 14816 16287
mp 16243 1545 16288
intro 16289
mp 192 16286 16290
intro 16291
dne 16292
intro 16293
gen 16294
intro 16295
gen 16296
mp 16247 16257 16297
mp 207 16239 16298
intro 16299
imp 16100 89
= 6 193
imp 16302 89
all 16303
imp 16304 89
imp 16301 16305
imp 198 16306
all 16307
imp 16105 89
= 0 193
imp 16310 89
all 16311
imp 16312 89
imp 16309 16313
ind 198
mp 16105 1545 16109
intro 16316
dne 16317
intro 16318
mp 16314 16315 16319
= 193 193
spec 16303 1 1545
refl 193
law 16323
mp 16321 16322 16324
intro 16325
intro 16326
intro 16327
gen 16328
mp 16308 16320 16329
mp 199 16300 16330
intro 16331
mp 186 16136 1545
spec 110 1 1545
spec 109 5 16334
subst 5446 5 1 1545 5514
mp 5518 16335 16336
mp 204 16333 16337
mp 8785 8786 16338
intro 16339
intro 16340
gen 16341
gen 16342
mp 190 16332 16343
intro 16344
nz 1
law 16346
= 16098 13320
+ 1 6
= 16349 13350
= 6 0
imp 16350 16351
+ 1 168
= 16353 13
= 168 5
imp 16354 16355
all 16356
spec 46 193 1545
spec 16357 0 16358
spec 16352 5 16359
= 16117 1
= 1 1571
refl 13320
law 16363
subst 16362 13320 5 13324 16364
subst 13300 5 13320 16365 1545
+ 17 2320
= 16367 1
+ 17 313
= 16369 13309
spec 11041 51 11042
spec 16370 1 16371
subst 16368 4071 13297 13307 16372
= 16117 25
subst 16374 193 313 13364 16122
subst 16361 12233 13297 16373 16375
subst 16361 13297 7 13339 16376
subst 16361 7 13320 16366 16377
mp 16348 16360 16378
mp 16100 16347 16379
mp 89 1545 16380
intro 16381
gen 16382
mp 179 1545 16383
intro 16384
dne 16385
intro 16386
gen 16387
mp 182 16345 16388
intro 16389
spec 15481 1 1545
+ 380 5
= 16392 193
= 1 135
refl 25
law 16395
subst 16394 25 5 1545 16396
subst 5446 5 25 16397 5514
= 16392 1
+ 51 42
s 25
s 135
= 1 16402
= 16402 1
+ 42 51
+ 5 112
+ 16406 51
= 16407 1
+ 1 1534
spec 12234 17 12236
+ 1 1522
+ 5 1530
= 16412 8
refl 16411
law 16414
subst 16413 1522 1534 1561 16415
+ 16406 1
= 16417 11039
spec 22 17 10750
spec 16418 51 16419
subst 16408 16411 16409 16416 16420
subst 16408 16409 16400 16410 16421
s 42
= 1 16407
+ 42 0
s 16425
+ 16406 0
s 16427
= 16428 193
add0 42
law 16430
refl 16426
law 16432
subst 16429 16425 42 16431 16433
addS 42 0
law 16435
subst 16408 16426 16423 16434 16436
refl 16405
law 16438
subst 16424 16405 16423 16437 16439
= 16402 193
spec 1559 1 1560
refl 16401
law 16443
subst 16441 25 42 16442 16444
subst 16404 16423 16405 16440 16445
subst 16404 16405 16400 16422 16446
subst 16403 16401 16400 16447 16444
+ 1536 5
= 16449 1
+ 51 135
= 16451 313
refl 13309
law 16453
subst 16452 25 42 16442 16454
= 16187 16169
spec 4073 17 4074
spec 16456 1 16457
subst 16450 13309 16400 16455 16458
= 16392 13
refl 169
law 16461
subst 16460 168 1534 1587 16462
subst 16399 13308 16400 16459 16463
subst 16399 16400 16401 16448 16464
subst 16393 25 5 16398 16465
mp 170 16391 16466
intro 16467
mp 15483 1545 16468
intro 16469
gen 16470
mp 107 1545 16471
intro 16472
dne 16473
intro 16474
gen 16475
gen 16476
mp 176 16390 16477
intro 16478
spec 130 1 1545
+ 113 5
= 16481 18
= 11501 113
= 2964 112
imp 16483 16484
= 8225 8
= 8224 5
imp 16486 16487
all 16488
spec 40 113 1545
spec 16489 17 16490
spec 16485 5 16491
+ 2964 17
= 16493 1
+ 1 16406
+ 133 5
= 1 16496
= 16496 1
+ 17 127
+ 16499 5
= 16500 1
+ 5 1558
spec 32 112 11057
+ 17 2964
= 16504 25
refl 11039
law 16506
subst 16505 113 1558 15997 16507
+ 16499 1
+ 17 128
= 16509 16510
spec 10708 112 10709
spec 16511 1 16512
subst 16501 11039 16502 16508 16513
subst 16501 16502 16495 16503 16514
= 16496 13
spec 2262 5 2263
refl 159
law 16518
subst 16516 135 16406 16517 16519
subst 16498 16417 16495 16515 16520
subst 16497 159 16495 16521 16519
+ 1558 5
+ 15919 17
= 16524 1
+ 1 135
+ 5 133
= 16527 8
refl 16526
law 16529
subst 16528 135 16406 16517 16530
+ 15919 1
= 16532 11206
spec 22 112 10750
spec 16533 5 16534
subst 16525 16526 16495 16531 16535
= 16493 42
refl 16481
law 16538
subst 16537 113 1558 15997 16539
subst 16494 16523 16495 16536 16540
subst 16494 16495 159 16522 16541
subst 16494 159 18 1545 16542
mp 16482 16492 16543
mp 114 16480 16544
intro 16545
mp 132 1545 16546
intro 16547
gen 16548
mp 162 1545 16549
intro 16550
dne 16551
intro 16552
gen 16553
gen 16554
gen 16555
mp 167 16479 16556
intro 16557
* 446 112
+ 16559 1
= 16560 146
imp 16561 89
all 16562
imp 16563 89
* 590 127
+ 16565 1
= 16566 16559
imp 16567 89
all 16568
imp 16569 89
+ 1541 2302
+ 16559 16571
= 16572 146
spec 16568 16571 1545
+ 11435 64
+ 16565 16575
= 16576 2682
= 1 10599
refl 553
law 16579
subst 16578 553 127 1545 16580
subst 5826 127 553 16581 5938
* 10599 5
+ 11435 16583
+ 16565 16584
* 10599 1
= 16585 16586
= 1 2964
refl 113
law 16589
subst 16588 113 17 1545 16590
subst 6283 17 113 16591 6291
= 16585 1
+ 1541 11549
+ 5758 16594
+ 64 16595
* 553 113
* 10599 2964
= 1 16598
= 16598 1
+ 5 446
* 16601 1558
+ 17 590
* 16603 15919
= 16604 1
+ 64 1541
+ 5758 11549
+ 16606 16607
+ 2542 11435
* 127 590
+ 5262 16610
+ 16609 16611
= 16612 1
+ 1541 16607
+ 64 16614
+ 11435 16611
+ 2542 16616
= 16617 11452
+ 11435 10678
+ 5262 12762
= 16619 16620
spec 13760 5758 13761
spec 16621 11549 16622
refl 16615
law 16624
subst 16618 16614 16595 16623 16625
+ 16609 1
= 16627 16019
spec 11569 1541 11570
spec 16628 16607 16629
subst 16613 16615 16596 16626 16630
* 5 1558
* 446 1558
+ 16632 16633
* 17 15919
* 590 15919
+ 16635 16636
= 16637 1
+ 16606 16633
+ 16609 16636
= 16640 16627
= 16636 1
+ 10957 16559
+ 5269 16565
= 16644 1
+ 5758 16559
+ 5262 16565
= 16647 10678
spec 2596 112 2597
refl 16646
law 16650
subst 16648 16559 11549 16649 16651
+ 1 16565
= 16644 16653
refl 16643
law 16655
subst 16654 10957 5758 11270 16656
subst 16645 16646 16607 16652 16657
* 590 8
+ 5269 2578
= 16659 16660
spec 2790 1 2791
spec 16661 112 16662
subst 16642 16643 16607 16658 16663
refl 16639
law 16665
subst 16641 16633 16607 16664 16666
+ 1 16636
= 16637 16668
= 16635 1
+ 59 1541
+ 69 11435
= 16672 13598
refl 16671
law 16674
subst 16673 59 64 12817 16675
spec 10817 1 10818
spec 72 112 16677
subst 16670 16671 16606 16676 16678
refl 16634
law 16680
subst 16669 16632 16606 16679 16681
subst 16638 16639 16608 16667 16682
* 16603 1
+ 70 2578
= 16684 16685
* 135 1
+ 335 59
= 16687 16688
all 16689
spec 80 5 1545
spec 16690 446 16691
spec 16686 1558 16692
subst 16605 16634 16608 16683 16693
subst 16605 16608 16596 16631 16694
* 16601 113
* 16603 2964
= 16697 16684
refl 16696
law 16699
subst 16698 113 1558 15997 16700
* 1 2964
= 16598 16702
spec 10905 5 10906
refl 16597
law 16705
subst 16703 553 16601 16704 16706
subst 16600 16696 16602 16701 16707
subst 16600 16602 16596 16695 16708
subst 16599 16597 16596 16709 16706
+ 5758 1541
+ 64 16711
+ 11549 16712
+ 5262 11435
+ 2542 16714
+ 16610 16715
= 16716 1
+ 11549 16711
+ 64 16718
+ 16610 16714
+ 2542 16720
= 16721 11452
= 16720 1
+ 11549 1541
+ 5758 16724
+ 16610 11435
+ 5262 16726
= 16727 10678
+ 16610 1
+ 1 16610
= 16729 16730
spec 15 11549 1545
spec 16731 1541 16732
refl 16725
law 16734
subst 16728 16724 16594 16733 16735
+ 16610 10678
+ 5262 16729
= 16737 16738
+ 2534 8
+ 2534 1
+ 5 16741
= 16740 16742
all 16743
spec 34 11549 1545
spec 16744 5758 16745
spec 16739 1541 16746
subst 16723 16725 16595 16736 16747
refl 16719
law 16749
subst 16722 16718 16595 16748 16750
+ 16610 11452
+ 2542 16729
= 16752 16753
spec 16744 64 16745
spec 16754 16711 16755
subst 16717 16719 16596 16751 16756
* 553 1
+ 1541 16758
+ 11549 16759
+ 16610 16584
= 16761 16729
= 16584 1
+ 64 5758
+ 1541 16764
+ 2542 5262
+ 11435 16766
= 16767 1
+ 1541 5758
+ 64 16769
+ 11435 5262
+ 2542 16771
= 16772 11452
spec 13599 5758 13600
refl 16770
law 16775
subst 16773 16769 16711 16774 16776
spec 16020 5758 16021
subst 16768 16770 16712 16777 16778
= 16584 12762
= 16583 1
* 16601 1
* 16603 5
= 16783 1
+ 59 10957
+ 69 5269
= 16786 1
+ 64 10957
+ 2542 5269
= 16789 11452
refl 16788
law 16791
subst 16790 10957 5758 11270 16792
= 16786 11274
refl 16785
law 16795
subst 16794 59 64 12817 16796
subst 16787 16788 16764 16793 16797
spec 16686 1 16692
subst 16784 16785 16764 16798 16799
= 16583 64
refl 16758
law 16802
subst 16801 553 16601 16704 16803
subst 16781 16782 16764 16800 16804
refl 16759
law 16806
subst 16780 16758 16764 16805 16807
subst 16763 16765 16712 16779 16808
refl 16760
law 16810
subst 16762 16759 16712 16809 16811
+ 1 16584
= 16585 16813
+ 16559 16759
refl 16815
law 16816
subst 16814 16559 11549 16649 16817
subst 16593 16760 16713 16812 16818
subst 16593 16713 16596 16757 16819
subst 16593 16596 16597 16710 16820
subst 16587 113 17 16592 16821
subst 16577 553 127 16582 16822
mp 16573 16574 16823
intro 16824
mp 16570 1545 16825
intro 16826
gen 16827
mp 116 1545 16828
intro 16829
dne 16830
mp 16564 1545 16831
intro 16832
gen 16833
mp 131 1545 16834
intro 16835
dne 16836
intro 16837
intro 16838
gen 16839
gen 16840
gen 16841
gen 16842
mp 158 16558 16843
intro 16844
+ 1177 1
= 16846 133
imp 16847 89
all 16848
imp 16849 89
+ 590 127
+ 16851 1
= 16852 1177
imp 16853 89
all 16854
imp 16855 89
+ 1177 8
= 16857 133
spec 16854 8 1545
+ 16851 18
= 16860 1558
+ 10599 1
= 16860 16862
= 16860 1
+ 112 446
+ 5 16865
+ 1 16866
+ 553 113
+ 10599 2964
= 1 16869
= 16869 1
+ 16601 1558
+ 16603 15919
= 16873 1
+ 1 16865
+ 5 16875
spec 32 16865 11057
+ 446 1558
+ 5 16878
+ 590 15919
+ 17 16880
= 16881 25
= 16880 1
+ 1 1177
+ 5 16851
= 16885 8
spec 10905 112 10906
refl 16884
law 16888
subst 16886 1177 16865 16887 16889
+ 597 8
+ 5 5384
= 16891 16892
all 16893
spec 34 446 1545
spec 16894 1 16895
spec 4012 112 16896
subst 16883 16884 16875 16890 16897
refl 16879
law 16899
subst 16882 16878 16875 16898 16900
+ 16603 1
+ 17 1030
= 16902 16903
spec 10708 446 10709
spec 16904 1558 16905
subst 16874 16879 16876 16901 16906
subst 16874 16876 16867 16877 16907
+ 16601 113
+ 16603 2964
= 16910 16902
refl 16909
law 16912
subst 16911 113 1558 15997 16913
+ 1 2964
= 16869 16915
refl 16868
law 16917
subst 16916 553 16601 16704 16918
subst 16871 16909 16872 16914 16919
subst 16871 16872 16867 16908 16920
subst 16870 16868 16867 16921 16918
+ 16865 13
+ 127 590
+ 16924 10759
= 16925 1
+ 1 16601
+ 112 16927
+ 5 16603
+ 127 16929
= 16930 1
+ 112 16601
+ 1 16932
+ 127 16603
+ 5 16934
= 16935 8
+ 127 25
= 16937 16510
spec 11197 5 11198
spec 16938 446 16939
refl 16933
law 16941
subst 16936 16932 16866 16940 16942
spec 11207 16601 11208
subst 16931 16933 16867 16943 16944
+ 446 13
+ 112 16946
+ 590 10759
+ 127 16948
= 16949 128
= 16948 1
+ 1 553
+ 5 10599
= 16953 8
refl 16952
law 16955
subst 16954 553 16601 16704 16956
spec 4012 5 16896
subst 16951 16952 16927 16957 16958
refl 16947
law 16960
subst 16950 16946 16927 16959 16961
+ 16924 1
+ 127 1030
= 16963 16964
+ 553 1
= 16966 11194
all 16967
spec 23 112 1545
spec 16968 446 16969
spec 16965 13 16970
subst 16926 16947 16928 16962 16971
subst 16926 16928 16867 16945 16972
+ 16865 8
+ 16924 18
= 16975 16963
refl 16974
law 16977
subst 16976 8 13 10999 16978
+ 1 18
= 16860 16980
refl 16857
law 16982
subst 16981 1177 16865 16887 16983
subst 16864 16974 16923 16979 16984
subst 16864 16923 16867 16973 16985
subst 16864 16867 16868 16922 16986
subst 16863 113 17 16592 16987
subst 16861 553 127 16582 16988
mp 16858 16859 16989
intro 16990
mp 16856 1545 16991
intro 16992
gen 16993
mp 116 1545 16994
intro 16995
dne 16996
mp 16850 1545 16997
intro 16998
gen 16999
mp 131 1545 17000
intro 17001
dne 17002
intro 17003
intro 17004
gen 17005
gen 17006
gen 17007
gen 17008
mp 145 16845 17009
intro 17010
= 11205 17
spec 15401 8 1545
+ 446 18
= 17014 1
= 17014 13
= 1 8224
subst 17017 2964 112 1545 8357
refl 112
law 17019
subst 12564 112 2964 17018 17020
+ 1 15919
+ 8224 5
= 1 17023
= 17023 1
+ 8541 5
= 17026 1
+ 5 2261
spec 32 127 11057
+ 17 553
= 17030 25
spec 10966 1 10967
refl 11206
law 17033
subst 17031 128 2261 17032 17034
+ 8541 1
+ 17 1795
= 17036 17037
spec 10708 127 10709
spec 17038 1 17039
subst 17027 11206 17028 17035 17040
subst 17027 17028 17022 17029 17041
= 17023 13
spec 10966 5 10967
refl 11501
law 17045
subst 17043 2964 15919 17044 17046
subst 17025 16532 17022 17042 17047
subst 17024 11501 17022 17048 17046
+ 127 13
+ 446 10759
= 17051 1
+ 5 8224
= 17053 8
refl 16915
law 17055
subst 17054 2964 15919 17044 17056
spec 4013 1 4014
spec 11196 5 17058
subst 17052 16915 17022 17057 17059
= 17014 1795
refl 11205
law 17062
subst 17061 8 13 10999 17063
subst 17015 17050 17022 17060 17064
subst 17015 17022 11501 17049 17065
subst 17016 2964 112 17021 17066
subst 17015 113 17 16592 17067
mp 17012 17013 17068
intro 17069
mp 15403 1545 17070
intro 17071
gen 17072
mp 116 1545 17073
intro 17074
dne 17075
mp 10276 1545 17076
intro 17077
gen 17078
mp 116 1545 17079
intro 17080
dne 17081
intro 17082
intro 17083
gen 17084
gen 17085
gen 17086
mp 126 17011 17087
intro 17088
= 13320 1
spec 106 0 1545
= 1571 1
subst 17092 5 1 1545 13324
mp 17090 17091 17093
intro 17094
intro 17095
gen 17096
gen 17097
mp 111 17089 17098
intro 17099
= 13345 193
spec 100 51 1545
= 1 6
subst 17103 193 313 13364 16324
subst 13349 313 193 17104 13347
mp 17101 17102 17105
intro 17106
gen 17107
mp 103 17100 17108
intro 17109
spec 95 1 1545
spec 3 1 1545
mp 3 17111 17112
intro 17113
gen 17114
mp 98 17110 17115
intro 17116
= 13350 1
spec 90 0 1545
mp 17118 17119 13354
intro 17120
gen 17121
mp 93 17117 17122
intro 17123
* 69 193
* 17 221
= 17125 17126
imp 84 17127
all 17128
* 59 0
* 5 5587
= 17130 17131
ind 84
* 69 0
= 17134 1
* 5 0
* 17 0
= 17137 70
= 1 17136
mul0 1
law 17140
refl 5587
law 17142
subst 17139 5587 0 17141 17143
refl 17136
law 17145
subst 17138 0 5587 17144 17146
= 1 17137
mul0 5
law 17149
subst 17148 17136 0 17150 17146
subst 2411 17136 17131 17147 17151
mul0 59
law 17153
subst 17135 0 17131 17152 17154
mp 17132 17133 17155
* 430 6
= 17157 1
+ 82 69
* 430 5
+ 17160 430
= 17161 1
+ 83 69
+ 13975 430
= 17164 1
+ 59 5
* 17 17166
+ 69 17
* 112 17168
= 17169 335
= 1 15894
mulS 5 1
law 17172
refl 221
law 17174
subst 17171 221 17166 17173 17175
refl 17167
law 17177
subst 17170 17166 221 17176 17178
= 1 17169
+ 69 1
* 112 17181
+ 13975 335
= 17182 17183
spec 11635 59 11636
spec 17184 5 17185
subst 17180 17167 17163 17186 17178
subst 17165 17167 17126 17179 17187
= 17161 13110
refl 17159
law 17190
subst 17189 82 83 1545 17191
subst 17162 17163 17126 17188 17192
mulS 69 1
law 17194
subst 17158 17159 17126 17193 17195
intro 17196
gen 17197
mp 17129 17156 17198
gen 17199
gen 17200
mp 87 17124 17201
intro 17202
+ 112 17
* 17204 5
= 17205 1
* 1 18
* 5 17204
= 17208 1
+ 1528 64
+ 1541 2542
= 17211 1
+ 70 64
+ 148 2542
+ 148 1
= 17214 17215
spec 66 1 1545
spec 65 5 17217
refl 17213
law 17219
subst 17216 64 59 17218 17220
= 17211 15973
spec 65 17 17217
refl 17210
law 17224
subst 17222 1528 70 17223 17225
subst 17212 17213 77 17221 17226
* 5 113
+ 1541 59
= 17228 17229
spec 73 17 1553
spec 17230 5 17231
subst 17209 17210 77 17227 17232
* 17204 1
* 1 17204
= 17234 17235
spec 66 18 1545
spec 17236 1 17237
subst 17206 17207 77 17233 17238
gen 17239
gen 17240
gen 17241
mp 81 17203 17242
intro 17243
* 17 16098
+ 69 220
= 17245 17246
imp 72 17247
all 17248
* 5 13350
+ 59 17136
= 17250 17251
ind 72
* 17 13320
= 17254 1
= 69 1
+ 59 0
+ 69 0
= 17258 17181
refl 17257
law 17260
subst 17259 0 17136 17151 17261
= 1 17258
add0 59
law 17264
subst 17263 17257 59 17265 17261
subst 17256 17257 17251 17262 17266
= 17254 70
refl 17250
law 17269
subst 17268 13350 1 13354 17270
subst 17255 59 17251 17267 17271
mp 17252 17253 17272
* 112 16117
= 17274 1
* 17 9
* 112 16115
= 17277 1
+ 68 17
* 112 18
+ 17280 112
= 17281 1
+ 71 17
+ 430 148
+ 17284 112
= 17285 1
+ 70 17
+ 69 17287
+ 148 112
+ 430 17289
+ 430 1
= 17290 17291
mulS 17 1
law 17293
subst 15814 220 17287 17294 15816
refl 17288
law 17296
subst 17292 17287 220 17295 17297
+ 17284 1
+ 430 17215
= 17299 17300
+ 5638 5
+ 17302 1
+ 5638 8
= 17303 17304
all 17305
spec 23 69 1545
spec 17306 70 17307
spec 17301 17 17308
subst 17286 17288 17246 17298 17309
= 17281 1558
refl 17279
law 17312
subst 17311 68 71 1545 17313
subst 17282 17283 17246 17310 17314
mulS 17 8
law 17316
subst 17278 17279 17246 17315 17317
= 17274 335
refl 17245
law 17320
subst 17319 16098 9 16120 17321
subst 17275 17276 17246 17318 17322
intro 17323
gen 17324
mp 17249 17273 17325
gen 17326
gen 17327
mp 75 17244 17328
intro 17329
= 221 14836
imp 65 17331
all 17332
= 5587 48
ind 65
= 17136 1
* 0 5
= 1 17337
spec 49 1 1545
refl 48
law 17340
subst 17338 48 0 17339 17341
subst 17336 0 48 17342 17141
mp 17334 17335 17343
= 15894 1
= 17168 1
+ 64 5
= 1 7692
spec 62 1 1545
spec 61 5 17349
refl 14836
law 17351
subst 17348 14836 17347 17350 17352
= 17168 42
refl 17166
law 17355
subst 17354 59 64 1545 17356
subst 17346 17347 14836 17353 17357
subst 17345 17166 14836 17358 17173
intro 17359
gen 17360
mp 17333 17344 17361
gen 17362
mp 67 17330 17363
intro 17364
* 6 193
+ 221 193
= 17366 17367
imp 61 17368
all 17369
+ 5587 0
= 14959 17371
ind 61
= 14963 1
+ 17136 0
= 1 17375
add0 5587
law 17377
refl 17371
law 17379
subst 17376 17371 5587 17378 17380
subst 2411 5587 17371 17381 17144
subst 17374 0 17371 17382 14967
mp 17372 17373 17383
* 168 6
= 17385 1
+ 278 168
= 17387 1
+ 60 6
+ 69 5
+ 17390 168
= 17391 1
+ 60 5
s 17393
+ 17390 17
s 17395
= 17396 1
+ 17166 1
s 17398
+ 17168 5
s 17400
= 17401 1
+ 17166 193
+ 17168 6
= 17404 16349
refl 17403
law 17406
subst 17405 17166 221 17176 17407
= 1 17404
addS 17166 1
law 17410
subst 17409 17403 17399 17411 17407
subst 17402 17403 17367 17408 17412
= 17396 193
+ 17390 1
+ 17181 5
= 17415 17416
+ 523 1
+ 17291 5
= 17418 17419
all 17420
spec 29 59 1545
spec 17421 1 17422
spec 17417 5 17423
refl 17394
law 17425
subst 17414 17393 17398 17424 17426
subst 17397 17399 17367 17413 17427
addS 60 5
law 17429
subst 17392 17394 17367 17428 17430
= 17387 16353
subst 17432 58 60 1545 15084
subst 17388 17389 17367 17431 17433
mulS 6 1
law 17435
subst 17386 15082 17367 17434 17436
intro 17437
gen 17438
mp 17370 17384 17439
gen 17440
mp 63 17365 17441
intro 17442
* 51 193
= 17444 193
imp 56 17445
all 17446
* 51 0
= 17448 0
ind 56
mul0 51
law 17451
mp 17449 17450 17452
* 51 6
= 17454 1
+ 55 51
+ 244 51
= 17457 1
+ 55 0
s 17459
+ 244 0
s 17461
= 17462 1
s 55
= 245 193
refl 17464
law 17466
subst 17465 55 1 1545 17467
= 17462 193
add0 55
law 17470
refl 17460
law 17472
subst 17469 17459 55 17471 17473
subst 17463 17464 193 17468 17474
addS 55 0
law 17476
subst 17458 17460 193 17475 17477
mulS 51 1
law 17479
subst 17455 17456 193 17478 17480
intro 17481
gen 17482
mp 17447 17453 17483
mp 57 17443 17484
intro 17485
= 1540 1
+ 5587 1
+ 17136 5
= 17489 1
= 17489 13
refl 17488
law 17492
subst 17491 5587 0 17141 17493
subst 17490 2 1 17112 17494
mulS 1 0
law 17496
subst 17487 17488 1 17495 17497
gen 17498
mp 54 17486 17499
intro 17500
* 0 193
= 17502 0
imp 49 17503
all 17504
* 0 0
= 17506 0
ind 49
mul0 0
law 17509
mp 17507 17508 17510
* 0 6
= 17512 1
+ 48 0
+ 17337 0
= 17515 1
add0 48
law 17517
subst 17516 48 0 1545 17518
mulS 0 1
law 17520
subst 17513 17514 0 17519 17521
intro 17522
gen 17523
mp 17505 17511 17524
mp 50 17501 17525
intro 17526
= 113 25
imp 17528 6279
= 128 8
imp 17530 15827
all 17531
spec 40 17 1545
spec 17532 5 17533
spec 17529 1 17534
= 135 1
= 16406 1
spec 14 5 13346
subst 17537 13 8 17538 1545
subst 17536 42 8 17539 16442
mp 36 17535 17540
intro 17541
gen 17542
gen 17543
gen 17544
mp 47 17527 17545
intro 17546
+ 17 193
= 17548 16098
imp 17549 37
imp 38 17550
all 17551
= 13320 13350
imp 17553 104
ind 38
subst 17092 13350 1 13354 1545
subst 6140 13320 1 17556 16365
intro 17557
mp 17554 17555 17558
= 16401 9
inj 25 8
law 17561
+ 112 6
= 17563 1
subst 17564 16098 9 16120 1545
= 1 17563
addS 17 1
law 17567
refl 17548
law 17569
subst 17566 17548 16401 17568 17570
subst 16404 17548 9 17565 17571
mp 17560 17562 17572
mp 36 1545 17573
intro 17574
intro 17575
gen 17576
mp 17552 17559 17577
gen 17578
gen 17579
mp 41 17547 17580
intro 17581
+ 112 18
= 17583 1
+ 17204 5
= 17585 1
+ 10759 1
+ 17 112
+ 17588 1
= 17589 11479
spec 10708 17 10709
spec 17590 1 17591
= 17585 13
spec 1559 5 1560
refl 19
law 17595
subst 17593 18 10759 17594 17596
subst 17586 17587 31 17592 17597
= 1 17585
+ 17204 1
= 17600 11478
spec 11503 5 11504
spec 17601 1 17602
subst 17599 19 20 17603 17596
subst 17584 19 31 17598 17604
gen 17605
gen 17606
gen 17607
mp 35 17582 17608
intro 17609
+ 17 13
+ 135 17
= 1 17612
spec 11503 1 11504
spec 10707 5 17614
refl 26
law 17616
subst 17613 26 17611 17615 17617
= 17583 113
refl 20
law 17620
subst 17619 8 13 10999 17621
subst 17584 17611 26 17618 17622
subst 17586 20 26 17623 17603
gen 17624
gen 17625
gen 17626
mp 30 17610 17627
intro 17628
+ 18 193
+ 17 16098
= 17630 17631
imp 21 17632
all 17633
+ 8 0
+ 5 13350
= 17635 17636
ind 21
+ 18 0
= 17639 1
= 18 25
= 1 13320
refl 13350
law 17643
subst 17642 13350 1 13354 17644
refl 8
law 17646
subst 17641 1 13350 17645 17647
add0 8
law 17649
subst 17640 8 17636 17648 17650
mp 17637 17638 17651
+ 17204 6
= 17653 1
s 19
s 17585
= 17656 1
s 20
s 17583
= 17659 1
+ 17 9
+ 112 16115
= 17662 113
refl 17661
law 17664
subst 17663 9 16098 16123 17665
= 1 17662
addS 17 8
law 17668
subst 17667 17661 17658 17669 17665
subst 17660 17661 17631 17666 17670
= 17656 193
refl 17655
law 17673
subst 17672 19 20 1545 17674
subst 17657 17658 17631 17671 17675
addS 18 1
law 17677
subst 17654 17655 17631 17676 17678
intro 17679
gen 17680
mp 17634 17652 17681
gen 17682
gen 17683
mp 24 17629 17684
intro 17685
= 16098 13292
imp 14 17687
all 17688
= 13350 2
ind 14
+ 0 5
= 1 17692
refl 2
law 17694
subst 17693 2 1 17112 17695
subst 17090 1 2 17696 13354
mp 17690 17691 17697
s 13
= 1 13295
spec 11 1 1545
spec 10 5 17701
subst 17700 13292 17699 17702 13366
= 16115 193
refl 9
law 17705
subst 17704 8 13 1545 17706
subst 16116 17699 13292 17703 17707
subst 16361 9 13292 17708 16120
intro 17709
gen 17710
mp 17689 17698 17711
gen 17712
mp 16 17686 17713
intro 17714
+ 6 193
s 16098
= 17716 17717
imp 10 17718
all 17719
+ 193 0
= 17721 13351
ind 10
+ 6 0
= 17724 1
subst 16302 1 13350 17645 16324
add0 193
law 17727
subst 17725 193 13351 17726 17728
mp 17722 17723 17729
+ 168 6
= 17731 1
s 7
s 13298
= 17734 1
s 9
s 16115
= 17737 193
refl 17736
law 17739
subst 17738 9 16098 16123 17740
= 17734 193
refl 17733
law 17743
subst 17742 7 9 1545 17744
subst 17735 17736 17717 17741 17745
addS 6 1
law 17747
subst 17732 17733 17717 17746 17748
intro 17749
gen 17750
mp 17720 17730 17751
gen 17752
mp 12 17715 17753
intro 17754
+ 0 193
= 17756 193
imp 3 17757
all 17758
+ 0 0
= 17760 0
ind 3
add0 0
law 17763
mp 17761 17762 17764
+ 0 6
= 17766 1
s 2
s 17692
= 17769 193
refl 17768
law 17771
subst 17770 2 1 1545 17772
addS 0 1
law 17774
subst 17767 17768 193 17773 17775
intro 17776
gen 17777
mp 17759 17765 17778
mp 4 17755 17779"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 4
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 2
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 2 result9
    (link Peanis.Theory.pa target part9.rest 1 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n2) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ (n0 + (Nat.succ 0))) + n4) = (n1 + (Nat.succ 0))) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, ((((n1 + (Nat.succ 0)) + n4) = (n0 + (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, ((((((n1 + (Nat.succ 0)) + n4) = (n0 + (Nat.succ 0))) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (n0 + (Nat.succ 0))) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (n1 + (Nat.succ 0))) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n3) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((n0 + (Nat.succ 0)) * n2) = (n3 * (n1 + (Nat.succ 0)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n2) = n5))))))))))) → ((((∃ n4 : Nat, (((Nat.succ (n0 + (Nat.succ 0))) + n4) = (n1 + (Nat.succ 0)))) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((n1 + (Nat.succ 0)) + n4) = (n0 + (Nat.succ 0)))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, ((((n1 + (Nat.succ 0)) + n4) = (n0 + (Nat.succ 0))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (n0 + (Nat.succ 0)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (n1 + (Nat.succ 0)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n3) = n5))))))))))) → (((n0 + (Nat.succ 0)) * n2) = (n3 * (n1 + (Nat.succ 0)))))))))) :=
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
