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
  peanis_table% "v n0
z
= 0 1
bot
imp 2 3
v n1
* 5 5
+ 6 0
v n2
s 1
+ 8 9
= 7 10
imp 11 3
all 12
imp 13 3
s 10
+ 15 0
s 5
* 17 17
= 16 18
imp 19 3
all 20
imp 21 3
imp 22 3
imp 14 23
imp 24 3
+ 5 0
= 26 8
imp 27 3
all 28
imp 29 3
imp 25 30
all 31
imp 4 32
all 33"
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
* 51 1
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
= 1 0
imp 174 80
s 1
= 5 176
imp 177 80
all 178
imp 179 80
imp 175 180
all 181
imp 99 80
= 8 17
imp 184 80
all 185
imp 186 80
imp 183 187
all 188
all 189
imp 95 80
= 160 5
imp 192 80
all 193
imp 194 80
imp 191 195
imp 99 196
all 197
all 198
imp 164 99
all 200
all 201
= 7 17
imp 203 80
all 204
imp 205 80
imp 183 206
all 207
all 208
s 118
+ 210 1
= 211 103
imp 212 80
all 213
imp 214 80
+ 51 1
= 216 17
imp 217 80
all 218
imp 219 80
s 137
+ 221 1
= 222 139
imp 223 80
all 224
imp 225 80
imp 99 226
imp 220 227
imp 215 228
all 229
all 230
all 231
all 232
s 51
+ 234 1
= 235 5
imp 236 80
all 237
imp 238 80
* 5 5
= 7 240
imp 241 80
all 242
imp 243 80
imp 239 244
all 245
= 235 17
imp 247 80
all 248
imp 249 80
+ 240 1
= 251 17
imp 252 80
all 253
imp 254 80
* 6 6
= 160 256
imp 257 80
all 258
imp 259 80
imp 260 80
imp 255 261
imp 262 80
imp 263 206
imp 250 264
all 265
all 266
= 7 159
imp 268 80
all 269
imp 270 80
hyp
spec 201 1 272
spec 200 5 273
+ 5 51
+ 17 51
= 276 1
+ 51 5
= 1 159
= 159 1
= 25 42
spec 15 5 272
spec 281 51 282
= 1 276
+ 5 0
s 285
+ 17 0
s 287
= 288 176
add0 5
law 290
refl 286
law 292
subst 289 285 5 291 293
addS 5 0
law 295
subst 277 286 6 294 296
refl 275
law 298
subst 284 275 6 297 299
subst 280 275 278 283 300
refl 6
law 302
subst 279 6 278 301 303
subst 277 278 6 304 283
= 251 276
imp 306 80
all 307
imp 308 80
s 276
+ 310 1
= 311 256
imp 312 80
all 313
imp 314 80
imp 315 80
imp 309 316
imp 317 80
= 235 276
imp 319 80
all 320
imp 321 80
+ 103 51
= 235 323
imp 324 80
all 325
imp 326 80
= 251 323
imp 328 80
all 329
imp 330 80
s 323
+ 332 1
= 333 256
imp 334 80
all 335
imp 336 80
imp 337 80
imp 331 338
imp 339 80
= 7 323
imp 341 80
all 342
imp 343 80
imp 340 344
imp 327 345
spec 266 275 272
spec 346 1 347
= 235 234
imp 349 80
all 350
imp 351 80
imp 239 239
imp 352 353
imp 99 239
imp 250 355
all 356
spec 116 234 272
spec 357 234 358
spec 354 275 359
= 234 234
= 234 1
imp 362 239
spec 101 234 272
spec 363 234 364
refl 234
law 366
mp 361 365 367
mp 352 360 368
= 160 276
imp 370 80
all 371
imp 372 80
= 235 159
imp 374 80
all 375
imp 376 80
s 103
= 235 378
imp 379 80
all 380
imp 381 80
+ 378 1
= 383 5
imp 384 80
all 385
imp 386 80
imp 387 239
imp 382 388
spec 357 6 358
spec 389 275 390
= 216 5
imp 392 80
all 393
imp 394 80
= 235 6
imp 396 80
all 397
imp 398 80
imp 395 399
spec 166 51 272
spec 400 5 401
= 0 5
imp 403 80
= 2 17
imp 405 80
all 406
imp 407 80
= 0 1
imp 409 80
imp 410 395
imp 88 411
spec 198 0 272
spec 412 5 413
spec 88 5 272
mp 408 414 415
= 5 0
refl 0
law 418
subst 174 0 5 272 419
mp 417 272 420
intro 421
mp 404 416 422
mp 220 402 423
mp 377 391 424
= 6 275
imp 280 387
spec 101 6 272
spec 427 275 428
subst 284 275 278 283 299
subst 280 278 275 430 301
mp 426 429 431
mp 373 425 432
mp 322 369 433
mp 322 348 434
mp 318 435 272
subst 195 275 6 305 436
mp 271 274 437
intro 438
gen 439
intro 440
gen 441
intro 442
imp 112 80
= 7 103
imp 445 80
all 446
imp 447 80
imp 444 448
spec 208 5 272
spec 449 1 450
= 160 17
imp 452 80
all 453
imp 454 80
spec 172 5 272
* 17 17
+ 457 1
= 458 17
imp 459 80
all 460
imp 461 80
= 160 457
imp 463 80
all 464
imp 465 80
* 103 103
= 383 467
imp 468 80
all 469
imp 470 80
+ 467 1
= 472 5
imp 473 80
all 474
imp 475 80
imp 476 387
imp 471 477
= 211 17
imp 479 80
all 480
imp 481 80
= 211 5
imp 483 80
all 484
imp 485 80
imp 99 486
imp 482 487
all 488
spec 116 6 272
spec 489 240 490
spec 478 5 491
spec 245 5 272
mp 250 493 272
mp 466 492 494
= 458 240
imp 496 80
all 497
imp 498 80
= 472 457
imp 500 80
all 501
imp 502 80
= 458 5
imp 504 80
all 505
imp 506 80
imp 507 476
imp 503 508
* 118 118
+ 510 1
= 511 17
imp 512 80
all 513
imp 514 80
= 511 5
imp 516 80
all 517
imp 518 80
imp 99 519
imp 515 520
all 521
* 1 1
spec 116 240 272
spec 522 523 524
spec 509 5 525
= 472 66
imp 527 80
all 528
imp 529 80
imp 112 530
imp 108 531
v n5
+ 533 1
= 534 103
imp 535 80
all 536
imp 537 80
* 533 17
+ 539 1
= 540 139
imp 541 80
all 542
imp 543 80
imp 99 544
imp 538 545
all 546
all 547
spec 148 5 272
spec 548 1 549
spec 146 5 550
spec 532 1 551
mp 99 552 272
mp 99 553 272
mp 499 526 554
mp 255 272 272
intro 556
intro 557
mp 262 272 558
intro 559
dne 560
mp 255 555 561
mp 462 495 562
mp 455 456 563
intro 564
mp 183 451 565
intro 566
intro 567
gen 568
gen 569
mp 267 443 570
intro 571
* 51 5
s 573
+ 574 1
= 575 240
imp 576 80
all 577
imp 578 80
= 7 574
imp 580 80
all 581
imp 582 80
* 51 17
s 584
= 160 585
imp 586 80
all 587
imp 588 80
+ 585 1
= 590 5
imp 591 80
all 592
imp 593 80
imp 594 195
imp 589 595
= 383 17
imp 597 80
all 598
imp 599 80
imp 99 387
imp 600 601
all 602
s 52
spec 116 176 272
spec 603 604 605
spec 596 523 606
= 176 604
= 6 1
imp 609 195
spec 101 176 272
spec 610 604 611
= 1 574
= 574 1
+ 1 51
spec 15 1 272
spec 14 51 616
= 1 275
= 275 1
+ 1 0
s 620
= 286 176
add0 1
law 623
refl 621
law 625
subst 622 620 1 624 626
addS 1 0
law 628
subst 619 621 176 627 629
refl 615
law 631
subst 618 615 176 630 632
= 574 176
spec 53 1 272
refl 604
law 636
subst 634 52 1 635 637
subst 614 176 615 633 638
subst 614 615 216 617 639
subst 613 604 216 640 637
subst 609 615 216 617 633
subst 609 216 604 641 642
mp 608 612 643
mp 583 607 644
= 251 240
imp 646 80
all 647
imp 648 80
= 590 457
imp 650 80
all 651
imp 652 80
imp 507 594
imp 653 654
* 51 103
s 656
+ 657 1
= 658 17
imp 659 80
all 660
imp 661 80
= 658 5
imp 663 80
all 664
imp 665 80
imp 99 666
imp 662 667
all 668
spec 116 604 272
spec 669 523 670
spec 655 523 671
= 590 66
imp 673 80
all 674
imp 675 80
imp 99 676
imp 220 677
imp 250 678
= 235 103
imp 680 80
all 681
imp 682 80
= 590 139
imp 684 80
all 685
imp 686 80
imp 99 687
imp 220 688
imp 683 689
all 690
all 691
spec 232 51 272
spec 692 1 693
spec 691 1 694
spec 679 1 695
mp 239 696 272
= 216 234
imp 698 80
all 699
imp 700 80
imp 239 395
imp 701 702
imp 99 395
imp 220 704
all 705
spec 116 51 272
spec 706 234 707
spec 703 1 708
spec 93 51 272
mp 701 709 710
mp 239 711 272
mp 395 697 712
spec 83 1 272
mp 83 713 714
mp 579 672 715
= 523 523
= 240 1
imp 718 507
spec 101 523 272
spec 719 523 720
refl 523
law 722
mp 717 721 723
mp 649 716 724
mp 579 645 725
intro 726
gen 727
mp 246 572 728
intro 729
* 210 17
+ 731 1
= 732 139
imp 733 80
all 734
imp 735 80
= 222 731
imp 737 80
all 738
imp 739 80
* 533 103
s 741
+ 742 1
s 533
* 744 103
= 743 745
imp 746 80
all 747
imp 748 80
+ 745 1
= 750 5
imp 751 80
all 752
imp 753 80
= 743 5
imp 755 80
all 756
imp 757 80
imp 754 758
imp 749 759
v n6
* 761 118
s 762
+ 763 1
= 764 17
imp 765 80
all 766
imp 767 80
= 764 5
imp 769 80
all 770
imp 771 80
imp 99 772
imp 768 773
all 774
* 378 5
s 139
spec 116 777 272
spec 775 776 778
spec 760 67 779
+ 137 51
+ 781 1
= 782 731
imp 783 80
all 784
imp 785 80
= 222 781
imp 787 80
all 788
imp 789 80
+ 741 51
= 743 791
imp 792 80
all 793
imp 794 80
+ 791 1
= 796 5
imp 797 80
all 798
imp 799 80
imp 800 758
imp 795 801
+ 139 51
spec 775 803 778
spec 802 776 804
= 777 803
= 221 1
imp 807 758
spec 101 777 272
spec 808 803 809
* 5 103
+ 51 811
= 1 781
= 781 1
+ 811 51
* 17 118
+ 816 1
+ 1 816
= 817 818
spec 15 811 272
spec 819 51 820
= 781 615
* 118 1
* 1 118
= 823 824
spec 63 103 272
spec 825 5 826
refl 803
law 828
subst 822 139 811 827 829
subst 814 815 812 821 830
subst 813 803 812 831 829
s 811
+ 816 51
= 1 834
= 834 1
+ 811 0
s 837
+ 816 0
s 839
= 840 176
add0 811
law 842
refl 838
law 844
subst 841 837 811 843 845
addS 811 0
law 847
subst 836 838 833 846 848
refl 815
law 850
subst 835 815 833 849 851
= 221 176
refl 777
law 854
subst 853 139 811 827 855
subst 807 833 815 852 856
subst 807 815 812 821 857
subst 807 812 803 832 858
mp 806 810 859
mp 790 805 860
+ 137 17
+ 862 1
= 863 731
imp 864 80
all 865
imp 866 80
= 782 862
imp 868 80
all 869
imp 870 80
+ 741 103
= 796 872
imp 873 80
all 874
imp 875 80
+ 872 1
= 877 5
imp 878 80
all 879
imp 880 80
imp 881 800
imp 876 882
+ 762 51
+ 884 1
= 885 17
imp 886 80
all 887
imp 888 80
= 885 5
imp 890 80
all 891
imp 892 80
imp 99 893
imp 889 894
all 895
+ 139 5
spec 116 803 272
spec 896 897 898
spec 883 776 899
= 138 137
imp 901 80
all 902
imp 903 80
+ 741 1
= 905 741
imp 906 80
all 907
imp 908 80
+ 741 5
= 796 910
imp 911 80
all 912
imp 913 80
imp 395 914
imp 909 915
+ 762 1
= 917 762
imp 918 80
all 919
imp 920 80
+ 762 17
+ 922 1
+ 762 5
= 923 924
imp 925 80
all 926
imp 927 80
imp 99 928
imp 921 929
all 930
v n7
* 932 533
+ 933 1
= 934 103
imp 935 80
all 936
imp 937 80
+ 933 17
+ 939 1
= 940 126
imp 941 80
all 942
imp 943 80
imp 99 944
imp 938 945
all 946
all 947
spec 135 139 272
spec 948 139 949
spec 931 51 950
spec 916 5 951
spec 83 139 272
mp 904 952 953
mp 220 954 272
mp 871 900 955
= 897 776
= 862 1
imp 958 881
spec 101 897 272
spec 959 776 960
+ 5 811
= 1 731
= 731 1
+ 51 103
* 965 5
+ 51 118
* 967 17
= 968 1
+ 573 139
+ 584 137
= 971 1
+ 5 139
+ 17 137
= 974 25
refl 973
law 976
subst 975 139 811 827 977
+ 1 137
= 971 979
spec 53 5 272
refl 970
law 982
subst 980 573 5 981 983
subst 972 973 962 978 984
* 967 1
+ 52 823
= 986 987
* 278 1
+ 52 56
= 989 990
all 991
spec 77 51 272
spec 992 103 993
spec 988 5 994
subst 969 970 962 985 995
* 1 17
= 731 997
= 210 1
+ 1 118
= 119 1000
spec 15 103 272
spec 1001 51 1002
+ 118 51
= 1 1004
= 1004 1
+ 103 0
s 1007
+ 118 0
s 1009
= 1010 176
add0 103
law 1012
refl 1008
law 1014
subst 1011 1007 103 1013 1015
addS 103 0
law 1017
subst 1006 1008 378 1016 1018
refl 323
law 1020
subst 1005 323 378 1019 1021
subst 999 323 965 1003 1022
refl 776
law 1024
subst 998 378 965 1023 1025
subst 964 966 962 996 1026
subst 963 776 962 1027 1025
+ 811 5
spec 819 5 820
= 862 42
refl 897
law 1032
subst 1031 139 811 827 1033
subst 958 1029 962 1030 1034
subst 958 962 776 1028 1035
mp 957 961 1036
mp 867 956 1037
mp 786 861 1038
mp 740 780 1039
+ 744 1
= 1041 118
imp 1042 80
all 1043
imp 1044 80
* 118 5
= 750 1046
imp 1047 80
all 1048
imp 1049 80
imp 112 1050
imp 1045 1051
s 761
+ 1053 1
= 1054 533
imp 1055 80
all 1056
imp 1057 80
* 1053 17
+ 1059 1
* 533 5
= 1060 1061
imp 1062 80
all 1063
imp 1064 80
imp 99 1065
imp 1058 1066
all 1067
s 932
+ 1069 1
= 1070 103
imp 1071 80
all 1072
imp 1073 80
* 1069 17
+ 1075 1
= 1076 139
imp 1077 80
all 1078
imp 1079 80
imp 99 1080
imp 1074 1081
all 1082
all 1083
spec 148 378 272
spec 1084 17 1085
spec 1068 5 1086
spec 1052 1 1087
mp 215 1088 272
mp 99 1089 272
mp 736 1040 1090
intro 1091
intro 1092
intro 1093
gen 1094
gen 1095
gen 1096
gen 1097
mp 233 730 1098
intro 1099
= 1 5
imp 1101 80
spec 198 1 272
spec 197 5 1103
= 8 103
imp 1105 80
all 1106
imp 1107 80
imp 444 1108
spec 189 5 272
spec 1109 1 1110
mp 183 1111 272
mp 187 1104 1112
= 17 1
imp 1114 112
spec 101 5 272
spec 1115 1 1116
refl 1
law 1118
subst 1101 1 5 272 1119
mp 95 1117 1120
mp 99 272 1121
intro 1122
mp 1102 1113 1123
intro 1124
gen 1125
gen 1126
mp 209 1100 1127
intro 1128
+ 276 1
= 1130 275
imp 1131 80
all 1132
imp 1133 80
+ 118 5
+ 1135 1
= 1136 18
imp 1137 80
all 1138
imp 1139 80
= 119 17
imp 1141 80
all 1142
imp 1143 80
imp 1140 1144
all 1145
spec 157 5 272
spec 1146 1 1147
spec 155 51 1148
= 160 275
imp 1150 80
all 1151
imp 1152 80
= 1130 159
imp 1154 80
all 1155
imp 1156 80
+ 323 1
= 1158 378
imp 1159 80
all 1160
imp 1161 80
= 1158 5
imp 1163 80
all 1164
imp 1165 80
imp 387 1166
imp 1162 1167
+ 1004 1
= 1169 17
imp 1170 80
all 1171
imp 1172 80
= 1169 5
imp 1174 80
all 1175
imp 1176 80
imp 99 1177
imp 1173 1178
all 1179
spec 116 275 272
spec 1180 6 1181
spec 1168 615 1182
= 275 6
imp 277 1166
spec 101 275 272
spec 1185 6 1186
mp 1184 1187 305
mp 1157 1183 1188
= 7 275
imp 1190 80
all 1191
imp 1192 80
= 383 159
imp 1194 80
all 1195
imp 1196 80
imp 195 387
imp 1197 1198
spec 489 176 490
spec 1199 615 1200
mp 164 1201 272
= 176 615
spec 610 615 611
subst 618 615 216 617 632
subst 609 216 615 1205 642
mp 1203 1204 1206
mp 1193 1202 1207
mp 1153 1189 1208
mp 1134 1149 1209
intro 1210
gen 1211
gen 1212
mp 202 1129 1213
intro 1214
spec 181 1 272
mp 175 1216 272
spec 213 1 272
+ 210 5
= 1219 1
= 1 103
= 1 124
refl 126
law 1223
subst 1222 126 17 272 1224
refl 17
law 1226
subst 1221 17 126 1225 1227
= 1219 119
= 1 17
refl 5
law 1231
subst 1230 5 176 272 1232
+ 1 103
+ 51 1234
+ 103 176
+ 118 6
= 1 1237
= 1237 1
+ 103 216
+ 118 278
= 1241 1
+ 51 104
+ 51 1135
= 1244 216
spec 1001 1 1002
refl 1243
law 1247
subst 1245 104 1234 1246 1248
+ 118 216
+ 51 119
= 1250 1251
+ 533 8
+ 5 534
= 1253 1254
all 1255
spec 34 103 272
spec 1256 51 1257
spec 1252 1 1258
subst 1242 1243 1235 1249 1259
= 1237 119
refl 1236
law 1262
subst 1261 176 216 642 1263
subst 1239 1240 1235 1260 1264
subst 1238 1236 1235 1265 1263
+ 965 1
+ 967 5
= 1268 1
+ 967 1
= 1270 1251
+ 278 1
+ 51 8
= 1272 1273
all 1274
spec 23 51 272
spec 1275 103 1276
spec 1271 1 1277
subst 1269 1243 1235 1249 1278
= 1219 13
refl 383
law 1281
subst 1280 378 965 1023 1282
subst 1220 1267 1235 1279 1283
subst 1220 1235 1236 1266 1284
subst 1229 176 5 1233 1285
subst 1220 126 17 1228 1286
mp 597 1218 1287
intro 1288
mp 215 272 1289
intro 1290
gen 1291
mp 179 1217 1292
intro 1293
dne 1294
mp 600 272 1295
intro 1296
= 103 1
= 103 104
subst 1101 1 0 272 1119
= 1 1007
add0 17
law 1302
refl 287
law 1304
subst 1301 287 17 1303 1305
subst 1299 0 1 1300 1306
subst 1298 25 5 272 1307
mp 37 272 1308
intro 1309
dne 1310
mp 600 272 1311
intro 1312
mp 175 1297 1313
intro 1314
dne 1315
mp 600 272 1316
intro 1317
gen 1318
mp 98 272 1319
intro 1320
dne 1321
intro 1322
intro 1323
gen 1324
gen 1325
mp 199 1215 1326
intro 1327
imp 195 80
= 8 159
imp 1330 80
all 1331
imp 1332 80
imp 1329 1333
all 1334
imp 189 1335
all 1336
imp 88 80
= 8 0
imp 1339 80
all 1340
imp 1341 80
imp 1338 1342
all 1343
ind 189
spec 88 1 272
mp 88 272 1346
intro 1347
dne 1348
intro 1349
gen 1350
mp 1344 1345 1351
= 25 378
imp 1353 80
all 1354
imp 1355 80
= 8 210
imp 1357 80
all 1358
imp 1359 80
spec 166 1 272
spec 165 17 1361
= 119 5
imp 1363 80
all 1364
imp 1365 80
imp 1366 80
= 8 118
imp 1368 80
all 1369
imp 1370 80
imp 1367 1371
spec 1372 1 272
= 211 6
imp 1374 80
all 1375
imp 1376 80
imp 1366 1377
spec 166 17 272
spec 1378 1 1379
mp 112 1380 272
subst 486 176 5 1233 1381
mp 600 272 1382
intro 1383
mp 444 1373 1384
mp 1108 1362 1385
subst 1360 176 5 1233 1386
mp 1356 272 1387
intro 1388
gen 1389
mp 179 1217 1390
intro 1391
dne 1392
mp 1333 272 1393
intro 1394
= 8 378
imp 1396 80
all 1397
imp 1398 80
spec 88 6 272
subst 1399 0 1 1300 1400
mp 1333 272 1401
intro 1402
mp 175 1395 1403
intro 1404
dne 1405
intro 1406
gen 1407
intro 1408
gen 1409
mp 1337 1352 1410
mp 190 1328 1411
intro 1412
= 176 0
imp 1414 80
= 6 176
imp 1416 80
all 1417
imp 1418 80
imp 1415 1419
imp 181 1420
all 1421
= 0 0
imp 1423 80
= 0 176
imp 1425 80
all 1426
imp 1427 80
imp 1424 1428
ind 181
mp 1423 272 419
intro 1431
dne 1432
intro 1433
mp 1429 1430 1434
= 176 176
spec 1417 1 272
refl 176
law 1438
mp 1436 1437 1439
intro 1440
intro 1441
intro 1442
gen 1443
mp 1422 1435 1444
mp 182 1413 1445
intro 1446
nz 1
law 1448
+ 5 176
= 1450 285
+ 1 6
= 1452 620
= 6 0
imp 1453 1454
+ 1 159
= 1456 13
= 159 5
imp 1457 1458
all 1459
spec 46 176 272
spec 1460 0 1461
spec 1455 5 1462
+ 17 6
= 1464 1
+ 159 5
= 1466 1
= 1 287
refl 285
law 1469
subst 1468 285 5 291 1470
subst 1467 5 285 1471 272
+ 51 13
= 1 1466
+ 51 17
+ 1475 5
= 1476 1
+ 51 18
= 1478 216
spec 281 1 282
refl 1273
law 1481
subst 1479 8 13 1480 1482
+ 1475 1
+ 51 25
= 1484 1485
spec 1275 5 1276
spec 1486 1 1487
subst 1477 1273 1473 1483 1488
= 1466 13
refl 7
law 1491
subst 1490 6 278 301 1492
subst 1467 1272 1473 1489 1493
subst 1474 7 1473 1494 1492
+ 5 216
+ 17 278
= 1497 1
+ 17 216
= 1499 1485
+ 103 8
+ 5 104
= 1501 1502
all 1503
spec 34 5 272
spec 1504 51 1505
spec 1500 1 1506
subst 1498 1273 1473 1483 1507
= 1464 25
refl 1450
law 1510
subst 1509 176 216 642 1511
subst 1465 1496 1473 1508 1512
subst 1465 1473 7 1495 1513
subst 1465 7 285 1472 1514
mp 1451 1463 1515
mp 1414 1449 1516
mp 80 272 1517
intro 1518
gen 1519
mp 170 272 1520
intro 1521
dne 1522
intro 1523
gen 1524
mp 173 1447 1525
intro 1526
spec 1195 1 272
+ 378 5
= 1529 176
= 1 126
refl 25
law 1532
subst 1531 25 5 272 1533
subst 1230 5 25 1534 1232
= 1529 1
+ 51 42
s 25
s 126
= 1 1539
= 1539 1
+ 42 51
+ 5 103
+ 1543 51
= 1544 1
+ 1 1475
= 1496 1273
spec 34 1 272
spec 33 51 1548
spec 1547 17 1549
+ 1 276
+ 5 323
= 1552 8
= 104 1234
spec 15 17 272
spec 1554 51 1555
refl 1551
law 1557
subst 1553 276 1475 1556 1558
+ 1543 1
= 1560 1502
spec 23 1 272
spec 22 17 1562
spec 1561 51 1563
subst 1545 1551 1546 1559 1564
subst 1545 1546 1537 1550 1565
s 42
= 1 1544
+ 42 0
s 1569
+ 1543 0
s 1571
= 1572 176
add0 42
law 1574
refl 1570
law 1576
subst 1573 1569 42 1575 1577
addS 42 0
law 1579
subst 1545 1570 1567 1578 1580
refl 1542
law 1582
subst 1568 1542 1567 1581 1583
= 1539 176
spec 1554 1 1555
refl 1538
law 1587
subst 1585 25 42 1586 1588
subst 1541 1567 1542 1584 1589
subst 1541 1542 1537 1566 1590
subst 1540 1538 1537 1591 1588
+ 965 5
= 1593 1
+ 51 126
= 1595 216
refl 1485
law 1597
subst 1596 25 42 1586 1598
= 1267 1243
spec 1275 17 1276
spec 1600 1 1601
subst 1594 1485 1537 1599 1602
= 1529 13
= 378 1
= 1 323
= 323 1
= 1008 176
refl 288
law 1609
subst 1608 287 17 1303 1610
addS 17 0
law 1612
subst 1607 288 159 1611 1613
refl 276
law 1615
subst 1606 276 159 1614 1616
subst 1605 276 1475 1556 1617
refl 160
law 1619
subst 1604 159 1475 1618 1620
subst 1536 1484 1537 1603 1621
subst 1536 1537 1538 1592 1622
subst 1530 25 5 1535 1623
mp 161 1528 1624
intro 1625
mp 1197 272 1626
intro 1627
gen 1628
mp 98 272 1629
intro 1630
dne 1631
intro 1632
gen 1633
gen 1634
mp 167 1527 1635
intro 1636
spec 121 1 272
+ 104 5
= 1639 18
= 1136 104
= 1135 103
imp 1641 1642
+ 533 17
+ 1644 1
= 1645 8
= 1644 5
imp 1646 1647
all 1648
spec 40 104 272
spec 1649 17 1650
spec 1643 5 1651
+ 1135 17
= 1653 1
+ 1 1543
+ 124 5
= 1 1656
= 1656 1
+ 17 118
+ 1659 5
= 1660 1
+ 5 1234
spec 1504 1 1505
spec 32 103 1663
+ 17 1135
= 1665 25
refl 1502
law 1667
subst 1666 104 1234 1246 1668
+ 1659 1
+ 17 119
= 1670 1671
= 150 1501
all 1673
spec 23 5 272
spec 1674 103 1675
spec 1672 1 1676
subst 1661 1502 1662 1669 1677
subst 1661 1662 1655 1664 1678
= 1656 13
spec 1001 5 1002
refl 150
law 1682
subst 1680 126 1543 1681 1683
subst 1658 1560 1655 1679 1684
subst 1657 150 1655 1685 1683
+ 1234 5
+ 5 118
+ 1688 17
= 1689 1
+ 1 126
+ 5 124
= 1692 8
refl 1691
law 1694
subst 1693 126 1543 1681 1695
+ 1688 1
+ 5 119
= 1697 1698
spec 22 103 1562
spec 1699 5 1700
subst 1690 1691 1655 1696 1701
= 1653 42
refl 1639
law 1704
subst 1703 104 1234 1246 1705
subst 1654 1687 1655 1702 1706
subst 1654 1655 150 1686 1707
subst 1654 150 18 272 1708
mp 1640 1652 1709
mp 105 1638 1710
intro 1711
mp 123 272 1712
intro 1713
gen 1714
mp 153 272 1715
intro 1716
dne 1717
intro 1718
gen 1719
gen 1720
gen 1721
mp 158 1637 1722
intro 1723
= 905 137
imp 1725 80
all 1726
imp 1727 80
= 917 741
imp 1729 80
all 1730
imp 1731 80
+ 811 823
+ 741 1733
= 1734 137
spec 1730 1733 272
+ 816 61
+ 762 1737
* 1 103
= 1738 1739
+ 533 5
= 1 533
+ 761 17
= 1 1743
refl 1741
law 1745
subst 1744 1741 118 272 1746
refl 118
law 1748
subst 1742 118 1741 1747 1749
* 1743 5
+ 816 1751
+ 762 1752
* 1743 1
= 1753 1754
= 1 1135
refl 104
law 1757
subst 1756 104 17 272 1758
subst 1221 17 104 1759 1227
= 1753 1
* 1 533
* 103 533
+ 811 1763
+ 1762 1764
+ 61 1765
* 1741 104
* 1743 1135
= 1 1768
= 1768 1
+ 5 533
* 1771 1234
+ 17 761
* 1773 1688
= 1774 1
+ 61 811
+ 1762 1763
+ 1776 1777
* 5 17
+ 1779 816
* 5 761
* 118 761
+ 1781 1782
+ 1780 1783
= 1784 1
+ 811 1777
+ 61 1786
+ 816 1783
+ 1779 1788
+ 1779 1
= 1789 1790
+ 1781 1
+ 816 1792
+ 1781 817
= 1793 1794
+ 1763 8
+ 1763 1
+ 5 1797
= 1796 1798
all 1799
spec 34 811 272
spec 1800 1762 1801
spec 1795 1763 1802
refl 1787
law 1804
subst 1791 1786 1765 1803 1805
+ 1780 1
+ 1779 817
= 1807 1808
* 17 103
+ 1810 5
+ 1811 1
+ 1810 8
= 1812 1813
all 1814
spec 23 61 272
spec 1815 811 1816
spec 1809 1777 1817
subst 1785 1787 1766 1806 1818
* 5 1234
* 533 1234
+ 1820 1821
* 17 1688
* 761 1688
+ 1823 1824
= 1825 1
+ 1776 1821
+ 1780 1824
= 1828 1807
= 1824 1
* 533 1
+ 1831 741
* 761 5
+ 1833 762
= 1834 1
+ 1762 741
+ 1781 762
= 1837 1792
* 761 1
* 1 761
= 1839 1840
spec 63 533 272
spec 1841 103 1842
refl 1836
law 1844
subst 1838 741 1763 1843 1845
+ 1 762
= 1834 1847
spec 1841 1 1842
refl 1832
law 1850
subst 1848 1831 1762 1849 1851
subst 1835 1836 1777 1846 1852
* 761 8
+ 1833 1839
= 1854 1855
* 932 8
* 932 5
* 932 1
+ 1858 1859
= 1857 1860
all 1861
spec 71 533 272
spec 1862 1 1863
spec 1856 103 1864
subst 1830 1832 1777 1853 1865
refl 1827
law 1867
subst 1829 1821 1777 1866 1868
+ 1 1824
= 1825 1870
= 1823 1
+ 56 811
+ 66 816
= 1874 818
= 67 997
spec 63 5 272
spec 1876 1 1877
refl 1873
law 1879
subst 1875 56 61 1878 1880
* 103 8
* 103 1
+ 139 1883
= 1882 1884
all 1885
spec 71 5 272
spec 1886 1 1887
spec 69 103 1888
subst 1872 1873 1776 1881 1889
refl 1822
law 1891
subst 1871 1820 1776 1890 1892
subst 1826 1827 1778 1869 1893
* 1773 1
+ 67 1839
= 1895 1896
* 126 1
+ 1883 56
= 1898 1899
all 1900
spec 77 5 272
spec 1901 533 1902
spec 1897 1234 1903
subst 1775 1822 1778 1894 1904
subst 1775 1778 1766 1819 1905
* 1771 104
* 1773 1135
= 1908 1895
refl 1907
law 1910
subst 1909 104 1234 1246 1911
* 1 1135
= 1768 1913
+ 761 1
+ 1 761
= 1915 1916
spec 15 533 272
spec 1917 5 1918
refl 1767
law 1920
subst 1914 1741 1771 1919 1921
subst 1770 1907 1772 1912 1922
subst 1770 1772 1766 1906 1923
subst 1769 1767 1766 1924 1921
+ 1762 811
+ 61 1926
+ 1763 1927
+ 1781 816
+ 1779 1929
+ 1782 1930
= 1931 1
+ 1763 1926
+ 61 1933
+ 1782 1929
+ 1779 1935
= 1936 1790
= 1935 1
+ 1763 811
+ 1762 1939
+ 1782 816
+ 1781 1941
= 1942 1792
+ 1782 1
+ 1 1782
= 1944 1945
spec 15 1763 272
spec 1946 811 1947
refl 1940
law 1949
subst 1943 1939 1764 1948 1950
+ 1782 1792
+ 1781 1944
= 1952 1953
* 533 932
+ 1955 8
+ 1955 1
+ 5 1957
= 1956 1958
all 1959
spec 34 1763 272
spec 1960 1762 1961
spec 1954 811 1962
subst 1938 1940 1765 1951 1963
refl 1934
law 1965
subst 1937 1933 1765 1964 1966
+ 1782 1790
+ 1779 1944
= 1968 1969
spec 1960 61 1961
spec 1970 1926 1971
subst 1932 1934 1766 1967 1972
* 1741 1
+ 811 1974
+ 1763 1975
+ 1782 1752
= 1977 1944
= 1752 1
+ 61 1762
+ 811 1980
+ 1779 1781
+ 816 1982
= 1983 1
+ 811 1762
+ 61 1985
+ 816 1781
+ 1779 1987
= 1988 1790
spec 819 1762 820
refl 1986
law 1991
subst 1989 1985 1926 1990 1992
+ 816 1790
= 1994 1808
spec 1800 61 1801
spec 1995 1762 1996
subst 1984 1986 1927 1993 1997
= 1752 817
= 1751 1
* 1771 1
* 1773 5
= 2002 1
+ 56 1831
+ 66 1833
= 2005 1
+ 61 1831
+ 1779 1833
= 2008 1790
refl 2007
law 2010
subst 2009 1831 1762 1849 2011
+ 1 1833
= 2005 2013
refl 2004
law 2015
subst 2014 56 61 1878 2016
subst 2006 2007 1980 2012 2017
spec 1897 1 1903
subst 2003 2004 1980 2018 2019
= 1751 61
refl 1974
law 2022
subst 2021 1741 1771 1919 2023
subst 2000 2001 1980 2020 2024
refl 1975
law 2026
subst 1999 1974 1980 2025 2027
subst 1979 1981 1927 1998 2028
refl 1976
law 2030
subst 1978 1975 1927 2029 2031
+ 1 1752
= 1753 2033
+ 741 1975
refl 2035
law 2036
subst 2034 741 1763 1843 2037
subst 1761 1976 1928 2032 2038
subst 1761 1928 1766 1973 2039
subst 1761 1766 1767 1925 2040
subst 1755 104 17 1760 2041
subst 1740 1741 118 1750 2042
mp 1735 1736 2043
intro 2044
mp 1732 272 2045
intro 2046
gen 2047
mp 107 272 2048
intro 2049
dne 2050
mp 1728 272 2051
intro 2052
gen 2053
mp 122 272 2054
intro 2055
dne 2056
intro 2057
intro 2058
gen 2059
gen 2060
gen 2061
gen 2062
mp 149 1724 2063
intro 2064
+ 533 103
+ 2066 1
= 2067 124
imp 2068 80
all 2069
imp 2070 80
+ 761 118
+ 2072 1
= 2073 2066
imp 2074 80
all 2075
imp 2076 80
+ 2066 8
= 2078 124
spec 2075 8 272
+ 2072 18
= 2081 1234
+ 1743 1
= 2081 2083
= 2081 1
+ 103 533
+ 5 2086
+ 1 2087
+ 1741 104
+ 1743 1135
= 1 2090
= 2090 1
+ 1771 1234
+ 1773 1688
= 2094 1
+ 1 2086
+ 5 2096
spec 32 2086 1663
+ 533 1234
+ 5 2099
+ 761 1688
+ 17 2101
= 2102 25
= 2101 1
+ 1 2066
+ 5 2072
= 2106 8
spec 1917 103 1918
refl 2105
law 2109
subst 2107 2066 2086 2108 2110
+ 761 8
+ 5 1915
= 2112 2113
+ 932 8
+ 932 1
+ 5 2116
= 2115 2117
all 2118
spec 34 533 272
spec 2119 1 2120
spec 2114 103 2121
subst 2104 2105 2096 2111 2122
refl 2100
law 2124
subst 2103 2099 2096 2123 2125
+ 1773 1
+ 17 1915
= 2127 2128
spec 1674 533 1675
spec 2129 1234 2130
subst 2095 2100 2097 2126 2131
subst 2095 2097 2088 2098 2132
+ 1771 104
+ 1773 1135
= 2135 2127
refl 2134
law 2137
subst 2136 104 1234 1246 2138
+ 1 1135
= 2090 2140
refl 2089
law 2142
subst 2141 1741 1771 1919 2143
subst 2092 2134 2093 2139 2144
subst 2092 2093 2088 2133 2145
subst 2091 2089 2088 2146 2143
+ 2086 13
+ 118 761
+ 5 17
+ 2149 2150
= 2151 1
+ 1 1771
+ 103 2153
+ 5 1773
+ 118 2155
= 2156 1
+ 103 1771
+ 1 2158
+ 118 1773
+ 5 2160
= 2161 8
+ 118 25
= 2163 1671
spec 1256 5 1257
spec 2164 533 2165
refl 2159
law 2167
subst 2162 2158 2087 2166 2168
+ 118 8
= 2170 1698
spec 1256 1 1257
spec 2171 1771 2172
subst 2157 2159 2088 2169 2173
+ 533 13
+ 103 2175
+ 761 2150
+ 118 2177
= 2178 119
= 2177 1
+ 1 1741
+ 5 1743
= 2182 8
refl 2181
law 2184
subst 2183 1741 1771 1919 2185
spec 2114 5 2121
subst 2180 2181 2153 2186 2187
refl 2176
law 2189
subst 2179 2175 2153 2188 2190
+ 2149 1
+ 118 1915
= 2192 2193
+ 1741 1
= 2195 1253
all 2196
spec 23 103 272
spec 2197 533 2198
spec 2194 13 2199
subst 2152 2176 2154 2191 2200
subst 2152 2154 2088 2174 2201
+ 2086 8
+ 2149 18
= 2204 2192
refl 2203
law 2206
subst 2205 8 13 1480 2207
+ 1 18
= 2081 2209
refl 2078
law 2211
subst 2210 2066 2086 2108 2212
subst 2085 2203 2148 2208 2213
subst 2085 2148 2088 2202 2214
subst 2085 2088 2089 2147 2215
subst 2084 104 17 1760 2216
subst 2082 1741 118 1750 2217
mp 2079 2080 2218
intro 2219
mp 2077 272 2220
intro 2221
gen 2222
mp 107 272 2223
intro 2224
dne 2225
mp 2071 272 2226
intro 2227
gen 2228
mp 122 272 2229
intro 2230
dne 2231
intro 2232
intro 2233
gen 2234
gen 2235
gen 2236
gen 2237
mp 136 2065 2238
intro 2239
= 2170 17
spec 536 8 272
+ 533 18
= 2243 1
= 2243 13
= 1 118
= 1 1644
refl 1135
law 2248
subst 2247 1135 103 272 2249
refl 103
law 2251
subst 2246 103 1135 2250 2252
+ 1 1688
+ 1644 5
= 1 2255
= 2255 1
+ 17 533
+ 2258 5
= 2259 1
+ 5 1000
spec 32 118 1663
+ 17 1741
= 2263 25
+ 1 533
= 534 2265
spec 15 118 272
spec 2266 1 2267
refl 1698
law 2269
subst 2264 119 1000 2268 2270
+ 2258 1
+ 17 534
= 2272 2273
spec 1674 118 1675
spec 2274 1 2275
subst 2260 1698 2261 2271 2276
subst 2260 2261 2254 2262 2277
= 2255 13
spec 2266 5 2267
refl 1136
law 2281
subst 2279 1135 1688 2280 2282
subst 2257 1697 2254 2278 2283
subst 2256 1136 2254 2284 2282
+ 118 13
+ 533 2150
= 2287 1
+ 5 1644
= 2289 8
refl 2140
law 2291
subst 2290 1135 1688 2280 2292
all 2114
spec 34 118 272
spec 2294 1 2295
spec 1255 5 2296
subst 2288 2140 2254 2293 2297
= 2243 534
refl 2170
law 2300
subst 2299 8 13 1480 2301
subst 2244 2286 2254 2298 2302
subst 2244 2254 1136 2285 2303
subst 2245 1135 103 2253 2304
subst 2244 104 17 1760 2305
mp 2241 2242 2306
intro 2307
mp 538 272 2308
intro 2309
gen 2310
mp 107 272 2311
intro 2312
dne 2313
mp 1144 272 2314
intro 2315
gen 2316
mp 107 272 2317
intro 2318
dne 2319
intro 2320
intro 2321
gen 2322
gen 2323
gen 2324
mp 117 2240 2325
intro 2326
= 285 1
spec 97 0 272
= 287 1
subst 2330 5 1 272 291
mp 2328 2329 2331
intro 2332
intro 2333
gen 2334
gen 2335
mp 102 2327 2336
intro 2337
= 615 176
spec 91 51 272
= 1 6
subst 2341 176 216 642 1439
subst 619 216 176 2342 617
mp 2339 2340 2343
intro 2344
gen 2345
mp 94 2338 2346
intro 2347
spec 86 1 272
spec 3 1 272
mp 3 2349 2350
intro 2351
gen 2352
mp 89 2348 2353
intro 2354
= 620 1
spec 81 0 272
mp 2356 2357 624
intro 2358
gen 2359
mp 84 2355 2360
intro 2361
+ 103 17
* 2363 5
= 2364 1
* 1 18
* 5 2363
= 2367 1
+ 997 61
+ 811 1779
= 2370 1
+ 67 61
+ 139 1779
+ 139 1
= 2373 2374
spec 63 1 272
spec 62 5 2376
refl 2372
law 2378
subst 2375 61 56 2377 2379
+ 1 1779
= 2370 2381
spec 62 17 2376
refl 2369
law 2384
subst 2382 997 67 2383 2385
subst 2371 2372 74 2380 2386
* 5 104
+ 811 56
= 2388 2389
spec 71 1 272
spec 70 17 2391
spec 2390 5 2392
subst 2368 2369 74 2387 2393
* 2363 1
* 1 2363
= 2395 2396
spec 63 18 272
spec 2397 1 2398
subst 2365 2366 74 2394 2399
gen 2400
gen 2401
gen 2402
mp 78 2362 2403
intro 2404
* 17 1450
* 17 176
+ 66 2407
= 2406 2408
imp 69 2409
all 2410
* 5 620
* 5 0
+ 56 2413
= 2412 2414
ind 69
* 17 285
= 2417 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 2421 2422
* 17 0
= 1 2424
mul0 5
law 2426
refl 2413
law 2428
subst 2425 2413 0 2427 2429
refl 2420
law 2431
subst 2423 0 2413 2430 2432
= 1 2421
add0 56
law 2435
subst 2434 2420 56 2436 2432
subst 2419 2420 2414 2433 2437
= 2417 67
refl 2412
law 2440
subst 2439 620 1 624 2441
subst 2418 56 2414 2438 2442
mp 2415 2416 2443
* 103 1464
= 2445 1
* 17 9
s 18
* 103 2448
= 2449 1
+ 65 17
* 103 18
+ 2452 103
= 2453 1
+ 68 17
* 103 17
+ 2456 139
+ 2457 103
= 2458 1
+ 67 17
+ 66 2460
+ 139 103
+ 2456 2462
+ 2456 1
= 2463 2464
* 103 6
= 1 2466
mulS 17 1
law 2468
refl 2407
law 2470
subst 2467 2407 2460 2469 2471
refl 2461
law 2473
subst 2465 2460 2407 2472 2474
+ 2457 1
+ 2456 2374
= 2476 2477
* 118 103
+ 2479 5
+ 2480 1
+ 2479 8
= 2481 2482
all 2483
spec 23 66 272
spec 2484 67 2485
spec 2478 17 2486
subst 2459 2461 2408 2475 2487
= 2453 1234
refl 2451
law 2490
subst 2489 65 68 272 2491
subst 2454 2455 2408 2488 2492
mulS 17 8
law 2494
subst 2450 2451 2408 2493 2495
= 2445 1883
addS 5 1
law 2498
refl 2406
law 2500
subst 2497 1450 9 2499 2501
subst 2446 2447 2408 2496 2502
intro 2503
gen 2504
mp 2411 2444 2505
gen 2506
gen 2507
mp 72 2405 2508
intro 2509
* 5 176
* 176 5
= 2511 2512
imp 62 2513
all 2514
* 1 0
= 2516 48
ind 62
= 2413 1
* 0 5
= 1 2520
spec 49 1 272
refl 48
law 2523
subst 2521 48 0 2522 2524
mul0 1
law 2526
subst 2519 0 48 2525 2527
mp 2517 2518 2528
* 17 6
= 2530 1
+ 56 5
+ 66 17
= 2533 1
+ 61 5
* 6 17
= 1 2536
spec 59 1 272
spec 58 5 2538
refl 2512
law 2540
subst 2537 2512 2535 2539 2541
= 2533 42
refl 2532
law 2544
subst 2543 56 61 272 2545
subst 2534 2535 2512 2542 2546
mulS 5 1
law 2548
subst 2531 2532 2512 2547 2549
intro 2550
gen 2551
mp 2515 2529 2552
gen 2553
mp 64 2510 2554
intro 2555
* 6 176
+ 2511 176
= 2557 2558
imp 58 2559
all 2560
* 176 0
+ 2516 0
= 2562 2563
ind 58
* 6 0
= 2566 1
+ 2413 0
= 1 2568
add0 2516
law 2570
refl 2563
law 2572
subst 2569 2563 2516 2571 2573
= 1 2413
refl 2516
law 2576
subst 2575 2516 0 2527 2577
subst 409 2516 2563 2574 2578
mul0 176
law 2580
subst 2567 0 2563 2579 2581
mp 2564 2565 2582
* 159 6
= 2584 1
+ 55 6
* 159 5
+ 2587 159
= 2588 1
+ 57 6
+ 66 5
+ 2591 159
= 2592 1
+ 57 5
s 2594
+ 2591 17
s 2596
= 2597 1
+ 2532 1
s 2599
+ 2533 5
s 2601
= 2602 1
+ 2532 176
+ 2533 6
= 2605 1452
= 1 2530
refl 2511
law 2608
subst 2607 2511 2532 2549 2609
refl 2604
law 2611
subst 2606 2532 2511 2610 2612
= 1 2605
addS 2532 1
law 2615
subst 2614 2604 2600 2616 2612
subst 2603 2604 2558 2613 2617
= 2597 176
+ 2591 1
+ 2422 5
= 2620 2621
+ 2456 5
+ 2623 1
+ 2464 5
= 2624 2625
all 2626
spec 29 56 272
spec 2627 1 2628
spec 2622 5 2629
refl 2595
law 2631
subst 2619 2594 2599 2630 2632
subst 2598 2600 2558 2618 2633
addS 57 5
law 2635
subst 2593 2595 2558 2634 2636
= 2588 1456
refl 2586
law 2639
subst 2638 55 57 272 2640
subst 2589 2590 2558 2637 2641
mulS 6 1
law 2643
subst 2585 2586 2558 2642 2644
intro 2645
gen 2646
mp 2561 2583 2647
gen 2648
mp 60 2556 2649
intro 2650
* 51 176
= 2652 176
imp 53 2653
all 2654
* 51 0
= 2656 0
ind 53
mul0 51
law 2659
mp 2657 2658 2660
* 51 6
= 2662 1
+ 52 51
+ 573 51
= 2665 1
+ 52 0
s 2667
+ 573 0
s 2669
= 2670 1
subst 634 52 1 272 637
= 2670 176
add0 52
law 2674
refl 2668
law 2676
subst 2673 2667 52 2675 2677
subst 2671 604 176 2672 2678
addS 52 0
law 2680
subst 2666 2668 176 2679 2681
mulS 51 1
law 2683
subst 2663 2664 176 2682 2684
intro 2685
gen 2686
mp 2655 2661 2687
mp 54 2651 2688
intro 2689
* 0 176
= 2691 0
imp 49 2692
all 2693
* 0 0
= 2695 0
ind 49
mul0 0
law 2698
mp 2696 2697 2699
* 0 6
= 2701 1
+ 48 0
+ 2520 0
= 2704 1
add0 48
law 2706
subst 2705 48 0 272 2707
mulS 0 1
law 2709
subst 2702 2703 0 2708 2710
intro 2711
gen 2712
mp 2694 2700 2713
mp 50 2690 2714
intro 2715
= 104 25
= 103 17
imp 2717 2718
= 119 8
= 118 5
imp 2720 2721
all 2722
spec 40 17 272
spec 2723 5 2724
spec 2719 1 2725
= 126 1
= 1543 1
spec 14 5 616
subst 2728 13 8 2729 272
subst 2727 42 8 2730 1586
mp 36 2726 2731
intro 2732
gen 2733
gen 2734
gen 2735
mp 47 2716 2736
intro 2737
+ 17 176
= 2739 1450
imp 2740 37
imp 38 2741
all 2742
= 285 620
imp 2744 95
ind 38
subst 2330 620 1 624 272
subst 1114 285 1 2747 1471
intro 2748
mp 2745 2746 2749
= 1538 9
inj 25 8
law 2752
+ 103 6
= 2754 1
subst 2755 1450 9 2499 272
= 1 2754
addS 17 1
law 2758
refl 2739
law 2760
subst 2757 2739 1538 2759 2761
subst 1541 2739 9 2756 2762
mp 2751 2753 2763
mp 36 272 2764
intro 2765
intro 2766
gen 2767
mp 2743 2750 2768
gen 2769
gen 2770
mp 41 2738 2771
intro 2772
+ 103 18
= 2774 1
+ 2363 5
= 2776 1
+ 2150 1
+ 17 103
+ 2779 1
+ 17 104
= 2780 2781
spec 1674 17 1675
spec 2782 1 2783
= 2776 13
spec 1554 5 1555
refl 19
law 2787
subst 2785 18 2150 2786 2788
subst 2777 2778 31 2784 2789
= 1 2776
+ 2363 1
+ 103 25
= 2792 2793
= 1136 2170
all 2795
spec 23 17 272
spec 2796 5 2797
spec 2794 1 2798
subst 2791 19 20 2799 2788
subst 2775 19 31 2790 2800
gen 2801
gen 2802
gen 2803
mp 35 2773 2804
intro 2805
+ 17 13
+ 126 17
= 1 2808
spec 2796 1 2797
spec 1673 5 2810
refl 26
law 2812
subst 2809 26 2807 2811 2813
= 2774 104
refl 20
law 2816
subst 2815 8 13 1480 2817
subst 2775 2807 26 2814 2818
subst 2777 20 26 2819 2799
gen 2820
gen 2821
gen 2822
mp 30 2806 2823
intro 2824
+ 18 176
+ 17 1450
= 2826 2827
imp 21 2828
all 2829
+ 8 0
+ 5 620
= 2831 2832
ind 21
+ 18 0
= 2835 1
= 18 25
= 1 285
refl 620
law 2839
subst 2838 620 1 624 2840
refl 8
law 2842
subst 2837 1 620 2841 2843
add0 8
law 2845
subst 2836 8 2832 2844 2846
mp 2833 2834 2847
+ 2363 6
= 2849 1
s 19
s 2776
= 2852 1
s 20
s 2774
= 2855 1
+ 17 9
+ 103 2448
= 2858 104
= 1 1464
subst 2860 1450 9 2499 1511
refl 2857
law 2862
subst 2859 9 1450 2861 2863
= 1 2858
addS 17 8
law 2866
subst 2865 2857 2854 2867 2863
subst 2856 2857 2827 2864 2868
= 2852 176
refl 2851
law 2871
subst 2870 19 20 272 2872
subst 2853 2854 2827 2869 2873
addS 18 1
law 2875
subst 2850 2851 2827 2874 2876
intro 2877
gen 2878
mp 2830 2848 2879
gen 2880
gen 2881
mp 24 2825 2882
intro 2883
+ 176 5
= 1450 2885
imp 14 2886
all 2887
= 620 2
ind 14
+ 0 5
= 1 2891
refl 2
law 2893
subst 2892 2 1 2350 2894
subst 2328 1 2 2895 624
mp 2889 2890 2896
= 2448 1
s 13
+ 6 17
= 1 2900
spec 11 1 272
spec 10 5 2902
refl 2885
law 2904
subst 2901 2885 2899 2903 2905
= 2448 176
refl 9
law 2908
subst 2907 8 13 272 2909
subst 2898 2899 2885 2906 2910
subst 1465 9 2885 2911 2499
intro 2912
gen 2913
mp 2888 2897 2914
gen 2915
mp 16 2884 2916
intro 2917
+ 6 176
s 1450
= 2919 2920
imp 10 2921
all 2922
+ 176 0
= 2924 621
ind 10
+ 6 0
= 2927 1
subst 1416 1 620 2841 1439
add0 176
law 2930
subst 2928 176 621 2929 2931
mp 2925 2926 2932
+ 159 6
= 2934 1
s 7
s 1466
= 2937 1
s 9
s 2448
= 2940 176
refl 2939
law 2942
subst 2941 9 1450 2861 2943
= 2937 176
refl 2936
law 2946
subst 2945 7 9 272 2947
subst 2938 2939 2920 2944 2948
addS 6 1
law 2950
subst 2935 2936 2920 2949 2951
intro 2952
gen 2953
mp 2923 2933 2954
gen 2955
mp 12 2918 2956
intro 2957
+ 0 176
= 2959 176
imp 3 2960
all 2961
+ 0 0
= 2963 0
ind 3
add0 0
law 2966
mp 2964 2965 2967
+ 0 6
= 2969 1
s 2
s 2891
= 2972 176
refl 2971
law 2974
subst 2973 2 1 272 2975
addS 0 1
law 2977
subst 2970 2971 176 2976 2978
intro 2979
gen 2980
mp 2962 2968 2981
mp 4 2958 2982"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 10 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (((n0 = 0) → False) → (∀ n1 : Nat, (((((∀ n2 : Nat, ((((n1 * n1) + n2) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (n0 + (Nat.succ 0))) + n2) = ((Nat.succ n1) * (Nat.succ n1))) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((n0 = 0) → False) → (∀ n1 : Nat, (((∃ n2 : Nat, (((n1 * n1) + n2) = (n0 + (Nat.succ 0)))) ∧ (∃ n2 : Nat, (((Nat.succ (n0 + (Nat.succ 0))) + n2) = ((Nat.succ n1) * (Nat.succ n1))))) → (∃ n2 : Nat, ((n1 + n2) = n0)))))) :=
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
