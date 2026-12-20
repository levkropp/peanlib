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
  peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n2
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
= 4 11
imp 12 7
all 13
imp 14 7
+ 1 3
v n3
v n4
+ 17 18
= 16 19
imp 20 7
all 21
imp 22 7
+ 1 11
+ 5 17
= 24 25
imp 23 26
+ 19 3
= 28 1
imp 29 7
all 30
imp 31 7
= 11 0
imp 32 33
imp 34 7
imp 27 35
imp 36 7
= 17 0
= 3 0
imp 38 39
= 16 18
imp 41 7
all 42
imp 43 7
s 11
+ 45 3
v n5
= 46 47
imp 48 7
all 49
imp 50 7
* 18 11
+ 52 3
= 53 5
imp 54 7
imp 51 55
imp 56 7
imp 57 7
all 58
imp 59 7
imp 44 60
imp 61 7
imp 40 62
imp 63 7
= 46 17
imp 65 7
all 66
imp 67 7
imp 64 68
imp 37 69
all 70
all 71
imp 15 72
imp 10 73
all 74
all 75"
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
= 8 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 2 5
imp 88 83
all 89
imp 90 83
all 91
= 8 6
imp 93 83
all 94
imp 95 83
all 96
= 5 1
= 25 5
imp 99 83
all 100
imp 101 83
imp 98 102
all 103
all 104
v n3
+ 106 1
= 107 17
imp 108 83
all 109
imp 110 83
= 107 5
imp 112 83
all 113
imp 114 83
imp 102 115
imp 111 116
all 117
all 118
all 119
v n4
+ 121 1
= 122 106
imp 123 83
all 124
imp 125 83
+ 121 17
+ 127 1
+ 106 5
= 128 129
imp 130 83
all 131
imp 132 83
imp 102 133
imp 126 134
all 135
all 136
all 137
all 138
* 121 17
+ 140 1
* 106 5
= 141 142
imp 143 83
all 144
imp 145 83
imp 102 146
imp 126 147
all 148
all 149
all 150
all 151
s 17
+ 153 1
= 154 6
imp 155 83
all 156
imp 157 83
imp 102 158
all 159
all 160
= 7 5
imp 162 83
all 163
imp 164 83
imp 165 83
all 166
= 154 5
imp 168 83
all 169
imp 170 83
imp 98 83
imp 171 172
all 173
all 174
= 1 0
imp 176 83
s 1
= 5 178
imp 179 83
all 180
imp 181 83
imp 177 182
all 183
imp 102 83
= 8 17
imp 186 83
all 187
imp 188 83
imp 185 189
all 190
all 191
imp 172 171
imp 102 193
all 194
all 195
imp 189 98
imp 102 197
all 198
all 199
= 7 17
imp 201 83
all 202
imp 203 83
imp 185 204
all 205
all 206
s 51
+ 208 1
= 209 17
imp 210 83
all 211
imp 212 83
= 209 5
imp 214 83
all 215
imp 216 83
+ 5 17
+ 218 1
= 219 69
imp 220 83
all 221
imp 222 83
imp 217 223
imp 213 224
all 225
all 226
+ 51 1
= 228 5
imp 229 83
all 230
imp 231 83
imp 232 182
all 233
= 228 6
imp 235 83
all 236
imp 237 83
all 238
s 106
= 7 240
imp 241 83
all 242
imp 243 83
* 240 1
+ 245 5
= 246 17
imp 247 83
all 248
imp 249 83
imp 250 83
imp 244 251
imp 252 83
imp 253 83
all 254
imp 255 83
all 256
all 257
= 7 106
imp 259 83
all 260
imp 261 83
+ 69 1
= 263 106
imp 264 83
imp 262 265
imp 266 83
imp 267 83
all 268
imp 269 83
imp 270 83
all 271
imp 272 83
imp 232 273
all 274
all 275
= 17 0
= 1 106
imp 277 278
= 228 106
imp 280 83
all 281
imp 282 83
* 106 1
+ 284 5
= 285 121
imp 286 83
all 287
imp 288 83
imp 289 83
imp 262 290
imp 291 83
imp 283 292
imp 293 83
imp 279 294
imp 295 83
imp 267 296
all 297
all 298
all 299
all 300
= 5 0
= 1 17
imp 302 303
= 228 17
imp 305 83
all 306
imp 307 83
+ 70 5
= 309 106
imp 310 83
all 311
imp 312 83
imp 313 83
imp 204 314
imp 315 83
imp 308 316
imp 317 83
imp 304 318
imp 319 83
imp 320 83
all 321
imp 322 83
all 323
all 324
s 121
+ 326 1
v n5
s 328
= 327 329
imp 330 83
all 331
imp 332 83
* 326 5
+ 334 106
= 335 328
* 326 1
+ 337 17
= 338 328
imp 339 189
imp 336 340
imp 333 341
all 342
all 343
all 344
all 345
all 346
all 347
+ 240 1
= 349 328
imp 350 83
all 351
imp 352 83
* 121 106
+ 354 17
= 355 328
imp 356 83
imp 353 357
imp 358 83
= 7 328
imp 360 83
all 361
imp 362 83
* 121 5
+ 364 1
= 365 328
imp 366 83
imp 363 367
imp 368 83
= 106 5
= 17 1
imp 371 83
imp 370 372
imp 373 83
imp 369 374
imp 359 375
all 376
all 377
all 378
all 379
all 380
all 381
imp 277 302
= 7 121
imp 384 83
all 385
imp 386 83
* 106 17
+ 388 1
= 389 121
imp 390 83
imp 387 391
imp 392 83
imp 393 83
all 394
imp 395 83
imp 283 396
imp 397 83
imp 383 398
imp 399 83
imp 296 267
imp 400 401
imp 283 402
all 403
all 404
all 405
all 406
imp 296 264
imp 400 408
all 409
all 410
all 411
all 412
imp 302 176
imp 308 270
imp 415 83
imp 414 416
imp 417 83
all 265
imp 419 83
imp 418 420
all 421
all 422
all 423
imp 115 83
= 122 5
imp 426 83
all 427
imp 428 83
imp 429 83
imp 430 387
hyp
spec 206 17 432
spec 431 1 433
= 154 17
imp 435 83
all 436
imp 437 83
spec 166 5 432
+ 106 121
+ 440 1
= 441 17
imp 442 83
all 443
imp 444 83
= 154 440
imp 446 83
all 447
imp 448 83
+ 121 328
= 349 450
imp 451 83
all 452
imp 453 83
+ 450 1
= 455 5
imp 456 83
all 457
imp 458 83
= 349 5
imp 460 83
all 461
imp 462 83
imp 459 463
imp 454 464
= 327 17
imp 466 83
all 467
imp 468 83
= 327 5
imp 470 83
all 471
imp 472 83
imp 102 473
imp 469 474
all 475
+ 17 106
spec 119 6 432
spec 476 477 478
spec 465 5 479
= 6 477
= 153 1
imp 482 463
spec 104 6 432
spec 483 477 484
+ 51 5
= 228 440
imp 487 83
all 488
imp 489 83
= 486 477
imp 490 491
= 441 51
imp 493 83
all 494
imp 495 83
imp 496 302
imp 497 83
imp 492 498
mp 492 432 432
intro 500
intro 501
mp 499 432 502
intro 503
dne 504
= 107 440
imp 506 83
all 507
imp 508 83
= 228 121
imp 510 83
all 511
imp 512 83
imp 429 232
imp 513 514
imp 102 232
imp 308 516
all 517
spec 119 51 432
spec 518 17 519
spec 515 477 520
= 209 106
imp 522 83
all 523
imp 524 83
= 228 208
imp 526 83
all 527
imp 528 83
imp 217 232
imp 529 530
spec 518 208 519
spec 531 17 532
spec 96 51 432
mp 529 533 534
mp 525 535 432
mp 283 521 536
= 477 477
spec 507 106 432
refl 477
law 540
mp 538 539 541
intro 542
mp 509 537 543
mp 490 505 544
+ 5 51
= 25 42
spec 15 5 432
spec 547 51 548
+ 17 51
= 1 550
= 550 1
+ 5 0
s 553
+ 17 0
s 555
= 556 178
add0 5
law 558
refl 554
law 560
subst 557 553 5 559 561
addS 5 0
law 563
subst 552 554 6 562 564
refl 546
law 566
subst 551 546 6 565 567
subst 482 546 486 549 568
subst 482 486 477 545 569
mp 481 485 570
mp 449 480 571
+ 354 1
= 573 17
imp 574 83
all 575
imp 576 83
= 441 354
imp 578 83
all 579
imp 580 83
* 328 121
= 455 582
imp 583 83
all 584
imp 585 83
+ 582 1
= 587 5
imp 588 83
all 589
imp 590 83
imp 591 459
imp 586 592
v n6
+ 328 594
+ 595 1
= 596 17
imp 597 83
all 598
imp 599 83
= 596 5
imp 601 83
all 602
imp 603 83
imp 102 604
imp 600 605
all 606
spec 119 477 432
spec 607 388 608
spec 593 5 609
= 209 121
imp 611 83
all 612
imp 613 83
= 209 328
imp 615 83
all 616
imp 617 83
+ 5 328
+ 619 1
* 328 5
= 620 621
imp 622 83
all 623
imp 624 83
imp 217 625
imp 618 626
spec 226 106 432
spec 627 17 628
mp 614 629 432
mp 525 630 432
mp 581 610 631
= 365 17
imp 633 83
all 634
imp 635 83
= 573 364
imp 637 83
all 638
imp 639 83
* 328 17
= 587 641
imp 642 83
all 643
imp 644 83
+ 641 1
= 646 5
imp 647 83
all 648
imp 649 83
imp 650 591
imp 645 651
* 594 328
+ 653 1
= 654 17
imp 655 83
all 656
imp 657 83
= 654 5
imp 659 83
all 660
imp 661 83
imp 102 662
imp 658 663
all 664
spec 119 388 432
spec 665 284 666
spec 652 5 667
= 122 121
imp 669 83
all 670
imp 671 83
+ 328 1
= 673 328
imp 674 83
all 675
imp 676 83
= 587 621
imp 678 83
all 679
imp 680 83
imp 429 681
imp 677 682
+ 594 1
= 684 594
imp 685 83
all 686
imp 687 83
* 594 17
+ 689 1
* 594 5
= 690 691
imp 692 83
all 693
imp 694 83
imp 102 695
imp 688 696
all 697
v n7
+ 699 1
= 700 106
imp 701 83
all 702
imp 703 83
* 699 17
+ 705 1
= 706 142
imp 707 83
all 708
imp 709 83
imp 102 710
imp 704 711
all 712
all 713
spec 151 106 432
spec 714 106 715
spec 698 17 716
spec 683 1 717
spec 86 106 432
mp 672 718 719
mp 115 720 432
mp 640 668 721
= 106 0
imp 723 176
imp 363 634
imp 725 83
imp 726 83
all 727
imp 728 83
imp 513 729
imp 730 83
imp 724 731
imp 732 83
= 121 0
imp 734 176
= 228 328
imp 736 83
all 737
imp 738 83
= 7 594
imp 740 83
all 741
imp 742 83
+ 621 1
= 744 106
imp 745 83
imp 743 746
imp 747 83
imp 748 83
all 749
imp 750 83
imp 739 751
imp 752 83
imp 735 753
imp 754 83
all 746
imp 756 83
imp 755 757
= 263 121
imp 759 83
imp 262 760
imp 761 83
imp 762 83
all 763
imp 764 83
imp 308 765
imp 766 83
imp 414 767
imp 768 83
all 760
imp 770 83
imp 769 771
all 772
spec 423 5 432
spec 773 106 774
spec 758 1 775
mp 733 776 432
mp 636 722 777
mp 577 632 778
mp 445 572 779
mp 438 439 780
intro 781
mp 425 434 782
intro 783
intro 784
gen 785
gen 786
intro 787
intro 788
gen 789
gen 790
intro 791
imp 296 83
all 793
= 1 121
imp 302 795
= 309 328
imp 797 83
all 798
imp 799 83
imp 800 83
imp 204 801
imp 802 83
imp 308 803
imp 804 83
imp 796 805
imp 806 83
imp 807 83
all 808
imp 809 83
spec 324 17 432
spec 810 5 811
all 391
imp 813 83
spec 391 1 432
imp 723 277
= 573 328
imp 817 83
imp 363 818
imp 819 83
imp 820 83
all 821
imp 822 83
imp 513 823
imp 824 83
imp 816 825
imp 826 83
imp 723 795
* 121 1
+ 829 5
= 830 328
imp 831 83
all 832
imp 833 83
imp 834 83
imp 387 835
imp 836 83
imp 513 837
imp 838 83
imp 828 839
imp 840 83
imp 841 390
imp 827 842
imp 734 302
= 646 594
imp 845 83
imp 743 846
imp 847 83
imp 848 83
all 849
imp 850 83
imp 739 851
imp 852 83
imp 844 853
imp 854 83
= 1 328
imp 734 856
* 328 1
+ 858 5
= 859 594
imp 860 83
all 861
imp 862 83
imp 863 83
imp 363 864
imp 865 83
imp 739 866
imp 867 83
imp 857 868
imp 869 83
imp 870 366
imp 855 871
all 872
= 389 699
imp 874 83
imp 387 875
imp 876 83
imp 877 83
all 878
imp 879 83
imp 283 880
imp 881 83
imp 383 882
imp 883 83
= 1 594
imp 277 885
= 285 699
imp 887 83
all 888
imp 889 83
imp 890 83
imp 262 891
imp 892 83
imp 283 893
imp 894 83
imp 886 895
imp 896 83
= 263 594
imp 897 898
imp 884 899
all 900
all 901
spec 412 106 432
spec 902 17 903
spec 873 5 904
spec 843 1 905
mp 400 906 432
mp 296 907 432
mp 264 815 908
intro 909
mp 814 432 910
intro 911
gen 912
mp 794 812 913
intro 914
dne 915
intro 916
gen 917
gen 918
gen 919
mp 424 792 920
intro 921
imp 277 83
imp 841 393
imp 827 924
imp 513 925
imp 870 369
imp 855 927
imp 739 928
all 929
imp 898 83
imp 262 931
imp 932 83
imp 897 933
imp 884 934
imp 283 935
all 936
all 937
spec 406 106 432
spec 938 17 939
spec 930 5 940
spec 926 1 941
= 0 17
imp 943 83
= 2 106
imp 945 83
all 946
imp 947 83
= 0 1
imp 949 83
imp 950 232
imp 91 951
spec 195 0 432
spec 952 17 953
spec 91 17 432
mp 948 954 955
refl 0
law 957
subst 176 0 17 432 958
mp 277 432 959
intro 960
mp 944 956 961
mp 283 942 962
mp 400 963 432
mp 296 964 432
mp 264 432 432
intro 966
intro 967
mp 266 965 968
intro 969
dne 970
mp 264 432 971
intro 972
+ 388 5
= 974 1
mp 279 432 432
intro 976
intro 977
mp 295 432 978
intro 979
dne 980
mp 277 981 432
spec 3 1 432
= 974 13
= 388 1
* 0 5
spec 49 5 432
* 1 17
= 388 988
refl 69
law 990
subst 989 17 0 432 991
subst 985 986 0 987 992
refl 263
law 994
subst 984 69 0 993 995
subst 975 2 1 983 996
subst 975 1 106 982 997
mp 264 432 998
intro 999
mp 923 973 1000
intro 1001
dne 1002
intro 1003
intro 1004
gen 1005
gen 1006
gen 1007
gen 1008
mp 413 922 1009
intro 1010
mp 397 432 432
intro 1012
intro 1013
mp 399 432 1014
intro 1015
dne 1016
mp 283 1017 432
= 154 121
imp 1019 83
all 1020
imp 1021 83
= 974 121
imp 1023 83
imp 1022 1024
imp 1025 83
+ 829 17
= 1027 328
imp 1028 83
all 1029
imp 1030 83
imp 1031 83
imp 1022 1032
imp 1033 83
imp 353 1029
imp 1035 83
= 587 594
imp 1037 83
imp 743 1038
imp 1039 83
= 106 1
= 5 17
imp 1042 83
imp 1041 1043
= 154 328
imp 1045 83
all 1046
imp 1047 83
+ 354 5
= 1049 328
imp 1050 83
imp 1048 1051
imp 1052 83
= 349 594
imp 1054 83
all 1055
imp 1056 83
+ 582 17
= 1058 594
imp 1059 83
imp 1057 1060
imp 1061 83
= 744 594
imp 1063 83
imp 743 1064
imp 1065 83
= 121 5
imp 1067 372
imp 1068 83
imp 1066 1069
imp 1062 1070
= 327 699
imp 1072 83
all 1073
imp 1074 83
+ 653 106
= 1076 699
imp 1077 83
imp 1075 1078
imp 1079 83
= 7 699
imp 1081 83
all 1082
imp 1083 83
+ 691 1
= 1085 699
imp 1086 83
imp 1084 1087
imp 1088 83
= 328 5
imp 1041 83
imp 1090 1091
imp 1092 83
imp 1089 1093
imp 1080 1094
all 1095
v n8
= 349 1097
imp 1098 83
all 1099
imp 1100 83
* 699 594
+ 1102 17
= 1103 1097
imp 1104 83
imp 1101 1105
imp 1106 83
= 7 1097
imp 1108 83
all 1109
imp 1110 83
* 699 5
+ 1112 1
= 1113 1097
imp 1114 83
imp 1111 1115
imp 1116 83
= 594 5
imp 1118 372
imp 1119 83
imp 1117 1120
imp 1107 1121
all 1122
all 1123
v n9
= 349 1125
imp 1126 83
all 1127
imp 1128 83
* 1097 106
+ 1130 17
= 1131 1125
imp 1132 83
imp 1129 1133
imp 1134 83
= 7 1125
imp 1136 83
all 1137
imp 1138 83
* 1097 5
+ 1140 1
= 1141 1125
imp 1142 83
imp 1139 1143
imp 1144 83
imp 1145 374
imp 1135 1146
all 1147
all 1148
all 1149
v n10
= 355 1151
imp 1152 83
imp 353 1153
imp 1154 83
= 365 1151
imp 1156 83
imp 363 1157
imp 1158 83
imp 1159 374
imp 1155 1160
all 1161
all 1162
all 1163
all 1164
spec 381 328 432
spec 1165 121 1166
spec 1150 106 1167
spec 1124 5 1168
spec 1096 1 1169
spec 1071 17 1170
mp 1053 1171 432
mp 1036 1172 432
mp 1042 432 432
intro 1174
intro 1175
mp 1044 1173 1176
intro 1177
dne 1178
subst 1040 5 17 1179 432
intro 1180
mp 353 432 432
mp 1028 1182 432
intro 1183
mp 1036 1181 1184
mp 359 432 1185
intro 1186
gen 1187
mp 1030 432 1188
intro 1189
dne 1190
intro 1191
mp 1031 432 432
intro 1193
intro 1194
mp 1033 432 1195
intro 1196
dne 1197
mp 1031 1192 1198
intro 1199
mp 1022 432 432
intro 1201
intro 1202
mp 1033 432 1203
intro 1204
dne 1205
mp 1022 1200 1206
intro 1207
= 5 121
imp 723 1209
imp 513 1034
imp 1211 83
imp 1210 1212
mp 1211 432 432
intro 1214
intro 1215
mp 1213 432 1216
intro 1217
dne 1218
mp 513 1219 432
mp 1034 1208 1220
intro 1221
mp 390 432 432
intro 1223
intro 1224
mp 392 432 1225
intro 1226
dne 1227
mp 390 1222 1228
intro 1229
mp 387 432 432
intro 1231
intro 1232
mp 392 432 1233
intro 1234
dne 1235
mp 387 1230 1236
intro 1237
mp 393 1238 432
mp 1026 432 1239
intro 1240
gen 1241
mp 395 1018 1242
intro 1243
dne 1244
intro 1245
intro 1246
intro 1247
gen 1248
gen 1249
gen 1250
gen 1251
mp 407 1011 1252
intro 1253
= 328 178
imp 1255 83
all 1256
spec 233 121 432
= 228 240
imp 1259 83
all 1260
imp 1261 83
= 228 326
imp 1263 83
all 1264
imp 1265 83
imp 473 232
imp 1266 1267
spec 518 153 519
spec 1268 121 1269
imp 91 238
spec 160 0 432
spec 1271 17 1272
mp 948 1273 955
mp 1262 1270 1274
intro 1182
intro 1276
mp 358 432 1277
intro 1278
dne 1279
mp 353 1275 1280
mp 739 1258 1281
= 121 17
imp 370 83
imp 1283 1284
imp 1285 83
= 327 6
imp 1287 83
all 1288
imp 1289 83
* 178 121
+ 1291 106
= 1292 594
imp 1293 83
imp 1290 1294
imp 1295 83
* 178 17
+ 1297 5
= 1298 594
imp 1299 83
imp 158 1300
imp 1301 83
= 107 328
imp 1303 83
all 1304
imp 1305 83
= 673 106
imp 1307 83
all 1308
imp 1309 83
= 684 5
imp 1311 83
all 1312
imp 1313 83
= 8 594
imp 1315 83
all 1316
imp 1317 83
= 328 1
imp 1318 1319
imp 1314 1320
spec 199 121 432
spec 1321 17 1322
= 349 153
imp 1324 83
all 1325
imp 1326 83
* 6 106
+ 1328 17
= 1329 699
+ 58 121
= 1331 699
= 8 121
imp 1333 83
all 1334
imp 1335 83
imp 1332 1336
imp 1330 1337
imp 1327 1338
= 327 240
imp 1340 83
all 1341
imp 1342 83
* 153 5
+ 1344 106
= 1345 1097
* 153 1
+ 1347 328
= 1348 1097
imp 1349 189
imp 1346 1350
imp 1343 1351
all 1352
+ 329 1
= 1354 326
imp 1355 83
all 1356
imp 1357 83
* 240 5
+ 1359 121
= 1360 1125
+ 245 17
= 1362 1125
imp 1363 189
imp 1361 1364
imp 1358 1365
all 1366
all 1367
= 335 1151
= 338 1151
imp 1370 189
imp 1369 1371
imp 333 1372
all 1373
all 1374
all 1375
v n11
= 335 1377
= 338 1377
imp 1379 189
imp 1378 1380
imp 333 1381
all 1382
all 1383
all 1384
all 1385
spec 347 594 432
spec 1386 1 1387
spec 1376 5 1388
spec 1368 106 1389
spec 1353 17 1390
spec 1339 121 1391
mp 158 1392 432
mp 1299 1393 432
mp 1293 1394 432
mp 1310 1323 1395
= 1354 153
imp 1397 83
all 1398
imp 1399 83
* 6 328
+ 1401 121
= 1402 699
+ 58 17
= 1404 699
imp 1405 1318
imp 1403 1406
imp 1400 1407
s 594
+ 1409 1
= 1410 240
imp 1411 83
all 1412
imp 1413 83
+ 1344 328
= 1415 1097
+ 1347 106
= 1417 1097
imp 1418 189
imp 1416 1419
imp 1414 1420
all 1421
s 699
+ 1423 1
= 1424 326
imp 1425 83
all 1426
imp 1427 83
+ 1359 594
= 1429 1125
imp 1430 1364
imp 1428 1431
all 1432
all 1433
spec 1376 106 1388
spec 1434 5 1435
spec 1422 121 1436
spec 1408 17 1437
mp 1290 1438 432
mp 1293 1439 432
mp 1299 1440 432
mp 1306 1396 1441
mp 1283 432 1442
+ 1291 5
= 1292 1444
+ 1 121
= 1446 42
imp 1447 1283
+ 1 328
= 1449 13
imp 1450 1090
all 1451
spec 46 106 432
spec 1452 5 1453
spec 1448 1291 1454
= 1402 1
= 699 1
= 1329 1404
refl 121
law 1459
subst 856 121 17 1442 1460
refl 1298
law 1462
subst 1458 17 121 1461 1463
= 1 1329
subst 1465 1298 594 432 1463
subst 1457 1298 1444 1464 1466
subst 1456 594 1444 1467 432
mp 1445 1455 1468
mp 370 1443 1469
intro 1470
intro 1471
mp 1299 432 432
intro 1473
intro 1474
mp 1301 432 1475
intro 1476
dne 1477
mp 1299 1472 1478
intro 1479
mp 158 432 432
intro 1481
intro 1482
mp 1301 432 1483
intro 1484
dne 1485
mp 158 1480 1486
intro 1487
* 1 106
+ 1489 17
= 1490 699
imp 1491 83
imp 463 1492
imp 1493 83
subst 1494 328 178 432 432
mp 1302 1488 1495
intro 1496
mp 1293 432 432
intro 1498
intro 1499
mp 1295 432 1500
intro 1501
dne 1502
mp 1293 1497 1503
intro 1504
mp 1290 432 432
intro 1506
intro 1507
mp 1295 432 1508
intro 1509
dne 1510
mp 1290 1505 1511
intro 1512
= 1354 5
imp 1514 83
all 1515
imp 1516 83
* 1 328
+ 1518 121
= 1519 699
imp 1520 83
imp 1517 1521
imp 1522 83
subst 1523 328 178 432 432
mp 1296 1513 1524
mp 1286 432 1525
intro 1526
gen 1527
mp 1257 1282 1528
intro 1529
dne 1530
intro 1531
intro 1532
gen 1533
gen 1534
gen 1535
gen 1536
gen 1537
gen 1538
mp 382 1254 1539
intro 1540
* 329 17
+ 1542 121
s 1543
+ 1544 1
= 1545 1543
imp 1546 83
all 1547
imp 1548 83
spec 166 335 432
* 329 5
+ 1551 106
+ 1552 1
= 1553 1543
imp 1554 83
all 1555
imp 1556 83
= 1545 1552
imp 1558 83
all 1559
imp 1560 83
* 1409 106
+ 1562 328
s 1563
+ 1564 1
* 1409 17
+ 1566 121
= 1565 1567
imp 1568 83
all 1569
imp 1570 83
+ 1567 1
= 1572 5
imp 1573 83
all 1574
imp 1575 83
= 1565 5
imp 1577 83
all 1578
imp 1579 83
imp 1576 1580
imp 1571 1581
* 1423 121
+ 1583 594
s 1584
+ 1585 1
= 1586 17
imp 1587 83
all 1588
imp 1589 83
= 1586 5
imp 1591 83
all 1592
imp 1593 83
imp 102 1594
imp 1590 1595
all 1596
s 335
spec 119 1598 432
spec 1597 338 1599
spec 1582 335 1600
+ 1542 329
+ 1602 1
= 1603 1552
imp 1604 83
all 1605
imp 1606 83
= 1545 1602
imp 1608 83
all 1609
imp 1610 83
+ 1562 1409
= 1565 1612
imp 1613 83
all 1614
imp 1615 83
+ 1612 1
= 1617 5
imp 1618 83
all 1619
imp 1620 83
imp 1621 1580
imp 1616 1622
+ 334 326
spec 1597 1624 1599
spec 1623 338 1625
+ 1542 326
+ 1627 1
= 1628 1602
imp 1629 83
all 1630
imp 1631 83
= 1545 1627
imp 1633 83
all 1634
imp 1635 83
+ 1562 329
= 1565 1637
imp 1638 83
all 1639
imp 1640 83
+ 1637 1
= 1642 5
imp 1643 83
all 1644
imp 1645 83
imp 1646 1580
imp 1641 1647
+ 334 240
spec 1597 1649 1599
spec 1648 1624 1650
= 1598 1649
= 1544 1
imp 1653 1580
spec 104 1598 432
spec 1654 1649 1655
= 1 1627
addS 334 106
law 1658
refl 1649
law 1660
subst 1657 1649 1598 1659 1661
mp 1652 1656 1662
mp 1636 1651 1663
+ 1542 1
= 1665 1542
imp 1666 83
all 1667
imp 1668 83
+ 1562 1
= 1670 1562
imp 1671 83
all 1672
imp 1673 83
+ 1562 5
= 1642 1675
imp 1676 83
all 1677
imp 1678 83
imp 1517 1679
imp 1674 1680
+ 1583 1
= 1682 1583
imp 1683 83
all 1684
imp 1685 83
+ 1583 17
+ 1687 1
+ 1583 5
= 1688 1689
imp 1690 83
all 1691
imp 1692 83
imp 102 1693
imp 1686 1694
all 1695
s 1097
* 1697 328
+ 1698 1
= 1699 106
imp 1700 83
all 1701
imp 1702 83
+ 1698 17
+ 1704 1
= 1705 129
imp 1706 83
all 1707
imp 1708 83
imp 102 1709
imp 1703 1710
all 1711
all 1712
spec 138 334 432
spec 1713 334 1714
spec 1696 240 1715
spec 1681 326 1716
spec 86 334 432
mp 1669 1717 1718
mp 333 1719 432
mp 1632 1664 1720
mp 1611 1626 1721
+ 1551 1
= 1723 1552
imp 1724 83
all 1725
imp 1726 83
= 1603 1551
imp 1728 83
all 1729
imp 1730 83
= 1617 1566
imp 1732 83
all 1733
imp 1734 83
+ 1566 1
= 1736 5
imp 1737 83
all 1738
imp 1739 83
imp 1740 1621
imp 1735 1741
+ 1583 1423
+ 1743 1
= 1744 17
imp 1745 83
all 1746
imp 1747 83
= 1744 5
imp 1749 83
all 1750
imp 1751 83
imp 102 1752
imp 1748 1753
all 1754
spec 119 1624 432
spec 1755 337 1756
spec 1742 338 1757
* 329 153
+ 1759 1
= 1760 1551
imp 1761 83
all 1762
imp 1763 83
= 1603 1759
imp 1765 83
all 1766
imp 1767 83
* 1409 240
= 1617 1769
imp 1770 83
all 1771
imp 1772 83
+ 1769 1
= 1774 5
imp 1775 83
all 1776
imp 1777 83
imp 1778 1621
imp 1773 1779
* 326 6
spec 1755 1781 1756
spec 1780 337 1782
= 1624 1781
= 1602 1
imp 1785 1621
spec 104 1624 432
spec 1786 1781 1787
= 1 1759
mulS 326 5
law 1790
refl 1781
law 1792
subst 1789 1781 1624 1791 1793
mp 1784 1788 1794
mp 1768 1783 1795
= 1354 329
imp 1797 83
all 1798
imp 1799 83
= 1410 1409
imp 1801 83
all 1802
imp 1803 83
* 1409 5
= 1774 1805
imp 1806 83
all 1807
imp 1808 83
imp 463 1809
imp 1804 1810
= 1424 1423
imp 1812 83
all 1813
imp 1814 83
* 1423 17
+ 1816 1
* 1423 5
= 1817 1818
imp 1819 83
all 1820
imp 1821 83
imp 102 1822
imp 1815 1823
all 1824
+ 1697 1
= 1826 106
imp 1827 83
all 1828
imp 1829 83
* 1697 17
+ 1831 1
= 1832 142
imp 1833 83
all 1834
imp 1835 83
imp 102 1836
imp 1830 1837
all 1838
all 1839
spec 151 326 432
spec 1840 326 1841
spec 1825 6 1842
spec 1811 1 1843
spec 86 326 432
mp 1800 1844 1845
mp 171 1846 432
mp 1764 1796 1847
mp 1731 1758 1848
= 338 338
spec 1725 17 432
refl 338
law 1852
mp 1850 1851 1853
intro 1854
mp 1727 1849 1855
mp 1607 1722 1856
mp 1561 1601 1857
= 338 335
= 1552 1
imp 1860 1576
spec 104 338 432
spec 1861 335 1862
= 1 1543
refl 335
law 1865
subst 1864 335 328 432 1866
subst 1860 328 335 1867 432
mp 1859 1863 1868
mp 1557 1858 1869
mp 1549 1550 1870
intro 1871
imp 189 83
spec 206 1 432
spec 205 5 1874
mp 1873 1875 432
mp 171 1872 1876
intro 1877
dne 1878
intro 1879
intro 1880
intro 1881
gen 1882
gen 1883
gen 1884
gen 1885
gen 1886
gen 1887
mp 348 1541 1888
intro 1889
imp 765 83
all 1891
imp 1892 83
imp 232 1893
spec 275 5 432
spec 1894 1 1895
spec 952 1 953
spec 91 1 432
mp 91 1897 1898
subst 176 0 1 432 958
mp 176 432 1900
intro 1901
mp 950 1899 1902
mp 232 1896 1903
imp 794 83
imp 841 83
all 1906
imp 1907 83
spec 1906 1 432
imp 393 841
imp 369 870
all 1911
imp 933 897
all 1913
all 1914
spec 300 106 432
spec 1915 17 1916
spec 1912 5 1917
spec 1910 1 1918
mp 267 1919 432
mp 296 1909 1920
intro 1921
mp 1908 432 1922
intro 1923
gen 1924
mp 269 432 1925
intro 1926
dne 1927
mp 1905 432 1928
intro 1929
gen 1930
mp 272 1904 1931
intro 1932
dne 1933
mp 323 432 1934
intro 1935
= 5 5
imp 176 1937
+ 59 17
= 1939 17
imp 1940 83
all 1941
imp 1942 83
imp 1943 83
imp 171 1944
imp 1945 83
imp 232 1946
imp 1947 83
imp 1938 1948
imp 1949 83
spec 321 5 432
refl 5
law 1952
intro 1953
mp 1938 432 1954
imp 232 950
spec 174 0 432
spec 1956 1 1957
mp 232 1958 432
= 1 5
refl 1
law 1961
subst 1960 1 0 432 1962
mp 949 1959 1963
intro 1964
dne 1965
intro 1966
mp 1947 1955 1967
intro 1968
mp 1950 1951 1969
intro 1970
mp 323 432 1971
intro 1972
mp 177 1936 1973
intro 1974
dne 1975
gen 1976
gen 1977
mp 325 1890 1978
intro 1979
spec 1956 17 1957
= 228 153
imp 1982 83
all 1983
imp 1984 83
imp 171 232
imp 1985 1986
spec 518 178 519
spec 1987 17 1988
spec 1271 1 1272
mp 91 1990 1898
mp 238 1989 1991
mp 262 432 432
intro 1993
intro 1994
mp 266 432 1995
intro 1996
dne 1997
mp 262 1992 1998
mp 283 1981 1999
refl 17
law 2001
subst 278 17 0 432 2002
mp 943 2000 2003
intro 2004
dne 2005
intro 2006
mp 279 432 2007
mp 262 432 1998
spec 287 5 432
mp 266 432 968
intro 2011
dne 2012
mp 264 2010 2013
intro 2014
mp 289 2009 2015
intro 2016
intro 2017
mp 293 2008 2018
intro 2019
intro 2020
gen 2021
gen 2022
gen 2023
gen 2024
mp 301 1980 2025
intro 2026
spec 233 1 432
mp 232 2028 432
+ 142 1
= 2030 121
imp 2031 83
imp 387 2032
imp 2033 83
imp 2034 83
all 2035
imp 2036 83
imp 2037 83
all 2038
imp 2039 83
= 263 328
imp 2041 83
imp 262 2042
imp 2043 83
imp 2044 83
all 2045
imp 2046 83
imp 2047 83
all 2048
imp 2049 83
subst 303 5 178 432 1953
= 7 153
imp 2052 83
all 2053
imp 2054 83
+ 1347 5
= 2056 121
imp 2057 83
all 2058
imp 2059 83
imp 2060 83
imp 2055 2061
imp 2062 83
imp 2063 83
all 2064
spec 257 1 432
spec 256 17 2066
= 7 326
imp 2068 83
all 2069
imp 2070 83
+ 1359 1
= 2072 328
imp 2073 83
imp 2071 2074
imp 2075 83
imp 2076 83
all 2077
imp 2078 83
imp 2079 83
all 2080
imp 2081 83
= 7 329
imp 2083 83
all 2084
imp 2085 83
+ 334 1
= 2087 594
imp 2088 83
imp 2086 2089
imp 2090 83
imp 2091 83
all 2092
imp 2093 83
imp 2094 83
all 2095
imp 2096 83
spec 2095 1 432
= 154 240
imp 2099 83
all 2100
imp 2101 83
imp 2102 2058
imp 2103 83
spec 2077 5 432
mp 2102 432 432
mp 2057 2106 432
intro 2107
mp 2104 2105 2108
intro 2109
mp 2079 2098 2110
intro 2111
mp 2097 432 2112
intro 2113
gen 2114
mp 2059 432 2115
intro 2116
dne 2117
intro 2118
mp 2060 432 432
intro 2120
intro 2121
mp 2062 432 2122
intro 2123
dne 2124
mp 2060 2119 2125
intro 2126
mp 2055 432 432
intro 2128
intro 2129
mp 2062 432 2130
intro 2131
dne 2132
mp 2055 2127 2133
intro 2134
mp 2063 2135 432
mp 2082 432 2136
intro 2137
gen 2138
mp 2065 2067 2139
intro 2140
dne 2141
subst 2050 178 5 2051 2142
mp 2040 432 2143
intro 2144
gen 2145
mp 181 2029 2146
intro 2147
dne 2148
intro 2149
gen 2150
gen 2151
mp 276 2027 2152
intro 2153
= 246 153
imp 2155 83
all 2156
imp 2157 83
imp 2158 83
imp 244 2159
imp 2160 83
imp 2161 83
all 2162
imp 2163 83
imp 256 2164
all 2165
= 2056 0
imp 2167 83
all 2168
imp 2169 83
imp 2170 83
imp 2055 2171
imp 2172 83
imp 2173 83
all 2174
imp 2175 83
ind 256
+ 58 0
= 2178 0
imp 2179 83
all 2180
imp 2181 83
imp 2182 83
imp 238 2183
imp 2184 83
spec 2174 0 432
spec 238 1 432
mp 238 432 2187
* 178 0
+ 2189 0
= 2190 0
spec 2180 0 432
* 6 0
+ 2193 0
= 2194 1
mul0 178
law 2196
add0 2189
law 2198
subst 2195 2189 0 2197 2199
mp 2191 2192 2200
intro 2201
mp 2182 2188 2202
intro 2203
mp 2185 2186 2204
intro 2205
mp 2176 2177 2206
+ 337 5
= 2208 240
imp 2209 83
all 2210
imp 2211 83
imp 2212 83
imp 2071 2213
imp 2214 83
imp 2215 83
all 2216
imp 2217 83
mp 250 432 432
intro 2219
intro 2220
mp 252 432 2221
intro 2222
dne 2223
* 329 1
+ 2225 5
= 2226 326
imp 2227 83
all 2228
imp 2229 83
imp 2230 83
imp 2086 2231
imp 2232 83
imp 2233 83
all 2234
imp 2235 83
= 6 240
imp 2237 83
s 153
+ 2239 1
= 2240 326
imp 2241 83
all 2242
imp 2243 83
+ 337 153
= 2245 240
imp 2246 83
all 2247
imp 2248 83
imp 2249 83
imp 2244 2250
imp 2251 83
spec 2234 6 432
= 154 326
imp 2254 83
all 2255
imp 2256 83
imp 482 83
s 240
+ 2259 1
= 2260 5
imp 2261 83
all 2262
imp 2263 83
imp 2258 2264
imp 463 2265
spec 195 6 432
spec 2266 240 2267
mp 2257 2268 432
mp 2238 2269 432
mp 2244 432 2270
+ 245 6
= 2272 153
spec 2247 1 432
+ 334 153
= 2275 1
s 246
+ 334 17
s 2278
= 2279 178
refl 2277
law 2281
subst 2280 246 17 432 2282
addS 245 5
law 2284
subst 2276 2277 153 2283 2285
mp 2273 2274 2286
intro 2287
mp 2249 2271 2288
intro 2289
mp 2252 2253 2290
intro 2291
mp 2236 432 2292
intro 2293
+ 337 0
= 2295 240
imp 2296 83
all 2297
imp 2298 83
imp 2299 83
imp 1266 2300
imp 2301 83
spec 2234 0 432
spec 238 106 432
mp 1266 432 2304
* 240 178
+ 2306 0
= 2307 153
spec 2297 178 432
+ 1781 0
= 2310 1
+ 245 240
= 1624 1
+ 64 1
+ 64 153
= 2314 2315
= 1 326
= 1 153
refl 6
law 2319
subst 2318 6 240 432 2320
refl 240
law 2322
subst 2317 240 6 2321 2323
+ 58 6
refl 2325
law 2326
subst 2316 6 240 2324 2327
subst 2313 2272 153 2286 2328
mulS 240 1
law 2330
add0 2306
law 2332
subst 2311 2306 2312 2331 2333
subst 2311 2312 153 2329 2334
mp 2308 2309 2335
intro 2336
mp 2299 2305 2337
intro 2338
mp 2302 2303 2339
intro 2340
mp 2236 432 2341
intro 2342
mp 2238 2294 2343
intro 2344
dne 2345
mp 2236 432 2346
intro 2347
gen 2348
mp 249 2224 2349
intro 2350
dne 2351
intro 2352
mp 244 432 432
intro 2354
intro 2355
mp 252 432 2356
intro 2357
dne 2358
mp 244 2353 2359
mp 2218 432 2360
intro 2361
gen 2362
mp 255 432 2363
intro 2364
dne 2365
intro 2366
gen 2367
mp 2166 2207 2368
gen 2369
mp 258 2154 2370
intro 2371
gen 1991
mp 239 2372 2373
intro 2374
spec 183 1 432
mp 177 2376 1965
intro 2377
gen 2378
mp 234 2375 2379
intro 2380
+ 477 1
= 2382 388
imp 2383 83
all 2384
imp 2385 83
+ 8 59
+ 477 2387
= 2388 388
spec 579 2387 432
+ 18 69
+ 107 2391
= 2392 1489
+ 208 5
+ 208 17
= 1 2395
refl 2394
law 2397
subst 2396 2394 106 432 2398
refl 106
law 2400
subst 795 106 2394 2399 2401
+ 1 2395
+ 2403 2391
* 2395 1
= 2404 2405
= 1 2394
refl 209
law 2408
subst 2407 209 17 432 2409
subst 278 17 209 2410 2002
+ 2394 2395
+ 2412 2391
= 2413 1
+ 5 5
+ 64 2415
+ 1 2416
+ 1 2417
+ 51 2418
+ 51 2419
+ 51 2420
+ 51 2421
* 2394 209
* 2395 2394
= 1 2424
= 2424 1
+ 51 486
+ 51 228
* 2427 2428
+ 51 17
+ 51 2430
* 2431 2427
= 2432 1
+ 51 2417
+ 51 2434
+ 2428 2435
* 5 17
+ 17 17
+ 2437 2438
+ 5 2439
+ 51 2440
+ 51 2441
+ 2427 2442
= 2443 1
+ 228 2435
+ 51 2445
+ 486 2442
+ 51 2447
= 2448 228
= 2447 1
+ 1 2435
+ 51 2451
+ 5 2442
+ 51 2453
= 2454 228
= 2453 1
+ 1 2434
+ 51 2457
+ 5 2441
+ 51 2459
= 2460 228
+ 5 228
+ 51 8
= 2462 2463
spec 34 1 432
spec 33 51 2465
spec 2464 2417 2466
refl 2458
law 2468
subst 2461 2457 2419 2467 2469
spec 2464 2434 2466
subst 2456 2458 2420 2470 2471
refl 2452
law 2473
subst 2455 2451 2420 2472 2474
+ 486 1
= 2476 2463
all 2477
spec 23 51 432
spec 2478 1 2479
spec 2477 2435 2480
subst 2450 2452 2421 2475 2481
refl 2446
law 2483
subst 2449 2445 2421 2482 2484
+ 2427 1
+ 51 2476
= 2486 2487
spec 2478 228 2479
spec 2488 2435 2489
subst 2444 2446 2422 2485 2490
* 51 2428
* 486 2428
+ 2492 2493
* 51 2427
* 2430 2427
+ 2495 2496
= 2497 1
+ 2428 2493
+ 2427 2496
= 2500 2486
= 2496 1
+ 2428 2416
+ 2427 2439
= 2504 1
+ 228 2416
+ 51 2506
+ 486 2439
+ 51 2508
= 2509 228
spec 2477 2416 2480
refl 2507
law 2512
subst 2510 2506 2434 2511 2513
spec 2488 2416 2489
subst 2505 2507 2435 2514 2515
* 5 2428
+ 2492 2517
* 17 2427
+ 2495 2519
= 2520 1
+ 2428 2517
+ 2427 2519
= 2523 2486
= 2519 1
+ 64 5
+ 5 2526
+ 2437 1
+ 17 2528
+ 2437 25
= 2529 2530
+ 106 8
+ 5 107
= 2532 2533
all 2534
spec 34 5 432
spec 2535 64 2536
spec 2531 5 2537
* 5 51
* 5 228
+ 2539 2540
* 17 51
* 17 486
+ 2542 2543
= 2544 1
+ 5 2540
+ 17 2543
= 2547 25
= 2543 1
+ 5 64
spec 547 64 548
+ 2539 59
+ 2542 69
= 2553 1
+ 5 59
+ 17 69
= 2556 25
= 70 988
spec 66 5 432
spec 2558 1 2559
refl 2555
law 2561
subst 2557 59 64 2560 2562
+ 1 69
= 2553 2564
spec 53 5 432
refl 2552
law 2567
subst 2565 2539 5 2566 2568
subst 2554 2555 2550 2563 2569
* 17 228
+ 2542 70
= 2571 2572
* 106 8
+ 142 284
= 2574 2575
all 2576
spec 74 5 432
spec 2577 51 2578
spec 2573 1 2579
subst 2549 2552 2550 2570 2580
subst 2549 2550 2526 2551 2581
refl 2546
law 2583
subst 2548 2540 2526 2582 2584
+ 1 2543
= 2544 2586
refl 2541
law 2588
subst 2587 2539 5 2566 2589
subst 2545 2546 2527 2585 2590
spec 2573 228 2579
subst 2525 2541 2527 2591 2592
subst 2525 2527 2416 2538 2593
refl 2522
law 2595
subst 2524 2517 2416 2594 2596
+ 1 2519
= 2520 2598
= 2495 1
* 51 51
* 51 228
+ 2601 2602
* 51 486
+ 2601 2604
= 2605 1
+ 51 2602
+ 51 2604
= 2608 228
= 2604 1
+ 2601 55
* 51 5
+ 2601 2612
= 2613 1
+ 51 55
+ 51 2612
= 2616 228
spec 56 1 432
refl 2615
law 2619
subst 2617 55 1 2618 2620
+ 1 2612
= 2613 2622
spec 56 51 432
refl 2611
law 2625
subst 2623 2601 51 2624 2626
subst 2614 2615 228 2621 2627
= 2602 2611
* 51 8
+ 2612 55
= 2630 2631
all 2632
spec 74 51 432
spec 2633 51 2634
spec 2629 1 2635
subst 2610 2611 228 2628 2636
refl 2607
law 2638
subst 2609 2602 228 2637 2639
+ 1 2604
= 2605 2641
refl 2603
law 2643
subst 2642 2601 51 2624 2644
subst 2606 2607 2428 2640 2645
spec 2629 228 2635
subst 2600 2603 2428 2646 2647
refl 2518
law 2649
subst 2599 2492 2428 2648 2650
subst 2521 2522 2503 2597 2651
* 2430 1
+ 55 70
= 2653 2654
* 486 1
+ 55 59
= 2656 2657
all 2658
spec 80 51 432
spec 2659 5 2660
spec 2655 2428 2661
subst 2502 2518 2503 2652 2662
subst 2502 2503 2435 2516 2663
refl 2499
law 2665
subst 2501 2493 2435 2664 2666
+ 1 2496
= 2497 2668
refl 2494
law 2670
subst 2669 2492 2428 2648 2671
subst 2498 2499 2436 2667 2672
* 2431 1
+ 55 2653
= 2674 2675
spec 2659 486 2660
spec 2676 2428 2677
subst 2433 2494 2436 2673 2678
subst 2433 2436 2422 2491 2679
* 2427 209
* 2431 2394
= 2682 2674
= 2394 1
+ 51 51
+ 2685 1
= 2686 2428
spec 2478 51 2479
spec 2687 1 2688
= 2394 13
= 1 2685
= 2685 1
+ 51 0
s 2693
= 2694 178
add0 51
law 2696
refl 2694
law 2698
subst 2695 2693 51 2697 2699
addS 51 0
law 2701
subst 2692 2694 208 2700 2702
refl 2685
law 2704
subst 2691 2685 208 2703 2705
subst 2690 208 2685 2706 2409
subst 2684 2686 2428 2689 2707
refl 2681
law 2709
subst 2683 209 2428 2708 2710
* 1 2394
= 2424 2712
= 2395 1
+ 2685 5
spec 2687 5 2688
= 2395 42
subst 2717 208 2685 2706 2398
subst 2714 2715 2427 2716 2718
refl 2423
law 2720
subst 2713 2394 2427 2719 2721
subst 2426 2681 2429 2711 2722
subst 2426 2429 2422 2680 2723
subst 2425 2423 2422 2724 2721
+ 51 13
+ 51 2726
+ 51 2727
+ 51 2728
+ 1 2526
+ 2729 2730
+ 51 218
+ 51 2732
+ 51 2733
+ 51 2734
+ 2437 17
+ 5 2736
+ 2735 2737
= 2738 1
+ 2728 2730
+ 51 2740
+ 2734 2737
+ 51 2742
= 2743 228
= 2742 1
+ 2727 2730
+ 51 2746
+ 2733 2737
+ 51 2748
= 2749 228
= 2748 1
+ 2726 2730
+ 51 2752
+ 2732 2737
+ 51 2754
= 2755 228
= 2754 1
+ 13 2730
+ 51 2758
+ 218 2737
+ 51 2760
= 2761 228
= 2760 1
+ 5 2730
+ 1 2764
+ 17 2737
+ 5 2766
= 2767 8
= 2766 1
+ 1 2527
+ 17 2736
+ 5 2771
= 2772 8
refl 2770
law 2774
subst 2773 2527 2416 2538 2775
spec 2535 1 2536
spec 32 2526 2777
subst 2769 2770 2417 2776 2778
refl 2765
law 2780
subst 2768 2764 2417 2779 2781
= 219 31
spec 23 1 432
spec 22 5 2784
spec 2783 2730 2785
subst 2763 2765 2418 2782 2786
refl 2759
law 2788
subst 2762 2758 2418 2787 2789
+ 2732 1
+ 51 219
= 2791 2792
spec 2478 13 2479
spec 2793 2730 2794
subst 2757 2759 2419 2790 2795
refl 2753
law 2797
subst 2756 2752 2419 2796 2798
+ 2733 1
+ 51 2791
= 2800 2801
spec 2478 2726 2479
spec 2802 2730 2803
subst 2751 2753 2420 2799 2804
refl 2747
law 2806
subst 2750 2746 2420 2805 2807
+ 2734 1
+ 51 2800
= 2809 2810
spec 2478 2727 2479
spec 2811 2730 2812
subst 2745 2747 2421 2808 2813
refl 2741
law 2815
subst 2744 2740 2421 2814 2816
+ 2735 1
+ 51 2809
= 2818 2819
spec 2478 2728 2479
spec 2820 2730 2821
subst 2739 2741 2422 2817 2822
+ 2729 2387
+ 2735 2391
= 2825 2818
= 2391 1
+ 13 64
+ 218 2437
= 2829 1
+ 1 2550
+ 17 2437
+ 5 2832
= 2833 8
refl 2831
law 2835
subst 2834 2550 2526 2551 2836
spec 2783 64 2785
subst 2830 2831 2730 2837 2838
+ 13 59
+ 218 69
= 2841 219
refl 2840
law 2843
subst 2842 59 64 2560 2844
= 2391 2564
spec 547 1 548
refl 2387
law 2848
subst 2846 8 13 2847 2849
subst 2827 2840 2828 2845 2850
subst 2827 2828 2730 2839 2851
refl 2824
law 2853
subst 2826 2387 2730 2852 2854
+ 1 2391
= 2413 2856
+ 209 2394
= 2412 1
+ 2428 2427
+ 2427 2431
= 2861 1
+ 228 2427
+ 51 2863
+ 486 2431
+ 51 2865
= 2866 228
= 2865 1
+ 1 2427
+ 51 2869
+ 5 2431
+ 51 2871
= 2872 228
= 2871 1
+ 1 486
+ 51 2875
+ 5 2430
+ 51 2877
= 2878 228
spec 2464 5 2466
refl 2876
law 2881
subst 2879 2875 2726 2880 2882
spec 2464 486 2466
subst 2874 2876 2727 2883 2884
refl 2870
law 2886
subst 2873 2869 2727 2885 2887
spec 2477 2427 2480
subst 2868 2870 2728 2888 2889
refl 2864
law 2891
subst 2867 2863 2728 2890 2892
spec 2488 2427 2489
subst 2862 2864 2729 2893 2894
+ 2428 2394
+ 2427 2395
= 2897 2486
refl 2896
law 2899
subst 2898 2394 2427 2719 2900
= 2412 2403
refl 2858
law 2903
subst 2902 209 2428 2708 2904
subst 2859 2896 2860 2901 2905
subst 2859 2860 2729 2895 2906
+ 2858 2387
refl 2908
law 2909
subst 2857 2858 2729 2907 2910
subst 2414 2824 2731 2855 2911
subst 2414 2731 2422 2823 2912
subst 2414 2422 2423 2725 2913
subst 2406 209 17 2411 2914
subst 2393 2394 106 2402 2915
mp 2389 2390 2916
intro 2917
mp 581 432 2918
intro 2919
gen 2920
mp 212 432 2921
intro 2922
dne 2923
mp 2386 432 2924
intro 2925
gen 2926
mp 212 432 2927
intro 2928
dne 2929
intro 2930
intro 2931
gen 2932
gen 2933
mp 227 2381 2934
intro 2935
imp 1960 83
spec 195 1 432
spec 194 5 2938
= 8 106
imp 2940 83
all 2941
imp 2942 83
imp 425 2943
spec 191 5 432
spec 2944 1 2945
mp 185 2946 432
mp 189 2939 2947
imp 371 115
spec 104 5 432
spec 2949 1 2950
subst 1960 1 5 432 1962
mp 98 2951 2952
mp 102 432 2953
intro 2954
mp 2937 2948 2955
intro 2956
gen 2957
gen 2958
mp 207 2936 2959
intro 2960
= 349 17
imp 2962 83
all 2963
imp 2964 83
imp 102 463
imp 2965 2966
spec 476 1 478
spec 2967 5 2968
imp 372 463
imp 115 2970
spec 195 5 432
spec 2971 1 2972
mp 102 2973 432
mp 172 2974 432
mp 171 2969 2975
mp 189 2976 432
mp 438 439 2977
intro 2978
dne 2979
intro 2980
intro 2981
gen 2982
gen 2983
mp 200 2961 2984
intro 2985
mp 177 2376 432
= 327 106
imp 2988 83
all 2989
imp 2990 83
spec 2989 1 432
+ 326 5
= 2993 1
= 1 127
refl 129
law 2996
subst 2995 129 17 432 2997
subst 278 17 129 2998 2002
= 2993 122
+ 1 106
+ 51 3001
+ 106 178
+ 121 6
= 1 3004
= 3004 1
+ 106 228
+ 121 486
= 3008 1
+ 51 107
+ 121 5
+ 51 3011
= 3012 228
= 122 1446
spec 15 106 432
spec 3014 1 3015
refl 3010
law 3017
subst 3013 107 3001 3016 3018
+ 121 228
+ 51 122
= 3020 3021
+ 328 8
+ 5 673
= 3023 3024
all 3025
spec 34 106 432
spec 3026 51 3027
spec 3022 1 3028
subst 3009 3010 3002 3019 3029
= 3004 122
= 6 1
+ 1 51
spec 15 1 432
spec 14 51 3034
= 1 546
= 546 1
+ 1 0
s 3038
= 554 178
add0 1
law 3041
refl 3039
law 3043
subst 3040 3038 1 3042 3044
addS 1 0
law 3046
subst 3037 3039 178 3045 3047
refl 3033
law 3049
subst 3036 3033 178 3048 3050
subst 3032 3033 228 3035 3051
refl 3003
law 3053
subst 3031 178 228 3052 3054
subst 3006 3007 3002 3030 3055
subst 3005 3003 3002 3056 3054
+ 51 106
+ 3058 1
+ 51 121
+ 3060 5
= 3061 1
+ 3060 1
= 3063 3021
spec 2478 106 2479
spec 3064 1 3065
subst 3062 3010 3002 3019 3066
= 2993 13
= 326 1
+ 106 51
spec 3014 51 3015
+ 121 51
= 1 3072
= 3072 1
+ 106 0
s 3075
+ 121 0
s 3077
= 3078 178
add0 106
law 3080
refl 3076
law 3082
subst 3079 3075 106 3081 3083
addS 106 0
law 3085
subst 3074 3076 240 3084 3086
refl 3070
law 3088
subst 3073 3070 240 3087 3089
subst 3069 3070 3058 3071 3090
refl 349
law 3092
subst 3068 240 3058 3091 3093
subst 2994 3059 3002 3067 3094
subst 2994 3002 3003 3057 3095
subst 3000 178 5 2051 3096
subst 2994 129 17 2999 3097
mp 2962 2992 3098
intro 3099
mp 2991 432 3100
intro 3101
gen 3102
mp 181 2987 3103
intro 3104
dne 3105
mp 2965 432 3106
intro 3107
= 106 107
= 1 3075
add0 17
law 3111
refl 555
law 3113
subst 3110 555 17 3112 3114
subst 3109 0 1 1963 3115
subst 1041 25 5 432 3116
mp 37 432 3117
intro 3118
dne 3119
mp 2965 432 3120
intro 3121
mp 177 3108 3122
intro 3123
dne 3124
mp 2965 432 3125
intro 3126
gen 3127
mp 101 432 3128
intro 3129
dne 3130
intro 3131
intro 3132
gen 3133
gen 3134
mp 196 2986 3135
intro 3136
imp 171 83
= 8 153
imp 3139 83
all 3140
imp 3141 83
imp 3138 3142
all 3143
imp 191 3144
all 3145
imp 91 83
= 8 0
imp 3148 83
all 3149
imp 3150 83
imp 3147 3151
all 3152
ind 191
mp 91 432 1898
intro 3155
dne 3156
intro 3157
gen 3158
mp 3153 3154 3159
= 25 240
imp 3161 83
all 3162
imp 3163 83
= 8 326
imp 3165 83
all 3166
imp 3167 83
spec 160 1 432
spec 159 17 3169
imp 430 1336
spec 3171 1 432
imp 429 1290
spec 160 17 432
spec 3173 1 3174
mp 115 3175 432
subst 473 178 5 2051 3176
mp 2965 432 3177
intro 3178
mp 425 3172 3179
mp 2943 3170 3180
subst 3168 178 5 2051 3181
mp 3164 432 3182
intro 3183
gen 3184
mp 181 2987 3185
intro 3186
dne 3187
mp 3142 432 3188
intro 3189
= 8 240
imp 3191 83
all 3192
imp 3193 83
spec 91 6 432
subst 3194 0 1 1963 3195
mp 3142 432 3196
intro 3197
mp 177 3190 3198
intro 3199
dne 3200
intro 3201
gen 3202
intro 3203
gen 3204
mp 3146 3160 3205
mp 192 3137 3206
intro 3207
= 178 0
imp 3209 83
= 6 178
imp 3211 83
all 3212
imp 3213 83
imp 3210 3214
imp 183 3215
all 3216
= 0 0
imp 3218 83
= 0 178
imp 3220 83
all 3221
imp 3222 83
imp 3219 3223
ind 183
mp 3218 432 958
intro 3226
dne 3227
intro 3228
mp 3224 3225 3229
= 178 178
spec 3212 1 432
refl 178
law 3233
mp 3231 3232 3234
intro 3235
intro 3236
intro 3237
gen 3238
mp 3217 3230 3239
mp 184 3208 3240
intro 3241
mp 171 2969 432
spec 104 1 432
spec 103 5 3244
subst 303 5 1 432 1953
mp 1960 3245 3246
mp 189 3243 3247
mp 438 439 3248
intro 3249
intro 3250
gen 3251
gen 3252
mp 175 3242 3253
intro 3254
nz 1
law 3256
+ 5 178
= 3258 553
+ 1 6
= 3260 3038
= 6 0
imp 3261 3262
+ 1 153
= 3264 13
= 153 5
imp 3265 3266
all 3267
spec 46 178 432
spec 3268 0 3269
spec 3263 5 3270
+ 17 6
= 3272 1
+ 153 5
= 3274 1
= 1 555
refl 553
law 3277
subst 3276 553 5 559 3278
subst 3275 5 553 3279 432
= 1 3274
+ 2430 5
= 3282 1
+ 51 18
= 3284 228
refl 2463
law 3286
subst 3285 8 13 2847 3287
+ 2430 1
+ 51 25
= 3289 3290
spec 2478 5 2479
spec 3291 1 3292
subst 3283 2463 2726 3288 3293
= 3274 13
refl 7
law 3296
subst 3295 6 486 569 3297
subst 3275 2476 2726 3294 3298
subst 3281 7 2726 3299 3297
+ 17 486
= 3301 1
+ 17 228
= 3303 3290
spec 2535 51 2536
spec 3304 1 3305
subst 3302 2463 2726 3288 3306
= 3272 25
refl 3258
law 3309
subst 3308 178 228 3052 3310
subst 3273 2462 2726 3307 3311
subst 3273 2726 7 3300 3312
subst 3273 7 553 3280 3313
mp 3259 3271 3314
mp 3209 3257 3315
mp 83 432 3316
intro 3317
gen 3318
mp 164 432 3319
intro 3320
dne 3321
intro 3322
gen 3323
mp 167 3255 3324
intro 3325
spec 1325 1 432
+ 240 5
= 3328 178
= 1 129
refl 25
law 3331
subst 3330 25 5 432 3332
subst 303 5 25 3333 1953
= 3328 1
+ 51 42
s 25
s 129
= 1 3338
= 3338 1
+ 42 51
+ 5 106
+ 3342 51
= 3343 1
+ 1 2430
spec 2464 17 2466
+ 1 550
+ 5 3070
= 3348 8
= 107 3001
spec 15 17 432
spec 3350 51 3351
refl 3347
law 3353
subst 3349 550 2430 3352 3354
+ 3342 1
= 3356 2533
spec 22 17 2784
spec 3357 51 3358
subst 3344 3347 3345 3355 3359
subst 3344 3345 3336 3346 3360
s 42
= 1 3343
+ 42 0
s 3364
+ 3342 0
s 3366
= 3367 178
add0 42
law 3369
refl 3365
law 3371
subst 3368 3364 42 3370 3372
addS 42 0
law 3374
subst 3344 3365 3362 3373 3375
refl 3341
law 3377
subst 3363 3341 3362 3376 3378
= 3338 178
spec 3350 1 3351
refl 3337
law 3382
subst 3380 25 42 3381 3383
subst 3340 3362 3341 3379 3384
subst 3340 3341 3336 3361 3385
subst 3339 3337 3336 3386 3383
+ 3058 5
= 3388 1
+ 51 129
= 3390 228
refl 3290
law 3392
subst 3391 25 42 3381 3393
= 3059 3010
spec 2478 17 2479
spec 3395 1 3396
subst 3389 3290 3336 3394 3397
= 3328 13
= 240 1
= 1 3070
= 3070 1
= 3076 178
refl 556
law 3404
subst 3403 555 17 3112 3405
addS 17 0
law 3407
subst 3402 556 153 3406 3408
refl 550
law 3410
subst 3401 550 153 3409 3411
subst 3400 550 2430 3352 3412
refl 154
law 3414
subst 3399 153 2430 3413 3415
subst 3335 3289 3336 3398 3416
subst 3335 3336 3337 3387 3417
subst 3329 25 5 3334 3418
mp 155 3327 3419
intro 3420
mp 1327 432 3421
intro 3422
gen 3423
mp 101 432 3424
intro 3425
dne 3426
intro 3427
gen 3428
gen 3429
mp 161 3326 3430
intro 3431
* 328 106
+ 3433 1
= 3434 140
imp 3435 83
all 3436
imp 3437 83
* 594 121
+ 3439 1
= 3440 3433
imp 3441 83
all 3442
imp 3443 83
* 5 106
+ 3445 829
+ 3433 3446
= 3447 140
spec 3442 3446 432
* 17 121
+ 3450 64
+ 3439 3451
= 3452 1489
+ 328 5
+ 594 17
= 1 3455
refl 3454
law 3457
subst 3456 3454 121 432 3458
subst 856 121 3454 3459 1460
* 3455 5
+ 3450 3461
+ 3439 3462
* 3455 1
= 3463 3464
= 1 3011
refl 107
law 3467
subst 3466 107 17 432 3468
subst 278 17 107 3469 2002
= 3463 1
* 106 328
+ 3445 3472
+ 1518 3473
+ 64 3474
* 3454 107
* 3455 3011
= 1 3477
= 3477 1
* 619 3001
+ 17 594
+ 5 121
* 3481 3482
= 3483 1
+ 64 3445
+ 1518 3472
+ 3485 3486
+ 2437 3450
* 5 594
* 121 594
+ 3489 3490
+ 3488 3491
= 3492 1
+ 3445 3486
+ 64 3494
+ 3450 3491
+ 2437 3496
= 3497 2528
+ 3489 1
+ 3450 3499
+ 3450 1
+ 3489 3501
= 3500 3502
+ 3472 8
+ 3472 1
+ 5 3505
= 3504 3506
all 3507
spec 34 3445 432
spec 3508 1518 3509
spec 3503 3472 3510
refl 3495
law 3512
subst 3498 3494 3474 3511 3513
+ 3488 1
+ 2437 3501
= 3515 3516
* 17 106
+ 3518 5
+ 3519 1
+ 3518 8
= 3520 3521
all 3522
spec 23 64 432
spec 3523 3445 3524
spec 3517 3486 3525
subst 3493 3495 3475 3514 3526
* 5 3001
* 328 3001
+ 3528 3529
* 17 3482
* 594 3482
+ 3531 3532
= 3533 1
+ 3485 3529
+ 3488 3532
= 3536 3515
= 3532 1
+ 858 3433
+ 691 3439
= 3540 1
+ 1518 3433
+ 3489 3439
= 3543 3499
* 594 1
* 1 594
= 3545 3546
spec 66 328 432
spec 3547 106 3548
refl 3542
law 3550
subst 3544 3433 3472 3549 3551
+ 1 3439
= 3540 3553
spec 3547 1 3548
refl 3539
law 3556
subst 3554 858 1518 3555 3557
subst 3541 3542 3486 3552 3558
* 594 8
+ 691 3545
= 3560 3561
* 699 8
* 699 1
+ 1112 3564
= 3563 3565
all 3566
spec 74 328 432
spec 3567 1 3568
spec 3562 106 3569
subst 3538 3539 3486 3559 3570
refl 3535
law 3572
subst 3537 3529 3486 3571 3573
+ 1 3532
= 3533 3575
= 3531 1
+ 59 3445
+ 69 3450
+ 1 3450
= 3579 3580
refl 3578
law 3582
subst 3581 59 64 2560 3583
spec 2577 1 2578
spec 72 106 3585
subst 3577 3578 3485 3584 3586
refl 3530
law 3588
subst 3576 3528 3485 3587 3589
subst 3534 3535 3487 3574 3590
* 3481 1
+ 70 3545
= 3592 3593
* 129 1
+ 284 59
= 3595 3596
all 3597
spec 80 5 432
spec 3598 328 3599
spec 3594 3001 3600
subst 3484 3530 3487 3591 3601
subst 3484 3487 3475 3527 3602
* 619 107
* 3481 3011
= 3605 3592
refl 3604
law 3607
subst 3606 107 3001 3016 3608
* 1 3011
= 3477 3610
+ 1 594
= 684 3612
spec 15 328 432
spec 3613 5 3614
refl 3476
law 3616
subst 3611 3454 619 3615 3617
subst 3479 3604 3480 3609 3618
subst 3479 3480 3475 3603 3619
subst 3478 3476 3475 3620 3617
+ 1518 3445
+ 64 3622
+ 3472 3623
+ 3489 3450
+ 2437 3625
+ 3490 3626
= 3627 1
+ 3472 3622
+ 64 3629
+ 3490 3625
+ 2437 3631
= 3632 2528
= 3631 1
+ 3472 3445
+ 1518 3635
+ 3490 3450
+ 3489 3637
= 3638 3499
+ 3490 1
+ 1 3490
= 3640 3641
spec 15 3472 432
spec 3642 3445 3643
refl 3636
law 3645
subst 3639 3635 3473 3644 3646
+ 3490 3499
+ 3489 3640
= 3648 3649
* 328 699
+ 3651 8
+ 3651 1
+ 5 3653
= 3652 3654
all 3655
spec 34 3472 432
spec 3656 1518 3657
spec 3650 3445 3658
subst 3634 3636 3474 3647 3659
refl 3630
law 3661
subst 3633 3629 3474 3660 3662
+ 3490 2528
+ 2437 3640
= 3664 3665
spec 3656 64 3657
spec 3666 3622 3667
subst 3628 3630 3475 3663 3668
* 3454 1
+ 3445 3670
+ 3472 3671
+ 3490 3462
= 3673 3640
= 3462 1
+ 64 1518
+ 3445 3676
+ 2437 3489
+ 3450 3678
= 3679 1
+ 3445 1518
+ 64 3681
+ 3450 3489
+ 2437 3683
= 3684 2528
= 3501 3580
spec 15 3445 432
spec 3686 1518 3687
refl 3682
law 3689
subst 3685 3681 3622 3688 3690
+ 3450 2528
= 3692 3516
spec 3508 64 3509
spec 3693 1518 3694
subst 3680 3682 3623 3691 3695
= 3462 3501
= 3461 1
* 619 1
* 3481 5
= 3700 1
+ 59 858
+ 69 691
= 3703 1
+ 64 858
+ 2437 691
= 3706 2528
refl 3705
law 3708
subst 3707 858 1518 3555 3709
+ 1 691
= 3703 3711
refl 3702
law 3713
subst 3712 59 64 2560 3714
subst 3704 3705 3676 3710 3715
spec 3594 1 3600
subst 3701 3702 3676 3716 3717
= 3461 64
refl 3670
law 3720
subst 3719 3454 619 3615 3721
subst 3698 3699 3676 3718 3722
refl 3671
law 3724
subst 3697 3670 3676 3723 3725
subst 3675 3677 3623 3696 3726
refl 3672
law 3728
subst 3674 3671 3623 3727 3729
+ 1 3462
= 3463 3731
+ 3433 3671
refl 3733
law 3734
subst 3732 3433 3472 3549 3735
subst 3471 3672 3624 3730 3736
subst 3471 3624 3475 3669 3737
subst 3471 3475 3476 3621 3738
subst 3465 107 17 3470 3739
subst 3453 3454 121 3460 3740
mp 3448 3449 3741
intro 3742
mp 3444 432 3743
intro 3744
gen 3745
mp 110 432 3746
intro 3747
dne 3748
mp 3438 432 3749
intro 3750
gen 3751
mp 125 432 3752
intro 3753
dne 3754
intro 3755
intro 3756
gen 3757
gen 3758
gen 3759
gen 3760
mp 152 3432 3761
intro 3762
+ 328 106
+ 3764 1
= 3765 127
imp 3766 83
all 3767
imp 3768 83
+ 594 121
+ 3770 1
= 3771 3764
imp 3772 83
all 3773
imp 3774 83
+ 3764 8
= 3776 127
spec 3773 8 432
+ 3770 18
= 3779 3001
+ 3455 1
= 3779 3781
= 3779 1
+ 106 328
+ 5 3784
+ 1 3785
+ 3454 107
+ 3455 3011
= 1 3788
= 3788 1
+ 619 3001
+ 3481 3482
= 3792 1
+ 1 3784
+ 5 3794
spec 32 3784 2777
+ 328 3001
+ 5 3797
+ 594 3482
+ 17 3799
= 3800 25
= 3799 1
+ 1 3764
+ 5 3770
= 3804 8
spec 3613 106 3614
refl 3803
law 3807
subst 3805 3764 3784 3806 3808
+ 594 8
+ 5 684
= 3810 3811
+ 699 8
+ 5 700
= 3813 3814
all 3815
spec 34 328 432
spec 3816 1 3817
spec 3812 106 3818
subst 3802 3803 3794 3809 3819
refl 3798
law 3821
subst 3801 3797 3794 3820 3822
+ 3481 1
+ 17 684
= 3824 3825
+ 129 1
= 3827 2532
all 3828
spec 23 5 432
spec 3829 328 3830
spec 3826 3001 3831
subst 3793 3798 3795 3823 3832
subst 3793 3795 3786 3796 3833
+ 619 107
+ 3481 3011
= 3836 3824
refl 3835
law 3838
subst 3837 107 3001 3016 3839
+ 1 3011
= 3788 3841
refl 3787
law 3843
subst 3842 3454 619 3615 3844
subst 3790 3835 3791 3840 3845
subst 3790 3791 3786 3834 3846
subst 3789 3787 3786 3847 3844
+ 3784 13
+ 121 594
+ 3850 218
= 3851 1
+ 1 619
+ 106 3853
+ 5 3481
+ 121 3855
= 3856 1
+ 106 619
+ 1 3858
+ 121 3481
+ 5 3860
= 3861 8
+ 121 25
+ 17 122
= 3863 3864
spec 3026 5 3027
spec 3865 328 3866
refl 3859
law 3868
subst 3862 3858 3785 3867 3869
+ 121 8
+ 5 122
= 3871 3872
spec 3026 1 3027
spec 3873 619 3874
subst 3857 3859 3786 3870 3875
+ 328 13
+ 106 3877
+ 594 218
+ 121 3879
= 3880 122
= 3879 1
+ 1 3454
+ 5 3455
= 3884 8
refl 3883
law 3886
subst 3885 3454 619 3615 3887
spec 3812 5 3818
subst 3882 3883 3853 3888 3889
refl 3878
law 3891
subst 3881 3877 3853 3890 3892
+ 3850 1
+ 121 684
= 3894 3895
+ 3454 1
= 3897 3023
all 3898
spec 23 106 432
spec 3899 328 3900
spec 3896 13 3901
subst 3852 3878 3854 3893 3902
subst 3852 3854 3786 3876 3903
+ 3784 8
+ 3850 18
= 3906 3894
refl 3905
law 3908
subst 3907 8 13 2847 3909
+ 1 18
= 3779 3911
refl 3776
law 3913
subst 3912 3764 3784 3806 3914
subst 3783 3905 3849 3910 3915
subst 3783 3849 3786 3904 3916
subst 3783 3786 3787 3848 3917
subst 3782 107 17 3470 3918
subst 3780 3454 121 3460 3919
mp 3777 3778 3920
intro 3921
mp 3775 432 3922
intro 3923
gen 3924
mp 110 432 3925
intro 3926
dne 3927
mp 3769 432 3928
intro 3929
gen 3930
mp 125 432 3931
intro 3932
dne 3933
intro 3934
intro 3935
gen 3936
gen 3937
gen 3938
gen 3939
mp 139 3763 3940
intro 3941
= 122 17
imp 3943 83
all 3944
imp 3945 83
= 3871 17
spec 1308 8 432
+ 328 18
= 3949 1
= 3949 13
+ 328 17
= 1 3952
refl 3011
law 3954
subst 3953 3011 106 432 3955
subst 795 106 3011 3956 2401
+ 1 3482
+ 3011 1
+ 3952 5
= 1 3960
= 3960 1
+ 3482 1
+ 17 328
+ 3964 5
= 3965 1
+ 5 1446
spec 32 121 2777
+ 17 3454
= 3969 25
= 673 1449
spec 15 121 432
spec 3971 1 3972
refl 3872
law 3974
subst 3970 122 1446 3973 3975
+ 3964 1
+ 17 673
= 3977 3978
spec 3829 121 3830
spec 3979 1 3980
subst 3966 3872 3967 3976 3981
subst 3966 3967 3958 3968 3982
= 3960 13
spec 3971 5 3972
refl 3959
law 3986
subst 3984 3011 3482 3985 3987
subst 3962 3963 3958 3983 3988
subst 3961 3959 3958 3989 3987
+ 121 13
+ 328 218
= 3992 1
+ 5 3952
= 3994 8
refl 3841
law 3996
subst 3995 3011 3482 3985 3997
all 3812
spec 34 121 432
spec 3999 1 4000
spec 3025 5 4001
subst 3993 3841 3958 3998 4002
= 3949 673
refl 3871
law 4005
subst 4004 8 13 2847 4006
subst 3950 3991 3958 4003 4007
subst 3950 3958 3959 3990 4008
subst 3951 3011 106 3957 4009
subst 3950 107 17 3470 4010
mp 3947 3948 4011
intro 4012
mp 1310 432 4013
intro 4014
gen 4015
mp 110 432 4016
intro 4017
dne 4018
mp 3946 432 4019
intro 4020
gen 4021
mp 110 432 4022
intro 4023
dne 4024
intro 4025
intro 4026
gen 4027
gen 4028
gen 4029
mp 120 3942 4030
intro 4031
= 553 1
spec 100 0 432
= 555 1
subst 4035 5 1 432 559
mp 4033 4034 4036
intro 4037
intro 4038
gen 4039
gen 4040
mp 105 4032 4041
intro 4042
= 3033 178
spec 94 51 432
= 1 6
subst 4046 178 228 3052 3234
subst 3037 228 178 4047 3035
mp 4044 4045 4048
intro 4049
gen 4050
mp 97 4043 4051
intro 4052
spec 89 1 432
mp 3 4054 983
intro 4055
gen 4056
mp 92 4053 4057
intro 4058
= 3038 1
spec 84 0 432
mp 4060 4061 3042
intro 4062
gen 4063
mp 87 4059 4064
intro 4065
+ 106 17
* 4067 5
= 4068 1
* 1 18
* 5 4067
= 4071 1
+ 988 64
+ 3445 2437
= 4074 1
+ 70 64
+ 142 2437
= 4077 2030
spec 66 1 432
spec 65 5 4079
refl 4076
law 4081
subst 4078 64 59 4080 4082
+ 1 2437
= 4074 4084
spec 65 17 4079
refl 4073
law 4087
subst 4085 988 70 4086 4088
subst 4075 4076 77 4083 4089
* 5 107
+ 3445 59
= 4091 4092
spec 74 1 432
spec 73 17 4094
spec 4093 5 4095
subst 4072 4073 77 4090 4096
* 4067 1
* 1 4067
= 4098 4099
spec 66 18 432
spec 4100 1 4101
subst 4069 4070 77 4097 4102
gen 4103
gen 4104
gen 4105
mp 81 4066 4106
intro 4107
* 17 3258
* 17 178
+ 69 4110
= 4109 4111
imp 72 4112
all 4113
* 5 3038
* 5 0
+ 59 4116
= 4115 4117
ind 72
* 17 553
= 4120 1
= 69 1
+ 59 0
+ 69 0
= 4124 263
* 17 0
= 1 4126
mul0 5
law 4128
refl 4116
law 4130
subst 4127 4116 0 4129 4131
refl 4123
law 4133
subst 4125 0 4116 4132 4134
= 1 4124
add0 59
law 4137
subst 4136 4123 59 4138 4134
subst 4122 4123 4117 4135 4139
= 4120 70
refl 4115
law 4142
subst 4141 3038 1 3042 4143
subst 4121 59 4117 4140 4144
mp 4118 4119 4145
* 106 3272
= 4147 1
* 17 9
s 18
* 106 4150
= 4151 1
+ 68 17
* 106 18
+ 4154 106
= 4155 1
+ 71 17
+ 388 142
+ 4158 106
= 4159 1
+ 70 17
+ 69 4161
+ 142 106
+ 388 4163
= 4164 389
* 106 6
= 1 4166
mulS 17 1
law 4168
refl 4110
law 4170
subst 4167 4110 4161 4169 4171
refl 4162
law 4173
subst 4165 4161 4110 4172 4174
+ 4158 1
+ 388 2030
= 4176 4177
+ 1049 1
+ 354 8
= 4179 4180
all 4181
spec 23 69 432
spec 4182 70 4183
spec 4178 17 4184
subst 4160 4162 4111 4175 4185
= 4155 3001
refl 4153
law 4188
subst 4187 68 71 432 4189
subst 4156 4157 4111 4186 4190
mulS 17 8
law 4192
subst 4152 4153 4111 4191 4193
= 4147 284
addS 5 1
law 4196
refl 4109
law 4198
subst 4195 3258 9 4197 4199
subst 4148 4149 4111 4194 4200
intro 4201
gen 4202
mp 4114 4146 4203
gen 4204
gen 4205
mp 75 4108 4206
intro 4207
* 5 178
* 178 5
= 4209 4210
imp 65 4211
all 4212
* 1 0
= 4214 48
ind 65
= 4116 1
= 1 986
spec 49 1 432
refl 48
law 4220
subst 4218 48 0 4219 4221
mul0 1
law 4223
subst 4217 0 48 4222 4224
mp 4215 4216 4225
* 17 6
= 4227 1
+ 59 5
+ 69 17
= 4230 1
* 6 17
= 1 4232
spec 62 1 432
spec 61 5 4234
refl 4210
law 4236
subst 4233 4210 2526 4235 4237
= 4230 42
refl 4229
law 4240
subst 4239 59 64 432 4241
subst 4231 2526 4210 4238 4242
mulS 5 1
law 4244
subst 4228 4229 4210 4243 4245
intro 4246
gen 4247
mp 4213 4226 4248
gen 4249
mp 67 4208 4250
intro 4251
* 6 178
+ 4209 178
= 4253 4254
imp 61 4255
all 4256
+ 4214 0
= 2189 4258
ind 61
= 2193 1
+ 4116 0
= 1 4262
add0 4214
law 4264
refl 4258
law 4266
subst 4263 4258 4214 4265 4267
= 1 4116
refl 4214
law 4270
subst 4269 4214 0 4224 4271
subst 949 4214 4258 4268 4272
subst 4261 0 4258 4273 2197
mp 4259 4260 4274
* 153 6
= 4276 1
+ 1344 153
= 4278 1
+ 60 6
+ 69 5
+ 4281 153
= 4282 1
+ 60 5
s 4284
+ 4281 17
s 4286
= 4287 1
+ 4229 1
s 4289
+ 4230 5
s 4291
= 4292 1
+ 4229 178
+ 4230 6
= 4295 3260
= 1 4227
refl 4209
law 4298
subst 4297 4209 4229 4245 4299
refl 4294
law 4301
subst 4296 4229 4209 4300 4302
= 1 4295
addS 4229 1
law 4305
subst 4304 4294 4290 4306 4302
subst 4293 4294 4254 4303 4307
= 4287 178
+ 4281 1
+ 263 5
= 4310 4311
+ 974 1
+ 389 5
= 4313 4314
all 4315
spec 29 59 432
spec 4316 1 4317
spec 4312 5 4318
refl 4285
law 4320
subst 4309 4284 4289 4319 4321
subst 4288 4290 4254 4308 4322
addS 60 5
law 4324
subst 4283 4285 4254 4323 4325
= 4278 3264
subst 4327 58 60 432 2327
subst 4279 4280 4254 4326 4328
mulS 6 1
law 4330
subst 4277 2325 4254 4329 4331
intro 4332
gen 4333
mp 4257 4275 4334
gen 4335
mp 63 4252 4336
intro 4337
* 51 178
= 4339 178
imp 56 4340
all 4341
* 51 0
= 4343 0
ind 56
mul0 51
law 4346
mp 4344 4345 4347
* 51 6
= 4349 1
+ 55 51
+ 2612 51
= 4352 1
+ 55 0
s 4354
+ 2612 0
s 4356
= 4357 1
s 55
s 2612
= 4360 178
refl 4359
law 4362
subst 4361 55 1 432 4363
= 4357 178
add0 55
law 4366
refl 4355
law 4368
subst 4365 4354 55 4367 4369
subst 4358 4359 178 4364 4370
addS 55 0
law 4372
subst 4353 4355 178 4371 4373
mulS 51 1
law 4375
subst 4350 4351 178 4374 4376
intro 4377
gen 4378
mp 4342 4348 4379
mp 57 4338 4380
intro 4381
= 2539 1
+ 4214 1
+ 4116 5
= 4385 1
= 4385 13
refl 4384
law 4388
subst 4387 4214 0 4224 4389
subst 4386 2 1 983 4390
mulS 1 0
law 4392
subst 4383 4384 1 4391 4393
gen 4394
mp 54 4382 4395
intro 4396
* 0 178
= 4398 0
imp 49 4399
all 4400
* 0 0
= 4402 0
ind 49
mul0 0
law 4405
mp 4403 4404 4406
* 0 6
= 4408 1
+ 48 0
+ 986 0
= 4411 1
add0 48
law 4413
subst 4412 48 0 432 4414
mulS 0 1
law 4416
subst 4409 4410 0 4415 4417
intro 4418
gen 4419
mp 4401 4407 4420
mp 50 4397 4421
intro 4422
= 107 25
= 106 17
imp 4424 4425
= 122 8
imp 4427 1067
all 4428
spec 40 17 432
spec 4429 5 4430
spec 4426 1 4431
= 129 1
= 3342 1
spec 14 5 3034
subst 4434 13 8 4435 432
subst 4433 42 8 4436 3381
mp 36 4432 4437
intro 4438
gen 4439
gen 4440
gen 4441
mp 47 4423 4442
intro 4443
+ 17 178
= 4445 3258
imp 4446 37
imp 38 4447
all 4448
= 553 3038
imp 4450 98
ind 38
subst 4035 3038 1 3042 432
subst 371 553 1 4453 3279
intro 4454
mp 4451 4452 4455
= 3337 9
inj 25 8
law 4458
+ 106 6
= 4460 1
subst 4461 3258 9 4197 432
= 1 4460
addS 17 1
law 4464
refl 4445
law 4466
subst 4463 4445 3337 4465 4467
subst 3340 4445 9 4462 4468
mp 4457 4459 4469
mp 36 432 4470
intro 4471
intro 4472
gen 4473
mp 4449 4456 4474
gen 4475
gen 4476
mp 41 4444 4477
intro 4478
+ 106 18
= 4480 1
+ 4067 5
= 4482 1
+ 17 107
= 2382 4484
spec 3829 17 3830
spec 4485 1 4486
= 4482 13
spec 3350 5 3351
refl 19
law 4490
subst 4488 18 218 4489 4491
subst 4483 219 31 4487 4492
= 1 4482
+ 4067 1
+ 106 25
= 4495 4496
= 3959 3871
all 4498
spec 23 17 432
spec 4499 5 4500
spec 4497 1 4501
subst 4494 19 20 4502 4491
subst 4481 19 31 4493 4503
gen 4504
gen 4505
gen 4506
mp 35 4479 4507
intro 4508
+ 17 13
+ 129 17
= 1 4511
spec 4499 1 4500
spec 3828 5 4513
refl 26
law 4515
subst 4512 26 4510 4514 4516
= 4480 107
refl 20
law 4519
subst 4518 8 13 2847 4520
subst 4481 4510 26 4517 4521
subst 4483 20 26 4522 4502
gen 4523
gen 4524
gen 4525
mp 30 4509 4526
intro 4527
+ 18 178
+ 17 3258
= 4529 4530
imp 21 4531
all 4532
+ 8 0
+ 5 3038
= 4534 4535
ind 21
+ 18 0
= 4538 1
= 18 25
= 1 553
refl 3038
law 4542
subst 4541 3038 1 3042 4543
refl 8
law 4545
subst 4540 1 3038 4544 4546
add0 8
law 4548
subst 4539 8 4535 4547 4549
mp 4536 4537 4550
+ 4067 6
= 4552 1
s 19
s 4482
= 4555 1
s 20
s 4480
= 4558 1
+ 17 9
+ 106 4150
= 4561 107
= 1 3272
subst 4563 3258 9 4197 3310
refl 4560
law 4565
subst 4562 9 3258 4564 4566
= 1 4561
addS 17 8
law 4569
subst 4568 4560 4557 4570 4566
subst 4559 4560 4530 4567 4571
= 4555 178
refl 4554
law 4574
subst 4573 19 20 432 4575
subst 4556 4557 4530 4572 4576
addS 18 1
law 4578
subst 4553 4554 4530 4577 4579
intro 4580
gen 4581
mp 4533 4551 4582
gen 4583
gen 4584
mp 24 4528 4585
intro 4586
+ 178 5
= 3258 4588
imp 14 4589
all 4590
= 3038 2
ind 14
+ 0 5
= 1 4594
refl 2
law 4596
subst 4595 2 1 983 4597
subst 4033 1 2 4598 3042
mp 4592 4593 4599
= 4150 1
s 13
+ 6 17
= 1 4603
spec 11 1 432
spec 10 5 4605
refl 4588
law 4607
subst 4604 4588 4602 4606 4608
= 4150 178
refl 9
law 4611
subst 4610 8 13 432 4612
subst 4601 4602 4588 4609 4613
subst 3273 9 4588 4614 4197
intro 4615
gen 4616
mp 4591 4600 4617
gen 4618
mp 16 4587 4619
intro 4620
+ 6 178
s 3258
= 4622 4623
imp 10 4624
all 4625
+ 178 0
= 4627 3039
ind 10
+ 6 0
= 4630 1
subst 3211 1 3038 4544 3234
add0 178
law 4633
subst 4631 178 3039 4632 4634
mp 4628 4629 4635
+ 153 6
= 4637 1
s 7
s 3274
= 4640 1
s 9
s 4150
= 4643 178
refl 4642
law 4645
subst 4644 9 3258 4564 4646
= 4640 178
refl 4639
law 4649
subst 4648 7 9 432 4650
subst 4641 4642 4623 4647 4651
addS 6 1
law 4653
subst 4638 4639 4623 4652 4654
intro 4655
gen 4656
mp 4626 4636 4657
gen 4658
mp 12 4621 4659
intro 4660
+ 0 178
= 4662 178
imp 3 4663
all 4664
+ 0 0
= 4666 0
ind 3
add0 0
law 4669
mp 4667 4668 4670
+ 0 6
= 4672 1
s 2
s 4594
= 4675 178
refl 4674
law 4677
subst 4676 2 1 432 4678
addS 0 1
law 4680
subst 4673 4674 178 4679 4681
intro 4682
gen 4683
mp 4665 4671 4684
mp 4 4661 4685"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 7
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 7 result2
    (link Peanis.Theory.pa target part2.rest 2 result3 bodyOk))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (n1 + n0)) → False)) → False) → (((Nat.succ 0) + n2) = (n1 + n0))) → ((((∀ n4 : Nat, ((((n1 + n0) + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → False)) → False) → (((((n0 = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n0) → False)) → False) → ((((n0 * n3) + n4) = n2) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ 0) + n4) = (n1 + n0))) → (((Nat.succ 0) + n2) = (n1 + n0))) ∧ ((∃ n4 : Nat, (((n1 + n0) + n4) = (Nat.succ 0))) → (n2 = 0))) → ((((n0 = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n0)) ∧ (((n0 * n3) + n4) = n2))))) → (∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)))))))))) :=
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
