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
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n11
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
* 23 5
s 49
+ 50 3
s 23
* 52 32
s 53
= 51 54
imp 55 9
all 56
imp 57 9
* 3 54
+ 59 49
= 39 60
imp 61 9
all 62
imp 63 9
imp 64 9
imp 58 65
imp 66 9
imp 48 67
imp 29 68
all 69
all 70
s 39
+ 72 3
v n9
s 74
* 75 5
s 76
= 73 77
imp 78 9
all 79
imp 80 9
* 3 77
+ 82 39
= 13 83
imp 84 9
all 85
imp 86 9
imp 87 9
imp 81 88
imp 89 9
imp 90 9
imp 71 91
imp 92 9
imp 93 9
imp 22 94
imp 95 9
imp 96 9
all 97
imp 98 9
imp 99 9
all 100
imp 101 9
+ 1 3
+ 74 1
v n8
+ 104 105
= 103 106
imp 107 9
all 108
imp 109 9
+ 105 1
v n7
+ 111 112
= 103 113
imp 110 114
+ 106 3
= 116 1
imp 117 9
all 118
imp 119 9
= 3 0
imp 120 121
imp 122 9
imp 115 123
imp 124 9
= 31 105
imp 126 9
all 127
imp 128 9
= 5 0
imp 129 130
+ 105 3
= 132 5
imp 133 9
all 134
imp 135 9
+ 25 32
= 137 39
= 24 74
imp 139 9
all 140
imp 141 9
imp 142 68
all 143
all 144
v n5
s 146
+ 147 3
s 112
* 149 5
s 150
= 148 151
imp 152 9
all 153
imp 154 9
* 3 151
+ 156 146
= 13 157
imp 158 9
all 159
imp 160 9
imp 161 9
imp 155 162
imp 163 9
imp 164 9
imp 145 165
imp 166 9
imp 167 9
imp 22 168
imp 169 9
imp 170 9
all 171
imp 172 9
imp 173 9
all 174
imp 175 9
v n16
= 24 177
imp 178 9
all 179
imp 180 9
imp 181 68
all 182
all 183
v n14
s 185
* 186 5
s 187
= 73 188
imp 189 9
all 190
imp 191 9
* 3 188
+ 193 39
= 13 194
imp 195 9
all 196
imp 197 9
imp 198 9
imp 192 199
imp 200 9
imp 201 9
imp 184 202
imp 203 9
imp 204 9
imp 22 205
imp 206 9
imp 207 9
all 208
imp 209 9
imp 210 9
all 211
imp 212 9
= 24 105
imp 214 9
all 215
imp 216 9
imp 217 68
all 218
all 219
s 32
+ 221 3
v n6
s 223
* 224 5
s 225
= 222 226
imp 227 9
all 228
imp 229 9
* 3 226
+ 231 32
= 13 232
imp 233 9
all 234
imp 235 9
imp 236 9
imp 230 237
imp 238 9
imp 239 9
imp 220 240
imp 241 9
imp 242 9
imp 22 243
imp 244 9
imp 245 9
all 246
imp 247 9
imp 248 9
all 249
imp 250 9
* 5 3
* 252 146
= 253 13
imp 254 9
imp 251 255
imp 256 9
imp 257 9
imp 213 258
imp 259 9
imp 260 9
imp 176 261
imp 262 9
imp 263 9
imp 138 264
imp 265 9
imp 266 9
all 267
imp 268 9
imp 269 9
all 270
imp 271 9
imp 272 9
all 273
imp 274 9
imp 275 9
all 276
imp 277 9
imp 136 278
imp 279 9
imp 131 280
imp 281 9
imp 282 9
imp 125 283
imp 284 9
imp 285 9
all 286
imp 287 9
= 146 252
imp 289 9
imp 288 290
imp 291 9
imp 292 9
imp 102 293
imp 294 9
imp 295 9
all 296
imp 297 9
imp 298 9
all 299
imp 300 9
v n10
+ 302 74
= 24 303
imp 304 9
all 305
imp 306 9
imp 307 68
all 308
all 309
+ 105 112
s 311
* 312 5
s 313
= 148 314
imp 315 9
all 316
imp 317 9
* 3 314
+ 319 146
= 13 320
imp 321 9
all 322
imp 323 9
imp 324 9
imp 318 325
imp 326 9
imp 327 9
imp 310 328
imp 329 9
imp 330 9
imp 22 331
imp 332 9
imp 333 9
all 334
imp 335 9
imp 336 9
all 337
imp 338 9
= 24 302
imp 340 9
all 341
imp 342 9
imp 343 68
all 344
all 345
s 105
* 347 5
s 348
= 73 349
imp 350 9
all 351
imp 352 9
* 3 349
+ 354 39
= 13 355
imp 356 9
all 357
imp 358 9
imp 359 9
imp 353 360
imp 361 9
imp 362 9
imp 346 363
imp 364 9
imp 365 9
imp 22 366
imp 367 9
imp 368 9
all 369
imp 370 9
imp 371 9
all 372
imp 373 9
imp 130 121
= 103 13
imp 376 9
all 377
imp 378 9
= 31 32
imp 380 9
all 381
imp 382 9
* 13 5
+ 384 3
= 385 32
imp 386 9
imp 383 387
imp 388 9
imp 389 9
all 390
imp 391 9
imp 379 392
imp 393 9
imp 375 394
imp 395 9
= 32 3
imp 396 397
imp 374 398
imp 339 399
imp 301 400
all 401
all 402
all 403
all 404
all 405
all 406"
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
+ 51 1
= 231 5
imp 232 89
all 233
imp 234 89
imp 235 197
all 236
= 7 17
imp 238 89
all 239
imp 240 89
imp 200 241
all 242
all 243
s 127
+ 245 1
v n5
s 247
= 246 248
imp 249 89
all 250
imp 251 89
* 245 5
+ 253 112
= 254 247
* 245 1
+ 256 17
= 257 247
imp 258 204
imp 255 259
imp 252 260
all 261
all 262
all 263
all 264
all 265
all 266
s 112
+ 268 1
= 269 247
imp 270 89
all 271
imp 272 89
* 127 112
+ 274 17
= 275 247
imp 276 89
imp 273 277
imp 278 89
= 7 247
imp 280 89
all 281
imp 282 89
* 127 5
+ 284 1
= 285 247
imp 286 89
imp 283 287
imp 288 89
= 112 5
= 17 1
imp 291 89
imp 290 292
imp 293 89
imp 289 294
imp 279 295
all 296
all 297
all 298
all 299
all 300
all 301
= 17 0
= 5 0
imp 303 304
= 231 112
imp 306 89
all 307
imp 308 89
= 7 127
imp 310 89
all 311
imp 312 89
* 112 17
+ 314 1
= 315 127
imp 316 89
imp 313 317
imp 318 89
imp 319 89
all 320
imp 321 89
imp 309 322
imp 323 89
imp 305 324
imp 325 89
imp 303 191
+ 148 1
= 328 127
imp 329 89
imp 313 330
imp 331 89
imp 332 89
all 333
imp 334 89
imp 309 335
imp 336 89
imp 327 337
imp 338 89
imp 339 104
imp 326 340
all 341
all 342
all 343
all 344
= 7 112
imp 346 89
all 347
imp 348 89
+ 69 1
= 350 112
imp 351 89
imp 349 352
imp 353 89
imp 354 326
all 355
all 356
all 357
all 358
= 169 268
imp 360 89
all 361
imp 362 89
* 268 1
+ 364 17
= 365 127
imp 366 89
all 367
imp 368 89
imp 369 89
imp 363 370
imp 371 89
= 7 268
imp 373 89
all 374
imp 375 89
+ 364 5
= 377 127
imp 378 89
all 379
imp 380 89
imp 381 89
imp 376 382
imp 383 89
imp 384 104
imp 372 385
all 386
all 387
all 388
all 389
* 168 112
s 391
= 7 392
imp 393 89
all 394
imp 395 89
* 1 392
+ 397 5
= 127 398
imp 399 89
all 400
imp 401 89
imp 402 89
imp 396 403
imp 404 89
* 392 1
+ 406 5
= 407 127
imp 408 89
all 409
imp 410 89
imp 411 89
imp 396 412
imp 413 89
imp 405 414
all 415
all 416
all 417
all 418
* 268 127
s 420
= 169 421
imp 422 89
all 423
imp 424 89
* 1 421
+ 426 17
= 247 427
imp 428 89
all 429
imp 430 89
imp 431 89
imp 425 432
imp 433 89
= 7 421
imp 435 89
all 436
imp 437 89
+ 426 5
= 247 439
imp 440 89
all 441
imp 442 89
imp 443 89
imp 438 444
imp 445 89
imp 446 104
imp 434 447
all 448
all 449
all 450
all 451
all 452
s 51
+ 454 1
* 51 5
s 456
= 455 457
imp 458 89
all 459
imp 460 89
* 1 457
+ 462 51
= 17 463
imp 464 89
all 465
imp 466 89
imp 467 89
imp 461 468
imp 469 89
= 169 0
imp 471 89
all 472
imp 473 89
* 168 5
s 475
+ 476 1
s 168
* 478 112
s 479
= 477 480
imp 481 89
all 482
imp 483 89
* 1 480
+ 485 475
= 127 486
imp 487 89
all 488
imp 489 89
imp 490 89
imp 484 491
imp 492 89
imp 405 493
imp 474 494
all 495
all 496
= 269 457
imp 498 89
all 499
imp 500 89
+ 462 112
= 17 502
imp 503 89
all 504
imp 505 89
imp 506 89
imp 501 507
imp 508 89
imp 509 89
imp 497 510
imp 511 89
imp 512 89
imp 470 513
imp 514 89
imp 515 89
all 516
imp 517 89
imp 518 89
all 519
imp 520 89
= 1 51
imp 521 522
all 523
= 231 6
imp 525 89
all 526
imp 527 89
all 528
= 377 17
imp 530 89
all 531
imp 532 89
imp 533 89
imp 376 534
imp 535 89
imp 536 89
all 537
imp 538 89
all 539
all 540
imp 414 405
all 542
all 543
all 544
all 545
imp 405 89
all 547
imp 548 89
all 549
all 550
all 551
v n6
s 553
= 169 554
imp 555 89
all 556
imp 557 89
imp 558 494
all 559
all 560
s 245
* 562 5
s 563
= 269 564
imp 565 89
all 566
imp 567 89
* 1 564
+ 569 112
= 17 570
imp 571 89
all 572
imp 573 89
imp 574 89
imp 568 575
imp 576 89
imp 577 89
imp 561 578
imp 579 89
imp 580 89
imp 470 581
imp 582 89
imp 583 89
all 584
imp 585 89
imp 586 89
all 587
imp 588 89
v n7
= 169 590
imp 591 89
all 592
imp 593 89
imp 594 494
all 595
all 596
* 248 5
s 598
= 269 599
imp 600 89
all 601
imp 602 89
* 1 599
+ 604 112
= 17 605
imp 606 89
all 607
imp 608 89
imp 609 89
imp 603 610
imp 611 89
imp 612 89
imp 597 613
imp 614 89
imp 615 89
imp 470 616
imp 617 89
imp 618 89
all 619
imp 620 89
imp 621 89
all 622
imp 623 89
* 168 1
= 5 625
imp 626 89
imp 624 627
imp 628 89
imp 629 89
all 630
imp 631 89
imp 589 632
all 633
all 634
= 231 17
imp 636 89
all 637
imp 638 89
= 231 69
imp 640 89
all 641
imp 642 89
imp 235 643
imp 639 644
all 645
all 646
= 169 553
imp 648 89
all 649
imp 650 89
imp 651 494
all 652
all 653
s 253
= 269 655
imp 656 89
all 657
imp 658 89
* 1 655
+ 660 112
= 17 661
imp 662 89
all 663
imp 664 89
imp 665 89
imp 659 666
imp 667 89
imp 668 89
imp 654 669
imp 670 89
imp 671 89
imp 470 672
imp 673 89
imp 674 89
all 675
imp 676 89
imp 677 89
all 678
imp 679 89
imp 680 235
all 681
all 682
imp 470 89
imp 497 684
imp 685 89
imp 686 89
imp 470 687
imp 688 89
imp 689 89
all 690
imp 691 89
imp 692 89
all 693
imp 694 89
* 112 1
= 696 17
imp 697 89
all 698
imp 699 89
= 696 69
imp 701 89
all 702
imp 703 89
imp 700 704
all 705
all 706
all 707
imp 173 108
all 709
all 710
= 25 69
imp 712 89
all 713
imp 714 89
imp 235 715
all 716
all 717
= 8 112
imp 719 89
all 720
imp 721 89
= 59 17
imp 723 89
all 724
imp 725 89
imp 722 726
imp 235 727
all 728
imp 121 89
imp 729 730
imp 731 89
imp 732 89
imp 235 733
imp 734 89
imp 735 89
all 736
imp 737 89
all 738
all 739
* 5 5
* 5 741
s 742
= 58 743
imp 744 89
all 745
imp 746 89
imp 235 747
all 748
* 314 59
* 148 70
= 750 751
all 752
all 753
all 754
all 755
= 231 127
imp 757 89
all 758
imp 759 89
= 8 127
imp 761 89
all 762
imp 763 89
= 59 247
imp 765 89
all 766
imp 767 89
imp 764 768
imp 235 769
all 770
= 25 112
imp 772 89
all 773
imp 774 89
* 168 247
s 776
* 777 5
* 268 247
s 779
* 780 1
s 781
= 778 782
imp 783 89
all 784
imp 785 89
imp 786 89
all 787
imp 788 89
imp 241 789
imp 775 790
imp 771 791
imp 760 792
all 793
all 794
all 795
all 796
s 70
* 5 798
+ 799 1
* 17 800
s 801
s 69
* 803 798
= 802 804
all 805
all 806
all 807
= 59 112
imp 809 89
all 810
imp 811 89
imp 204 812
imp 235 813
all 814
* 6 127
s 816
* 817 1
* 421 17
s 819
= 818 820
imp 821 89
all 822
imp 823 89
imp 349 824
all 825
imp 826 89
all 827
imp 828 89
imp 815 829
imp 639 830
all 831
all 832
s 364
+ 314 5
* 834 835
+ 17 836
* 1 835
+ 838 17
* 839 268
+ 840 5
= 837 841
all 842
all 843
all 844
all 845
* 421 1
= 847 5
imp 848 89
all 849
imp 850 89
+ 247 5
= 852 427
imp 853 89
all 854
imp 855 89
imp 856 89
imp 425 857
imp 858 89
imp 851 859
imp 434 860
all 861
all 862
all 863
all 864
all 865
= 59 127
imp 867 89
all 868
imp 869 89
imp 722 870
imp 235 871
all 872
= 5 427
imp 874 89
all 875
imp 876 89
imp 877 89
imp 425 878
imp 879 89
= 169 247
imp 881 89
all 882
imp 883 89
* 168 553
s 885
= 7 886
imp 887 89
all 888
imp 889 89
* 1 886
+ 891 5
= 590 892
imp 893 89
all 894
imp 895 89
imp 896 89
imp 890 897
imp 898 89
= 112 892
imp 900 89
all 901
imp 902 89
imp 903 89
imp 890 904
imp 905 89
imp 899 906
imp 884 907
all 908
all 909
imp 910 89
imp 880 911
imp 912 89
imp 913 89
all 914
imp 915 89
imp 722 916
imp 873 917
imp 309 918
all 919
all 920
all 921
all 922
imp 405 764
all 924
all 925
all 926
all 927
= 128 5
imp 929 89
all 930
imp 931 89
* 168 127
s 933
= 7 934
imp 935 89
all 936
imp 937 89
* 1 934
+ 939 5
= 112 940
imp 941 89
all 942
imp 943 89
imp 944 89
imp 938 945
imp 946 89
imp 899 947
imp 884 948
all 949
all 950
imp 951 89
all 952
imp 953 89
imp 932 954
imp 729 955
imp 235 956
all 957
all 958
all 959
all 960
* 168 590
s 962
= 7 963
imp 964 89
all 965
imp 966 89
v n8
* 1 963
+ 969 5
= 968 970
imp 971 89
all 972
imp 973 89
imp 974 89
imp 967 975
imp 976 89
imp 977 405
imp 651 978
all 979
all 980
imp 981 89
imp 668 982
imp 983 89
imp 984 89
all 985
imp 986 89
imp 987 89
all 988
imp 989 89
all 990
all 991
all 992
all 993
* 168 968
s 995
= 7 996
imp 997 89
all 998
imp 999 89
v n9
* 1 996
+ 1002 5
= 1001 1003
imp 1004 89
all 1005
imp 1006 89
imp 1007 89
imp 1000 1008
imp 1009 89
imp 1010 899
imp 884 1011
all 1012
all 1013
= 169 112
imp 1015 89
all 1016
imp 1017 89
= 247 940
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
imp 938 1023
imp 1024 89
imp 1025 899
imp 1018 1026
imp 1014 1027
all 1028
all 1029
all 1030
all 1031
all 1032
all 1033
all 1034
* 245 112
s 1036
+ 1037 1
= 1038 564
imp 1039 89
all 1040
imp 1041 89
+ 569 1036
= 17 1043
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
imp 1042 1048
imp 1049 89
imp 1050 89
imp 561 1051
imp 1052 89
imp 1053 89
imp 470 1054
imp 1055 89
imp 1056 89
all 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
imp 680 1062
all 1063
all 1064
imp 680 89
all 1066
imp 1067 89
all 1068
= 0 0
imp 186 1070
+ 127 112
= 1072 247
v n10
= 169 1074
imp 1075 89
all 1076
imp 1077 89
imp 1078 494
all 1079
all 1080
+ 248 1
s 968
* 1083 5
s 1084
= 1082 1085
imp 1086 89
all 1087
imp 1088 89
* 1 1085
+ 1090 247
= 17 1091
imp 1092 89
all 1093
imp 1094 89
imp 1095 89
imp 1089 1096
imp 1097 89
imp 1098 89
imp 1081 1099
imp 1100 89
imp 1101 89
imp 470 1102
imp 1103 89
imp 1104 89
all 1105
imp 1106 89
imp 1107 89
all 1108
imp 1109 89
= 169 1001
imp 1111 89
all 1112
imp 1113 89
imp 1114 494
all 1115
all 1116
s 590
* 1118 5
s 1119
= 246 1120
imp 1121 89
all 1122
imp 1123 89
* 1 1120
+ 1125 127
= 17 1126
imp 1127 89
all 1128
imp 1129 89
imp 1130 89
imp 1124 1131
imp 1132 89
imp 1133 89
imp 1117 1134
imp 1135 89
imp 1136 89
imp 470 1137
imp 1138 89
imp 1139 89
all 1140
imp 1141 89
imp 1142 89
all 1143
imp 1144 89
= 169 968
imp 1146 89
all 1147
imp 1148 89
imp 1149 494
all 1150
all 1151
* 554 5
s 1153
= 269 1154
imp 1155 89
all 1156
imp 1157 89
* 1 1154
+ 1159 112
= 17 1160
imp 1161 89
all 1162
imp 1163 89
imp 1164 89
imp 1158 1165
imp 1166 89
imp 1167 89
imp 1152 1168
imp 1169 89
imp 1170 89
imp 470 1171
imp 1172 89
imp 1173 89
all 1174
imp 1175 89
imp 1176 89
all 1177
imp 1178 89
* 59 0
= 1180 17
imp 1181 89
imp 1179 1182
imp 1183 89
imp 1184 89
imp 1145 1185
imp 1186 89
imp 1187 89
imp 1110 1188
imp 1189 89
imp 1190 89
imp 1073 1191
imp 1192 89
imp 1193 89
all 1194
imp 1195 89
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
all 1200
imp 1201 89
imp 1202 89
all 1203
imp 1204 89
imp 204 1205
imp 1206 89
imp 1071 1207
imp 1208 89
imp 186 1209
all 1210
all 1211
+ 247 112
= 1213 553
v n11
= 169 1215
imp 1216 89
all 1217
imp 1218 89
imp 1219 494
all 1220
all 1221
s 1001
* 1223 5
s 1224
= 1082 1225
imp 1226 89
all 1227
imp 1228 89
* 1 1225
+ 1230 247
= 17 1231
imp 1232 89
all 1233
imp 1234 89
imp 1235 89
imp 1229 1236
imp 1237 89
imp 1238 89
imp 1222 1239
imp 1240 89
imp 1241 89
imp 470 1242
imp 1243 89
imp 1244 89
all 1245
imp 1246 89
imp 1247 89
all 1248
imp 1249 89
= 246 1085
imp 1251 89
all 1252
imp 1253 89
+ 1090 127
= 17 1255
imp 1256 89
all 1257
imp 1258 89
imp 1259 89
imp 1254 1260
imp 1261 89
imp 1262 89
imp 1081 1263
imp 1264 89
imp 1265 89
imp 470 1266
imp 1267 89
imp 1268 89
all 1269
imp 1270 89
imp 1271 89
all 1272
imp 1273 89
* 59 127
= 1275 17
+ 1118 1
= 1277 553
imp 1278 89
all 1279
imp 1280 89
= 127 0
imp 1281 1282
+ 553 1
= 1284 590
imp 1285 89
all 1286
imp 1287 89
+ 1001 112
= 1289 1074
v n15
= 169 1291
imp 1292 89
all 1293
imp 1294 89
imp 1295 494
all 1296
all 1297
v n13
s 1299
* 1300 5
s 1301
= 1082 1302
imp 1303 89
all 1304
imp 1305 89
* 1 1302
+ 1307 247
= 17 1308
imp 1309 89
all 1310
imp 1311 89
imp 1312 89
imp 1306 1313
imp 1314 89
imp 1315 89
imp 1298 1316
imp 1317 89
imp 1318 89
imp 470 1319
imp 1320 89
imp 1321 89
all 1322
imp 1323 89
imp 1324 89
all 1325
imp 1326 89
v n14
= 169 1328
imp 1329 89
all 1330
imp 1331 89
imp 1332 494
all 1333
all 1334
v n12
s 1336
* 1337 5
s 1338
= 246 1339
imp 1340 89
all 1341
imp 1342 89
* 1 1339
+ 1344 127
= 17 1345
imp 1346 89
all 1347
imp 1348 89
imp 1349 89
imp 1343 1350
imp 1351 89
imp 1352 89
imp 1335 1353
imp 1354 89
imp 1355 89
imp 470 1356
imp 1357 89
imp 1358 89
all 1359
imp 1360 89
imp 1361 89
all 1362
imp 1363 89
* 59 968
= 1365 17
imp 1366 89
imp 1179 1367
imp 1368 89
imp 1369 89
imp 1364 1370
imp 1371 89
imp 1372 89
imp 1327 1373
imp 1374 89
imp 1375 89
imp 1290 1376
imp 1377 89
imp 1378 89
all 1379
imp 1380 89
imp 1381 89
all 1382
imp 1383 89
imp 1384 89
all 1385
imp 1386 89
imp 1387 89
all 1388
imp 1389 89
imp 1288 1390
imp 1391 89
imp 1283 1392
imp 1393 89
imp 1276 1394
imp 1179 1395
imp 1274 1396
imp 1250 1397
imp 1214 1398
all 1399
all 1400
all 1401
all 1402
all 1403
all 1404
all 1405
= 7 0
imp 1407 89
all 1408
imp 1409 89
= 51 0
imp 1410 1411
+ 0 112
= 1413 127
= 1082 1120
imp 1415 89
all 1416
imp 1417 89
+ 1125 247
= 17 1419
imp 1420 89
all 1421
imp 1422 89
imp 1423 89
imp 1418 1424
imp 1425 89
imp 1426 89
imp 1117 1427
imp 1428 89
imp 1429 89
imp 470 1430
imp 1431 89
imp 1432 89
all 1433
imp 1434 89
imp 1435 89
all 1436
imp 1437 89
= 246 457
imp 1439 89
all 1440
imp 1441 89
+ 462 127
= 17 1443
imp 1444 89
all 1445
imp 1446 89
imp 1447 89
imp 1442 1448
imp 1449 89
imp 1450 89
imp 497 1451
imp 1452 89
imp 1453 89
imp 470 1454
imp 1455 89
imp 1456 89
all 1457
imp 1458 89
imp 1459 89
all 1460
imp 1461 89
* 59 51
= 1463 17
imp 1464 89
imp 1179 1465
imp 1466 89
imp 1467 89
imp 1462 1468
imp 1469 89
imp 1470 89
imp 1438 1471
imp 1472 89
imp 1473 89
imp 1414 1474
imp 1475 89
imp 1476 89
all 1477
imp 1478 89
imp 1479 89
all 1480
imp 1481 89
imp 1482 89
all 1483
imp 1484 89
imp 1485 89
all 1486
imp 1487 89
imp 97 1488
imp 1489 89
imp 1412 1490
imp 1491 89
all 1492
imp 186 89
imp 1494 204
all 1495
all 1496
= 246 599
imp 1498 89
all 1499
imp 1500 89
+ 604 127
= 17 1502
imp 1503 89
all 1504
imp 1505 89
imp 1506 89
imp 1501 1507
imp 1508 89
imp 1509 89
imp 597 1510
imp 1511 89
imp 1512 89
imp 470 1513
imp 1514 89
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
all 1519
imp 1520 89
imp 624 104
imp 1521 1522
all 1523
all 1524
all 1525
imp 1179 1276
imp 1274 1527
imp 1250 1528
imp 1214 1529
imp 1394 1530
all 1531
all 1532
all 1533
all 1534
all 1535
all 1536
all 1537
+ 268 17
= 1539 127
= 1082 127
imp 1541 89
all 1542
imp 1543 89
imp 1544 304
= 128 247
imp 1546 89
all 1547
imp 1548 89
+ 590 112
= 1550 968
= 169 1299
imp 1552 89
all 1553
imp 1554 89
imp 1555 494
all 1556
all 1557
s 1215
* 1559 5
s 1560
= 1082 1561
imp 1562 89
all 1563
imp 1564 89
* 1 1561
+ 1566 247
= 17 1567
imp 1568 89
all 1569
imp 1570 89
imp 1571 89
imp 1565 1572
imp 1573 89
imp 1574 89
imp 1558 1575
imp 1576 89
imp 1577 89
imp 470 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
all 1584
imp 1585 89
= 169 1336
imp 1587 89
all 1588
imp 1589 89
imp 1590 494
all 1591
all 1592
s 1074
* 1594 5
s 1595
= 246 1596
imp 1597 89
all 1598
imp 1599 89
* 1 1596
+ 1601 127
= 17 1602
imp 1603 89
all 1604
imp 1605 89
imp 1606 89
imp 1600 1607
imp 1608 89
imp 1609 89
imp 1593 1610
imp 1611 89
imp 1612 89
imp 470 1613
imp 1614 89
imp 1615 89
all 1616
imp 1617 89
imp 1618 89
all 1619
imp 1620 89
* 59 247
= 1622 17
imp 1623 89
imp 1179 1624
imp 1625 89
imp 1626 89
imp 1621 1627
imp 1628 89
imp 1629 89
imp 1586 1630
imp 1631 89
imp 1632 89
imp 1551 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
imp 1638 89
all 1639
imp 1640 89
imp 1641 89
all 1642
imp 1643 89
imp 1644 89
all 1645
imp 1646 89
imp 1549 1647
imp 1648 89
imp 1545 1649
imp 1650 89
= 1082 245
imp 1652 89
all 1653
imp 1654 89
imp 1655 191
= 246 247
imp 1657 89
all 1658
imp 1659 89
+ 1118 112
= 1661 968
= 169 1337
imp 1663 89
all 1664
imp 1665 89
imp 1666 494
all 1667
all 1668
s 1594
* 1670 5
s 1671
= 246 1672
imp 1673 89
all 1674
imp 1675 89
* 1 1672
+ 1677 127
= 17 1678
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
imp 1676 1683
imp 1684 89
imp 1685 89
imp 1669 1686
imp 1687 89
imp 1688 89
imp 470 1689
imp 1690 89
imp 1691 89
all 1692
imp 1693 89
imp 1694 89
all 1695
imp 1696 89
imp 1276 89
imp 1179 1698
imp 1699 89
imp 1700 89
imp 1697 1701
imp 1702 89
imp 1703 89
imp 1586 1704
imp 1705 89
imp 1706 89
imp 1662 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 1712 89
all 1713
imp 1714 89
imp 1715 89
all 1716
imp 1717 89
imp 1718 89
all 1719
imp 1720 89
imp 1660 1721
imp 1722 89
imp 1656 1723
imp 1724 89
s 248
+ 1726 1
= 1727 245
imp 1728 89
all 1729
imp 1730 89
imp 1731 216
= 1661 1083
= 169 1300
imp 1734 89
all 1735
imp 1736 89
imp 1737 494
all 1738
all 1739
s 1559
* 1741 5
s 1742
= 1082 1743
imp 1744 89
all 1745
imp 1746 89
* 1 1743
+ 1748 247
= 17 1749
imp 1750 89
all 1751
imp 1752 89
imp 1753 89
imp 1747 1754
imp 1755 89
imp 1756 89
imp 1740 1757
imp 1758 89
imp 1759 89
imp 470 1760
imp 1761 89
imp 1762 89
all 1763
imp 1764 89
imp 1765 89
all 1766
imp 1767 89
+ 247 127
* 59 1769
= 1770 17
imp 1771 89
imp 1179 1772
imp 1773 89
imp 1774 89
imp 1697 1775
imp 1776 89
imp 1777 89
imp 1768 1778
imp 1779 89
imp 1780 89
imp 1733 1781
imp 1782 89
imp 1783 89
all 1784
imp 1785 89
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
imp 1792 89
all 1793
imp 1794 89
imp 252 1795
imp 1796 89
imp 1732 1797
imp 1798 89
imp 1725 1799
imp 1651 1800
imp 1540 1801
all 1802
all 1803
all 1804
all 1805
all 1806
= 269 17
imp 1808 89
all 1809
imp 1810 89
imp 1811 191
imp 1274 1701
imp 1813 89
imp 1814 89
imp 1250 1815
imp 1816 89
imp 1817 89
imp 1214 1818
imp 1819 89
imp 1820 89
all 1821
imp 1822 89
imp 1823 89
all 1824
imp 1825 89
imp 1826 89
all 1827
imp 1828 89
imp 1829 89
all 1830
imp 1831 89
imp 775 1832
imp 1833 89
imp 1812 1834
imp 1835 89
imp 1836 191
imp 1811 1837
all 1838
all 1839
all 1840
= 246 112
imp 1842 89
all 1843
imp 1844 89
imp 1845 304
= 113 127
imp 1847 89
all 1848
imp 1849 89
+ 553 112
= 1851 590
= 1082 1596
imp 1853 89
all 1854
imp 1855 89
+ 1601 247
= 17 1857
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
imp 1856 1862
imp 1863 89
imp 1864 89
imp 1593 1865
imp 1866 89
imp 1867 89
imp 470 1868
imp 1869 89
imp 1870 89
all 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
= 246 1225
imp 1877 89
all 1878
imp 1879 89
+ 1230 127
= 17 1881
imp 1882 89
all 1883
imp 1884 89
imp 1885 89
imp 1880 1886
imp 1887 89
imp 1888 89
imp 1222 1889
imp 1890 89
imp 1891 89
imp 470 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 1897 89
all 1898
imp 1899 89
imp 1900 1627
imp 1901 89
imp 1902 89
imp 1876 1903
imp 1904 89
imp 1905 89
imp 1852 1906
imp 1907 89
imp 1908 89
all 1909
imp 1910 89
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
all 1918
imp 1919 89
imp 1850 1920
imp 1921 89
imp 1846 1922
imp 1923 89
imp 1845 191
imp 1900 1701
imp 1926 89
imp 1927 89
imp 1876 1928
imp 1929 89
imp 1930 89
imp 1852 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
all 1937
imp 1938 89
imp 1939 89
all 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1850 1945
imp 1946 89
imp 1925 1947
imp 1948 89
imp 1949 104
imp 1924 1950
all 1951
all 1952
all 1953
all 1954
imp 180 1411
= 1072 127
imp 1145 1468
imp 1958 89
imp 1959 89
imp 1438 1960
imp 1961 89
imp 1962 89
imp 1957 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
imp 1968 89
all 1969
imp 1970 89
imp 1971 89
all 1972
imp 1973 89
imp 1974 89
all 1975
imp 1976 89
imp 92 1977
imp 1978 89
imp 1956 1979
imp 1980 89
all 1981
= 246 268
imp 1983 89
all 1984
imp 1985 89
imp 1986 191
= 269 127
imp 1988 89
all 1989
imp 1990 89
+ 554 112
= 1992 590
= 169 1559
imp 1994 89
all 1995
imp 1996 89
imp 1997 494
all 1998
all 1999
s 1223
* 2001 5
s 2002
= 246 2003
imp 2004 89
all 2005
imp 2006 89
* 1 2003
+ 2008 127
= 17 2009
imp 2010 89
all 2011
imp 2012 89
imp 2013 89
imp 2007 2014
imp 2015 89
imp 2016 89
imp 2000 2017
imp 2018 89
imp 2019 89
imp 470 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
all 2026
imp 2027 89
imp 2028 1701
imp 2029 89
imp 2030 89
imp 1876 2031
imp 2032 89
imp 2033 89
imp 1993 2034
imp 2035 89
imp 2036 89
all 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
imp 2042 89
all 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
imp 1991 2048
imp 2049 89
imp 1987 2050
imp 2051 89
+ 562 1
= 2053 268
imp 2054 89
all 2055
imp 2056 89
imp 2057 216
= 269 245
imp 2059 89
all 2060
imp 2061 89
= 1992 1118
= 1082 1672
imp 2064 89
all 2065
imp 2066 89
+ 1677 247
= 17 2068
imp 2069 89
all 2070
imp 2071 89
imp 2072 89
imp 2067 2073
imp 2074 89
imp 2075 89
imp 1669 2076
imp 2077 89
imp 2078 89
imp 470 2079
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
imp 2028 1775
imp 2088 89
imp 2089 89
imp 2087 2090
imp 2091 89
imp 2092 89
imp 2063 2093
imp 2094 89
imp 2095 89
all 2096
imp 2097 89
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
all 2105
imp 2106 89
imp 2062 2107
imp 2108 89
imp 2058 2109
imp 2110 89
imp 2052 2111
imp 1924 2112
all 2113
all 2114
all 2115
all 2116
imp 1836 89
all 2118
imp 2119 89
all 2120
all 2121
imp 1281 191
imp 1364 1701
imp 2124 89
imp 2125 89
imp 1327 2126
imp 2127 89
imp 2128 89
imp 1290 2129
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
all 2135
imp 2136 89
imp 2137 89
all 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
imp 1288 2143
imp 2144 89
imp 2123 2145
imp 2146 89
= 127 59
imp 2148 89
imp 2147 2149
imp 2150 89
imp 2151 89
imp 1274 2152
imp 2153 89
imp 2154 89
all 2155
imp 2156 89
imp 2157 89
all 2158
imp 2159 89
= 246 1154
imp 2161 89
all 2162
imp 2163 89
+ 1159 127
= 17 2165
imp 2166 89
all 2167
imp 2168 89
imp 2169 89
imp 2164 2170
imp 2171 89
imp 2172 89
imp 1152 2173
imp 2174 89
imp 2175 89
imp 470 2176
imp 2177 89
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 1544 191
imp 1621 1701
imp 2186 89
imp 2187 89
imp 1586 2188
imp 2189 89
imp 2190 89
imp 1551 2191
imp 2192 89
imp 2193 89
all 2194
imp 2195 89
imp 2196 89
all 2197
imp 2198 89
imp 2199 89
all 2200
imp 2201 89
imp 2202 89
all 2203
imp 2204 89
imp 1549 2205
imp 2206 89
imp 2185 2207
imp 2208 89
= 17 59
imp 2209 2210
imp 2184 2211
imp 2160 2212
all 2213
all 2214
all 2215
all 2216
all 2217
+ 247 1
= 2219 553
imp 2220 89
all 2221
imp 2222 89
imp 2223 1073
= 1284 247
imp 2225 89
all 2226
imp 2227 89
= 112 0
imp 2228 2229
imp 2230 89
imp 2224 2231
imp 2232 89
= 1082 1154
imp 2234 89
all 2235
imp 2236 89
+ 1159 247
= 17 2238
imp 2239 89
all 2240
imp 2241 89
imp 2242 89
imp 2237 2243
imp 2244 89
imp 2245 89
imp 1152 2246
imp 2247 89
imp 2248 89
imp 470 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
+ 1083 1
= 2258 590
imp 2259 89
all 2260
imp 2261 89
imp 2262 191
+ 590 1
= 2264 968
imp 2265 89
all 2266
imp 2267 89
+ 1074 112
= 2269 1215
v n16
= 169 2271
imp 2272 89
all 2273
imp 2274 89
imp 2275 494
all 2276
all 2277
s 1328
* 2279 5
s 2280
= 1082 2281
imp 2282 89
all 2283
imp 2284 89
* 1 2281
+ 2286 247
= 17 2287
imp 2288 89
all 2289
imp 2290 89
imp 2291 89
imp 2285 2292
imp 2293 89
imp 2294 89
imp 2278 2295
imp 2296 89
imp 2297 89
imp 470 2298
imp 2299 89
imp 2300 89
all 2301
imp 2302 89
imp 2303 89
all 2304
imp 2305 89
= 246 1302
imp 2307 89
all 2308
imp 2309 89
+ 1307 127
= 17 2311
imp 2312 89
all 2313
imp 2314 89
imp 2315 89
imp 2310 2316
imp 2317 89
imp 2318 89
imp 1298 2319
imp 2320 89
imp 2321 89
imp 470 2322
imp 2323 89
imp 2324 89
all 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
imp 2330 1701
imp 2331 89
imp 2332 89
imp 2306 2333
imp 2334 89
imp 2335 89
imp 2270 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 2341 89
all 2342
imp 2343 89
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
all 2348
imp 2349 89
imp 2268 2350
imp 2351 89
imp 2263 2352
imp 2353 89
= 112 59
imp 2355 89
imp 2354 2356
imp 2357 89
imp 2358 89
imp 1900 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
imp 2364 89
all 2365
imp 2366 89
= 269 1085
imp 2368 89
all 2369
imp 2370 89
+ 1090 112
= 17 2372
imp 2373 89
all 2374
imp 2375 89
imp 2376 89
imp 2371 2377
imp 2378 89
imp 2379 89
imp 1081 2380
imp 2381 89
imp 2382 89
imp 470 2383
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
imp 2388 89
all 2389
imp 2390 89
= 69 1
imp 2391 2392
imp 2367 2393
imp 2257 2394
imp 2233 2395
imp 2223 2396
all 2397
all 2398
all 2399
all 2400
all 2401
all 2402
imp 775 201
imp 117 191
imp 2405 89
imp 2404 2406
imp 2407 89
imp 2408 89
all 2409
imp 2410 89
all 2411
all 2412
imp 201 2408
all 2414
all 2415
all 2416
= 231 1072
imp 2418 89
all 2419
imp 2420 89
+ 112 17
= 231 2422
imp 2421 2423
+ 1072 1
= 2425 51
imp 2426 89
all 2427
imp 2428 89
imp 2429 191
imp 2430 89
imp 2424 2431
imp 2432 89
imp 349 304
= 1851 127
imp 1438 1903
imp 2436 89
imp 2437 89
imp 2435 2438
imp 2439 89
imp 2440 89
all 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
imp 2449 89
all 2450
imp 2451 89
imp 121 2452
imp 2453 89
imp 2434 2454
imp 2455 89
imp 2456 89
imp 2433 2457
imp 2458 89
imp 2459 89
all 2460
imp 2461 89
imp 2462 89
all 2463
imp 2464 89
all 2465
all 2466
= 18 112
imp 1850 2468
imp 132 304
imp 2470 89
imp 2469 2471
imp 2472 89
imp 1850 772
imp 132 191
imp 2475 89
imp 2474 2476
imp 2477 89
imp 2478 104
imp 2473 2479
all 2480
all 2481
all 2482
all 2483
= 231 1769
imp 2485 89
all 2486
imp 2487 89
imp 2488 2418
+ 1769 1
= 2490 51
imp 2491 89
all 2492
imp 2493 89
imp 2494 191
imp 2495 89
imp 2489 2496
imp 2497 89
imp 313 303
= 1550 127
* 59 553
= 2501 17
imp 2502 89
imp 1179 2503
imp 2504 89
imp 2505 89
imp 1621 2506
imp 2507 89
imp 2508 89
imp 1438 2509
imp 2510 89
imp 2511 89
imp 2500 2512
imp 2513 89
imp 2514 89
all 2515
imp 2516 89
imp 2517 89
all 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
imp 2523 89
all 2524
imp 2525 89
imp 932 2526
imp 2527 89
imp 2499 2528
imp 2529 89
imp 2530 89
imp 2498 2531
imp 2532 89
imp 2533 89
all 2534
imp 2535 89
imp 2433 2456
imp 2536 2537
all 2538
all 2539
all 2540
all 2541
imp 313 304
imp 1438 1630
imp 2544 89
imp 2545 89
imp 2500 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
all 2555
imp 2556 89
imp 2557 89
all 2558
imp 2559 89
imp 932 2560
imp 2561 89
imp 2543 2562
imp 2563 89
imp 2564 89
imp 2498 2565
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
imp 2570 104
imp 2536 2571
all 2572
all 2573
all 2574
all 2575
+ 968 590
= 231 2577
imp 2578 89
all 2579
imp 2580 89
+ 590 553
= 231 2582
imp 2581 2583
+ 2577 1
= 2585 51
imp 2586 89
all 2587
imp 2588 89
imp 2589 191
imp 2590 89
imp 2584 2591
imp 2592 89
= 7 590
imp 2594 89
all 2595
imp 2596 89
imp 2597 304
= 2264 5
imp 2599 89
all 2600
imp 2601 89
= 2269 127
imp 2330 1627
imp 2604 89
imp 2605 89
imp 1438 2606
imp 2607 89
imp 2608 89
imp 2603 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
imp 2602 2623
imp 2624 89
imp 2598 2625
imp 2626 89
imp 2627 89
imp 2593 2628
imp 2629 89
imp 2630 89
all 2631
imp 2632 89
imp 2633 2149
imp 2634 89
imp 2635 89
imp 1274 2636
imp 2637 89
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
all 2642
imp 2643 89
+ 553 247
= 231 2645
imp 2646 89
all 2647
imp 2648 89
imp 2649 2485
+ 2645 1
= 2651 51
imp 2652 89
all 2653
imp 2654 89
imp 2655 191
imp 2656 89
imp 2650 2657
imp 2658 89
imp 283 304
= 2219 5
imp 2661 89
all 2662
imp 2663 89
+ 968 112
= 2665 127
= 246 1561
imp 2667 89
all 2668
imp 2669 89
+ 1566 127
= 17 2671
imp 2672 89
all 2673
imp 2674 89
imp 2675 89
imp 2670 2676
imp 2677 89
imp 2678 89
imp 1558 2679
imp 2680 89
imp 2681 89
imp 470 2682
imp 2683 89
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
all 2688
imp 2689 89
imp 2690 1627
imp 2691 89
imp 2692 89
imp 1438 2693
imp 2694 89
imp 2695 89
imp 2666 2696
imp 2697 89
imp 2698 89
all 2699
imp 2700 89
imp 2701 89
all 2702
imp 2703 89
imp 2704 89
all 2705
imp 2706 89
imp 2707 89
all 2708
imp 2709 89
imp 2664 2710
imp 2711 89
imp 2660 2712
imp 2713 89
imp 2714 89
imp 2659 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
imp 2720 2210
imp 2184 2721
imp 2644 2722
all 2723
all 2724
all 2725
all 2726
all 2727
imp 2583 89
all 2729
imp 2730 89
imp 2731 2646
+ 2582 1
= 2733 51
imp 2734 89
all 2735
imp 2736 89
imp 2737 191
imp 2738 89
imp 2732 2739
imp 2740 89
= 7 553
imp 2742 89
all 2743
imp 2744 89
imp 2745 304
= 1284 5
imp 2747 89
all 2748
imp 2749 89
= 1289 127
imp 1364 1627
imp 2752 89
imp 2753 89
imp 1438 2754
imp 2755 89
imp 2756 89
imp 2751 2757
imp 2758 89
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
all 2763
imp 2764 89
imp 2765 89
all 2766
imp 2767 89
imp 2768 89
all 2769
imp 2770 89
imp 2750 2771
imp 2772 89
imp 2746 2773
imp 2774 89
imp 2775 89
imp 2741 2776
imp 2777 89
imp 2778 89
all 2779
imp 2780 89
imp 2781 2356
imp 2782 89
imp 2783 89
imp 1145 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
all 2790
imp 2791 89
imp 273 191
= 2219 112
imp 2794 89
all 2795
imp 2796 89
= 2665 553
imp 2690 1701
imp 2799 89
imp 2800 89
imp 1250 2801
imp 2802 89
imp 2803 89
imp 2798 2804
imp 2805 89
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
all 2813
imp 2814 89
imp 2815 89
all 2816
imp 2817 89
imp 2797 2818
imp 2819 89
imp 2793 2820
imp 2821 89
imp 2822 2356
imp 2823 89
imp 2824 89
imp 1145 2825
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
imp 2830 89
all 2831
imp 2832 89
imp 2433 2833
imp 2792 2834
all 2835
all 2836
all 2837
all 2838
+ 968 51
+ 2840 590
= 231 2841
imp 2842 89
all 2843
imp 2844 89
+ 590 51
+ 2846 553
= 231 2847
imp 2845 2848
+ 2841 1
= 2850 51
imp 2851 89
all 2852
imp 2853 89
imp 2854 191
imp 2855 89
imp 2849 2856
imp 2857 89
imp 2858 2628
imp 2859 89
imp 2860 89
all 2861
imp 2862 89
imp 2863 2356
imp 2864 89
imp 2865 89
imp 1274 2866
imp 2867 89
imp 2868 89
all 2869
imp 2870 89
imp 2871 89
all 2872
imp 2873 89
+ 1001 968
= 169 2875
imp 2876 89
all 2877
imp 2878 89
imp 2879 494
all 2880
all 2881
s 2582
* 2883 5
s 2884
= 269 2885
imp 2886 89
all 2887
imp 2888 89
* 1 2885
+ 2890 112
= 17 2891
imp 2892 89
all 2893
imp 2894 89
imp 2895 89
imp 2889 2896
imp 2897 89
imp 2898 89
imp 2882 2899
imp 2900 89
imp 2901 89
imp 470 2902
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
imp 2910 2392
imp 2874 2911
imp 1438 2912
all 2913
all 2914
all 2915
all 2916
all 2917
imp 304 191
imp 354 89
all 2920
imp 2921 89
imp 639 2922
imp 2923 89
imp 2919 2924
imp 2925 89
imp 304 2229
* 17 127
+ 2928 1
= 2929 112
imp 2930 89
imp 349 2931
imp 2932 89
imp 2933 89
all 2934
imp 2935 89
imp 639 2936
imp 2937 89
imp 2927 2938
imp 2939 89
imp 303 1282
* 112 247
+ 2942 1
= 2943 127
imp 2944 89
imp 313 2945
imp 2946 89
imp 2947 89
all 2948
imp 2949 89
imp 309 2950
imp 2951 89
imp 2941 2952
imp 2953 89
= 127 1
imp 339 2955
imp 2954 2956
imp 2229 304
= 147 247
imp 2959 89
imp 283 2960
imp 2961 89
imp 2962 89
all 2963
imp 2964 89
imp 760 2965
imp 2966 89
imp 2958 2967
imp 2968 89
imp 2229 191
imp 289 89
all 2971
imp 2972 89
imp 760 2973
imp 2974 89
imp 2970 2975
imp 2976 89
imp 2977 104
imp 2969 2978
all 2979
= 315 553
imp 2981 89
imp 313 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
imp 309 2987
imp 2988 89
imp 305 2989
imp 2990 89
= 328 553
imp 2992 89
imp 313 2993
imp 2994 89
imp 2995 89
all 2996
imp 2997 89
imp 309 2998
imp 2999 89
imp 327 3000
imp 3001 89
imp 3002 104
imp 2991 3003
all 3004
all 3005
hyp
spec 344 17 3007
spec 3006 5 3008
spec 2980 112 3009
spec 2957 1 3010
* 5 112
+ 3012 0
= 3013 17
imp 3014 89
imp 639 3015
imp 3016 89
imp 2933 2954
imp 332 2969
all 3019
= 350 247
imp 3021 89
imp 349 3022
imp 3023 89
imp 3024 2991
all 3025
all 3026
spec 358 17 3007
spec 3027 5 3028
spec 3020 112 3029
spec 3018 0 3030
= 269 1225
imp 3032 89
all 3033
imp 3034 89
+ 1230 112
= 17 3036
imp 3037 89
all 3038
imp 3039 89
imp 3040 89
imp 3035 3041
imp 3042 89
imp 3043 89
imp 1222 3044
imp 3045 89
imp 3046 89
imp 470 3047
imp 3048 89
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
all 3053
imp 3054 89
imp 3055 235
spec 682 247 3007
spec 3056 5 3057
mp 1274 3058 3007
mp 639 3007 3059
+ 2928 0
= 3061 1
+ 1074 1001
= 169 3063
imp 3064 89
all 3065
imp 3066 89
imp 3067 494
all 3068
all 3069
s 2577
* 3071 5
s 3072
= 1082 3073
imp 3074 89
all 3075
imp 3076 89
* 1 3073
+ 3078 247
= 17 3079
imp 3080 89
all 3081
imp 3082 89
imp 3083 89
imp 3077 3084
imp 3085 89
imp 3086 89
imp 3070 3087
imp 3088 89
imp 3089 89
imp 470 3090
imp 3091 89
imp 3092 89
all 3093
imp 3094 89
imp 3095 89
all 3096
imp 3097 89
+ 1001 51
+ 3099 968
= 231 3100
imp 3101 89
all 3102
imp 3103 89
imp 3104 2842
+ 3100 1
= 3106 51
imp 3107 89
all 3108
imp 3109 89
imp 3110 191
imp 3111 89
imp 3105 3112
imp 3113 89
= 7 968
imp 3115 89
all 3116
imp 3117 89
imp 3118 304
+ 968 1
= 3120 5
imp 3121 89
all 3122
imp 3123 89
+ 1215 112
= 3125 127
= 246 2281
imp 3127 89
all 3128
imp 3129 89
+ 2286 127
= 17 3131
imp 3132 89
all 3133
imp 3134 89
imp 3135 89
imp 3130 3136
imp 3137 89
imp 3138 89
imp 2278 3139
imp 3140 89
imp 3141 89
imp 470 3142
imp 3143 89
imp 3144 89
all 3145
imp 3146 89
imp 3147 89
all 3148
imp 3149 89
imp 3150 1627
imp 3151 89
imp 3152 89
imp 1438 3153
imp 3154 89
imp 3155 89
imp 3126 3156
imp 3157 89
imp 3158 89
all 3159
imp 3160 89
imp 3161 89
all 3162
imp 3163 89
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
all 3168
imp 3169 89
imp 3124 3170
imp 3171 89
imp 3119 3172
imp 3173 89
imp 3174 89
imp 3114 3175
imp 3176 89
imp 3177 89
all 3178
imp 3179 89
= 247 59
imp 3181 89
imp 3180 3182
imp 3183 89
imp 3184 89
imp 1900 3185
imp 3186 89
imp 3187 89
all 3188
imp 3189 89
imp 3190 89
all 3191
imp 3192 89
+ 1074 51
+ 3194 1001
= 231 3195
imp 3196 89
all 3197
imp 3198 89
imp 3199 3101
+ 3195 1
= 3201 51
imp 3202 89
all 3203
imp 3204 89
imp 3205 191
imp 3206 89
imp 3200 3207
imp 3208 89
= 7 1001
imp 3210 89
all 3211
imp 3212 89
imp 3213 304
+ 1001 1
= 3215 5
imp 3216 89
all 3217
imp 3218 89
+ 1336 112
= 3220 127
v n17
= 169 3222
imp 3223 89
all 3224
imp 3225 89
imp 3226 494
all 3227
all 3228
s 1291
* 3230 5
s 3231
= 246 3232
imp 3233 89
all 3234
imp 3235 89
* 1 3232
+ 3237 127
= 17 3238
imp 3239 89
all 3240
imp 3241 89
imp 3242 89
imp 3236 3243
imp 3244 89
imp 3245 89
imp 3229 3246
imp 3247 89
imp 3248 89
imp 470 3249
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
imp 3254 89
all 3255
imp 3256 89
imp 3257 1627
imp 3258 89
imp 3259 89
imp 1438 3260
imp 3261 89
imp 3262 89
imp 3221 3263
imp 3264 89
imp 3265 89
all 3266
imp 3267 89
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
all 3272
imp 3273 89
imp 3274 89
all 3275
imp 3276 89
imp 3219 3277
imp 3278 89
imp 3214 3279
imp 3280 89
imp 3281 89
imp 3209 3282
imp 3283 89
imp 3284 89
all 3285
imp 3286 89
= 553 59
imp 3288 89
imp 3287 3289
imp 3290 89
imp 3291 89
imp 1621 3292
imp 3293 89
imp 3294 89
all 3295
imp 3296 89
imp 3297 89
all 3298
imp 3299 89
+ 1215 1074
= 169 3301
imp 3302 89
all 3303
imp 3304 89
imp 3305 494
all 3306
all 3307
s 2875
* 3309 5
s 3310
= 269 3311
imp 3312 89
all 3313
imp 3314 89
* 1 3311
+ 3316 112
= 17 3317
imp 3318 89
all 3319
imp 3320 89
imp 3321 89
imp 3315 3322
imp 3323 89
imp 3324 89
imp 3308 3325
imp 3326 89
imp 3327 89
imp 470 3328
imp 3329 89
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
= 2928 1
imp 3336 3337
imp 3300 3338
imp 1250 3339
+ 554 1
= 3341 1596
imp 3342 89
all 3343
imp 3344 89
+ 1601 553
= 17 3346
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
imp 3345 3351
imp 3352 89
imp 3353 89
imp 1593 3354
imp 3355 89
imp 3356 89
imp 470 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
imp 3362 89
all 3363
imp 3364 89
+ 1215 51
+ 3366 1074
= 231 3367
imp 3368 89
all 3369
imp 3370 89
imp 3371 3196
+ 3367 1
= 3373 51
imp 3374 89
all 3375
imp 3376 89
imp 3377 191
imp 3378 89
imp 3372 3379
imp 3380 89
= 7 1074
imp 3382 89
all 3383
imp 3384 89
imp 3385 304
+ 1074 1
= 3387 5
imp 3388 89
all 3389
imp 3390 89
+ 1299 112
= 3392 127
v n18
= 169 3394
imp 3395 89
all 3396
imp 3397 89
imp 3398 494
all 3399
all 3400
s 2271
* 3402 5
s 3403
= 246 3404
imp 3405 89
all 3406
imp 3407 89
* 1 3404
+ 3409 127
= 17 3410
imp 3411 89
all 3412
imp 3413 89
imp 3414 89
imp 3408 3415
imp 3416 89
imp 3417 89
imp 3401 3418
imp 3419 89
imp 3420 89
imp 470 3421
imp 3422 89
imp 3423 89
all 3424
imp 3425 89
imp 3426 89
all 3427
imp 3428 89
imp 3429 1627
imp 3430 89
imp 3431 89
imp 1438 3432
imp 3433 89
imp 3434 89
imp 3393 3435
imp 3436 89
imp 3437 89
all 3438
imp 3439 89
imp 3440 89
all 3441
imp 3442 89
imp 3443 89
all 3444
imp 3445 89
imp 3446 89
all 3447
imp 3448 89
imp 3391 3449
imp 3450 89
imp 3386 3451
imp 3452 89
imp 3453 89
imp 3381 3454
imp 3455 89
imp 3456 89
all 3457
imp 3458 89
imp 3459 2356
imp 3460 89
imp 3461 89
imp 2690 3462
imp 3463 89
imp 3464 89
all 3465
imp 3466 89
imp 3467 89
all 3468
imp 3469 89
+ 1336 1215
= 169 3471
imp 3472 89
all 3473
imp 3474 89
imp 3475 494
all 3476
all 3477
s 3063
* 3479 5
s 3480
= 269 3481
imp 3482 89
all 3483
imp 3484 89
* 1 3481
+ 3486 112
= 17 3487
imp 3488 89
all 3489
imp 3490 89
imp 3491 89
imp 3485 3492
imp 3493 89
imp 3494 89
imp 3478 3495
imp 3496 89
imp 3497 89
imp 470 3498
imp 3499 89
imp 3500 89
all 3501
imp 3502 89
imp 3503 89
all 3504
imp 3505 89
= 148 1
imp 3506 3507
imp 3470 3508
imp 3365 3509
all 3510
+ 1336 51
+ 3512 1215
= 231 3513
imp 3514 89
all 3515
imp 3516 89
imp 3517 3368
+ 3513 1
= 3519 51
imp 3520 89
all 3521
imp 3522 89
imp 3523 191
imp 3524 89
imp 3518 3525
imp 3526 89
= 7 1215
imp 3528 89
all 3529
imp 3530 89
imp 3531 304
+ 1215 1
= 3533 5
imp 3534 89
all 3535
imp 3536 89
+ 1328 112
= 3538 127
v n19
= 169 3540
imp 3541 89
all 3542
imp 3543 89
imp 3544 494
all 3545
all 3546
s 3222
* 3548 5
s 3549
= 246 3550
imp 3551 89
all 3552
imp 3553 89
* 1 3550
+ 3555 127
= 17 3556
imp 3557 89
all 3558
imp 3559 89
imp 3560 89
imp 3554 3561
imp 3562 89
imp 3563 89
imp 3547 3564
imp 3565 89
imp 3566 89
imp 470 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
imp 3572 89
all 3573
imp 3574 89
imp 3575 1627
imp 3576 89
imp 3577 89
imp 1438 3578
imp 3579 89
imp 3580 89
imp 3539 3581
imp 3582 89
imp 3583 89
all 3584
imp 3585 89
imp 3586 89
all 3587
imp 3588 89
imp 3589 89
all 3590
imp 3591 89
imp 3592 89
all 3593
imp 3594 89
imp 3537 3595
imp 3596 89
imp 3532 3597
imp 3598 89
imp 3599 89
imp 3527 3600
imp 3601 89
imp 3602 89
all 3603
imp 3604 89
imp 3605 2356
imp 3606 89
imp 3607 89
imp 1364 3608
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
+ 1299 1336
= 169 3617
imp 3618 89
all 3619
imp 3620 89
imp 3621 494
all 3622
all 3623
s 3301
* 3625 5
s 3626
= 269 3627
imp 3628 89
all 3629
imp 3630 89
* 1 3627
+ 3632 112
= 17 3633
imp 3634 89
all 3635
imp 3636 89
imp 3637 89
imp 3631 3638
imp 3639 89
imp 3640 89
imp 3624 3641
imp 3642 89
imp 3643 89
imp 470 3644
imp 3645 89
imp 3646 89
all 3647
imp 3648 89
imp 3649 89
all 3650
imp 3651 89
imp 3652 2392
imp 3616 3653
imp 1586 3654
all 3655
all 3656
= 1082 1339
imp 3658 89
all 3659
imp 3660 89
+ 1344 247
= 17 3662
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
imp 3661 3667
imp 3668 89
imp 3669 89
imp 1335 3670
imp 3671 89
imp 3672 89
imp 470 3673
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
imp 3678 89
all 3679
imp 3680 89
+ 1299 51
+ 3682 590
= 231 3683
imp 3684 89
all 3685
imp 3686 89
+ 3512 553
= 231 3688
imp 3687 3689
+ 3683 1
= 3691 51
imp 3692 89
all 3693
imp 3694 89
imp 3695 191
imp 3696 89
imp 3690 3697
imp 3698 89
imp 3699 2628
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
imp 3704 2356
imp 3705 89
imp 3706 89
imp 1274 3707
imp 3708 89
imp 3709 89
all 3710
imp 3711 89
imp 3712 89
all 3713
imp 3714 89
+ 1328 968
= 169 3716
imp 3717 89
all 3718
imp 3719 89
imp 3720 494
all 3721
all 3722
+ 1336 553
s 3724
* 3725 5
s 3726
= 269 3727
imp 3728 89
all 3729
imp 3730 89
* 1 3727
+ 3732 112
= 17 3733
imp 3734 89
all 3735
imp 3736 89
imp 3737 89
imp 3731 3738
imp 3739 89
imp 3740 89
imp 3723 3741
imp 3742 89
imp 3743 89
imp 470 3744
imp 3745 89
imp 3746 89
all 3747
imp 3748 89
imp 3749 89
all 3750
imp 3751 89
imp 3752 2392
imp 3715 3753
imp 3681 3754
all 3755
all 3756
all 3757
spec 2917 247 3007
spec 3758 127 3759
spec 3657 5 3760
spec 3511 112 3761
spec 3340 17 3762
mp 1274 3763 3007
mp 3193 3764 3007
mp 3098 3765 3007
add0 3012
law 3767
subst 3062 3012 17 3766 3768
mp 3014 3060 3769
intro 3770
mp 3017 3031 3771
mp 2940 3011 3772
mp 2926 3773 3007
intro 3774
intro 3775
intro 3776
intro 3777
gen 3778
gen 3779
gen 3780
gen 3781
gen 3782
gen 3783
intro 3784
+ 2883 1
= 3786 553
imp 3787 89
all 3788
imp 3789 89
imp 3790 191
= 1284 2582
imp 3792 89
all 3793
imp 3794 89
= 1289 3063
+ 1291 1328
= 169 3797
imp 3798 89
all 3799
imp 3800 89
imp 3801 494
all 3802
all 3803
s 3617
* 3805 5
s 3806
= 1082 3807
imp 3808 89
all 3809
imp 3810 89
* 1 3807
+ 3812 247
= 17 3813
imp 3814 89
all 3815
imp 3816 89
imp 3817 89
imp 3811 3818
imp 3819 89
imp 3820 89
imp 3804 3821
imp 3822 89
imp 3823 89
imp 470 3824
imp 3825 89
imp 3826 89
all 3827
imp 3828 89
imp 3829 89
all 3830
imp 3831 89
imp 3832 2126
imp 3833 89
imp 3834 89
imp 3796 3835
imp 3836 89
imp 3837 89
all 3838
imp 3839 89
imp 3840 89
all 3841
imp 3842 89
imp 3843 89
all 3844
imp 3845 89
imp 3846 89
all 3847
imp 3848 89
imp 3795 3849
imp 3850 89
imp 3791 3851
imp 3852 89
imp 3853 2356
imp 3854 89
imp 3855 89
imp 1274 3856
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
imp 3861 89
all 3862
imp 3863 89
= 128 1769
imp 3865 89
all 3866
imp 3867 89
+ 112 127
= 3869 1072
imp 3868 3870
= 2490 127
imp 3872 89
all 3873
imp 3874 89
imp 3875 1282
imp 3876 89
imp 3871 3877
imp 3878 89
= 2219 2645
imp 3880 89
all 3881
imp 3882 89
+ 127 247
= 3884 1769
imp 3883 3885
= 2651 247
imp 3887 89
all 3888
imp 3889 89
= 247 0
imp 3890 3891
imp 3892 89
imp 3886 3893
imp 3894 89
= 3341 1085
imp 3896 89
all 3897
imp 3898 89
+ 1090 553
= 17 3900
imp 3901 89
all 3902
imp 3903 89
imp 3904 89
imp 3899 3905
imp 3906 89
imp 3907 89
imp 1081 3908
imp 3909 89
imp 3910 89
imp 470 3911
imp 3912 89
imp 3913 89
all 3914
imp 3915 89
imp 3916 89
all 3917
imp 3918 89
+ 3071 1
= 3920 590
imp 3921 89
all 3922
imp 3923 89
imp 3924 191
= 2264 2577
imp 3926 89
all 3927
imp 3928 89
= 2269 3301
+ 2271 1291
= 169 3931
imp 3932 89
all 3933
imp 3934 89
imp 3935 494
all 3936
all 3937
+ 1328 1299
s 3939
* 3940 5
s 3941
= 1082 3942
imp 3943 89
all 3944
imp 3945 89
* 1 3942
+ 3947 247
= 17 3948
imp 3949 89
all 3950
imp 3951 89
imp 3952 89
imp 3946 3953
imp 3954 89
imp 3955 89
imp 3938 3956
imp 3957 89
imp 3958 89
imp 470 3959
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
imp 3964 89
all 3965
imp 3966 89
imp 3967 2333
imp 3968 89
imp 3969 89
imp 3930 3970
imp 3971 89
imp 3972 89
all 3973
imp 3974 89
imp 3975 89
all 3976
imp 3977 89
imp 3978 89
all 3979
imp 3980 89
imp 3981 89
all 3982
imp 3983 89
imp 3929 3984
imp 3985 89
imp 3925 3986
imp 3987 89
imp 3988 2149
imp 3989 89
imp 3990 89
imp 1900 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
imp 3996 89
all 3997
imp 3998 89
= 269 3073
imp 4000 89
all 4001
imp 4002 89
+ 3078 112
= 17 4004
imp 4005 89
all 4006
imp 4007 89
imp 4008 89
imp 4003 4009
imp 4010 89
imp 4011 89
imp 3070 4012
imp 4013 89
imp 4014 89
imp 470 4015
imp 4016 89
imp 4017 89
all 4018
imp 4019 89
imp 4020 89
all 4021
imp 4022 89
= 314 1
imp 4023 4024
imp 3999 4025
imp 3919 4026
imp 3895 4027
imp 3883 4028
+ 247 553
= 4030 2645
imp 3795 4031
= 2733 553
imp 4033 89
all 4034
imp 4035 89
= 553 0
imp 4036 4037
imp 4038 89
imp 4032 4039
imp 4040 89
= 1277 1225
imp 4042 89
all 4043
imp 4044 89
+ 1230 590
= 17 4046
imp 4047 89
all 4048
imp 4049 89
imp 4050 89
imp 4045 4051
imp 4052 89
imp 4053 89
imp 1222 4054
imp 4055 89
imp 4056 89
imp 470 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
imp 4062 89
all 4063
imp 4064 89
+ 3309 1
= 4066 968
imp 4067 89
all 4068
imp 4069 89
imp 4070 191
= 3120 2875
imp 4072 89
all 4073
imp 4074 89
= 3125 3471
+ 3222 2271
= 169 4077
imp 4078 89
all 4079
imp 4080 89
imp 4081 494
all 4082
all 4083
s 3797
* 4085 5
s 4086
= 1082 4087
imp 4088 89
all 4089
imp 4090 89
* 1 4087
+ 4092 247
= 17 4093
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
imp 4091 4098
imp 4099 89
imp 4100 89
imp 4084 4101
imp 4102 89
imp 4103 89
imp 470 4104
imp 4105 89
imp 4106 89
all 4107
imp 4108 89
imp 4109 89
all 4110
imp 4111 89
imp 3150 1701
imp 4113 89
imp 4114 89
imp 4112 4115
imp 4116 89
imp 4117 89
imp 4076 4118
imp 4119 89
imp 4120 89
all 4121
imp 4122 89
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
all 4127
imp 4128 89
imp 4129 89
all 4130
imp 4131 89
imp 4075 4132
imp 4133 89
imp 4071 4134
imp 4135 89
imp 4136 2356
imp 4137 89
imp 4138 89
imp 1621 4139
imp 4140 89
imp 4141 89
all 4142
imp 4143 89
imp 4144 89
all 4145
imp 4146 89
= 284 1
imp 3336 4148
imp 4147 4149
imp 4065 4150
imp 4041 4151
imp 3795 4152
all 4153
+ 553 590
= 4155 2582
imp 3929 4156
= 2585 590
imp 4158 89
all 4159
imp 4160 89
= 590 0
imp 4161 4162
imp 4163 89
imp 4157 4164
imp 4165 89
+ 3479 1
= 4167 1001
imp 4168 89
all 4169
imp 4170 89
imp 4171 191
= 3215 3063
imp 4173 89
all 4174
imp 4175 89
= 3220 3617
+ 3394 3222
= 169 4178
imp 4179 89
all 4180
imp 4181 89
imp 4182 494
all 4183
all 4184
s 3931
* 4186 5
s 4187
= 1082 4188
imp 4189 89
all 4190
imp 4191 89
* 1 4188
+ 4193 247
= 17 4194
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
imp 4192 4199
imp 4200 89
imp 4201 89
imp 4185 4202
imp 4203 89
imp 4204 89
imp 470 4205
imp 4206 89
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
imp 3257 1701
imp 4214 89
imp 4215 89
imp 4213 4216
imp 4217 89
imp 4218 89
imp 4177 4219
imp 4220 89
imp 4221 89
all 4222
imp 4223 89
imp 4224 89
all 4225
imp 4226 89
imp 4227 89
all 4228
imp 4229 89
imp 4230 89
all 4231
imp 4232 89
imp 4176 4233
imp 4234 89
imp 4172 4235
imp 4236 89
imp 4237 2356
imp 4238 89
imp 4239 89
imp 2690 4240
imp 4241 89
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
imp 3506 2392
imp 4248 4249
imp 1876 4250
imp 4166 4251
imp 3929 4252
all 4253
all 4254
= 1550 2577
imp 4075 4256
+ 2875 1
= 4258 968
imp 4259 89
all 4260
imp 4261 89
imp 4262 2229
imp 4263 89
imp 4257 4264
imp 4265 89
+ 3625 1
= 4267 1074
imp 4268 89
all 4269
imp 4270 89
imp 4271 191
= 3387 3301
imp 4273 89
all 4274
imp 4275 89
= 3392 3939
+ 3540 3394
= 169 4278
imp 4279 89
all 4280
imp 4281 89
imp 4282 494
all 4283
all 4284
s 4077
* 4286 5
s 4287
= 1082 4288
imp 4289 89
all 4290
imp 4291 89
* 1 4288
+ 4293 247
= 17 4294
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
imp 4292 4299
imp 4300 89
imp 4301 89
imp 4285 4302
imp 4303 89
imp 4304 89
imp 470 4305
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
imp 3429 1701
imp 4314 89
imp 4315 89
imp 4313 4316
imp 4317 89
imp 4318 89
imp 4277 4319
imp 4320 89
imp 4321 89
all 4322
imp 4323 89
imp 4324 89
all 4325
imp 4326 89
imp 4327 89
all 4328
imp 4329 89
imp 4330 89
all 4331
imp 4332 89
imp 4276 4333
imp 4334 89
imp 4272 4335
imp 4336 89
imp 4337 2356
imp 4338 89
imp 4339 89
imp 1364 4340
imp 4341 89
imp 4342 89
all 4343
imp 4344 89
imp 4345 89
all 4346
imp 4347 89
imp 4348 3653
imp 2257 4349
imp 4266 4350
imp 4075 4351
all 4352
all 4353
all 4354
= 2219 3063
imp 4356 89
all 4357
imp 4358 89
= 1072 2875
imp 4359 4360
+ 3063 1
= 4362 247
imp 4363 89
all 4364
imp 4365 89
imp 4366 2229
imp 4367 89
imp 4361 4368
imp 4369 89
s 3471
+ 4371 1
= 4372 590
imp 4373 89
all 4374
imp 4375 89
imp 4376 191
= 2264 3471
imp 4378 89
all 4379
imp 4380 89
= 2269 3797
v n20
+ 4383 3540
= 169 4384
imp 4385 89
all 4386
imp 4387 89
imp 4388 494
all 4389
all 4390
s 4178
* 4392 5
s 4393
= 1082 4394
imp 4395 89
all 4396
imp 4397 89
* 1 4394
+ 4399 247
= 17 4400
imp 4401 89
all 4402
imp 4403 89
imp 4404 89
imp 4398 4405
imp 4406 89
imp 4407 89
imp 4391 4408
imp 4409 89
imp 4410 89
imp 470 4411
imp 4412 89
imp 4413 89
all 4414
imp 4415 89
imp 4416 89
all 4417
imp 4418 89
imp 4419 2333
imp 4420 89
imp 4421 89
imp 4382 4422
imp 4423 89
imp 4424 89
all 4425
imp 4426 89
imp 4427 89
all 4428
imp 4429 89
imp 4430 89
all 4431
imp 4432 89
imp 4433 89
all 4434
imp 4435 89
imp 4381 4436
imp 4437 89
imp 4377 4438
imp 4439 89
imp 4440 2356
imp 4441 89
imp 4442 89
imp 1900 4443
imp 4444 89
imp 4445 89
all 4446
imp 4447 89
imp 4448 89
all 4449
imp 4450 89
= 169 3939
imp 4452 89
all 4453
imp 4454 89
imp 4455 494
all 4456
all 4457
* 4371 5
s 4459
= 269 4460
imp 4461 89
all 4462
imp 4463 89
* 1 4460
+ 4465 112
= 17 4466
imp 4467 89
all 4468
imp 4469 89
imp 4470 89
imp 4464 4471
imp 4472 89
imp 4473 89
imp 4458 4474
imp 4475 89
imp 4476 89
imp 470 4477
imp 4478 89
imp 4479 89
all 4480
imp 4481 89
imp 4482 89
all 4483
imp 4484 89
imp 4485 2392
imp 4451 4486
imp 2257 4487
imp 4370 4488
imp 4359 4489
all 4490
all 4491
all 4492
all 4493
spec 2402 1072 3007
spec 4494 112 4495
spec 4355 127 4496
spec 4255 17 4497
spec 4154 5 4498
spec 4029 1 4499
spec 3866 127 3007
= 1 1769
+ 1 247
= 2219 4503
spec 15 127 3007
spec 4504 112 4505
refl 1072
law 4507
subst 4502 1072 3869 4506 4508
mp 3870 4501 4509
intro 4510
mp 3868 4500 4511
imp 3883 3865
imp 3890 191
imp 4514 89
imp 4513 4515
imp 4516 89
imp 3865 4517
= 8 2645
= 25 2582
imp 4520 89
all 4521
imp 4522 89
imp 4523 4519
= 2733 17
imp 4525 89
all 4526
imp 4527 89
imp 4528 191
imp 4529 89
imp 4524 4530
imp 4531 89
imp 4519 4532
all 4533
spec 2416 1072 3007
spec 4534 112 4535
spec 4518 127 4536
mp 3870 4537 4509
mp 3879 4512 4538
mp 1438 4539 3007
+ 247 51
+ 4541 127
= 231 4542
imp 4543 89
all 4544
imp 4545 89
+ 51 1072
+ 127 51
+ 4548 112
= 4547 4549
imp 4546 4550
+ 4542 1
= 4552 51
imp 4553 89
all 4554
imp 4555 89
= 1072 0
imp 4556 4557
imp 4558 89
imp 4551 4559
imp 4560 89
imp 3180 2149
imp 4562 89
imp 4563 89
imp 1900 4564
imp 4565 89
imp 4566 89
all 4567
imp 4568 89
imp 4569 89
all 4570
imp 4571 89
+ 553 51
+ 4573 247
= 231 4574
imp 4575 89
all 4576
imp 4577 89
imp 4578 4543
+ 4574 1
= 4580 51
imp 4581 89
all 4582
imp 4583 89
imp 4584 191
imp 4585 89
imp 4579 4586
imp 4587 89
= 269 590
imp 4589 89
all 4590
imp 4591 89
imp 4592 191
= 2264 112
imp 4594 89
all 4595
imp 4596 89
= 2269 553
imp 1250 2333
imp 4599 89
imp 4600 89
imp 4598 4601
imp 4602 89
imp 4603 89
all 4604
imp 4605 89
imp 4606 89
all 4607
imp 4608 89
imp 4609 89
all 4610
imp 4611 89
imp 4612 89
all 4613
imp 4614 89
imp 4597 4615
imp 4616 89
imp 4593 4617
imp 4618 89
imp 4619 2149
imp 4620 89
imp 4621 89
imp 1900 4622
imp 4623 89
imp 4624 89
all 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
imp 4588 4630
imp 4572 4631
imp 3287 2356
imp 4633 89
imp 4634 89
imp 1621 4635
imp 4636 89
imp 4637 89
all 4638
imp 4639 89
imp 4640 89
all 4641
imp 4642 89
imp 2848 89
all 4644
imp 4645 89
imp 4646 4575
+ 2847 1
= 4648 51
imp 4649 89
all 4650
imp 4651 89
imp 4652 191
imp 4653 89
imp 4647 4654
imp 4655 89
= 269 968
imp 4657 89
all 4658
imp 4659 89
imp 4660 191
= 3120 112
imp 4662 89
all 4663
imp 4664 89
= 3125 553
imp 1250 4115
imp 4667 89
imp 4668 89
imp 4666 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
all 4675
imp 4676 89
imp 4677 89
all 4678
imp 4679 89
imp 4680 89
all 4681
imp 4682 89
imp 4665 4683
imp 4684 89
imp 4661 4685
imp 4686 89
imp 4687 2356
imp 4688 89
imp 4689 89
imp 1621 4690
imp 4691 89
imp 4692 89
all 4693
imp 4694 89
imp 4695 89
all 4696
imp 4697 89
imp 4656 4698
imp 4643 4699
all 4700
+ 3366 553
= 231 4702
imp 4703 89
all 4704
imp 4705 89
+ 3194 247
= 231 4707
imp 4706 4708
+ 4702 1
= 4710 51
imp 4711 89
all 4712
imp 4713 89
imp 4714 191
imp 4715 89
imp 4709 4716
imp 4717 89
imp 4718 2776
imp 4719 89
imp 4720 89
all 4721
imp 4722 89
imp 4723 2356
imp 4724 89
imp 4725 89
imp 1145 4726
imp 4727 89
imp 4728 89
all 4729
imp 4730 89
imp 4731 89
all 4732
imp 4733 89
+ 2840 112
= 231 4735
imp 4736 89
all 4737
imp 4738 89
+ 2846 17
= 231 4740
imp 4739 4741
+ 4735 1
= 4743 51
imp 4744 89
all 4745
imp 4746 89
imp 4747 191
imp 4748 89
imp 4742 4749
imp 4750 89
imp 4751 2833
imp 4734 4752
all 4753
all 4754
spec 2838 4548 3007
spec 4755 112 4756
spec 4701 5 4757
spec 4632 1072 4758
mp 2874 4759 3007
imp 4543 4588
= 8 4574
= 25 2847
imp 4763 89
all 4764
imp 4765 89
imp 4766 4762
= 4648 17
imp 4768 89
all 4769
imp 4770 89
imp 4771 191
imp 4772 89
imp 4767 4773
imp 4774 89
imp 4762 4775
all 4776
spec 2416 4549 3007
spec 4777 51 4778
spec 4761 1072 4779
+ 51 1769
= 4781 1
+ 51 3869
= 1 4542
= 4542 1
+ 51 127
+ 4786 112
+ 51 247
+ 4788 127
= 4789 1
= 4781 231
refl 4547
law 4792
subst 4791 1072 3869 4506 4793
+ 4788 1
+ 51 2219
= 4795 4796
+ 51 5
+ 4798 1
+ 51 8
= 4799 4800
all 4801
spec 23 51 3007
spec 4802 127 4803
spec 4797 112 4804
subst 4790 4547 4783 4794 4805
+ 1 127
= 4542 4807
spec 4504 51 4505
refl 4549
law 4810
subst 4808 4548 4786 4809 4811
subst 4785 4787 4783 4806 4812
subst 4784 4549 4783 4813 4811
subst 4782 4783 4549 4814 4794
mp 4550 4780 4815
mp 4561 4760 4816
mp 3864 4540 4817
mp 2910 4818 3007
intro 4819
intro 4820
intro 4821
gen 4822
gen 4823
gen 4824
gen 4825
gen 4826
mp 2918 3785 4827
intro 4828
imp 1179 89
all 4830
spec 1068 17 3007
= 246 553
imp 4833 89
all 4834
imp 4835 89
imp 4836 191
= 1284 127
imp 4838 89
all 4839
imp 4840 89
= 1289 590
imp 1876 2126
imp 4843 89
imp 4844 89
imp 4842 4845
imp 4846 89
imp 4847 89
all 4848
imp 4849 89
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
all 4854
imp 4855 89
imp 4856 89
all 4857
imp 4858 89
imp 4841 4859
imp 4860 89
imp 4837 4861
imp 4862 89
imp 4863 2149
imp 4864 89
imp 4865 89
imp 1274 4866
imp 4867 89
imp 4868 89
all 4869
imp 4870 89
imp 4871 89
all 4872
imp 4873 89
imp 2781 89
all 4875
= 231 2665
imp 4877 89
all 4878
imp 4879 89
+ 590 17
= 231 4881
imp 4880 4882
+ 2665 1
= 4884 51
imp 4885 89
all 4886
imp 4887 89
imp 4888 191
imp 4889 89
imp 4883 4890
imp 4891 89
imp 4892 2457
imp 4893 89
imp 4894 89
all 4895
imp 4896 89
imp 4897 89
all 4898
imp 4899 89
spec 2466 127 3007
spec 4900 112 4901
= 1082 590
imp 4903 89
all 4904
imp 4905 89
imp 4906 191
= 2264 247
imp 4908 89
all 4909
imp 4910 89
= 2269 968
imp 1586 2333
imp 4913 89
imp 4914 89
imp 4912 4915
imp 4916 89
imp 4917 89
all 4918
imp 4919 89
imp 4920 89
all 4921
imp 4922 89
imp 4923 89
all 4924
imp 4925 89
imp 4926 89
all 4927
imp 4928 89
imp 4911 4929
imp 4930 89
imp 4907 4931
imp 4932 89
imp 4933 3182
imp 4934 89
imp 4935 89
imp 1900 4936
imp 4937 89
imp 4938 89
all 4939
imp 4940 89
imp 4941 89
all 4942
imp 4943 89
= 127 70
imp 4945 89
imp 4863 4946
imp 4947 89
imp 4948 89
imp 1110 4949
imp 4950 89
imp 4951 89
all 4952
imp 4953 89
spec 4942 5 3007
spec 4952 1 3007
mp 1145 3007 3007
+ 51 17
= 4958 1769
imp 2649 4959
imp 2655 303
imp 4961 89
imp 4960 4962
imp 4963 89
imp 2597 303
imp 2330 2506
imp 4966 89
imp 4967 89
imp 1438 4968
imp 4969 89
imp 4970 89
imp 2603 4971
imp 4972 89
imp 4973 89
all 4974
imp 4975 89
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
all 4980
imp 4981 89
imp 4982 89
all 4983
imp 4984 89
imp 2602 4985
imp 4986 89
imp 4965 4987
imp 4988 89
imp 4989 89
imp 2593 4990
imp 4991 89
imp 4992 89
all 4993
imp 4994 89
imp 2741 2775
imp 4995 4996
= 231 2875
imp 4998 89
all 4999
imp 5000 89
imp 5001 2578
= 4258 51
imp 5003 89
all 5004
imp 5005 89
imp 5006 191
imp 5007 89
imp 5002 5008
imp 5009 89
imp 3118 303
imp 3150 2506
imp 5012 89
imp 5013 89
imp 1438 5014
imp 5015 89
imp 5016 89
imp 3126 5017
imp 5018 89
imp 5019 89
all 5020
imp 5021 89
imp 5022 89
all 5023
imp 5024 89
imp 5025 89
all 5026
imp 5027 89
imp 5028 89
all 5029
imp 5030 89
imp 3124 5031
imp 5032 89
imp 5011 5033
imp 5034 89
imp 5035 89
imp 5010 5036
imp 5037 89
imp 5038 89
all 5039
imp 5040 89
imp 2593 2627
imp 5041 5042
all 5043
+ 1074 127
= 231 5045
imp 5046 89
all 5047
imp 5048 89
= 231 1289
imp 5049 5050
+ 5045 1
= 5052 51
imp 5053 89
all 5054
imp 5055 89
imp 5056 191
imp 5057 89
imp 5051 5058
imp 5059 89
imp 5060 2531
imp 5061 89
imp 5062 89
all 5063
imp 5064 89
imp 5050 89
all 5066
imp 5067 89
+ 968 17
= 231 5069
imp 5068 5070
+ 1289 1
= 5072 51
imp 5073 89
all 5074
imp 5075 89
imp 5076 191
imp 5077 89
imp 5071 5078
imp 5079 89
imp 5080 2456
imp 5065 5081
all 5082
all 5083
spec 2541 247 3007
spec 5084 127 5085
spec 5044 1 5086
spec 4997 17 5087
mp 2781 5088 3007
mp 4964 5089 3007
mp 2822 3007 5090
imp 5010 3175
imp 5092 89
imp 5093 89
all 5094
imp 5095 89
imp 5096 3182
imp 5097 89
imp 5098 89
imp 1900 5099
imp 5100 89
imp 5101 89
all 5102
imp 5103 89
imp 5104 89
all 5105
imp 5106 89
= 231 3063
imp 5108 89
all 5109
imp 5110 89
imp 5111 4998
= 4362 51
imp 5113 89
all 5114
imp 5115 89
imp 5116 191
imp 5117 89
imp 5112 5118
imp 5119 89
imp 5120 3282
imp 5121 89
imp 5122 89
all 5123
imp 5124 89
imp 5125 3289
imp 5126 89
imp 5127 89
imp 1621 5128
imp 5129 89
imp 5130 89
all 5131
imp 5132 89
imp 5133 89
all 5134
imp 5135 89
imp 2633 4945
imp 1110 5137
imp 5136 5138
= 231 3301
imp 5140 89
all 5141
imp 5142 89
imp 5143 5108
+ 3301 1
= 5145 51
imp 5146 89
all 5147
imp 5148 89
imp 5149 191
imp 5150 89
imp 5144 5151
imp 5152 89
imp 5153 3454
imp 5154 89
imp 5155 89
all 5156
imp 5157 89
= 590 59
imp 5159 89
imp 5158 5160
imp 5161 89
imp 5162 89
imp 2690 5163
imp 5164 89
imp 5165 89
all 5166
imp 5167 89
imp 5168 89
all 5169
imp 5170 89
imp 5096 3181
imp 1900 5172
imp 5171 5173
all 5174
= 231 3471
imp 5176 89
all 5177
imp 5178 89
imp 5179 5140
+ 3471 1
= 5181 51
imp 5182 89
all 5183
imp 5184 89
imp 5185 191
imp 5186 89
imp 5180 5187
imp 5188 89
imp 5189 3600
imp 5190 89
imp 5191 89
all 5192
imp 5193 89
imp 5194 2149
imp 5195 89
imp 5196 89
imp 1364 5197
imp 5198 89
imp 5199 89
all 5200
imp 5201 89
imp 5202 89
all 5203
imp 5204 89
imp 5125 2210
imp 1621 5206
imp 5205 5207
all 5208
all 5209
+ 1299 590
= 231 5211
imp 5212 89
all 5213
imp 5214 89
= 231 3724
imp 5215 5216
+ 5211 1
= 5218 51
imp 5219 89
all 5220
imp 5221 89
imp 5222 191
imp 5223 89
imp 5217 5224
imp 5225 89
imp 5226 2628
imp 5227 89
imp 5228 89
all 5229
imp 5230 89
imp 5231 2149
imp 5232 89
imp 5233 89
imp 1274 5234
imp 5235 89
imp 5236 89
all 5237
imp 5238 89
imp 5239 89
all 5240
imp 5241 89
+ 1215 247
= 231 5243
imp 5244 89
all 5245
imp 5246 89
imp 5247 5046
+ 5243 1
= 5249 51
imp 5250 89
all 5251
imp 5252 89
imp 5253 191
imp 5254 89
imp 5248 5255
imp 5256 89
imp 5257 2715
imp 5258 89
imp 5259 89
all 5260
imp 5261 89
imp 5262 2210
imp 2184 5263
imp 5242 5264
all 5265
all 5266
all 5267
spec 2727 247 3007
spec 5268 127 5269
spec 5210 112 5270
spec 5175 5 5271
spec 5139 1 5272
mp 5107 5273 3007
mp 1145 5274 3007
mp 2781 5275 3007
mp 2355 5091 5276
intro 5277
mp 2824 4957 5278
intro 5279
mp 2827 4956 5280
intro 5281
mp 4954 4955 5282
intro 5283
mp 4944 3007 5284
intro 5285
gen 5286
mp 4876 4902 5287
intro 5288
dne 5289
mp 4874 3007 5290
intro 5291
gen 5292
mp 4831 4832 5293
intro 5294
dne 5295
intro 5296
intro 5297
gen 5298
gen 5299
gen 5300
gen 5301
mp 2839 4829 5302
intro 5303
= 112 69
= 127 314
= 247 1
= 64 274
= 1 17
imp 3055 291
imp 1250 5310
= 269 1596
imp 5312 89
all 5313
imp 5314 89
+ 1601 112
= 17 5316
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
imp 5315 5321
imp 5322 89
imp 5323 89
imp 1593 5324
imp 5325 89
imp 5326 89
imp 470 5327
imp 5328 89
imp 5329 89
all 5330
imp 5331 89
imp 5332 89
all 5333
imp 5334 89
imp 5335 104
imp 1621 5336
all 5337
spec 1525 247 3007
spec 5338 5 5339
spec 5311 112 5340
mp 1274 5341 3007
mp 3919 5342 3007
refl 5
law 5344
subst 5309 5 112 5343 5345
* 127 1
= 5347 274
= 1 5
imp 2597 2229
* 59 590
= 5351 17
imp 5352 89
imp 1179 5353
imp 5354 89
imp 5355 89
imp 2330 5356
imp 5357 89
imp 5358 89
imp 1438 5359
imp 5360 89
imp 5361 89
imp 2603 5362
imp 5363 89
imp 5364 89
all 5365
imp 5366 89
imp 5367 89
all 5368
imp 5369 89
imp 5370 89
all 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
imp 2602 5376
imp 5377 89
imp 5350 5378
imp 5379 89
imp 5380 89
imp 2593 5381
imp 5382 89
imp 5383 89
all 5384
imp 5385 89
imp 5096 104
imp 5041 5387
imp 3213 303
imp 3257 2506
imp 5390 89
imp 5391 89
imp 1438 5392
imp 5393 89
imp 5394 89
imp 3221 5395
imp 5396 89
imp 5397 89
all 5398
imp 5399 89
imp 5400 89
all 5401
imp 5402 89
imp 5403 89
all 5404
imp 5405 89
imp 5406 89
all 5407
imp 5408 89
imp 3219 5409
imp 5410 89
imp 5389 5411
imp 5412 89
imp 5413 89
imp 5120 5414
imp 5415 89
imp 5416 89
all 5417
imp 5418 89
imp 5125 104
imp 5419 5420
all 5421
+ 1215 127
= 231 5423
imp 5424 89
all 5425
imp 5426 89
= 231 2269
imp 5427 5428
+ 5423 1
= 5430 51
imp 5431 89
all 5432
imp 5433 89
imp 5434 191
imp 5435 89
imp 5429 5436
imp 5437 89
imp 5438 2531
imp 5439 89
imp 5440 89
all 5441
imp 5442 89
imp 5438 2565
imp 5444 89
imp 5445 89
all 5446
imp 5447 89
imp 5448 104
imp 5443 5449
all 5450
all 5451
spec 2575 553 3007
spec 5452 247 5453
spec 5422 1 5454
spec 5388 17 5455
mp 2633 5456 3007
mp 5386 5457 3007
refl 1
law 5459
subst 5349 1 17 5458 5460
refl 314
law 5462
subst 5348 17 1 5461 5463
subst 5308 112 5 5346 5464
subst 5307 59 314 5465 3007
intro 5466
mp 2148 3007 3007
intro 5468
intro 5469
mp 2634 3007 5470
intro 5471
dne 5472
mp 2148 5467 5473
intro 5474
mp 2633 3007 3007
intro 5476
intro 5477
mp 2634 3007 5478
intro 5479
dne 5480
mp 2633 5475 5481
intro 5482
mp 2635 3007 3007
intro 5484
intro 5485
mp 2637 3007 5486
intro 5487
dne 5488
mp 2635 5483 5489
intro 5490
mp 1274 3007 3007
intro 5492
intro 5493
mp 2637 3007 5494
intro 5495
dne 5496
mp 1274 5491 5497
intro 5498
mp 2638 5499 3007
mp 5306 3007 5500
intro 5501
gen 5502
mp 2640 3007 5503
intro 5504
dne 5505
mp 5305 3007 5506
intro 5507
gen 5508
mp 2643 3007 5509
intro 5510
dne 5511
intro 5512
intro 5513
intro 5514
gen 5515
gen 5516
gen 5517
gen 5518
gen 5519
mp 2728 5304 5520
intro 5521
imp 884 2229
= 2219 17
imp 5524 89
all 5525
imp 5526 89
= 2665 247
imp 2690 5356
imp 5529 89
imp 5530 89
imp 1110 5531
imp 5532 89
imp 5533 89
imp 5528 5534
imp 5535 89
imp 5536 89
all 5537
imp 5538 89
imp 5539 89
all 5540
imp 5541 89
imp 5542 89
all 5543
imp 5544 89
imp 5545 89
all 5546
imp 5547 89
imp 5527 5548
imp 5549 89
imp 5523 5550
imp 5551 89
imp 884 191
imp 1110 2801
imp 5554 89
imp 5555 89
imp 5528 5556
imp 5557 89
imp 5558 89
all 5559
imp 5560 89
imp 5561 89
all 5562
imp 5563 89
imp 5564 89
all 5565
imp 5566 89
imp 5567 89
all 5568
imp 5569 89
imp 5527 5570
imp 5571 89
imp 5553 5572
imp 5573 89
= 112 1
imp 5574 5575
imp 5552 5576
= 269 553
imp 5578 89
all 5579
imp 5580 89
imp 5581 304
= 1284 112
imp 5583 89
all 5584
imp 5585 89
= 1289 553
imp 1250 2754
imp 5588 89
imp 5589 89
imp 5587 5590
imp 5591 89
imp 5592 89
all 5593
imp 5594 89
imp 5595 89
all 5596
imp 5597 89
imp 5598 89
all 5599
imp 5600 89
imp 5601 89
all 5602
imp 5603 89
imp 5586 5604
imp 5605 89
imp 5582 5606
imp 5607 89
imp 5581 191
imp 1250 2126
imp 5610 89
imp 5611 89
imp 5587 5612
imp 5613 89
imp 5614 89
all 5615
imp 5616 89
imp 5617 89
all 5618
imp 5619 89
imp 5620 89
all 5621
imp 5622 89
imp 5623 89
all 5624
imp 5625 89
imp 5586 5626
imp 5627 89
imp 5609 5628
imp 5629 89
imp 5630 104
imp 5608 5631
all 5632
spec 1954 1 3007
spec 1953 112 5634
spec 5633 17 5635
spec 5577 5 5636
mp 2530 5637 3007
imp 283 303
imp 2690 2506
imp 5640 89
imp 5641 89
imp 1438 5642
imp 5643 89
imp 5644 89
imp 2666 5645
imp 5646 89
imp 5647 89
all 5648
imp 5649 89
imp 5650 89
all 5651
imp 5652 89
imp 5653 89
all 5654
imp 5655 89
imp 5656 89
all 5657
imp 5658 89
imp 2664 5659
imp 5660 89
imp 5639 5661
imp 5662 89
imp 5663 89
imp 2659 5664
imp 5665 89
imp 5666 89
all 5667
imp 5668 89
imp 2745 2229
imp 1364 5356
imp 5671 89
imp 5672 89
imp 1438 5673
imp 5674 89
imp 5675 89
imp 2751 5676
imp 5677 89
imp 5678 89
all 5679
imp 5680 89
imp 5681 89
all 5682
imp 5683 89
imp 5684 89
all 5685
imp 5686 89
imp 5687 89
all 5688
imp 5689 89
imp 2750 5690
imp 5691 89
imp 5670 5692
imp 5693 89
imp 5694 89
imp 2741 5695
imp 5696 89
imp 5697 89
all 5698
imp 5699 89
imp 2659 5663
imp 5700 5701
all 4997
+ 1001 127
= 231 5704
imp 5705 89
all 5706
imp 5707 89
imp 5708 4877
+ 5704 1
= 5710 51
imp 5711 89
all 5712
imp 5713 89
imp 5714 191
imp 5715 89
imp 5709 5716
imp 5717 89
imp 5718 2531
imp 5719 89
imp 5720 89
all 5721
imp 5722 89
imp 4892 2456
imp 5723 5724
all 5725
all 5726
spec 2541 127 3007
spec 5727 112 5728
spec 5703 5 5729
spec 5702 1 5730
mp 5669 5731 3007
mp 2498 5732 3007
mp 2564 5638 5733
intro 5734
mp 2530 3007 3007
intro 5736
intro 5737
mp 2532 3007 5738
intro 5739
dne 5740
mp 2530 5735 5741
intro 5742
mp 2498 3007 3007
intro 5744
intro 5745
mp 2532 3007 5746
intro 5747
dne 5748
mp 2498 5743 5749
intro 5750
mp 2533 5751 3007
mp 37 3007 5752
intro 5753
gen 5754
mp 2535 3007 5755
intro 5756
dne 5757
intro 5758
intro 5759
gen 5760
gen 5761
gen 5762
gen 5763
mp 2576 5522 5764
intro 5765
= 169 127
imp 5767 89
all 5768
imp 5769 89
imp 5770 303
= 128 17
imp 5772 89
all 5773
imp 5774 89
= 1550 247
imp 1110 2509
imp 5777 89
imp 5778 89
imp 5776 5779
imp 5780 89
imp 5781 89
all 5782
imp 5783 89
imp 5784 89
all 5785
imp 5786 89
imp 5787 89
all 5788
imp 5789 89
imp 5790 89
all 5791
imp 5792 89
imp 5775 5793
imp 5794 89
imp 5771 5795
imp 5796 89
imp 283 2229
imp 1438 5531
imp 5799 89
imp 5800 89
imp 2666 5801
imp 5802 89
imp 5803 89
all 5804
imp 5805 89
imp 5806 89
all 5807
imp 5808 89
imp 5809 89
all 5810
imp 5811 89
imp 5812 89
all 5813
imp 5814 89
imp 2664 5815
imp 5816 89
imp 5798 5817
imp 5818 89
= 4798 1072
imp 2488 5820
imp 2494 304
imp 5822 89
imp 5821 5823
imp 5824 89
= 4798 1769
imp 2649 5826
imp 2655 304
imp 5828 89
imp 5827 5829
imp 5830 89
imp 2659 104
imp 5831 5832
= 4798 2645
imp 2731 5834
imp 2737 304
imp 5836 89
imp 5835 5837
imp 5838 89
imp 2741 104
imp 5839 5840
all 5841
= 113 2577
imp 5843 89
all 5844
imp 5845 89
= 18 2582
imp 5846 5847
= 2585 112
imp 5849 89
all 5850
imp 5851 89
imp 5852 304
imp 5853 89
imp 5848 5854
imp 5855 89
imp 5846 4520
imp 5852 191
imp 5858 89
imp 5857 5859
imp 5860 89
imp 5861 104
imp 5856 5862
all 5863
all 5864
spec 2483 1072 3007
spec 5865 51 5866
spec 5842 1 5867
spec 5833 5 5868
mp 2498 5869 3007
mp 5825 5870 3007
subst 5819 1 5 5871 3007
intro 5872
mp 2530 5873 5741
intro 5874
mp 2498 5875 5749
intro 5876
mp 2533 5877 3007
mp 5797 3007 5878
intro 5879
gen 5880
mp 2535 3007 5881
intro 5882
dne 5883
intro 5884
intro 5885
gen 5886
gen 5887
gen 5888
gen 5889
mp 2542 5766 5890
intro 5891
imp 132 89
= 18 25
+ 1 112
= 5895 13
imp 5896 290
all 5897
spec 46 5 3007
spec 5898 1 5899
spec 44 17 5900
= 2422 1
= 1 135
mp 2474 3007 3007
intro 5904
intro 5905
mp 2477 3007 5906
intro 5907
dne 5908
imp 2664 89
= 8 247
imp 5911 89
all 5912
imp 5913 89
imp 5910 5914
spec 206 112 3007
spec 5915 17 5916
mp 5893 5917 3007
mp 1850 5909 5918
refl 25
law 5920
subst 5903 25 112 5919 5921
mp 2469 3007 3007
intro 5923
intro 5924
mp 2472 3007 5925
intro 5926
dne 5927
mp 1850 5928 5918
subst 5902 112 25 5922 5929
mp 5894 5901 5930
mp 104 3007 5931
intro 5932
mp 2475 3007 3007
intro 5934
intro 5935
mp 2477 3007 5936
intro 5937
dne 5938
mp 132 5939 3007
subst 5349 1 0 5940 5460
mp 2470 3007 3007
intro 5942
intro 5943
mp 2472 3007 5944
intro 5945
dne 5946
mp 132 5947 3007
subst 291 0 1 5941 5948
mp 104 3007 5949
intro 5950
mp 5893 5933 5951
intro 5952
dne 5953
intro 5954
intro 5955
gen 5956
gen 5957
gen 5958
gen 5959
mp 2484 5892 5960
intro 5961
imp 2423 89
all 5963
imp 5964 89
= 231 18
imp 5965 5966
+ 2422 1
= 5968 51
imp 5969 89
all 5970
imp 5971 89
imp 5972 191
imp 5973 89
imp 5967 5974
imp 5975 89
imp 5976 89
all 5977
= 25 1072
imp 5979 89
all 5980
imp 5981 89
= 8 2422
imp 5982 5983
= 2425 17
imp 5985 89
all 5986
imp 5987 89
imp 5988 191
imp 5989 89
imp 5984 5990
imp 5991 89
imp 5992 89
all 5993
imp 5994 89
spec 2412 8 3007
spec 5995 51 5996
imp 2570 89
all 5998
imp 5999 89
imp 1018 191
= 1851 247
imp 1110 1928
imp 6003 89
imp 6004 89
imp 6002 6005
imp 6006 89
imp 6007 89
all 6008
imp 6009 89
imp 6010 89
all 6011
imp 6012 89
imp 6013 89
all 6014
imp 6015 89
imp 6016 89
all 6017
imp 6018 89
imp 117 6019
imp 6020 89
imp 6001 6021
imp 6022 89
imp 6023 89
all 6024
spec 2121 1 3007
spec 2120 5 6026
imp 2720 89
all 6028
imp 6029 89
spec 6028 1 3007
= 4798 2422
imp 2421 6032
imp 2429 304
imp 6034 89
imp 6033 6035
imp 6036 89
imp 6037 6024
imp 6038 89
spec 2568 5 3007
mp 6037 3007 3007
mp 6023 6041 3007
intro 6042
mp 6039 6040 6043
intro 6044
mp 2570 6031 6045
intro 6046
mp 6030 3007 6047
intro 6048
gen 6049
mp 6025 6027 6050
intro 6051
dne 6052
mp 6000 3007 6053
intro 6054
gen 6055
mp 5978 5997 6056
intro 6057
dne 6058
gen 6059
gen 6060
mp 2467 5962 6061
intro 6062
imp 2478 89
all 6064
= 25 247
imp 6066 89
all 6067
imp 6068 89
imp 6069 761
imp 5527 191
imp 6071 89
imp 6070 6072
imp 6073 89
imp 6074 89
all 6075
imp 6076 89
spec 2412 17 3007
spec 6077 5 6078
imp 1549 1847
= 2219 127
imp 6081 89
all 6082
imp 6083 89
imp 6084 191
imp 6085 89
imp 6080 6086
imp 6087 89
= 25 18
= 13 42
= 5 17
imp 6090 6091
spec 46 1 3007
spec 45 5 6093
spec 6092 17 6094
= 135 1
= 1 2422
refl 18
law 6098
subst 6097 18 112 3007 6099
spec 1848 5 3007
mp 2468 6101 3007
intro 6102
mp 1850 5909 6103
subst 6096 112 18 6100 6104
mp 6089 6095 6105
subst 6088 1 5 6106 3007
mp 2473 3007 6107
intro 6108
gen 6109
mp 6065 6079 6110
intro 6111
dne 6112
intro 6113
gen 6114
gen 6115
gen 6116
mp 2417 6063 6117
intro 6118
imp 730 722
spec 206 5 3007
spec 6120 1 6121
mp 200 6122 3007
imp 6065 89
spec 6064 1 3007
intro 3007
mp 2404 3007 6126
mp 117 3007 3007
intro 6128
dne 6129
intro 6130
mp 2405 6127 6131
intro 6132
mp 2408 6125 6133
intro 6134
mp 6124 3007 6135
intro 6136
gen 6137
mp 203 6123 6138
intro 6139
dne 6140
mp 2411 3007 6141
intro 6142
+ 1 0
= 6144 5
imp 204 6145
imp 108 1070
imp 6147 89
imp 6146 6148
imp 6149 89
spec 2409 0 3007
+ 5 0
= 6152 1
spec 214 1 3007
spec 213 5 6154
mp 204 6155 3007
mp 108 6156 3007
add0 1
law 6158
subst 6153 1 5 6157 6159
intro 6160
mp 6146 3007 6161
refl 0
law 6163
intro 6164
mp 6147 6162 6165
intro 6166
mp 6150 6151 6167
intro 6168
mp 2411 3007 6169
intro 6170
mp 200 6143 6171
intro 6172
dne 6173
gen 6174
gen 6175
mp 2413 6119 6176
intro 6177
imp 2391 89
all 6179
spec 1068 127 3007
= 314 5
imp 2354 89
all 6183
+ 1223 1
= 6185 17
imp 6186 89
all 6187
imp 6188 89
imp 6189 191
= 25 1001
imp 6191 89
all 6192
imp 6193 89
= 1213 1336
= 1082 3232
imp 6196 89
all 6197
imp 6198 89
+ 3237 247
= 17 6200
imp 6201 89
all 6202
imp 6203 89
imp 6204 89
imp 6199 6205
imp 6206 89
imp 6207 89
imp 3229 6208
imp 6209 89
imp 6210 89
imp 470 6211
imp 6212 89
imp 6213 89
all 6214
imp 6215 89
imp 6216 89
all 6217
imp 6218 89
imp 6219 1815
imp 6220 89
imp 6221 89
imp 6195 6222
imp 6223 89
imp 6224 89
all 6225
imp 6226 89
imp 6227 89
all 6228
imp 6229 89
imp 6230 89
all 6231
imp 6232 89
imp 6233 89
all 6234
imp 6235 89
imp 6194 6236
imp 6237 89
imp 6190 6238
imp 6239 89
imp 6240 89
all 6241
imp 6242 89
spec 2121 553 3007
spec 6243 247 6244
= 274 17
* 247 127
= 6247 1
* 5 127
* 6249 1
= 1277 1085
imp 6251 89
all 6252
imp 6253 89
+ 1090 590
= 17 6255
imp 6256 89
all 6257
imp 6258 89
imp 6259 89
imp 6254 6260
imp 6261 89
imp 6262 89
imp 1081 6263
imp 6264 89
imp 6265 89
imp 470 6266
imp 6267 89
imp 6268 89
all 6269
imp 6270 89
imp 6271 89
all 6272
imp 6273 89
= 2645 590
= 6185 968
imp 6276 89
all 6277
imp 6278 89
imp 6279 304
= 3120 1001
imp 6281 89
all 6282
imp 6283 89
= 3125 1336
imp 6219 3153
imp 6286 89
imp 6287 89
imp 6285 6288
imp 6289 89
imp 6290 89
all 6291
imp 6292 89
imp 6293 89
all 6294
imp 6295 89
imp 6296 89
all 6297
imp 6298 89
imp 6299 89
all 6300
imp 6301 89
imp 6284 6302
imp 6303 89
imp 6280 6304
imp 6305 89
= 2582 968
= 3341 1561
imp 6308 89
all 6309
imp 6310 89
+ 1566 553
= 17 6312
imp 6313 89
all 6314
imp 6315 89
imp 6316 89
imp 6311 6317
imp 6318 89
imp 6319 89
imp 1558 6320
imp 6321 89
imp 6322 89
imp 470 6323
imp 6324 89
imp 6325 89
all 6326
imp 6327 89
imp 6328 89
all 6329
imp 6330 89
* 70 5
= 6332 112
imp 3055 6333
imp 1876 6334
imp 6331 6335
imp 6307 6336
imp 6306 6337
+ 1594 1
= 6339 1001
imp 6340 89
all 6341
imp 6342 89
imp 6343 303
= 3215 1074
imp 6345 89
all 6346
imp 6347 89
= 3220 1299
= 1082 3404
imp 6350 89
all 6351
imp 6352 89
+ 3409 247
= 17 6354
imp 6355 89
all 6356
imp 6357 89
imp 6358 89
imp 6353 6359
imp 6360 89
imp 6361 89
imp 3401 6362
imp 6363 89
imp 6364 89
imp 470 6365
imp 6366 89
imp 6367 89
all 6368
imp 6369 89
imp 6370 89
all 6371
imp 6372 89
imp 6373 5392
imp 6374 89
imp 6375 89
imp 6349 6376
imp 6377 89
imp 6378 89
all 6379
imp 6380 89
imp 6381 89
all 6382
imp 6383 89
imp 6384 89
all 6385
imp 6386 89
imp 6387 89
all 6388
imp 6389 89
imp 6348 6390
imp 6391 89
imp 6344 6392
imp 6393 89
= 2577 1001
= 1277 1339
imp 6396 89
all 6397
imp 6398 89
+ 1344 590
= 17 6400
imp 6401 89
all 6402
imp 6403 89
imp 6404 89
imp 6399 6405
imp 6406 89
imp 6407 89
imp 1335 6408
imp 6409 89
imp 6410 89
imp 470 6411
imp 6412 89
imp 6413 89
all 6414
imp 6415 89
imp 6416 89
all 6417
imp 6418 89
* 59 17
= 6420 127
imp 5335 6421
imp 2690 6422
imp 6419 6423
imp 6395 6424
imp 6394 6425
all 6426
+ 1559 1
= 6428 1074
imp 6429 89
all 6430
imp 6431 89
imp 6432 2229
= 3387 1215
imp 6434 89
all 6435
imp 6436 89
= 3392 1328
= 1082 3550
imp 6439 89
all 6440
imp 6441 89
+ 3555 247
= 17 6443
imp 6444 89
all 6445
imp 6446 89
imp 6447 89
imp 6442 6448
imp 6449 89
imp 6450 89
imp 3547 6451
imp 6452 89
imp 6453 89
imp 470 6454
imp 6455 89
imp 6456 89
all 6457
imp 6458 89
imp 6459 89
all 6460
imp 6461 89
imp 3429 5356
imp 6463 89
imp 6464 89
imp 6462 6465
imp 6466 89
imp 6467 89
imp 6438 6468
imp 6469 89
imp 6470 89
all 6471
imp 6472 89
imp 6473 89
all 6474
imp 6475 89
imp 6476 89
all 6477
imp 6478 89
imp 6479 89
all 6480
imp 6481 89
imp 6437 6482
imp 6483 89
imp 6433 6484
imp 6485 89
= 2875 1074
= 269 1561
imp 6488 89
all 6489
imp 6490 89
+ 1566 112
= 17 6492
imp 6493 89
all 6494
imp 6495 89
imp 6496 89
imp 6491 6497
imp 6498 89
imp 6499 89
imp 1558 6500
imp 6501 89
imp 6502 89
imp 470 6503
imp 6504 89
imp 6505 89
all 6506
imp 6507 89
imp 6508 89
all 6509
imp 6510 89
* 59 112
= 6512 17
imp 6511 6513
imp 1364 6514
imp 1327 6515
imp 6487 6516
imp 6486 6517
all 6518
all 6519
+ 1337 1
= 6521 1215
imp 6522 89
all 6523
imp 6524 89
imp 6525 1282
= 3533 1336
imp 6527 89
all 6528
imp 6529 89
= 3538 1291
= 169 4383
imp 6532 89
all 6533
imp 6534 89
imp 6535 494
all 6536
all 6537
s 3394
* 6539 5
s 6540
= 1082 6541
imp 6542 89
all 6543
imp 6544 89
* 1 6541
+ 6546 247
= 17 6547
imp 6548 89
all 6549
imp 6550 89
imp 6551 89
imp 6545 6552
imp 6553 89
imp 6554 89
imp 6538 6555
imp 6556 89
imp 6557 89
imp 470 6558
imp 6559 89
imp 6560 89
all 6561
imp 6562 89
imp 6563 89
all 6564
imp 6565 89
imp 3575 1370
imp 6567 89
imp 6568 89
imp 6566 6569
imp 6570 89
imp 6571 89
imp 6531 6572
imp 6573 89
imp 6574 89
all 6575
imp 6576 89
imp 6577 89
all 6578
imp 6579 89
imp 6580 89
all 6581
imp 6582 89
imp 6583 89
all 6584
imp 6585 89
imp 6530 6586
imp 6587 89
imp 6526 6588
imp 6589 89
imp 2330 1527
imp 2306 6591
imp 2270 6592
imp 6590 6593
all 6594
all 6595
all 6596
+ 1300 1
= 6598 1336
imp 6599 89
all 6600
imp 6601 89
imp 6602 1282
+ 1336 1
= 6604 1299
imp 6605 89
all 6606
imp 6607 89
+ 1291 112
= 6609 2271
v n21
= 169 6611
imp 6612 89
all 6613
imp 6614 89
imp 6615 494
all 6616
all 6617
s 3540
* 6619 5
s 6620
= 1082 6621
imp 6622 89
all 6623
imp 6624 89
* 1 6621
+ 6626 247
= 17 6627
imp 6628 89
all 6629
imp 6630 89
imp 6631 89
imp 6625 6632
imp 6633 89
imp 6634 89
imp 6618 6635
imp 6636 89
imp 6637 89
imp 470 6638
imp 6639 89
imp 6640 89
all 6641
imp 6642 89
imp 6643 89
all 6644
imp 6645 89
= 246 6541
imp 6647 89
all 6648
imp 6649 89
+ 6546 127
= 17 6651
imp 6652 89
all 6653
imp 6654 89
imp 6655 89
imp 6650 6656
imp 6657 89
imp 6658 89
imp 6538 6659
imp 6660 89
imp 6661 89
imp 470 6662
imp 6663 89
imp 6664 89
all 6665
imp 6666 89
imp 6667 89
all 6668
imp 6669 89
imp 6670 1370
imp 6671 89
imp 6672 89
imp 6646 6673
imp 6674 89
imp 6675 89
imp 6610 6676
imp 6677 89
imp 6678 89
all 6679
imp 6680 89
imp 6681 89
all 6682
imp 6683 89
imp 6684 89
all 6685
imp 6686 89
imp 6687 89
all 6688
imp 6689 89
imp 6608 6690
imp 6691 89
imp 6603 6692
imp 6693 89
imp 3150 1527
imp 6219 6695
imp 6285 6696
imp 6694 6697
all 6698
all 6699
all 6700
all 6701
+ 2279 1
= 6703 553
imp 6704 89
all 6705
imp 6706 89
imp 6707 1282
= 1284 1328
imp 6709 89
all 6710
imp 6711 89
= 1289 3222
v n22
= 169 6714
imp 6715 89
all 6716
imp 6717 89
imp 6718 494
all 6719
all 6720
s 4383
* 6722 5
s 6723
= 1082 6724
imp 6725 89
all 6726
imp 6727 89
* 1 6724
+ 6729 247
= 17 6730
imp 6731 89
all 6732
imp 6733 89
imp 6734 89
imp 6728 6735
imp 6736 89
imp 6737 89
imp 6721 6738
imp 6739 89
imp 6740 89
imp 470 6741
imp 6742 89
imp 6743 89
all 6744
imp 6745 89
imp 6746 89
all 6747
imp 6748 89
imp 6749 1373
imp 6750 89
imp 6751 89
imp 6713 6752
imp 6753 89
imp 6754 89
all 6755
imp 6756 89
imp 6757 89
all 6758
imp 6759 89
imp 6760 89
all 6761
imp 6762 89
imp 6763 89
all 6764
imp 6765 89
imp 6712 6766
imp 6767 89
imp 6708 6768
imp 6769 89
= 1213 1299
imp 6373 1528
imp 6771 6772
imp 6770 6773
all 6774
all 6775
all 6776
all 6777
all 6778
spec 1537 590 3007
spec 6779 553 6780
spec 6702 1 6781
spec 6597 247 6782
spec 6520 17 6783
spec 6427 5 6784
spec 6338 127 6785
mp 2354 6786 3007
imp 2268 6275
= 3120 590
imp 6789 89
all 6790
imp 6791 89
imp 6792 3891
imp 6793 89
imp 6788 6794
mp 6788 3007 3007
intro 6796
intro 6797
mp 6795 3007 6798
intro 6799
dne 6800
mp 2268 6801 3007
mp 6275 6787 6802
mp 1876 6803 3007
mp 1900 6804 3007
mp 6274 6805 3007
* 247 1
* 17 247
* 6808 5
= 6807 6809
= 1 127
imp 6343 191
imp 6373 4216
imp 6813 89
imp 6814 89
imp 6349 6815
imp 6816 89
imp 6817 89
all 6818
imp 6819 89
imp 6820 89
all 6821
imp 6822 89
imp 6823 89
all 6824
imp 6825 89
imp 6826 89
all 6827
imp 6828 89
imp 6348 6829
imp 6830 89
imp 6812 6831
imp 6832 89
imp 6833 3182
imp 6834 89
imp 6835 89
imp 2690 6836
imp 6837 89
imp 6838 89
all 6839
imp 6840 89
imp 6841 89
all 6842
imp 6843 89
imp 6432 191
imp 6462 4316
imp 6846 89
imp 6847 89
imp 6438 6848
imp 6849 89
imp 6850 89
all 6851
imp 6852 89
imp 6853 89
all 6854
imp 6855 89
imp 6856 89
all 6857
imp 6858 89
imp 6859 89
all 6860
imp 6861 89
imp 6437 6862
imp 6863 89
imp 6845 6864
imp 6865 89
imp 6866 3289
imp 6867 89
imp 6868 89
imp 1364 6869
imp 6870 89
imp 6871 89
all 6872
imp 6873 89
imp 6874 89
all 6875
imp 6876 89
imp 6279 191
imp 6219 4115
imp 6879 89
imp 6880 89
imp 6285 6881
imp 6882 89
imp 6883 89
all 6884
imp 6885 89
imp 6886 89
all 6887
imp 6888 89
imp 6889 89
all 6890
imp 6891 89
imp 6892 89
all 6893
imp 6894 89
imp 6284 6895
imp 6896 89
imp 6878 6897
imp 6898 89
imp 6899 4945
imp 1876 6900
imp 6877 6901
imp 6525 191
imp 3575 1701
imp 6904 89
imp 6905 89
imp 6566 6906
imp 6907 89
imp 6908 89
imp 6531 6909
imp 6910 89
imp 6911 89
all 6912
imp 6913 89
imp 6914 89
all 6915
imp 6916 89
imp 6917 89
all 6918
imp 6919 89
imp 6920 89
all 6921
imp 6922 89
imp 6530 6923
imp 6924 89
imp 6903 6925
imp 6926 89
imp 6927 5160
imp 6928 89
imp 6929 89
imp 2330 6930
imp 6931 89
imp 6932 89
all 6933
imp 6934 89
imp 6935 89
all 6936
imp 6937 89
imp 6833 3181
imp 2690 6939
imp 6938 6940
all 6941
imp 6602 191
imp 6670 1701
imp 6944 89
imp 6945 89
imp 6646 6946
imp 6947 89
imp 6948 89
imp 6610 6949
imp 6950 89
imp 6951 89
all 6952
imp 6953 89
imp 6954 89
all 6955
imp 6956 89
imp 6957 89
all 6958
imp 6959 89
imp 6960 89
all 6961
imp 6962 89
imp 6608 6963
imp 6964 89
imp 6943 6965
imp 6966 89
imp 6967 2149
imp 6968 89
imp 6969 89
imp 3150 6970
imp 6971 89
imp 6972 89
all 6973
imp 6974 89
imp 6975 89
all 6976
imp 6977 89
imp 6866 2210
imp 1364 6979
imp 6978 6980
all 6981
all 6982
imp 6707 191
imp 6749 2126
imp 6985 89
imp 6986 89
imp 6713 6987
imp 6988 89
imp 6989 89
all 6990
imp 6991 89
imp 6992 89
all 6993
imp 6994 89
imp 6995 89
all 6996
imp 6997 89
imp 6998 89
all 6999
imp 7000 89
imp 6712 7001
imp 7002 89
imp 6984 7003
imp 7004 89
imp 7005 2149
imp 7006 89
imp 7007 89
imp 1274 7008
imp 7009 89
imp 7010 89
all 7011
imp 7012 89
imp 7013 89
all 7014
imp 7015 89
= 6521 127
imp 7017 89
all 7018
imp 7019 89
imp 7020 191
= 128 1336
imp 7022 89
all 7023
imp 7024 89
= 1550 1291
imp 6566 2188
imp 7027 89
imp 7028 89
imp 7026 7029
imp 7030 89
imp 7031 89
all 7032
imp 7033 89
imp 7034 89
all 7035
imp 7036 89
imp 7037 89
all 7038
imp 7039 89
imp 7040 89
all 7041
imp 7042 89
imp 7025 7043
imp 7044 89
imp 7021 7045
imp 7046 89
imp 7047 2210
imp 2184 7048
imp 7016 7049
all 7050
all 7051
all 7052
spec 2217 590 3007
spec 7053 553 7054
spec 6983 112 7055
spec 6942 5 7056
spec 6902 1 7057
mp 6844 7058 3007
mp 1900 7059 3007
mp 2354 7060 3007
refl 112
law 7062
subst 6811 112 59 7061 7063
* 247 69
= 7065 1
* 1 6249
= 1 6809
= 6809 1
* 1 127
* 5 7070
* 5 247
* 17 7072
= 7073 1
* 64 127
* 5 17
* 7076 1
* 5 70
= 7077 7078
spec 86 1 3007
spec 85 5 7080
spec 7079 127 7081
* 69 247
* 1 247
= 7083 7084
* 1 17
= 70 7086
spec 66 5 3007
spec 7087 1 7088
refl 1275
law 7090
subst 7085 59 64 7089 7091
= 1 7083
* 148 1
* 112 59
= 7094 7095
all 7096
spec 86 5 3007
spec 7097 1 7098
spec 84 127 7099
subst 7093 1275 7071 7100 7091
subst 7074 1275 7075 7092 7101
subst 7074 7075 7067 7082 7102
* 5 5347
* 247 5
* 17 7105
= 7106 70
= 6807 7084
spec 66 127 3007
spec 7108 1 7109
refl 7104
law 7111
subst 7107 5347 7070 7110 7112
* 6808 1
* 17 6807
= 7114 7115
spec 7097 127 7098
spec 7116 1 7117
subst 7069 7104 7071 7113 7118
subst 7069 7071 7067 7103 7119
refl 6250
law 7121
subst 7068 6250 7067 7120 7122
* 127 64
* 247 7076
= 7125 1
* 1 284
* 247 17
* 5 7128
= 7129 59
spec 7108 5 7109
refl 7127
law 7132
subst 7130 284 6249 7131 7133
* 7070 5
* 7072 1
* 5 6807
= 7136 7137
spec 85 127 7080
spec 7138 5 7139
* 5347 5
* 7105 17
= 7142 7086
refl 7141
law 7144
subst 7143 5347 7070 7110 7145
= 1 7142
* 7105 1
* 247 59
= 7148 7149
* 553 5
* 7151 1
* 553 59
= 7152 7153
all 7154
spec 86 127 3007
spec 7155 1 7156
spec 7150 5 7157
subst 7147 7141 7124 7158 7145
subst 7126 7141 7135 7146 7159
subst 7126 7135 7127 7140 7160
subst 7126 7127 7067 7134 7161
= 7065 6807
* 127 59
refl 7164
law 7165
subst 7163 59 64 7089 7166
subst 7066 7124 7067 7162 7167
subst 7066 7067 6250 7123 7168
subst 6810 59 112 7064 7169
subst 6248 6250 17 6806 7170
mp 6246 3007 7171
intro 7172
gen 7173
mp 6184 6245 7174
intro 7175
dne 7176
mp 6182 3007 7177
intro 7178
gen 7179
mp 6180 6181 7180
intro 7181
dne 7182
intro 7183
intro 7184
intro 7185
intro 7186
intro 7187
gen 7188
gen 7189
gen 7190
gen 7191
gen 7192
gen 7193
mp 2403 6178 7194
intro 7195
imp 1281 303
imp 1364 2506
imp 7198 89
imp 7199 89
imp 1327 7200
imp 7201 89
imp 7202 89
imp 1290 7203
imp 7204 89
imp 7205 89
all 7206
imp 7207 89
imp 7208 89
all 7209
imp 7210 89
imp 7211 89
all 7212
imp 7213 89
imp 7214 89
all 7215
imp 7216 89
imp 1288 7217
imp 7218 89
imp 7197 7219
imp 7220 89
imp 2262 304
imp 2306 2606
imp 7223 89
imp 7224 89
imp 2270 7225
imp 7226 89
imp 7227 89
all 7228
imp 7229 89
imp 7230 89
all 7231
imp 7232 89
imp 7233 89
all 7234
imp 7235 89
imp 7236 89
all 7237
imp 7238 89
imp 2268 7239
imp 7240 89
imp 7222 7241
imp 7242 89
imp 2354 104
imp 7243 7244
imp 6899 104
imp 6306 7246
all 7247
= 6339 112
imp 7249 89
all 7250
imp 7251 89
imp 7252 304
= 113 1074
imp 7254 89
all 7255
imp 7256 89
= 1851 1299
imp 6373 1903
imp 7259 89
imp 7260 89
imp 7258 7261
imp 7262 89
imp 7263 89
all 7264
imp 7265 89
imp 7266 89
all 7267
imp 7268 89
imp 7269 89
all 7270
imp 7271 89
imp 7272 89
all 7273
imp 7274 89
imp 7257 7275
imp 7276 89
imp 7253 7277
imp 7278 89
imp 7252 191
imp 6373 1928
imp 7281 89
imp 7282 89
imp 7258 7283
imp 7284 89
imp 7285 89
all 7286
imp 7287 89
imp 7288 89
all 7289
imp 7290 89
imp 7291 89
all 7292
imp 7293 89
imp 7294 89
all 7295
imp 7296 89
imp 7257 7297
imp 7298 89
imp 7280 7299
imp 7300 89
imp 7301 104
imp 7279 7302
all 7303
all 7304
spec 1954 553 3007
spec 7305 247 7306
spec 7248 1 7307
spec 7245 17 7308
mp 2147 7309 3007
mp 7221 7310 3007
subst 5349 1 17 7311 5460
subst 5348 17 1 7312 5463
subst 5308 112 5 5346 7313
subst 5307 59 314 7314 3007
intro 7315
mp 2150 3007 5470
intro 7317
dne 7318
mp 2148 7316 7319
intro 7320
mp 2147 3007 3007
intro 7322
intro 7323
mp 2150 3007 7324
intro 7325
dne 7326
mp 2147 7321 7327
intro 7328
mp 2151 3007 3007
intro 7330
intro 7331
mp 2153 3007 7332
intro 7333
dne 7334
mp 2151 7329 7335
intro 7336
mp 2153 3007 5494
intro 7338
dne 7339
mp 1274 7337 7340
intro 7341
mp 2154 7342 3007
mp 5306 3007 7343
intro 7344
gen 7345
mp 2156 3007 7346
intro 7347
dne 7348
mp 5305 3007 7349
intro 7350
gen 7351
mp 2159 3007 7352
intro 7353
dne 7354
intro 7355
intro 7356
intro 7357
gen 7358
gen 7359
gen 7360
gen 7361
gen 7362
mp 2218 7196 7363
intro 7364
s 268
+ 7366 1
= 7367 17
imp 7368 89
all 7369
imp 7370 89
imp 7371 191
= 25 268
imp 7373 89
all 7374
imp 7375 89
= 1213 554
= 1082 2003
imp 7378 89
all 7379
imp 7380 89
+ 2008 247
= 17 7382
imp 7383 89
all 7384
imp 7385 89
imp 7386 89
imp 7381 7387
imp 7388 89
imp 7389 89
imp 2000 7390
imp 7391 89
imp 7392 89
imp 470 7393
imp 7394 89
imp 7395 89
all 7396
imp 7397 89
imp 7398 89
all 7399
imp 7400 89
imp 7401 1815
imp 7402 89
imp 7403 89
imp 7377 7404
imp 7405 89
imp 7406 89
all 7407
imp 7408 89
imp 7409 89
all 7410
imp 7411 89
imp 7412 89
all 7413
imp 7414 89
imp 7415 89
all 7416
imp 7417 89
imp 7376 7418
imp 7419 89
imp 7372 7420
imp 7421 89
imp 7422 89
all 7423
imp 7424 89
all 7425
imp 2121 7426
all 7427
imp 639 191
= 25 0
imp 7430 89
all 7431
imp 7432 89
= 1213 0
= 1082 457
imp 7435 89
all 7436
imp 7437 89
+ 462 247
= 17 7439
imp 7440 89
all 7441
imp 7442 89
imp 7443 89
imp 7438 7444
imp 7445 89
imp 7446 89
imp 497 7447
imp 7448 89
imp 7449 89
imp 470 7450
imp 7451 89
imp 7452 89
all 7453
imp 7454 89
imp 7455 89
all 7456
imp 7457 89
imp 7458 1815
imp 7459 89
imp 7460 89
imp 7434 7461
imp 7462 89
imp 7463 89
all 7464
imp 7465 89
imp 7466 89
all 7467
imp 7468 89
imp 7469 89
all 7470
imp 7471 89
imp 7472 89
all 7473
imp 7474 89
imp 7433 7475
imp 7476 89
imp 7429 7477
imp 7478 89
imp 7479 89
all 7480
imp 7481 89
all 7482
ind 2121
imp 235 1070
imp 216 89
all 7486
imp 7487 89
imp 7458 1188
imp 7489 89
imp 7490 89
imp 4557 7491
imp 7492 89
imp 7493 89
all 7494
imp 7495 89
imp 7496 89
all 7497
imp 7498 89
imp 7499 89
all 7500
imp 7501 89
imp 7502 89
all 7503
imp 7504 89
imp 7488 7505
imp 7506 89
imp 7485 7507
imp 7508 89
spec 7480 0 3007
imp 235 7509
spec 1211 0 3007
spec 7511 1 7512
= 0 1
imp 7514 89
imp 7515 235
imp 97 7516
spec 210 0 3007
spec 7517 1 7518
spec 97 1 3007
mp 97 7519 7520
subst 191 0 1 3007 6164
mp 191 3007 7522
intro 7523
mp 7515 7521 7524
mp 235 7513 7525
mp 7509 7510 7526
intro 7527
mp 7482 3007 7528
intro 7529
imp 235 1411
imp 7458 1960
imp 7532 89
imp 7533 89
imp 4557 7534
imp 7535 89
imp 7536 89
all 7537
imp 7538 89
imp 7539 89
all 7540
imp 7541 89
imp 7542 89
all 7543
imp 7544 89
imp 7545 89
all 7546
imp 7547 89
imp 7488 7548
imp 7549 89
imp 7531 7550
imp 7551 89
spec 7480 51 3007
subst 5349 1 0 3007 5460
spec 1492 0 3007
subst 7552 0 1 7554 7555
mp 7552 7553 7556
intro 7557
mp 7482 3007 7558
intro 7559
mp 192 7530 7560
intro 7561
dne 7562
gen 7563
mp 7483 7484 7564
spec 198 1 3007
mp 192 7566 3007
= 2053 112
imp 7568 89
all 7569
imp 7570 89
imp 7571 191
= 113 245
imp 7573 89
all 7574
imp 7575 89
= 1851 1118
imp 2087 1928
imp 7578 89
imp 7579 89
imp 7577 7580
imp 7581 89
imp 7582 89
all 7583
imp 7584 89
imp 7585 89
all 7586
imp 7587 89
imp 7588 89
all 7589
imp 7590 89
imp 7591 89
all 7592
imp 7593 89
imp 7576 7594
imp 7595 89
imp 7572 7596
imp 7597 89
imp 7598 89
all 7599
imp 7600 89
= 246 17
imp 7602 89
all 7603
imp 7604 89
imp 7605 191
= 25 127
imp 7607 89
all 7608
imp 7609 89
= 1213 590
imp 1876 1815
imp 7612 89
imp 7613 89
imp 7611 7614
imp 7615 89
imp 7616 89
all 7617
imp 7618 89
imp 7619 89
all 7620
imp 7621 89
imp 7622 89
all 7623
imp 7624 89
imp 7625 89
all 7626
imp 7627 89
imp 7610 7628
imp 7629 89
imp 7606 7630
imp 7631 89
imp 7632 89
all 7633
= 1082 17
imp 7635 89
all 7636
imp 7637 89
imp 7638 191
= 1213 968
imp 1586 1815
imp 7641 89
imp 7642 89
imp 7640 7643
imp 7644 89
imp 7645 89
all 7646
imp 7647 89
imp 7648 89
all 7649
imp 7650 89
imp 7651 89
all 7652
imp 7653 89
imp 7654 89
all 7655
imp 7656 89
imp 6069 7657
imp 7658 89
imp 7639 7659
imp 7660 89
imp 7661 89
all 7662
imp 7663 89
spec 7664 1 3007
= 1727 127
imp 7666 89
all 7667
imp 7668 89
imp 7669 191
= 128 248
imp 7671 89
all 7672
imp 7673 89
= 1550 1083
imp 1768 2188
imp 7676 89
imp 7677 89
imp 7675 7678
imp 7679 89
imp 7680 89
all 7681
imp 7682 89
imp 7683 89
all 7684
imp 7685 89
imp 7686 89
all 7687
imp 7688 89
imp 7689 89
all 7690
imp 7691 89
imp 7674 7692
imp 7693 89
imp 7670 7694
imp 7695 89
imp 7696 89
all 7697
imp 7698 89
= 1082 268
imp 7700 89
all 7701
imp 7702 89
imp 7703 191
= 1992 968
imp 1586 2031
imp 7706 89
imp 7707 89
imp 7705 7708
imp 7709 89
imp 7710 89
all 7711
imp 7712 89
imp 7713 89
all 7714
imp 7715 89
imp 7716 89
all 7717
imp 7718 89
imp 7719 89
all 7720
imp 7721 89
imp 273 7722
imp 7723 89
imp 7704 7724
imp 7725 89
imp 7726 89
all 7727
= 3341 17
imp 7729 89
all 7730
imp 7731 89
imp 7732 191
= 25 553
imp 7734 89
all 7735
imp 7736 89
= 1213 1001
imp 3681 1815
imp 7739 89
imp 7740 89
imp 7738 7741
imp 7742 89
imp 7743 89
all 7744
imp 7745 89
imp 7746 89
all 7747
imp 7748 89
imp 7749 89
all 7750
imp 7751 89
imp 7752 89
all 7753
imp 7754 89
imp 7737 7755
imp 7756 89
imp 7733 7757
imp 7758 89
imp 7759 89
all 7760
imp 7761 89
spec 7762 6 3007
s 554
+ 7764 1
= 7765 247
imp 7766 89
all 7767
imp 7768 89
imp 7769 191
= 2219 554
imp 7771 89
all 7772
imp 7773 89
= 2665 1223
= 169 2279
imp 7776 89
all 7777
imp 7778 89
imp 7779 494
all 7780
all 7781
s 1337
* 7783 5
s 7784
= 1082 7785
imp 7786 89
all 7787
imp 7788 89
* 1 7785
+ 7790 247
= 17 7791
imp 7792 89
all 7793
imp 7794 89
imp 7795 89
imp 7789 7796
imp 7797 89
imp 7798 89
imp 7782 7799
imp 7800 89
imp 7801 89
imp 470 7802
imp 7803 89
imp 7804 89
all 7805
imp 7806 89
imp 7807 89
all 7808
imp 7809 89
imp 7810 2801
imp 7811 89
imp 7812 89
imp 7775 7813
imp 7814 89
imp 7815 89
all 7816
imp 7817 89
imp 7818 89
all 7819
imp 7820 89
imp 7821 89
all 7822
imp 7823 89
imp 7824 89
all 7825
imp 7826 89
imp 7774 7827
imp 7828 89
imp 7770 7829
imp 7830 89
imp 7831 89
all 7832
imp 7833 89
imp 7669 216
imp 1621 1775
imp 7836 89
imp 7837 89
imp 1768 7838
imp 7839 89
imp 7840 89
imp 7675 7841
imp 7842 89
imp 7843 89
all 7844
imp 7845 89
imp 7846 89
all 7847
imp 7848 89
imp 7849 89
all 7850
imp 7851 89
imp 7852 89
all 7853
imp 7854 89
imp 7674 7855
imp 7856 89
imp 7835 7857
imp 7858 89
spec 7832 8 3007
= 7765 5
imp 7861 89
all 7862
imp 7863 89
= 18 0
imp 7864 7865
= 8 554
imp 7867 89
all 7868
imp 7869 89
= 1072 1223
* 59 2645
= 7872 17
imp 7873 89
imp 1179 7874
imp 7875 89
imp 7876 89
imp 1145 7877
imp 7878 89
imp 7879 89
imp 7810 7880
imp 7881 89
imp 7882 89
imp 7871 7883
imp 7884 89
imp 7885 89
all 7886
imp 7887 89
imp 7888 89
all 7889
imp 7890 89
imp 7891 89
all 7892
imp 7893 89
imp 7894 89
all 7895
imp 7896 89
imp 7870 7897
imp 7898 89
imp 7866 7899
imp 7900 89
subst 6811 112 168 3007 7063
= 1082 112
imp 7903 89
all 7904
imp 7905 89
imp 7906 304
= 113 247
imp 7908 89
all 7909
imp 7910 89
= 1851 968
imp 1586 1903
imp 7913 89
imp 7914 89
imp 7912 7915
imp 7916 89
imp 7917 89
all 7918
imp 7919 89
imp 7920 89
all 7921
imp 7922 89
imp 7923 89
all 7924
imp 7925 89
imp 7926 89
all 7927
imp 7928 89
imp 7911 7929
imp 7930 89
imp 7907 7931
imp 7932 89
= 3341 127
imp 7934 89
all 7935
imp 7936 89
imp 7937 303
= 128 553
imp 7939 89
all 7940
imp 7941 89
= 1550 1001
imp 3681 2509
imp 7944 89
imp 7945 89
imp 7943 7946
imp 7947 89
imp 7948 89
all 7949
imp 7950 89
imp 7951 89
all 7952
imp 7953 89
imp 7954 89
all 7955
imp 7956 89
imp 7957 89
all 7958
imp 7959 89
imp 7942 7960
imp 7961 89
imp 7938 7962
imp 7963 89
= 3341 245
imp 7965 89
all 7966
imp 7967 89
imp 7968 191
= 1661 1001
imp 3681 1704
imp 7971 89
imp 7972 89
imp 7970 7973
imp 7974 89
imp 7975 89
all 7976
imp 7977 89
imp 7978 89
all 7979
imp 7980 89
imp 7981 89
all 7982
imp 7983 89
imp 7984 89
all 7985
imp 7986 89
imp 4836 7987
imp 7988 89
imp 7969 7989
imp 7990 89
= 7765 245
imp 7992 89
all 7993
imp 7994 89
imp 7995 7430
= 246 554
imp 7997 89
all 7998
imp 7999 89
= 1661 1223
+ 553 127
* 59 8002
= 8003 17
imp 8004 89
imp 1179 8005
imp 8006 89
imp 8007 89
imp 1697 8008
imp 8009 89
imp 8010 89
imp 7810 8011
imp 8012 89
imp 8013 89
imp 8001 8014
imp 8015 89
imp 8016 89
all 8017
imp 8018 89
imp 8019 89
all 8020
imp 8021 89
imp 8022 89
all 8023
imp 8024 89
imp 8025 89
all 8026
imp 8027 89
imp 8000 8028
imp 8029 89
imp 7996 8030
imp 8031 89
imp 7991 8032
imp 7964 8033
= 1277 247
imp 8035 89
all 8036
imp 8037 89
imp 8038 304
= 2219 590
imp 8040 89
all 8041
imp 8042 89
= 2665 1074
imp 1327 2693
imp 8045 89
imp 8046 89
imp 8044 8047
imp 8048 89
imp 8049 89
all 8050
imp 8051 89
imp 8052 89
all 8053
imp 8054 89
imp 8055 89
all 8056
imp 8057 89
imp 8058 89
all 8059
imp 8060 89
imp 8043 8061
imp 8062 89
imp 8039 8063
imp 8064 89
= 1277 248
imp 8066 89
all 8067
imp 8068 89
imp 8069 191
+ 1083 112
= 8071 1074
= 246 1743
imp 8073 89
all 8074
imp 8075 89
+ 1748 127
= 17 8077
imp 8078 89
all 8079
imp 8080 89
imp 8081 89
imp 8076 8082
imp 8083 89
imp 8084 89
imp 1740 8085
imp 8086 89
imp 8087 89
imp 470 8088
imp 8089 89
imp 8090 89
all 8091
imp 8092 89
imp 8093 89
all 8094
imp 8095 89
imp 8096 1701
imp 8097 89
imp 8098 89
imp 1327 8099
imp 8100 89
imp 8101 89
imp 8072 8102
imp 8103 89
imp 8104 89
all 8105
imp 8106 89
imp 8107 89
all 8108
imp 8109 89
imp 8110 89
all 8111
imp 8112 89
imp 8113 89
all 8114
imp 8115 89
imp 4906 8116
imp 8117 89
imp 8070 8118
imp 8119 89
s 1118
+ 8121 1
= 8122 248
imp 8123 89
all 8124
imp 8125 89
imp 8126 216
= 1082 1118
imp 8128 89
all 8129
imp 8130 89
= 8071 1594
= 169 3230
imp 8133 89
all 8134
imp 8135 89
imp 8136 494
all 8137
all 8138
s 1300
* 8140 5
s 8141
= 1082 8142
imp 8143 89
all 8144
imp 8145 89
* 1 8142
+ 8147 247
= 17 8148
imp 8149 89
all 8150
imp 8151 89
imp 8152 89
imp 8146 8153
imp 8154 89
imp 8155 89
imp 8139 8156
imp 8157 89
imp 8158 89
imp 470 8159
imp 8160 89
imp 8161 89
all 8162
imp 8163 89
imp 8164 89
all 8165
imp 8166 89
imp 8096 1775
imp 8168 89
imp 8169 89
imp 8167 8170
imp 8171 89
imp 8172 89
imp 8132 8173
imp 8174 89
imp 8175 89
all 8176
imp 8177 89
imp 8178 89
all 8179
imp 8180 89
imp 8181 89
all 8182
imp 8183 89
imp 8184 89
all 8185
imp 8186 89
imp 8131 8187
imp 8188 89
imp 8127 8189
imp 8190 89
imp 8120 8191
imp 8065 8192
all 8193
= 2258 112
imp 8195 89
all 8196
imp 8197 89
imp 8198 304
= 113 968
imp 8200 89
all 8201
imp 8202 89
= 1851 1215
imp 2306 1903
imp 8205 89
imp 8206 89
imp 8204 8207
imp 8208 89
imp 8209 89
all 8210
imp 8211 89
imp 8212 89
all 8213
imp 8214 89
imp 8215 89
all 8216
imp 8217 89
imp 8218 89
all 8219
imp 8220 89
imp 8203 8221
imp 8222 89
imp 8199 8223
imp 8224 89
= 2258 268
imp 8226 89
all 8227
imp 8228 89
imp 8229 191
= 1992 1215
imp 2306 2031
imp 8232 89
imp 8233 89
imp 8231 8234
imp 8235 89
imp 8236 89
all 8237
imp 8238 89
imp 8239 89
all 8240
imp 8241 89
imp 8242 89
all 8243
imp 8244 89
imp 8245 89
all 8246
imp 8247 89
imp 4660 8248
imp 8249 89
imp 8230 8250
imp 8251 89
s 1083
+ 8253 1
= 8254 268
imp 8255 89
all 8256
imp 8257 89
imp 8258 216
= 269 1083
imp 8260 89
all 8261
imp 8262 89
= 1992 1559
= 169 3402
imp 8265 89
all 8266
imp 8267 89
imp 8268 494
all 8269
all 8270
s 2279
* 8272 5
s 8273
= 1082 8274
imp 8275 89
all 8276
imp 8277 89
* 1 8274
+ 8279 247
= 17 8280
imp 8281 89
all 8282
imp 8283 89
imp 8284 89
imp 8278 8285
imp 8286 89
imp 8287 89
imp 8271 8288
imp 8289 89
imp 8290 89
imp 470 8291
imp 8292 89
imp 8293 89
all 8294
imp 8295 89
imp 8296 89
all 8297
imp 8298 89
imp 8299 2090
imp 8300 89
imp 8301 89
imp 8264 8302
imp 8303 89
imp 8304 89
all 8305
imp 8306 89
imp 8307 89
all 8308
imp 8309 89
imp 8310 89
all 8311
imp 8312 89
imp 8313 89
all 8314
imp 8315 89
imp 8263 8316
imp 8317 89
imp 8259 8318
imp 8319 89
imp 8252 8320
imp 8225 8321
all 8322
all 8323
spec 2116 127 3007
spec 8324 17 8325
spec 8194 5 8326
spec 8034 1 8327
mp 7933 8328 3007
mp 7726 8329 3007
subst 7901 168 112 7902 8330
mp 7859 7860 8331
intro 8332
mp 7834 3007 8333
intro 8334
gen 8335
mp 7728 7763 8336
intro 8337
dne 8338
mp 7699 3007 8339
intro 8340
gen 8341
mp 7634 7665 8342
intro 8343
dne 8344
mp 7601 3007 8345
intro 8346
gen 8347
mp 196 7567 8348
intro 8349
dne 8350
mp 7425 3007 8351
intro 8352
+ 478 1
= 8354 5
imp 8355 89
all 8356
imp 8357 89
imp 8358 1411
= 8 168
imp 8360 89
all 8361
imp 8362 89
= 1072 248
= 169 1594
imp 8365 89
all 8366
imp 8367 89
imp 8368 494
all 8369
all 8370
* 8253 5
s 8372
= 1082 8373
imp 8374 89
all 8375
imp 8376 89
* 1 8373
+ 8378 247
= 17 8379
imp 8380 89
all 8381
imp 8382 89
imp 8383 89
imp 8377 8384
imp 8385 89
imp 8386 89
imp 8371 8387
imp 8388 89
imp 8389 89
imp 470 8390
imp 8391 89
imp 8392 89
all 8393
imp 8394 89
imp 8395 89
all 8396
imp 8397 89
imp 8398 1960
imp 8399 89
imp 8400 89
imp 8364 8401
imp 8402 89
imp 8403 89
all 8404
imp 8405 89
imp 8406 89
all 8407
imp 8408 89
imp 8409 89
all 8410
imp 8411 89
imp 8412 89
all 8413
imp 8414 89
imp 8363 8415
imp 8416 89
imp 8359 8417
imp 8418 89
spec 7423 51 3007
= 7367 5
imp 8421 89
all 8422
imp 8423 89
imp 8424 1411
= 8 268
imp 8426 89
all 8427
imp 8428 89
= 1072 554
imp 7401 1960
imp 8431 89
imp 8432 89
imp 8430 8433
imp 8434 89
imp 8435 89
all 8436
imp 8437 89
imp 8438 89
all 8439
imp 8440 89
imp 8441 89
all 8442
imp 8443 89
imp 8444 89
all 8445
imp 8446 89
imp 8429 8447
imp 8448 89
imp 8425 8449
imp 8450 89
spec 1492 6 3007
subst 8451 0 1 7554 8452
mp 8419 8420 8453
intro 8454
mp 7425 3007 8455
intro 8456
mp 192 8353 8457
intro 8458
dne 8459
gen 8460
intro 8461
gen 8462
mp 7428 7565 8463
mp 2122 7365 8464
intro 8465
imp 1845 89
= 112 17
imp 8468 89
= 17 112
imp 8470 89
imp 5575 89
= 246 5
imp 8473 89
all 8474
imp 8475 89
imp 8472 8476
imp 932 8477
spec 210 17 3007
spec 8478 112 8479
= 1082 5
imp 8481 89
all 8482
imp 8483 89
imp 8484 89
imp 8485 5914
spec 1496 112 3007
spec 8486 17 8487
mp 8467 8488 3007
mp 1850 8480 8489
= 1 112
refl 17
law 8492
subst 8491 17 112 3007 8493
mp 8468 3007 8494
intro 8495
mp 8471 8490 8496
imp 1731 7865
imp 1697 7877
imp 8499 89
imp 8500 89
imp 1768 8501
imp 8502 89
imp 8503 89
imp 1733 8504
imp 8505 89
imp 8506 89
all 8507
imp 8508 89
imp 8509 89
all 8510
imp 8511 89
imp 8512 89
all 8513
imp 8514 89
imp 8515 89
all 8516
imp 8517 89
imp 252 8518
imp 8519 89
imp 8498 8520
imp 8521 89
imp 1655 304
imp 1697 1627
imp 8524 89
imp 8525 89
imp 1586 8526
imp 8527 89
imp 8528 89
imp 1662 8529
imp 8530 89
imp 8531 89
all 8532
imp 8533 89
imp 8534 89
all 8535
imp 8536 89
imp 8537 89
all 8538
imp 8539 89
imp 8540 89
all 8541
imp 8542 89
imp 1660 8543
imp 8544 89
imp 8523 8545
imp 8546 89
imp 1544 303
imp 1586 2509
imp 8549 89
imp 8550 89
imp 1551 8551
imp 8552 89
imp 8553 89
all 8554
imp 8555 89
imp 8556 89
all 8557
imp 8558 89
imp 8559 89
all 8560
imp 8561 89
imp 8562 89
all 8563
imp 8564 89
imp 1549 8565
imp 8566 89
imp 8548 8567
imp 8568 89
+ 245 5
= 8570 247
= 3341 247
imp 8572 89
all 8573
imp 8574 89
imp 8575 2229
= 2665 1001
imp 3681 5531
imp 8578 89
imp 8579 89
imp 8577 8580
imp 8581 89
imp 8582 89
all 8583
imp 8584 89
imp 8585 89
all 8586
imp 8587 89
imp 8588 89
all 8589
imp 8590 89
imp 8591 89
all 8592
imp 8593 89
imp 2223 8594
imp 8595 89
imp 8576 8596
imp 8597 89
= 3341 248
imp 8599 89
all 8600
imp 8601 89
imp 8602 191
= 1082 553
imp 8604 89
all 8605
imp 8606 89
= 8071 1001
imp 3681 8099
imp 8609 89
imp 8610 89
imp 8608 8611
imp 8612 89
imp 8613 89
all 8614
imp 8615 89
imp 8616 89
all 8617
imp 8618 89
imp 8619 89
all 8620
imp 8621 89
imp 8622 89
all 8623
imp 8624 89
imp 8607 8625
imp 8626 89
imp 8603 8627
imp 8628 89
= 7765 248
imp 8630 89
all 8631
imp 8632 89
= 113 0
imp 8633 8634
= 1082 554
imp 8636 89
all 8637
imp 8638 89
= 8071 1223
+ 590 127
* 59 8641
= 8642 17
imp 8643 89
imp 1179 8644
imp 8645 89
imp 8646 89
imp 8096 8647
imp 8648 89
imp 8649 89
imp 7810 8650
imp 8651 89
imp 8652 89
imp 8640 8653
imp 8654 89
imp 8655 89
all 8656
imp 8657 89
imp 8658 89
all 8659
imp 8660 89
imp 8661 89
all 8662
imp 8663 89
imp 8664 89
all 8665
imp 8666 89
imp 8639 8667
imp 8668 89
imp 8635 8669
imp 8670 89
imp 8629 8671
imp 8598 8672
imp 8571 8673
+ 248 17
= 8675 553
imp 1281 304
imp 1327 2754
imp 8678 89
imp 8679 89
imp 1290 8680
imp 8681 89
imp 8682 89
all 8683
imp 8684 89
imp 8685 89
all 8686
imp 8687 89
imp 8688 89
all 8689
imp 8690 89
imp 8691 89
all 8692
imp 8693 89
imp 1288 8694
imp 8695 89
imp 8677 8696
imp 8697 89
= 1277 554
imp 8699 89
all 8700
imp 8701 89
imp 8702 191
= 3341 590
imp 8704 89
all 8705
imp 8706 89
+ 1223 112
= 8708 1074
= 246 7785
imp 8710 89
all 8711
imp 8712 89
+ 7790 127
= 17 8714
imp 8715 89
all 8716
imp 8717 89
imp 8718 89
imp 8713 8719
imp 8720 89
imp 8721 89
imp 7782 8722
imp 8723 89
imp 8724 89
imp 470 8725
imp 8726 89
imp 8727 89
all 8728
imp 8729 89
imp 8730 89
all 8731
imp 8732 89
imp 8733 1701
imp 8734 89
imp 8735 89
imp 1327 8736
imp 8737 89
imp 8738 89
imp 8709 8739
imp 8740 89
imp 8741 89
all 8742
imp 8743 89
imp 8744 89
all 8745
imp 8746 89
imp 8747 89
all 8748
imp 8749 89
imp 8750 89
all 8751
imp 8752 89
imp 8707 8753
imp 8754 89
imp 8703 8755
imp 8756 89
= 8122 554
imp 8758 89
all 8759
imp 8760 89
imp 8761 216
= 3341 1118
imp 8763 89
all 8764
imp 8765 89
= 8708 1594
imp 8733 1775
imp 8768 89
imp 8769 89
imp 8167 8770
imp 8771 89
imp 8772 89
imp 8767 8773
imp 8774 89
imp 8775 89
all 8776
imp 8777 89
imp 8778 89
all 8779
imp 8780 89
imp 8781 89
all 8782
imp 8783 89
imp 8784 89
all 8785
imp 8786 89
imp 8766 8787
imp 8788 89
imp 8762 8789
imp 8790 89
imp 8757 8791
imp 8698 8792
imp 8676 8793
all 8794
+ 554 17
= 8796 590
= 2258 1118
imp 8798 89
all 8799
imp 8800 89
imp 8801 191
= 1277 968
imp 8803 89
all 8804
imp 8805 89
+ 1594 112
= 8807 1215
= 246 8142
imp 8809 89
all 8810
imp 8811 89
+ 8147 127
= 17 8813
imp 8814 89
all 8815
imp 8816 89
imp 8817 89
imp 8812 8818
imp 8819 89
imp 8820 89
imp 8139 8821
imp 8822 89
imp 8823 89
imp 470 8824
imp 8825 89
imp 8826 89
all 8827
imp 8828 89
imp 8829 89
all 8830
imp 8831 89
imp 8832 1701
imp 8833 89
imp 8834 89
imp 2306 8835
imp 8836 89
imp 8837 89
imp 8808 8838
imp 8839 89
imp 8840 89
all 8841
imp 8842 89
imp 8843 89
all 8844
imp 8845 89
imp 8846 89
all 8847
imp 8848 89
imp 8849 89
all 8850
imp 8851 89
imp 8806 8852
imp 8853 89
imp 8802 8854
imp 8855 89
= 8254 1118
imp 8857 89
all 8858
imp 8859 89
imp 8860 216
= 1277 1083
imp 8862 89
all 8863
imp 8864 89
= 8807 1559
imp 8832 1775
imp 8867 89
imp 8868 89
imp 8299 8869
imp 8870 89
imp 8871 89
imp 8866 8872
imp 8873 89
imp 8874 89
all 8875
imp 8876 89
imp 8877 89
all 8878
imp 8879 89
imp 8880 89
all 8881
imp 8882 89
imp 8883 89
all 8884
imp 8885 89
imp 8865 8886
imp 8887 89
imp 8861 8888
imp 8889 89
imp 8856 8890
imp 7243 8891
imp 8797 8892
all 8893
all 8894
= 1539 968
= 6185 127
imp 8897 89
all 8898
imp 8899 89
imp 8900 304
= 128 1001
imp 8902 89
all 8903
imp 8904 89
= 1550 1336
imp 6219 1630
imp 8907 89
imp 8908 89
imp 8906 8909
imp 8910 89
imp 8911 89
all 8912
imp 8913 89
imp 8914 89
all 8915
imp 8916 89
imp 8917 89
all 8918
imp 8919 89
imp 8920 89
all 8921
imp 8922 89
imp 8905 8923
imp 8924 89
imp 8901 8925
imp 8926 89
= 6185 245
imp 8928 89
all 8929
imp 8930 89
imp 8931 191
= 246 1001
imp 8933 89
all 8934
imp 8935 89
= 1661 1336
imp 6219 1704
imp 8938 89
imp 8939 89
imp 8937 8940
imp 8941 89
imp 8942 89
all 8943
imp 8944 89
imp 8945 89
all 8946
imp 8947 89
imp 8948 89
all 8949
imp 8950 89
imp 8951 89
all 8952
imp 8953 89
imp 8936 8954
imp 8955 89
imp 8932 8956
imp 8957 89
+ 2001 1
= 8959 245
imp 8960 89
all 8961
imp 8962 89
imp 8963 216
= 246 1223
imp 8965 89
all 8966
imp 8967 89
= 1661 1337
= 169 3548
imp 8970 89
all 8971
imp 8972 89
imp 8973 494
all 8974
all 8975
s 3230
* 8977 5
s 8978
= 1082 8979
imp 8980 89
all 8981
imp 8982 89
* 1 8979
+ 8984 247
= 17 8985
imp 8986 89
all 8987
imp 8988 89
imp 8989 89
imp 8983 8990
imp 8991 89
imp 8992 89
imp 8976 8993
imp 8994 89
imp 8995 89
imp 470 8996
imp 8997 89
imp 8998 89
all 8999
imp 9000 89
imp 9001 89
all 9002
imp 9003 89
imp 9004 1778
imp 9005 89
imp 9006 89
imp 8969 9007
imp 9008 89
imp 9009 89
all 9010
imp 9011 89
imp 9012 89
all 9013
imp 9014 89
imp 9015 89
all 9016
imp 9017 89
imp 9018 89
all 9019
imp 9020 89
imp 8968 9021
imp 9022 89
imp 8964 9023
imp 9024 89
imp 8958 9025
imp 8927 9026
imp 8896 9027
all 9028
all 9029
all 9030
spec 1806 127 3007
spec 9031 112 9032
spec 8895 1 9033
spec 8795 17 9034
spec 8674 5 9035
mp 1988 9036 3007
mp 8569 9037 3007
mp 8547 9038 3007
mp 8522 3007 9039
intro 9040
gen 9041
mp 1990 8497 9042
intro 9043
dne 9044
mp 2111 3007 9045
intro 9046
imp 1731 191
imp 1768 1704
imp 9049 89
imp 9050 89
imp 1733 9051
imp 9052 89
imp 9053 89
all 9054
imp 9055 89
imp 9056 89
all 9057
imp 9058 89
imp 9059 89
all 9060
imp 9061 89
imp 9062 89
all 9063
imp 9064 89
imp 252 9065
imp 9066 89
imp 9048 9067
imp 9068 89
= 1 18
= 13 51
= 269 112
imp 9072 89
all 9073
imp 9074 89
imp 9075 1411
= 113 112
imp 9077 89
all 9078
imp 9079 89
= 1851 553
imp 1900 1468
imp 9082 89
imp 9083 89
imp 1250 9084
imp 9085 89
imp 9086 89
imp 9081 9087
imp 9088 89
imp 9089 89
all 9090
imp 9091 89
imp 9092 89
all 9093
imp 9094 89
imp 9095 89
all 9096
imp 9097 89
imp 9098 89
all 9099
imp 9100 89
imp 9080 9101
imp 9102 89
imp 9076 9103
imp 9104 89
imp 9075 304
imp 1250 1903
imp 9107 89
imp 9108 89
imp 9081 9109
imp 9110 89
imp 9111 89
all 9112
imp 9113 89
imp 9114 89
all 9115
imp 9116 89
imp 9117 89
all 9118
imp 9119 89
imp 9120 89
all 9121
imp 9122 89
imp 9080 9123
imp 9124 89
imp 9106 9125
imp 9126 89
= 246 127
imp 9128 89
all 9129
imp 9130 89
imp 9131 303
= 128 127
imp 9133 89
all 9134
imp 9135 89
= 1550 590
imp 1876 2509
imp 9138 89
imp 9139 89
imp 9137 9140
imp 9141 89
imp 9142 89
all 9143
imp 9144 89
imp 9145 89
all 9146
imp 9147 89
imp 9148 89
all 9149
imp 9150 89
imp 9151 89
all 9152
imp 9153 89
imp 9136 9154
imp 9155 89
imp 9132 9156
imp 9157 89
imp 9131 191
imp 1876 2188
imp 9160 89
imp 9161 89
imp 9137 9162
imp 9163 89
imp 9164 89
all 9165
imp 9166 89
imp 9167 89
all 9168
imp 9169 89
imp 9170 89
all 9171
imp 9172 89
imp 9173 89
all 9174
imp 9175 89
imp 9136 9176
imp 9177 89
imp 9159 9178
imp 9179 89
imp 9180 291
imp 9158 9181
= 1082 247
imp 9183 89
all 9184
imp 9185 89
imp 9186 304
= 2219 247
imp 9188 89
all 9189
imp 9190 89
= 2665 968
imp 1586 2693
imp 9193 89
imp 9194 89
imp 9192 9195
imp 9196 89
imp 9197 89
all 9198
imp 9199 89
imp 9200 89
all 9201
imp 9202 89
imp 9203 89
all 9204
imp 9205 89
imp 9206 89
all 9207
imp 9208 89
imp 9191 9209
imp 9210 89
imp 9187 9211
imp 9212 89
imp 9186 191
imp 1586 2801
imp 9215 89
imp 9216 89
imp 9192 9217
imp 9218 89
imp 9219 89
all 9220
imp 9221 89
imp 9222 89
all 9223
imp 9224 89
imp 9225 89
all 9226
imp 9227 89
imp 9228 89
all 9229
imp 9230 89
imp 9191 9231
imp 9232 89
imp 9214 9233
imp 9234 89
imp 9235 104
imp 9213 9236
all 9237
= 3341 112
imp 9239 89
all 9240
imp 9241 89
imp 9242 304
= 113 553
imp 9244 89
all 9245
imp 9246 89
= 1851 1001
imp 3681 1903
imp 9249 89
imp 9250 89
imp 9248 9251
imp 9252 89
imp 9253 89
all 9254
imp 9255 89
imp 9256 89
all 9257
imp 9258 89
imp 9259 89
all 9260
imp 9261 89
imp 9262 89
all 9263
imp 9264 89
imp 9247 9265
imp 9266 89
imp 9243 9267
imp 9268 89
imp 9242 191
imp 3681 1928
imp 9271 89
imp 9272 89
imp 9248 9273
imp 9274 89
imp 9275 89
all 9276
imp 9277 89
imp 9278 89
all 9279
imp 9280 89
imp 9281 89
all 9282
imp 9283 89
imp 9284 89
all 9285
imp 9286 89
imp 9247 9287
imp 9288 89
imp 9270 9289
imp 9290 89
imp 9291 104
imp 9269 9292
all 9293
all 9294
spec 1954 17 3007
spec 9295 17 9296
spec 9238 5 9297
spec 9182 51 9298
subst 2530 112 17 3007 3007
mp 9127 9299 9300
spec 1981 17 3007
mp 9105 9301 9302
subst 5309 5 51 9303 5345
= 231 51
imp 1725 191
imp 1655 9306
imp 7759 191
imp 7732 9308
all 9309
spec 1840 112 3007
spec 9310 168 9311
spec 9307 1 9312
= 7 245
imp 9314 89
all 9315
imp 9316 89
subst 6811 112 17 3007 7063
spec 92 168 3007
subst 9317 17 112 9318 9319
mp 1986 9313 9320
mp 2052 9321 3007
subst 5349 1 0 9322 5460
add0 51
law 9324
subst 9305 0 1 9323 9325
subst 9071 51 5 9304 9326
refl 8
law 9328
subst 9070 8 51 9327 9329
imp 9317 1411
= 1661 127
imp 1697 1468
imp 9333 89
imp 9334 89
imp 1438 9335
imp 9336 89
imp 9337 89
imp 9332 9338
imp 9339 89
imp 9340 89
all 9341
imp 9342 89
imp 9343 89
all 9344
imp 9345 89
imp 9346 89
all 9347
imp 9348 89
imp 9349 89
all 9350
imp 9351 89
imp 8476 9352
imp 9353 89
imp 9331 9354
imp 9355 89
= 268 193
refl 168
law 9358
subst 9357 17 112 9318 9359
spec 1981 168 3007
subst 9356 168 268 9360 9361
subst 9069 51 8 9330 9362
mp 2111 3007 9363
intro 9364
mp 8469 9047 9365
intro 9366
dne 9367
mp 2111 3007 9368
intro 9369
= 13 0
imp 2209 191
imp 1544 9372
spec 9310 17 9311
spec 9373 5 9374
mp 1845 9375 3007
mp 1924 9376 3007
subst 5309 5 0 9377 5345
= 2 0
= 113 268
imp 9380 89
all 9381
imp 9382 89
imp 932 8484
imp 1544 9384
= 3341 5
imp 9386 89
all 9387
imp 9388 89
imp 108 9389
imp 7732 9390
all 9391
spec 125 268 3007
spec 9392 17 9393
spec 9385 168 9394
mp 1845 9395 3007
spec 102 17 3007
mp 9383 9396 9397
mp 1986 9313 9398
mp 2052 9399 3007
subst 5349 1 0 9400 5460
add0 0
law 9402
subst 9379 0 1 9401 9403
subst 9371 0 5 9378 9404
subst 9070 8 0 9405 9329
= 1727 5
imp 9407 89
all 9408
imp 9409 89
imp 9410 1070
= 8 248
imp 9412 89
all 9413
imp 9414 89
= 1072 1083
imp 1768 1188
imp 9417 89
imp 9418 89
imp 9416 9419
imp 9420 89
imp 9421 89
all 9422
imp 9423 89
imp 9424 89
all 9425
imp 9426 89
imp 9427 89
all 9428
imp 9429 89
imp 9430 89
all 9431
imp 9432 89
imp 9415 9433
imp 9434 89
imp 9411 9435
imp 9436 89
imp 9410 9437
spec 1211 268 3007
spec 9438 168 9439
= 1727 6
imp 9441 89
all 9442
imp 9443 89
imp 8484 9444
spec 175 268 3007
spec 9445 17 9446
mp 1845 9447 3007
mp 2057 9440 9448
subst 9069 0 8 9406 9449
mp 2111 3007 9450
intro 9451
mp 8467 9370 9452
intro 9453
dne 9454
intro 9455
intro 9456
gen 9457
gen 9458
gen 9459
gen 9460
mp 2117 8466 9461
intro 9462
spec 1068 1 3007
= 169 17
imp 9465 89
all 9466
imp 9467 89
imp 9468 1411
= 25 17
imp 9470 89
all 9471
imp 9472 89
= 1213 247
imp 1274 1468
imp 9475 89
imp 9476 89
imp 1110 9477
imp 9478 89
imp 9479 89
imp 9474 9480
imp 9481 89
imp 9482 89
all 9483
imp 9484 89
imp 9485 89
all 9486
imp 9487 89
imp 9488 89
all 9489
imp 9490 89
imp 9491 89
all 9492
imp 9493 89
imp 9473 9494
imp 9495 89
imp 9469 9496
imp 9497 89
* 52 51
= 9499 1
= 6152 5
+ 17 0
= 9502 17
= 1463 5
imp 9504 9105
imp 521 9505
imp 1521 9506
imp 1521 9507
imp 9503 9508
+ 112 0
= 9510 112
imp 9131 1411
imp 1621 1468
imp 9513 89
imp 9514 89
imp 1876 9515
imp 9516 89
imp 9517 89
imp 9137 9518
imp 9519 89
imp 9520 89
all 9521
imp 9522 89
imp 9523 89
all 9524
imp 9525 89
imp 9526 89
all 9527
imp 9528 89
imp 9529 89
all 9530
imp 9531 89
imp 9136 9532
imp 9533 89
imp 9512 9534
imp 9535 89
imp 1464 9536
imp 521 9537
imp 2184 9538
imp 2257 9539
imp 9511 9540
all 9541
+ 127 0
= 9543 127
imp 9186 1411
imp 2690 1468
imp 9546 89
imp 9547 89
imp 1586 9548
imp 9549 89
imp 9550 89
imp 9192 9551
imp 9552 89
imp 9553 89
all 9554
imp 9555 89
imp 9556 89
all 9557
imp 9558 89
imp 9559 89
all 9560
imp 9561 89
imp 9562 89
all 9563
imp 9564 89
imp 9191 9565
imp 9566 89
imp 9545 9567
imp 9568 89
imp 1464 9569
imp 521 9570
imp 1145 9571
imp 1438 9572
imp 9544 9573
all 9574
all 9575
= 3341 553
imp 9577 89
all 9578
imp 9579 89
imp 9580 1411
= 1284 553
imp 9582 89
all 9583
imp 9584 89
= 1289 1001
imp 1364 1468
imp 9587 89
imp 9588 89
imp 3681 9589
imp 9590 89
imp 9591 89
imp 9586 9592
imp 9593 89
imp 9594 89
all 9595
imp 9596 89
imp 9597 89
all 9598
imp 9599 89
imp 9600 89
all 9601
imp 9602 89
imp 9603 89
all 9604
imp 9605 89
imp 9585 9606
imp 9607 89
imp 9581 9608
imp 9609 89
imp 1464 9610
imp 1179 9611
imp 1274 9612
imp 1110 9613
imp 9474 9614
all 9615
all 9616
all 9617
= 1277 590
imp 9619 89
all 9620
imp 9621 89
imp 9622 1282
= 2264 590
imp 9624 89
all 9625
imp 9626 89
= 2269 1074
imp 2330 1370
imp 9629 89
imp 9630 89
imp 1327 9631
imp 9632 89
imp 9633 89
imp 9628 9634
imp 9635 89
imp 9636 89
all 9637
imp 9638 89
imp 9639 89
all 9640
imp 9641 89
imp 9642 89
all 9643
imp 9644 89
imp 9645 89
all 9646
imp 9647 89
imp 9627 9648
imp 9649 89
imp 9623 9650
imp 9651 89
imp 1276 9652
imp 1179 9653
imp 1900 9654
imp 1250 9655
imp 9081 9656
all 9657
all 9658
all 9659
all 9660
= 2258 553
imp 9662 89
all 9663
imp 9664 89
imp 9665 1282
= 1284 968
imp 9667 89
all 9668
imp 9669 89
= 1289 1215
imp 2306 1373
imp 9672 89
imp 9673 89
imp 9671 9674
imp 9675 89
imp 9676 89
all 9677
imp 9678 89
imp 9679 89
all 9680
imp 9681 89
imp 9682 89
all 9683
imp 9684 89
imp 9685 89
all 9686
imp 9687 89
imp 9670 9688
imp 9689 89
imp 9666 9690
imp 9691 89
imp 1276 9692
imp 1179 9693
imp 1274 9694
imp 1876 9695
imp 7611 9696
all 9697
all 9698
all 9699
all 9700
all 9701
spec 1405 5 3007
spec 9702 5 9703
spec 9661 51 9704
spec 9618 0 9705
spec 9576 1 9706
spec 9542 1 9707
spec 9509 51 9708
add0 5
law 9710
mp 9501 9709 9711
mp 680 9712 3007
mp 680 9713 3007
mp 695 9714 3007
* 5 51
* 9716 51
= 9717 1
spec 53 1 3007
= 9717 52
refl 9499
law 9721
subst 9720 52 1 9719 9722
subst 9718 52 1 9719 9723
mp 9500 9715 9724
mp 9498 3007 9725
intro 9726
gen 9727
mp 1067 9464 9728
intro 9729
dne 9730
gen 9731
mp 1982 9463 9732
intro 9733
= 127 112
= 247 127
= 69 193
imp 9737 89
all 9738
= 59 0
imp 9740 89
spec 198 59 3007
= 0 59
imp 235 7515
spec 189 0 3007
spec 9744 59 9745
= 231 148
imp 9747 89
all 9748
imp 9749 89
imp 235 9750
imp 309 9751
spec 646 5 3007
spec 9752 1 9753
imp 5335 235
spec 682 553 3007
spec 9755 5 9756
mp 1900 9757 3007
mp 639 9754 9758
= 269 1120
imp 9760 89
all 9761
imp 9762 89
+ 1125 112
= 17 9764
imp 9765 89
all 9766
imp 9767 89
imp 9768 89
imp 9763 9769
imp 9770 89
imp 9771 89
imp 1117 9772
imp 9773 89
imp 9774 89
imp 470 9775
imp 9776 89
imp 9777 89
all 9778
imp 9779 89
imp 9780 89
all 9781
imp 9782 89
imp 9783 235
spec 682 112 3007
spec 9784 1 9785
mp 1179 9786 3007
mp 235 9759 9787
mp 643 9746 9788
= 1 69
refl 59
law 9791
subst 9790 59 0 3007 9792
mp 9743 9789 9793
intro 9794
mp 9741 9742 9795
= 553 247
* 553 193
* 247 193
= 9798 9799
* 590 193
= 9801 9798
= 590 553
imp 9802 9803
* 968 193
= 9805 221
= 968 5
imp 9806 9807
all 9808
spec 229 553 3007
spec 9809 247 9810
spec 9804 1 9811
* 590 1
* 553 1
= 9813 9814
* 590 314
= 9816 1
* 69 553
* 314 590
= 9819 1
* 314 553
= 9821 1
* 5 6808
* 553 314
= 1 9824
= 9824 1
* 17 112
* 553 9827
= 9828 1
* 553 112
* 17 9830
= 9831 70
* 1 553
= 9814 9833
spec 66 247 3007
spec 9834 17 9835
refl 7129
law 9837
subst 9832 7128 6808 9836 9838
* 7072 17
* 17 553
* 9841 1
* 17 9814
= 9842 9843
spec 7097 247 7098
spec 9844 17 9845
* 553 17
* 9847 112
* 1 112
= 9848 9849
spec 9834 5 9835
refl 7142
law 9852
subst 9850 7105 7072 9851 9853
= 1 9848
* 9847 1
* 553 70
= 9856 9857
* 590 5
* 9859 1
* 590 59
= 9860 9861
all 9862
spec 86 247 3007
spec 9863 5 9864
spec 9858 17 9865
subst 9855 7142 7125 9866 9853
subst 9829 7142 9840 9854 9867
subst 9829 9840 7129 9846 9868
subst 9829 7129 9823 9839 9869
= 9824 9814
= 696 9849
spec 66 17 3007
spec 9872 5 9873
refl 7065
law 9875
subst 9871 69 7076 9874 9876
subst 9826 7125 9823 9870 9877
subst 9825 7065 9823 9878 9876
* 7076 247
* 9827 1
* 17 696
= 9881 9882
spec 7097 17 7098
spec 9883 247 9884
= 9821 9833
refl 7083
law 9887
subst 9886 69 7076 9874 9888
subst 9822 9880 9823 9885 9889
subst 9822 9823 7065 9879 9890
= 1 9821
= 8641 968
imp 6279 3891
* 59 1001
= 9895 17
imp 9896 89
imp 1179 9897
imp 9898 89
imp 9899 89
imp 3150 9900
imp 9901 89
imp 9902 89
imp 6219 9903
imp 9904 89
imp 9905 89
imp 6285 9906
imp 9907 89
imp 9908 89
all 9909
imp 9910 89
imp 9911 89
all 9912
imp 9913 89
imp 9914 89
all 9915
imp 9916 89
imp 9917 89
all 9918
imp 9919 89
imp 6284 9920
imp 9921 89
imp 9894 9922
imp 9923 89
imp 6343 4037
* 59 1074
= 9926 17
imp 9927 89
imp 1179 9928
imp 9929 89
imp 9930 89
imp 3257 9931
imp 9932 89
imp 9933 89
imp 6373 9934
imp 9935 89
imp 9936 89
imp 6349 9937
imp 9938 89
imp 9939 89
all 9940
imp 9941 89
imp 9942 89
all 9943
imp 9944 89
imp 9945 89
all 9946
imp 9947 89
imp 9948 89
all 9949
imp 9950 89
imp 6348 9951
imp 9952 89
imp 9925 9953
imp 9954 89
+ 968 247
= 9956 1001
* 696 553
= 9958 127
imp 2391 9959
imp 6331 9960
imp 6419 9961
imp 9957 9962
imp 9955 9963
imp 6432 4162
* 59 1215
= 9966 17
imp 9967 89
imp 1179 9968
imp 9969 89
imp 9970 89
imp 3429 9971
imp 9972 89
imp 9973 89
imp 6462 9974
imp 9975 89
imp 9976 89
imp 6438 9977
imp 9978 89
imp 9979 89
all 9980
imp 9981 89
imp 9982 89
all 9983
imp 9984 89
imp 9985 89
all 9986
imp 9987 89
imp 9988 89
all 9989
imp 9990 89
imp 6437 9991
imp 9992 89
imp 9965 9993
imp 9994 89
+ 1001 553
= 9996 1074
= 2258 1302
imp 9998 89
all 9999
imp 10000 89
+ 1307 968
= 17 10002
imp 10003 89
all 10004
imp 10005 89
imp 10006 89
imp 10001 10007
imp 10008 89
imp 10009 89
imp 1298 10010
imp 10011 89
imp 10012 89
imp 470 10013
imp 10014 89
imp 10015 89
all 10016
imp 10017 89
imp 10018 89
all 10019
imp 10020 89
= 5351 247
imp 3055 10022
imp 1364 10023
imp 10021 10024
imp 9997 10025
imp 9995 10026
all 10027
= 968 0
imp 6525 10029
* 59 1336
= 10031 17
imp 10032 89
imp 1179 10033
imp 10034 89
imp 10035 89
imp 3575 10036
imp 10037 89
imp 10038 89
imp 6566 10039
imp 10040 89
imp 10041 89
imp 6531 10042
imp 10043 89
imp 10044 89
all 10045
imp 10046 89
imp 10047 89
all 10048
imp 10049 89
imp 10050 89
all 10051
imp 10052 89
imp 10053 89
all 10054
imp 10055 89
imp 6530 10056
imp 10057 89
imp 10030 10058
imp 10059 89
+ 1074 590
= 10061 1215
imp 5335 1366
imp 2330 10063
imp 2306 10064
imp 10062 10065
imp 10060 10066
all 10067
all 10068
= 1001 0
imp 6602 10070
* 59 1299
= 10072 17
imp 10073 89
imp 1179 10074
imp 10075 89
imp 10076 89
imp 6670 10077
imp 10078 89
imp 10079 89
imp 6646 10080
imp 10081 89
imp 10082 89
imp 6610 10083
imp 10084 89
imp 10085 89
all 10086
imp 10087 89
imp 10088 89
all 10089
imp 10090 89
imp 10091 89
all 10092
imp 10093 89
imp 10094 89
all 10095
imp 10096 89
imp 6608 10097
imp 10098 89
imp 10071 10099
imp 10100 89
imp 1179 9896
imp 3150 10102
imp 6219 10103
imp 6285 10104
imp 10101 10105
all 10106
all 10107
all 10108
= 6703 1299
imp 10110 89
all 10111
imp 10112 89
imp 10113 1282
+ 1299 1
= 10115 1328
imp 10116 89
all 10117
imp 10118 89
+ 2271 112
= 10120 3222
= 246 6621
imp 10122 89
all 10123
imp 10124 89
+ 6626 127
= 17 10126
imp 10127 89
all 10128
imp 10129 89
imp 10130 89
imp 10125 10131
imp 10132 89
imp 10133 89
imp 6618 10134
imp 10135 89
imp 10136 89
imp 470 10137
imp 10138 89
imp 10139 89
all 10140
imp 10141 89
imp 10142 89
all 10143
imp 10144 89
imp 10145 1370
imp 10146 89
imp 10147 89
imp 6749 10148
imp 10149 89
imp 10150 89
imp 10121 10151
imp 10152 89
imp 10153 89
all 10154
imp 10155 89
imp 10156 89
all 10157
imp 10158 89
imp 10159 89
all 10160
imp 10161 89
imp 10162 89
all 10163
imp 10164 89
imp 10119 10165
imp 10166 89
imp 10114 10167
imp 10168 89
imp 3257 1527
imp 6373 10170
imp 6349 10171
imp 10169 10172
all 10173
all 10174
all 10175
all 10176
+ 3230 1
= 10178 553
imp 10179 89
all 10180
imp 10181 89
imp 10182 1282
= 1284 1291
imp 10184 89
all 10185
imp 10186 89
= 1289 3394
v n23
= 169 10189
imp 10190 89
all 10191
imp 10192 89
imp 10193 494
all 10194
all 10195
s 6611
* 10197 5
s 10198
= 1082 10199
imp 10200 89
all 10201
imp 10202 89
* 1 10199
+ 10204 247
= 17 10205
imp 10206 89
all 10207
imp 10208 89
imp 10209 89
imp 10203 10210
imp 10211 89
imp 10212 89
imp 10196 10213
imp 10214 89
imp 10215 89
imp 470 10216
imp 10217 89
imp 10218 89
all 10219
imp 10220 89
imp 10221 89
all 10222
imp 10223 89
imp 10224 1373
imp 10225 89
imp 10226 89
imp 10188 10227
imp 10228 89
imp 10229 89
all 10230
imp 10231 89
imp 10232 89
all 10233
imp 10234 89
imp 10235 89
all 10236
imp 10237 89
imp 10238 89
all 10239
imp 10240 89
imp 10187 10241
imp 10242 89
imp 10183 10243
imp 10244 89
= 1213 1328
imp 6462 1528
imp 10246 10247
imp 10245 10248
all 10249
all 10250
all 10251
all 10252
all 10253
spec 1537 968 3007
spec 10254 590 10255
spec 10177 247 10256
spec 10109 127 10257
spec 10069 112 10258
spec 10028 17 10259
spec 9964 5 10260
mp 9924 10261 3007
mp 9893 10262 3007
mp 6331 10263 3007
mp 1876 10264 3007
mp 1145 10265 3007
subst 9892 7083 112 10266 9888
subst 2955 7083 7065 9891 10267
imp 6279 4037
imp 3150 9931
imp 10270 89
imp 10271 89
imp 6219 10272
imp 10273 89
imp 10274 89
imp 6285 10275
imp 10276 89
imp 10277 89
all 10278
imp 10279 89
imp 10280 89
all 10281
imp 10282 89
imp 10283 89
all 10284
imp 10285 89
imp 10286 89
all 10287
imp 10288 89
imp 6284 10289
imp 10290 89
imp 10269 10291
imp 10292 89
imp 6343 4162
imp 3257 9971
imp 10295 89
imp 10296 89
imp 6373 10297
imp 10298 89
imp 10299 89
imp 6349 10300
imp 10301 89
imp 10302 89
all 10303
imp 10304 89
imp 10305 89
all 10306
imp 10307 89
imp 10308 89
all 10309
imp 10310 89
imp 10311 89
all 10312
imp 10313 89
imp 6348 10314
imp 10315 89
imp 10294 10316
imp 10317 89
* 696 590
= 10319 127
imp 2391 10320
imp 6331 10321
imp 6419 10322
imp 9957 10323
imp 10318 10324
imp 6432 10029
imp 3429 10036
imp 10327 89
imp 10328 89
imp 6462 10329
imp 10330 89
imp 10331 89
imp 6438 10332
imp 10333 89
imp 10334 89
all 10335
imp 10336 89
imp 10337 89
all 10338
imp 10339 89
imp 10340 89
all 10341
imp 10342 89
imp 10343 89
all 10344
imp 10345 89
imp 6437 10346
imp 10347 89
imp 10326 10348
imp 10349 89
= 1365 247
imp 3055 10351
imp 1364 10352
imp 10021 10353
imp 9997 10354
imp 10350 10355
all 10356
imp 6525 10070
imp 3575 10077
imp 10359 89
imp 10360 89
imp 6566 10361
imp 10362 89
imp 10363 89
imp 6531 10364
imp 10365 89
imp 10366 89
all 10367
imp 10368 89
imp 10369 89
all 10370
imp 10371 89
imp 10372 89
all 10373
imp 10374 89
imp 10375 89
all 10376
imp 10377 89
imp 6530 10378
imp 10379 89
imp 10358 10380
imp 10381 89
imp 5335 9896
imp 2330 10383
imp 2306 10384
imp 10062 10385
imp 10382 10386
all 10387
all 10388
= 1074 0
imp 6602 10390
* 59 1328
= 10392 17
imp 10393 89
imp 1179 10394
imp 10395 89
imp 10396 89
imp 6670 10397
imp 10398 89
imp 10399 89
imp 6646 10400
imp 10401 89
imp 10402 89
imp 6610 10403
imp 10404 89
imp 10405 89
all 10406
imp 10407 89
imp 10408 89
all 10409
imp 10410 89
imp 10411 89
all 10412
imp 10413 89
imp 10414 89
all 10415
imp 10416 89
imp 6608 10417
imp 10418 89
imp 10391 10419
imp 10420 89
imp 1179 9927
imp 3150 10422
imp 6219 10423
imp 6285 10424
imp 10421 10425
all 10426
all 10427
all 10428
spec 10177 553 10256
spec 10429 127 10430
spec 10389 112 10431
spec 10357 17 10432
spec 10325 5 10433
mp 10293 10434 3007
mp 9893 10435 3007
mp 6331 10436 3007
mp 1876 10437 3007
mp 1145 10438 3007
subst 9820 112 7065 10268 10439
* 5 9841
= 1 9819
* 7076 553
spec 9883 553 9884
* 1 590
= 9819 10445
refl 9818
law 10447
subst 10446 69 7076 9874 10448
subst 9820 10443 10441 10444 10449
subst 10442 9818 10441 10450 10448
* 553 7076
* 590 9827
= 10453 1
* 5 9847
* 590 112
* 17 10456
= 10457 70
= 9813 10445
spec 66 553 3007
spec 10459 17 10460
refl 10455
law 10462
subst 10458 9847 9841 10461 10463
* 5 553
* 10465 17
* 17 590
* 10467 1
* 17 9813
= 10468 10469
spec 7097 553 7098
spec 10470 17 10471
* 7151 17
* 590 17
* 10474 112
= 10475 9849
spec 10459 5 10460
refl 10473
law 10478
subst 10476 7151 10465 10477 10479
= 1 10475
* 10474 1
* 590 70
= 10482 10483
* 968 5
* 10485 1
* 968 59
= 10486 10487
all 10488
spec 86 553 3007
spec 10489 5 10490
spec 10484 17 10491
subst 10481 10473 10452 10492 10479
subst 10454 10473 10466 10480 10493
subst 10454 10466 10455 10472 10494
subst 10454 10455 10441 10464 10495
= 9816 9813
* 553 69
refl 10498
law 10499
subst 10497 69 7076 9874 10500
subst 9817 10452 10441 10496 10501
subst 9817 10441 9818 10451 10502
subst 9817 9818 7065 10440 10503
subst 9815 69 193 3007 10504
mp 9800 9812 10505
mp 9797 3007 10506
intro 10507
gen 10508
mp 9739 9796 10509
intro 10510
dne 10511
mp 9736 3007 10512
intro 10513
gen 10514
mp 4831 4832 10515
intro 10516
dne 10517
mp 9735 3007 10518
intro 10519
gen 10520
mp 6180 6181 10521
intro 10522
dne 10523
mp 8468 3007 10524
intro 10525
gen 10526
mp 6180 6181 10527
intro 10528
dne 10529
mp 37 3007 10530
intro 10531
gen 10532
mp 1849 8489 10533
intro 10534
dne 10535
mp 104 3007 10536
intro 10537
spec 9373 1 9374
mp 1845 10539 3007
mp 1949 10540 3007
subst 5349 1 0 10541 5460
subst 291 0 1 10542 9377
mp 104 3007 10543
intro 10544
mp 8467 10538 10545
intro 10546
dne 10547
intro 10548
intro 10549
gen 10550
gen 10551
gen 10552
gen 10553
mp 1955 9734 10554
intro 10555
mp 1812 3007 3007
intro 10557
intro 10558
mp 1835 3007 10559
intro 10560
dne 10561
mp 1811 10562 3007
intro 10563
intro 10564
gen 10565
gen 10566
gen 10567
mp 1841 10556 10568
intro 10569
imp 8633 7865
imp 8096 7877
imp 10572 89
imp 10573 89
imp 7810 10574
imp 10575 89
imp 10576 89
imp 8640 10577
imp 10578 89
imp 10579 89
all 10580
imp 10581 89
imp 10582 89
all 10583
imp 10584 89
imp 10585 89
all 10586
imp 10587 89
imp 10588 89
all 10589
imp 10590 89
imp 8639 10591
imp 10592 89
imp 10571 10593
imp 10594 89
= 2422 0
imp 8761 10596
* 59 2582
= 10598 17
imp 10599 89
imp 1179 10600
imp 10601 89
imp 10602 89
imp 8733 10603
imp 10604 89
imp 10605 89
imp 8167 10606
imp 10607 89
imp 10608 89
imp 8767 10609
imp 10610 89
imp 10611 89
all 10612
imp 10613 89
imp 10614 89
all 10615
imp 10616 89
imp 10617 89
all 10618
imp 10619 89
imp 10620 89
all 10621
imp 10622 89
imp 8766 10623
imp 10624 89
imp 10597 10625
imp 10626 89
imp 8860 4557
* 59 2577
= 10629 17
imp 10630 89
imp 1179 10631
imp 10632 89
imp 10633 89
imp 8832 10634
imp 10635 89
imp 10636 89
imp 8299 10637
imp 10638 89
imp 10639 89
imp 8866 10640
imp 10641 89
imp 10642 89
all 10643
imp 10644 89
imp 10645 89
all 10646
imp 10647 89
imp 10648 89
all 10649
imp 10650 89
imp 10651 89
all 10652
imp 10653 89
imp 8865 10654
imp 10655 89
imp 10628 10656
imp 10657 89
* 248 1
* 1153 10659
* 10660 1072
* 1118 17
= 10661 10662
* 1083 112
s 10664
+ 10665 1
= 10666 8373
imp 10667 89
all 10668
imp 10669 89
+ 8378 10664
= 17 10671
imp 10672 89
all 10673
imp 10674 89
imp 10675 89
imp 10670 10676
imp 10677 89
imp 10678 89
imp 8371 10679
imp 10680 89
imp 10681 89
imp 470 10682
imp 10683 89
imp 10684 89
all 10685
imp 10686 89
imp 10687 89
all 10688
imp 10689 89
* 1223 127
s 10691
+ 10692 1
= 10693 2003
imp 10694 89
all 10695
imp 10696 89
+ 2008 10691
= 17 10698
imp 10699 89
all 10700
imp 10701 89
imp 10702 89
imp 10697 10703
imp 10704 89
imp 10705 89
imp 2000 10706
imp 10707 89
imp 10708 89
imp 470 10709
imp 10710 89
imp 10711 89
all 10712
imp 10713 89
imp 10714 89
all 10715
imp 10716 89
* 1594 247
s 10718
+ 10719 1
= 10720 1672
imp 10721 89
all 10722
imp 10723 89
+ 1677 10718
= 17 10725
imp 10726 89
all 10727
imp 10728 89
imp 10729 89
imp 10724 10730
imp 10731 89
imp 10732 89
imp 1669 10733
imp 10734 89
imp 10735 89
imp 470 10736
imp 10737 89
imp 10738 89
all 10739
imp 10740 89
imp 10741 89
all 10742
imp 10743 89
+ 554 248
= 10745 1118
+ 1118 554
= 10747 1083
* 1559 553
s 10749
+ 10750 1
= 10751 1743
imp 10752 89
all 10753
imp 10754 89
+ 1748 10749
= 17 10756
imp 10757 89
all 10758
imp 10759 89
imp 10760 89
imp 10755 10761
imp 10762 89
imp 10763 89
imp 1740 10764
imp 10765 89
imp 10766 89
imp 470 10767
imp 10768 89
imp 10769 89
all 10770
imp 10771 89
imp 10772 89
all 10773
imp 10774 89
= 269 2003
imp 10776 89
all 10777
imp 10778 89
+ 2008 112
= 17 10780
imp 10781 89
all 10782
imp 10783 89
imp 10784 89
imp 10779 10785
imp 10786 89
imp 10787 89
imp 2000 10788
imp 10789 89
imp 10790 89
imp 470 10791
imp 10792 89
imp 10793 89
all 10794
imp 10795 89
imp 10796 89
all 10797
imp 10798 89
* 10662 1
* 10800 1769
= 10801 10664
= 8959 1083
imp 10803 89
all 10804
imp 10805 89
= 1769 0
imp 10806 10807
= 2258 1223
imp 10809 89
all 10810
imp 10811 89
+ 1559 112
= 10813 1337
= 246 8274
imp 10815 89
all 10816
imp 10817 89
+ 8279 127
= 17 10819
imp 10820 89
all 10821
imp 10822 89
imp 10823 89
imp 10818 10824
imp 10825 89
imp 10826 89
imp 8271 10827
imp 10828 89
imp 10829 89
imp 470 10830
imp 10831 89
imp 10832 89
all 10833
imp 10834 89
imp 10835 89
all 10836
imp 10837 89
* 59 2875
= 10839 17
imp 10840 89
imp 1179 10841
imp 10842 89
imp 10843 89
imp 10838 10844
imp 10845 89
imp 10846 89
imp 9004 10847
imp 10848 89
imp 10849 89
imp 10814 10850
imp 10851 89
imp 10852 89
all 10853
imp 10854 89
imp 10855 89
all 10856
imp 10857 89
imp 10858 89
all 10859
imp 10860 89
imp 10861 89
all 10862
imp 10863 89
imp 10812 10864
imp 10865 89
imp 10808 10866
imp 10867 89
imp 10802 10868
imp 10799 10869
imp 10744 10870
imp 10775 10871
imp 10748 10872
+ 1083 1118
= 10874 1223
* 1337 590
s 10876
+ 10877 1
= 10878 7785
imp 10879 89
all 10880
imp 10881 89
+ 7790 10876
= 17 10883
imp 10884 89
all 10885
imp 10886 89
imp 10887 89
imp 10882 10888
imp 10889 89
imp 10890 89
imp 7782 10891
imp 10892 89
imp 10893 89
imp 470 10894
imp 10895 89
imp 10896 89
all 10897
imp 10898 89
imp 10899 89
all 10900
imp 10901 89
= 269 1672
imp 10903 89
all 10904
imp 10905 89
+ 1677 112
= 17 10907
imp 10908 89
all 10909
imp 10910 89
imp 10911 89
imp 10906 10912
imp 10913 89
imp 10914 89
imp 1669 10915
imp 10916 89
imp 10917 89
imp 470 10918
imp 10919 89
imp 10920 89
all 10921
imp 10922 89
imp 10923 89
all 10924
imp 10925 89
= 7872 10691
+ 1670 1
= 10928 1223
imp 10929 89
all 10930
imp 10931 89
= 2645 0
imp 10932 10933
= 6185 1594
imp 10935 89
all 10936
imp 10937 89
+ 1337 112
= 10939 1300
= 169 6539
imp 10941 89
all 10942
imp 10943 89
imp 10944 494
all 10945
all 10946
s 3402
* 10948 5
s 10949
= 1082 10950
imp 10951 89
all 10952
imp 10953 89
* 1 10950
+ 10955 247
= 17 10956
imp 10957 89
all 10958
imp 10959 89
imp 10960 89
imp 10954 10961
imp 10962 89
imp 10963 89
imp 10947 10964
imp 10965 89
imp 10966 89
imp 470 10967
imp 10968 89
imp 10969 89
all 10970
imp 10971 89
imp 10972 89
all 10973
imp 10974 89
= 246 8979
imp 10976 89
all 10977
imp 10978 89
+ 8984 127
= 17 10980
imp 10981 89
all 10982
imp 10983 89
imp 10984 89
imp 10979 10985
imp 10986 89
imp 10987 89
imp 8976 10988
imp 10989 89
imp 10990 89
imp 470 10991
imp 10992 89
imp 10993 89
all 10994
imp 10995 89
imp 10996 89
all 10997
imp 10998 89
* 59 3063
= 11000 17
imp 11001 89
imp 1179 11002
imp 11003 89
imp 11004 89
imp 10999 11005
imp 11006 89
imp 11007 89
imp 10975 11008
imp 11009 89
imp 11010 89
imp 10940 11011
imp 11012 89
imp 11013 89
all 11014
imp 11015 89
imp 11016 89
all 11017
imp 11018 89
imp 11019 89
all 11020
imp 11021 89
imp 11022 89
all 11023
imp 11024 89
imp 10938 11025
imp 11026 89
imp 10934 11027
imp 11028 89
imp 10927 11029
imp 10926 11030
imp 8096 11031
imp 10902 11032
imp 10875 11033
all 11034
+ 1223 1083
= 11036 1594
= 269 1743
imp 11038 89
all 11039
imp 11040 89
+ 1748 112
= 17 11042
imp 11043 89
all 11044
imp 11045 89
imp 11046 89
imp 11041 11047
imp 11048 89
imp 11049 89
imp 1740 11050
imp 11051 89
imp 11052 89
imp 470 11053
imp 11054 89
imp 11055 89
all 11056
imp 11057 89
imp 11058 89
all 11059
imp 11060 89
+ 1741 1
= 11062 1594
imp 11063 89
all 11064
imp 11065 89
= 2582 0
imp 11066 11067
= 6339 1559
imp 11069 89
all 11070
imp 11071 89
+ 1300 112
= 11073 2279
= 169 6619
imp 11075 89
all 11076
imp 11077 89
imp 11078 494
all 11079
all 11080
s 3548
* 11082 5
s 11083
= 1082 11084
imp 11085 89
all 11086
imp 11087 89
* 1 11084
+ 11089 247
= 17 11090
imp 11091 89
all 11092
imp 11093 89
imp 11094 89
imp 11088 11095
imp 11096 89
imp 11097 89
imp 11081 11098
imp 11099 89
imp 11100 89
imp 470 11101
imp 11102 89
imp 11103 89
all 11104
imp 11105 89
imp 11106 89
all 11107
imp 11108 89
= 246 10950
imp 11110 89
all 11111
imp 11112 89
+ 10955 127
= 17 11114
imp 11115 89
all 11116
imp 11117 89
imp 11118 89
imp 11113 11119
imp 11120 89
imp 11121 89
imp 10947 11122
imp 11123 89
imp 11124 89
imp 470 11125
imp 11126 89
imp 11127 89
all 11128
imp 11129 89
imp 11130 89
all 11131
imp 11132 89
* 59 3301
= 11134 17
imp 11135 89
imp 1179 11136
imp 11137 89
imp 11138 89
imp 11133 11139
imp 11140 89
imp 11141 89
imp 11109 11142
imp 11143 89
imp 11144 89
imp 11074 11145
imp 11146 89
imp 11147 89
all 11148
imp 11149 89
imp 11150 89
all 11151
imp 11152 89
imp 11153 89
all 11154
imp 11155 89
imp 11156 89
all 11157
imp 11158 89
imp 11072 11159
imp 11160 89
imp 11068 11161
imp 11162 89
imp 10599 11163
imp 11061 11164
imp 8733 11165
imp 8167 11166
imp 11037 11167
all 11168
all 11169
+ 7783 1
= 11171 1559
imp 11172 89
all 11173
imp 11174 89
= 2577 0
imp 11175 11176
= 6428 1337
imp 11178 89
all 11179
imp 11180 89
+ 2279 112
= 11182 3230
= 169 6722
imp 11184 89
all 11185
imp 11186 89
imp 11187 494
all 11188
all 11189
s 6539
* 11191 5
s 11192
= 1082 11193
imp 11194 89
all 11195
imp 11196 89
* 1 11193
+ 11198 247
= 17 11199
imp 11200 89
all 11201
imp 11202 89
imp 11203 89
imp 11197 11204
imp 11205 89
imp 11206 89
imp 11190 11207
imp 11208 89
imp 11209 89
imp 470 11210
imp 11211 89
imp 11212 89
all 11213
imp 11214 89
imp 11215 89
all 11216
imp 11217 89
= 246 11084
imp 11219 89
all 11220
imp 11221 89
+ 11089 127
= 17 11223
imp 11224 89
all 11225
imp 11226 89
imp 11227 89
imp 11222 11228
imp 11229 89
imp 11230 89
imp 11081 11231
imp 11232 89
imp 11233 89
imp 470 11234
imp 11235 89
imp 11236 89
all 11237
imp 11238 89
imp 11239 89
all 11240
imp 11241 89
* 59 3471
= 11243 17
imp 11244 89
imp 1179 11245
imp 11246 89
imp 11247 89
imp 11242 11248
imp 11249 89
imp 11250 89
imp 11218 11251
imp 11252 89
imp 11253 89
imp 11183 11254
imp 11255 89
imp 11256 89
all 11257
imp 11258 89
imp 11259 89
all 11260
imp 11261 89
imp 11262 89
all 11263
imp 11264 89
imp 11265 89
all 11266
imp 11267 89
imp 11181 11268
imp 11269 89
imp 11177 11270
imp 11271 89
imp 10630 11272
imp 1179 11273
imp 8832 11274
imp 8299 11275
imp 8866 11276
all 11277
all 11278
all 11279
+ 8140 1
= 11281 1337
imp 11282 89
all 11283
imp 11284 89
imp 11285 1282
= 6521 1300
imp 11287 89
all 11288
imp 11289 89
+ 3230 112
= 11291 3402
= 169 10197
imp 11293 89
all 11294
imp 11295 89
imp 11296 494
all 11297
all 11298
s 6619
* 11300 5
s 11301
= 1082 11302
imp 11303 89
all 11304
imp 11305 89
* 1 11302
+ 11307 247
= 17 11308
imp 11309 89
all 11310
imp 11311 89
imp 11312 89
imp 11306 11313
imp 11314 89
imp 11315 89
imp 11299 11316
imp 11317 89
imp 11318 89
imp 470 11319
imp 11320 89
imp 11321 89
all 11322
imp 11323 89
imp 11324 89
all 11325
imp 11326 89
= 246 11193
imp 11328 89
all 11329
imp 11330 89
+ 11198 127
= 17 11332
imp 11333 89
all 11334
imp 11335 89
imp 11336 89
imp 11331 11337
imp 11338 89
imp 11339 89
imp 11190 11340
imp 11341 89
imp 11342 89
imp 470 11343
imp 11344 89
imp 11345 89
all 11346
imp 11347 89
imp 11348 89
all 11349
imp 11350 89
imp 11351 1370
imp 11352 89
imp 11353 89
imp 11327 11354
imp 11355 89
imp 11356 89
imp 11292 11357
imp 11358 89
imp 11359 89
all 11360
imp 11361 89
imp 11362 89
all 11363
imp 11364 89
imp 11365 89
all 11366
imp 11367 89
imp 11368 89
all 11369
imp 11370 89
imp 11290 11371
imp 11372 89
imp 11286 11373
imp 11374 89
imp 1276 11375
imp 1179 11376
imp 10838 11377
imp 9004 11378
imp 10814 11379
all 11380
all 11381
all 11382
all 11383
= 1213 1300
+ 8272 1
= 11386 553
imp 11387 89
all 11388
imp 11389 89
imp 11390 1282
= 1284 2279
imp 11392 89
all 11393
imp 11394 89
= 1289 3548
s 6714
= 169 11397
imp 11398 89
all 11399
imp 11400 89
imp 11401 494
all 11402
all 11403
s 6722
* 11405 5
s 11406
= 1082 11407
imp 11408 89
all 11409
imp 11410 89
* 1 11407
+ 11412 247
= 17 11413
imp 11414 89
all 11415
imp 11416 89
imp 11417 89
imp 11411 11418
imp 11419 89
imp 11420 89
imp 11404 11421
imp 11422 89
imp 11423 89
imp 470 11424
imp 11425 89
imp 11426 89
all 11427
imp 11428 89
imp 11429 89
all 11430
imp 11431 89
imp 11432 1373
imp 11433 89
imp 11434 89
imp 11396 11435
imp 11436 89
imp 11437 89
all 11438
imp 11439 89
imp 11440 89
all 11441
imp 11442 89
imp 11443 89
all 11444
imp 11445 89
imp 11446 89
all 11447
imp 11448 89
imp 11395 11449
imp 11450 89
imp 11391 11451
imp 11452 89
imp 1276 11453
imp 1179 11454
imp 1274 11455
imp 10975 11456
imp 11385 11457
all 11458
all 11459
all 11460
all 11461
all 11462
spec 1405 1118 3007
spec 11463 554 11464
spec 11384 1072 11465
spec 11280 248 11466
spec 11170 10662 11467
spec 11035 1153 11468
spec 10873 10659 11469
= 10747 1
+ 554 247
s 11472
+ 1118 553
s 11474
= 11475 193
refl 11473
law 11477
subst 11476 11472 590 3007 11478
+ 51 4030
+ 51 11480
= 1 11475
= 11475 1
+ 11480 51
+ 51 4155
+ 11485 51
= 11486 1
+ 4030 51
+ 51 11488
+ 4155 51
+ 51 11490
= 11491 231
= 11490 1
+ 51 553
+ 247 11494
+ 553 231
+ 51 1284
= 11496 11497
+ 590 8
+ 5 2264
= 11499 11500
all 11501
spec 34 247 3007
spec 11502 51 11503
spec 11498 553 11504
+ 247 4573
+ 553 2846
= 11507 1284
+ 1 590
= 2264 11509
spec 15 553 3007
spec 11510 51 11511
refl 11506
law 11513
subst 11508 4573 11494 11512 11514
+ 4155 1
+ 553 2264
= 11516 11517
+ 590 5
+ 11519 1
= 11520 11499
all 11521
spec 23 247 3007
spec 11522 553 11523
spec 11518 51 11524
subst 11493 11506 11495 11515 11525
subst 11493 11495 11480 11505 11526
refl 11489
law 11528
subst 11492 11488 11480 11527 11529
+ 11485 1
+ 51 11516
= 11531 11532
spec 4802 4030 4803
spec 11533 51 11534
subst 11487 11489 11481 11530 11535
s 11480
= 1 11486
+ 11480 0
s 11539
+ 11485 0
s 11541
= 11542 193
add0 11480
law 11544
refl 11540
law 11546
subst 11543 11539 11480 11545 11547
addS 11480 0
law 11549
subst 11487 11540 11537 11548 11550
refl 11484
law 11552
subst 11538 11484 11537 11551 11553
= 11474 1
+ 11494 247
+ 51 590
+ 11557 553
= 11558 1
+ 51 2645
+ 51 2582
= 11561 231
spec 11510 247 11511
refl 11560
law 11564
subst 11562 2645 4030 11563 11565
+ 11557 1
+ 51 2264
= 11567 11568
spec 4802 553 4803
spec 11569 247 11570
subst 11559 11560 11480 11566 11571
+ 1 553
= 11474 11573
= 1118 1
= 1 2846
= 2846 1
+ 553 0
s 11578
+ 590 0
s 11580
= 11581 193
add0 553
law 11583
refl 11579
law 11585
subst 11582 11578 553 11584 11586
addS 553 0
law 11588
subst 11577 11579 554 11587 11589
refl 4573
law 11591
subst 11576 4573 554 11590 11592
subst 11575 4573 11494 11512 11593
refl 11472
law 11595
subst 11574 554 11494 11594 11596
subst 11555 11556 11480 11572 11597
subst 11476 11472 11480 11598 11478
subst 11483 11537 11484 11554 11599
subst 11483 11484 11481 11536 11600
subst 11482 11473 11481 11601 11478
+ 11494 4788
+ 11557 11494
= 11604 1
+ 553 4788
+ 51 11606
+ 590 11494
+ 51 11608
= 11609 231
= 11608 1
+ 590 231
= 11612 11568
+ 968 8
+ 5 3120
= 11614 11615
all 11616
spec 34 553 3007
spec 11617 51 11618
spec 11613 247 11619
subst 11611 11560 11480 11566 11620
refl 11607
law 11622
subst 11610 11606 11480 11621 11623
spec 11569 4788 11570
subst 11605 11607 11481 11624 11625
+ 11494 248
+ 11557 554
= 11628 11567
= 554 1
= 1284 11573
spec 15 247 3007
spec 11631 51 11632
= 1 4573
= 4573 1
+ 247 0
s 11636
= 11579 193
add0 247
law 11639
refl 11637
law 11641
subst 11638 11636 247 11640 11642
addS 247 0
law 11644
subst 11635 11637 248 11643 11645
refl 4541
law 11647
subst 11634 4541 248 11646 11648
subst 11630 4541 4788 11633 11649
refl 11627
law 11651
subst 11629 248 4788 11650 11652
+ 1 554
= 10747 11654
refl 10745
law 11656
subst 11655 554 11494 11594 11657
subst 11471 11627 11603 11653 11658
subst 11471 11603 11481 11626 11659
subst 11471 11481 11473 11602 11660
subst 11471 11473 1118 11479 11661
mp 10746 11470 11662
* 1559 112
s 11664
+ 11665 1
= 11666 1743
imp 11667 89
all 11668
imp 11669 89
+ 1748 11664
= 17 11671
imp 11672 89
all 11673
imp 11674 89
imp 11675 89
imp 11670 11676
imp 11677 89
imp 11678 89
imp 1740 11679
imp 11680 89
imp 11681 89
imp 470 11682
imp 11683 89
imp 11684 89
all 11685
imp 11686 89
imp 11687 89
all 11688
imp 11689 89
imp 6511 11690
spec 1064 590 3007
spec 11691 17 11692
mp 1876 11693 3007
mp 10744 11663 11694
* 1594 112
s 11696
+ 11697 1
= 11698 1672
imp 11699 89
all 11700
imp 11701 89
+ 1677 11696
= 17 11703
imp 11704 89
all 11705
imp 11706 89
imp 11707 89
imp 11702 11708
imp 11709 89
imp 11710 89
imp 1669 11711
imp 11712 89
imp 11713 89
imp 470 11714
imp 11715 89
imp 11716 89
all 11717
imp 11718 89
imp 11719 89
all 11720
imp 11721 89
imp 5335 11722
spec 1064 553 3007
spec 11723 5 11724
mp 1900 11725 3007
mp 10717 11695 11726
* 1223 112
s 11728
+ 11729 1
= 11730 2003
imp 11731 89
all 11732
imp 11733 89
+ 2008 11728
= 17 11735
imp 11736 89
all 11737
imp 11738 89
imp 11739 89
imp 11734 11740
imp 11741 89
imp 11742 89
imp 2000 11743
imp 11744 89
imp 11745 89
imp 470 11746
imp 11747 89
imp 11748 89
all 11749
imp 11750 89
imp 11751 89
all 11752
imp 11753 89
imp 3055 11754
spec 1064 247 3007
spec 11755 1 11756
mp 2391 11757 3007
mp 10690 11727 11758
* 10662 1153
* 11760 1769
= 11761 1
* 5 10659
* 11763 127
* 554 11764
* 1153 1
* 11766 112
* 248 11767
+ 11765 11768
* 17 1153
* 11770 247
* 1118 11771
* 10662 5
* 11773 127
* 554 11774
+ 11772 11775
= 11776 1
* 554 17
* 248 17
+ 11778 11779
* 1118 112
* 554 112
+ 11781 11782
* 193 112
= 11783 11784
= 1 968
= 1 11474
subst 11787 11472 590 3007 11596
refl 590
law 11789
subst 11786 590 11472 11788 11790
= 11783 1
+ 6808 9841
+ 17 11793
+ 17 11794
* 11473 17
* 11475 112
= 1 11797
= 11797 1
* 11481 17
+ 51 11485
* 11801 112
= 11802 1
* 51 17
* 11480 17
+ 11804 11805
* 51 112
* 11485 112
+ 11807 11808
= 11809 1
+ 17 11805
+ 112 11808
= 11812 113
= 11808 1
* 4030 17
+ 11804 11815
* 4155 112
+ 11807 11817
= 11818 1
+ 17 11815
+ 112 11817
= 11821 113
= 11817 1
+ 7128 9847
+ 9830 10456
= 11825 1
+ 6808 9847
* 112 553
+ 11828 10456
+ 11828 1
= 11829 11830
refl 11827
law 11832
subst 11831 9847 9841 10461 11833
+ 1 10456
= 11825 11835
refl 11824
law 11837
subst 11836 7128 6808 9836 11838
subst 11826 11827 11793 11834 11839
* 4155 1
+ 9814 9813
= 11841 11842
* 11519 1
+ 9813 59
= 11844 11845
all 11846
spec 80 247 3007
spec 11847 553 11848
spec 11843 17 11849
subst 11823 11824 11793 11840 11850
refl 11820
law 11852
subst 11822 11815 11793 11851 11853
+ 1 11817
= 11818 11855
spec 56 17 3007
refl 11816
law 11858
subst 11856 11804 17 11857 11859
subst 11819 11820 11794 11854 11860
* 11485 1
+ 55 11841
= 11862 11863
* 4798 1
+ 55 59
= 11865 11866
all 11867
spec 80 51 3007
spec 11868 4030 11869
spec 11864 17 11870
subst 11814 11816 11794 11861 11871
refl 11811
law 11873
subst 11813 11805 11794 11872 11874
+ 1 11808
= 11809 11876
refl 11806
law 11878
subst 11877 11804 17 11857 11879
subst 11810 11811 11795 11875 11880
* 11801 1
+ 55 11862
= 11882 11883
spec 11868 11480 11869
spec 11884 17 11885
subst 11803 11806 11795 11881 11886
= 11797 9849
refl 11796
law 11889
subst 11888 11473 11481 11601 11890
subst 11799 11800 11795 11887 11891
subst 11798 11796 11795 11892 11890
+ 17 9841
+ 17 6808
+ 11894 11895
* 112 590
+ 112 11897
+ 112 11828
+ 11898 11899
= 11900 1
+ 9841 11895
+ 17 11902
+ 11897 11899
+ 112 11904
= 11905 113
= 11904 1
+ 9841 6808
+ 17 11908
+ 11897 11828
+ 112 11910
= 11911 113
+ 11897 1
+ 1 11897
= 11913 11914
spec 15 9841 3007
spec 11915 6808 11916
refl 11909
law 11918
subst 11912 11908 11793 11917 11919
+ 11897 113
+ 112 11913
= 11921 11922
* 127 968
+ 11924 8
+ 11924 1
+ 5 11926
= 11925 11927
all 11928
spec 34 9841 3007
spec 11929 17 11930
spec 11923 6808 11931
subst 11907 11909 11794 11920 11932
refl 11903
law 11934
subst 11906 11902 11794 11933 11935
+ 11898 1
= 11937 11922
+ 127 5
+ 11939 1
+ 127 8
= 11940 11941
all 11942
spec 23 17 3007
spec 11943 9841 11944
spec 11938 11895 11945
subst 11901 11903 11795 11936 11946
+ 11894 11779
+ 11898 11782
= 11949 11937
= 11782 1
* 4788 17
* 11494 112
= 11953 1
+ 11804 7128
+ 11807 9830
= 11956 1
+ 17 7128
+ 112 9830
= 11959 113
refl 11958
law 11961
subst 11960 7128 6808 9836 11962
+ 1 9830
= 11956 11964
refl 11955
law 11966
subst 11965 11804 17 11857 11967
subst 11957 11958 11895 11963 11968
* 11494 1
+ 55 9814
= 11970 11971
spec 11868 247 11869
spec 11972 17 11973
subst 11954 11955 11895 11969 11974
= 11782 9849
refl 11779
law 11977
subst 11976 248 4788 11650 11978
subst 11951 11952 11895 11975 11979
refl 11948
law 11981
subst 11950 11779 11895 11980 11982
+ 1 11782
= 11783 11984
= 11781 1
* 11494 17
* 11557 112
= 11988 1
+ 11804 9847
+ 11807 10456
= 11991 1
+ 17 9847
+ 112 10456
= 11994 113
refl 11993
law 11996
subst 11995 9847 9841 10461 11997
= 11991 11835
refl 11990
law 12000
subst 11999 11804 17 11857 12001
subst 11992 11993 11894 11998 12002
* 11557 1
+ 55 9813
= 12004 12005
spec 11868 553 11869
spec 12006 17 12007
subst 11989 11990 11894 12003 12008
= 11781 9849
refl 11778
law 12011
subst 12010 554 11494 11594 12012
subst 11986 11987 11894 12009 12013
refl 11780
law 12015
subst 11985 11778 11894 12014 12016
subst 11792 11948 11896 11983 12017
subst 11792 11896 11795 11947 12018
subst 11792 11795 11796 11893 12019
subst 11785 11472 590 11791 12020
* 1118 1
+ 12022 11775
= 12023 11783
= 1 11771
+ 553 248
= 12026 590
imp 2262 1282
imp 2306 9631
imp 12029 89
imp 12030 89
imp 2270 12031
imp 12032 89
imp 12033 89
all 12034
imp 12035 89
imp 12036 89
all 12037
imp 12038 89
imp 12039 89
all 12040
imp 12041 89
imp 12042 89
all 12043
imp 12044 89
imp 2268 12045
imp 12046 89
imp 12028 12047
imp 12048 89
+ 590 554
= 12050 968
* 70 247
= 12052 112
imp 10799 12053
imp 1876 12054
imp 6331 12055
imp 12051 12056
imp 9924 12057
+ 968 1118
= 12059 1001
= 2501 127
imp 10926 12061
imp 2690 12062
imp 6419 12063
imp 12060 12064
imp 9955 12065
all 12066
+ 1001 1083
= 12068 1074
imp 11061 5352
imp 1364 12070
imp 1327 12071
imp 12069 12072
imp 9995 12073
all 12074
all 12075
imp 1179 1366
imp 2330 12077
imp 2306 12078
imp 2270 12079
imp 10060 12080
all 12081
all 12082
all 12083
spec 6702 127 6781
spec 12084 248 12085
spec 12076 17 12086
spec 12067 5 12087
spec 12058 10659 12088
mp 12049 12089 3007
= 12050 1
subst 11787 11472 11480 11598 11596
= 12050 2264
refl 12026
law 12094
subst 12093 248 4788 11650 12095
subst 12091 11606 11480 11621 12096
subst 12091 11480 11472 12092 12097
subst 12091 11472 590 3007 12098
mp 12027 12090 12099
mp 1876 12100 3007
mp 1900 12101 3007
mp 10690 12102 11758
refl 11764
law 12104
subst 12025 11764 17 12103 12105
* 554 1
+ 11781 12107
= 12108 11783
= 1 11774
= 11472 590
imp 8801 2229
imp 8832 5356
imp 12113 89
imp 12114 89
imp 2306 12115
imp 12116 89
imp 12117 89
imp 8808 12118
imp 12119 89
imp 12120 89
all 12121
imp 12122 89
imp 12123 89
all 12124
imp 12125 89
imp 12126 89
all 12127
imp 12128 89
imp 12129 89
all 12130
imp 12131 89
imp 8806 12132
imp 12133 89
imp 12112 12134
imp 12135 89
= 6185 1083
imp 12137 89
all 12138
imp 12139 89
imp 12140 1282
= 2258 1001
imp 12142 89
all 12143
imp 12144 89
= 10813 1336
imp 10838 1370
imp 12147 89
imp 12148 89
imp 6219 12149
imp 12150 89
imp 12151 89
imp 12146 12152
imp 12153 89
imp 12154 89
all 12155
imp 12156 89
imp 12157 89
all 12158
imp 12159 89
imp 12160 89
all 12161
imp 12162 89
imp 12163 89
all 12164
imp 12165 89
imp 12145 12166
imp 12167 89
imp 12141 12168
imp 12169 89
= 11474 968
* 10800 127
= 12172 112
imp 3055 12173
imp 10744 12174
imp 6331 12175
imp 12171 12176
imp 12170 12177
= 6339 1223
imp 12179 89
all 12180
imp 12181 89
imp 12182 3891
= 6185 1074
imp 12184 89
all 12185
imp 12186 89
= 10939 1299
imp 10999 9900
imp 12189 89
imp 12190 89
imp 6373 12191
imp 12192 89
imp 12193 89
imp 12188 12194
imp 12195 89
imp 12196 89
all 12197
imp 12198 89
imp 12199 89
all 12200
imp 12201 89
imp 12202 89
all 12203
imp 12204 89
imp 12205 89
all 12206
imp 12207 89
imp 12187 12208
imp 12209 89
imp 12183 12210
imp 12211 89
+ 1083 590
= 12213 1001
= 1622 127
imp 5335 12215
imp 8096 12216
imp 6419 12217
imp 12214 12218
imp 12212 12219
all 12220
= 6428 1594
imp 12222 89
all 12223
imp 12224 89
imp 12225 4037
= 6339 1215
imp 12227 89
all 12228
imp 12229 89
= 11073 1328
imp 11133 9931
imp 12232 89
imp 12233 89
imp 6462 12234
imp 12235 89
imp 12236 89
imp 12231 12237
imp 12238 89
imp 12239 89
all 12240
imp 12241 89
imp 12242 89
all 12243
imp 12244 89
imp 12245 89
all 12246
imp 12247 89
imp 12248 89
all 12249
imp 12250 89
imp 12230 12251
imp 12252 89
imp 12226 12253
imp 12254 89
+ 1223 968
= 12256 1074
imp 6511 2502
imp 8733 12258
imp 1327 12259
imp 12257 12260
imp 12255 12261
all 12262
all 12263
= 6521 1559
imp 12265 89
all 12266
imp 12267 89
imp 12268 4162
= 6428 1336
imp 12270 89
all 12271
imp 12272 89
= 11182 1291
imp 11242 9971
imp 12275 89
imp 12276 89
imp 6566 12277
imp 12278 89
imp 12279 89
imp 12274 12280
imp 12281 89
imp 12282 89
all 12283
imp 12284 89
imp 12285 89
all 12286
imp 12287 89
imp 12288 89
all 12289
imp 12290 89
imp 12291 89
all 12292
imp 12293 89
imp 12273 12294
imp 12295 89
imp 12269 12296
imp 12297 89
imp 1179 5352
imp 8832 12299
imp 2306 12300
imp 8808 12301
imp 12298 12302
all 12303
all 12304
all 12305
= 6598 1337
imp 12307 89
all 12308
imp 12309 89
imp 12310 1282
= 6521 1299
imp 12312 89
all 12313
imp 12314 89
= 11291 2271
imp 6646 11354
imp 12317 89
imp 12318 89
imp 12316 12319
imp 12320 89
imp 12321 89
all 12322
imp 12323 89
imp 12324 89
all 12325
imp 12326 89
imp 12327 89
all 12328
imp 12329 89
imp 12330 89
all 12331
imp 12332 89
imp 12315 12333
imp 12334 89
imp 12311 12335
imp 12336 89
imp 10838 1527
imp 6219 12338
imp 12146 12339
imp 12337 12340
all 12341
all 12342
all 12343
all 12344
spec 6779 554 6780
spec 12345 112 12346
spec 12306 247 12347
spec 12264 17 12348
spec 12221 1153 12349
spec 12178 1 12350
mp 12136 12351 3007
mp 12111 12352 3007
mp 1876 12353 3007
mp 10717 12354 11726
mp 2391 12355 3007
refl 11767
law 12357
subst 12110 11767 17 12356 12358
subst 12109 17 11767 12359 12016
subst 12024 17 11764 12106 12360
subst 11777 11780 10662 12021 12361
* 1 3012
* 5 2942
* 1 12364
* 247 553
* 112 12366
* 5 12367
* 1 12368
* 5 11828
* 1 12370
* 127 247
* 5 12372
* 1 12373
* 127 12366
* 5 12375
* 1 12376
* 127 553
* 5 12378
* 1 12379
+ 12377 12380
+ 12374 12381
+ 7067 12382
+ 12371 12383
+ 12369 12384
+ 12365 12385
+ 12363 12386
= 1 11776
+ 12369 12371
+ 12365 12389
+ 12363 12390
+ 12383 12391
* 17 12366
* 5 12393
* 553 590
* 247 12395
* 17 12396
* 5 12397
* 247 590
* 17 12399
* 5 12400
+ 12398 12401
+ 12394 12402
+ 9823 12403
* 5 2928
* 17 12378
* 5 12406
* 127 12395
* 17 12408
* 5 12409
* 127 590
* 17 12411
* 5 12412
+ 12410 12413
+ 12407 12414
+ 12405 12415
+ 12404 12416
= 12417 1
+ 12371 12382
+ 12369 12419
+ 12365 12420
+ 12363 12421
+ 7067 12422
+ 12413 12403
+ 12410 12424
+ 12407 12425
+ 12405 12426
+ 9823 12427
= 12428 1
+ 7067 12421
+ 12363 12430
+ 9823 12426
+ 12405 12432
+ 12405 1
= 12433 12434
= 12432 1
+ 7067 12420
+ 12365 12437
+ 9823 12425
+ 12407 12439
+ 12407 1
= 12440 12441
= 12439 1
+ 7067 12419
+ 12369 12444
+ 9823 12424
+ 12410 12446
+ 12410 1
= 12447 12448
+ 12413 1
+ 9823 12450
+ 9823 1
+ 12413 12452
= 12451 12453
* 17 11828
+ 12455 8
+ 12455 1
+ 5 12457
= 12456 12458
all 12459
spec 34 7067 3007
spec 12460 12371 12461
spec 12454 12382 12462
refl 12445
law 12464
subst 12449 12444 12384 12463 12465
+ 9823 12448
+ 12410 12452
= 12467 12468
spec 12460 12369 12461
spec 12469 12419 12470
subst 12443 12445 12385 12466 12471
refl 12438
law 12473
subst 12442 12437 12385 12472 12474
+ 9823 12441
+ 12407 12452
= 12476 12477
spec 12460 12365 12461
spec 12478 12420 12479
subst 12436 12438 12386 12475 12480
refl 12431
law 12482
subst 12435 12430 12386 12481 12483
+ 9823 12434
+ 12405 12452
= 12485 12486
spec 12460 12363 12461
spec 12487 12421 12488
subst 12429 12431 12387 12484 12489
+ 12382 12391
+ 7067 12491
+ 12403 12416
+ 9823 12493
= 12494 12452
= 12493 1
+ 12371 12381
+ 12369 12497
+ 12365 12498
+ 12363 12499
+ 12374 12500
+ 12413 12402
+ 12410 12502
+ 12407 12503
+ 12405 12504
+ 12394 12505
= 12506 1
+ 12374 12499
+ 12363 12508
+ 12394 12504
+ 12405 12510
= 12511 12434
= 12510 1
+ 12374 12498
+ 12365 12514
+ 12394 12503
+ 12407 12516
= 12517 12441
= 12516 1
+ 12374 12497
+ 12369 12520
+ 12394 12502
+ 12410 12522
= 12523 12448
+ 12394 12450
+ 12394 1
+ 12413 12526
= 12525 12527
* 112 12395
* 17 12529
+ 12530 8
+ 12530 1
+ 5 12532
= 12531 12533
all 12534
spec 34 12374 3007
spec 12535 12371 12536
spec 12528 12381 12537
refl 12521
law 12539
subst 12524 12520 12419 12538 12540
+ 12394 12448
+ 12410 12526
= 12542 12543
spec 12535 12369 12536
spec 12544 12497 12545
subst 12519 12521 12420 12541 12546
refl 12515
law 12548
subst 12518 12514 12420 12547 12549
+ 12394 12441
+ 12407 12526
= 12551 12552
spec 12535 12365 12536
spec 12553 12498 12554
subst 12513 12515 12421 12550 12555
refl 12509
law 12557
subst 12512 12508 12421 12556 12558
+ 12394 12434
+ 12405 12526
= 12560 12561
spec 12535 12363 12536
spec 12562 12499 12563
subst 12507 12509 12422 12559 12564
+ 12381 12391
+ 12374 12566
+ 12402 12416
+ 12394 12568
= 12569 12526
= 12568 1
+ 12371 12380
+ 12369 12572
+ 12365 12573
+ 12363 12574
+ 12377 12575
+ 12413 12401
+ 12410 12577
+ 12407 12578
+ 12405 12579
+ 12398 12580
= 12581 1
+ 12377 12574
+ 12363 12583
+ 12398 12579
+ 12405 12585
= 12586 12434
= 12585 1
+ 12377 12573
+ 12365 12589
+ 12398 12578
+ 12407 12591
= 12592 12441
= 12591 1
+ 12377 12572
+ 12369 12595
+ 12398 12577
+ 12410 12597
= 12598 12448
+ 12398 12450
+ 12398 1
+ 12413 12601
= 12600 12602
* 590 968
* 553 12604
* 112 12605
* 17 12606
+ 12607 8
+ 12607 1
+ 5 12609
= 12608 12610
all 12611
spec 34 12377 3007
spec 12612 12371 12613
spec 12603 12380 12614
refl 12596
law 12616
subst 12599 12595 12497 12615 12617
+ 12398 12448
+ 12410 12601
= 12619 12620
spec 12612 12369 12613
spec 12621 12572 12622
subst 12594 12596 12498 12618 12623
refl 12590
law 12625
subst 12593 12589 12498 12624 12626
+ 12398 12441
+ 12407 12601
= 12628 12629
spec 12612 12365 12613
spec 12630 12573 12631
subst 12588 12590 12499 12627 12632
refl 12584
law 12634
subst 12587 12583 12499 12633 12635
+ 12398 12434
+ 12405 12601
= 12637 12638
spec 12612 12363 12613
spec 12639 12574 12640
subst 12582 12584 12500 12636 12641
+ 12380 12391
+ 12377 12643
+ 12401 12416
+ 12398 12645
= 12646 12601
= 12645 1
+ 12380 12390
+ 12363 12649
+ 12401 12415
+ 12405 12651
= 12652 12434
= 12651 1
+ 12380 12389
+ 12365 12655
+ 12401 12414
+ 12407 12657
= 12658 12441
= 12657 1
+ 12380 12371
+ 12369 12661
+ 12401 12413
+ 12410 12663
= 12664 12448
+ 12401 1
+ 1 12401
= 12666 12667
spec 15 12380 3007
spec 12668 12371 12669
refl 12662
law 12671
subst 12665 12661 12572 12670 12672
+ 12401 12448
+ 12410 12666
= 12674 12675
* 553 968
* 112 12677
* 17 12678
+ 12679 8
+ 12679 1
+ 5 12681
= 12680 12682
all 12683
spec 34 12380 3007
spec 12684 12369 12685
spec 12676 12371 12686
subst 12660 12662 12573 12673 12687
refl 12656
law 12689
subst 12659 12655 12573 12688 12690
+ 12401 12441
+ 12407 12666
= 12692 12693
spec 12684 12365 12685
spec 12694 12389 12695
subst 12654 12656 12574 12691 12696
refl 12650
law 12698
subst 12653 12649 12574 12697 12699
+ 12401 12434
+ 12405 12666
= 12701 12702
spec 12684 12363 12685
spec 12703 12390 12704
subst 12648 12650 12575 12700 12705
refl 12644
law 12707
subst 12647 12643 12575 12706 12708
+ 12402 1
+ 12398 12666
= 12710 12711
+ 12607 5
+ 12713 1
= 12714 12608
all 12715
spec 23 12377 3007
spec 12716 12380 12717
spec 12712 12391 12718
subst 12571 12644 12576 12709 12719
subst 12571 12576 12500 12642 12720
refl 12567
law 12722
subst 12570 12566 12500 12721 12723
+ 12403 1
+ 12394 12710
= 12725 12726
+ 12530 5
+ 12728 1
= 12729 12531
all 12730
spec 23 12374 3007
spec 12731 12381 12732
spec 12727 12391 12733
subst 12496 12567 12501 12724 12734
subst 12496 12501 12422 12565 12735
refl 12492
law 12737
subst 12495 12491 12422 12736 12738
+ 12404 1
+ 9823 12725
= 12740 12741
+ 12455 5
+ 12743 1
= 12744 12456
all 12745
spec 23 7067 3007
spec 12746 12382 12747
spec 12742 12391 12748
subst 12418 12492 12423 12739 12749
subst 12418 12423 12387 12490 12750
+ 12383 11768
+ 12404 11775
= 12753 12740
= 11775 1
+ 12363 12371
* 4788 12756
+ 12405 12413
* 11494 12758
= 12759 1
+ 12365 12369
+ 12756 12761
+ 12407 12410
+ 12758 12763
= 12764 1
+ 12371 12761
+ 12363 12766
+ 12413 12763
+ 12405 12768
= 12769 12434
= 12768 1
+ 12371 12369
+ 12365 12772
+ 12413 12410
+ 12407 12774
= 12775 12441
+ 1 12413
= 12450 12777
spec 15 12371 3007
spec 12778 12369 12779
refl 12773
law 12781
subst 12776 12772 12389 12780 12782
+ 12413 12441
+ 12407 12450
= 12784 12785
* 247 968
* 112 12787
* 17 12788
+ 12789 8
+ 12789 1
+ 5 12791
= 12790 12792
all 12793
spec 34 12371 3007
spec 12794 12365 12795
spec 12786 12369 12796
subst 12771 12773 12390 12783 12797
refl 12767
law 12799
subst 12770 12766 12390 12798 12800
+ 12758 1
+ 12405 12450
= 12802 12803
* 17 2942
+ 12805 5
+ 12806 1
+ 12805 8
= 12807 12808
all 12809
spec 23 12363 3007
spec 12810 12371 12811
spec 12804 12761 12812
subst 12765 12767 12391 12801 12813
* 51 12756
* 247 12756
+ 12815 12816
* 51 12758
* 553 12758
+ 12818 12819
= 12820 1
+ 12756 12816
+ 12758 12819
= 12823 12802
= 12819 1
* 247 12363
* 247 12371
+ 12826 12827
* 553 12405
* 553 12413
+ 12829 12830
= 12831 1
+ 12365 12827
+ 12407 12830
= 12834 12441
= 12830 1
* 247 12370
* 1 12837
* 553 12412
* 5 12839
= 12840 59
= 12839 1
* 247 11828
* 5 12843
* 553 12411
* 17 12845
= 12846 70
= 12845 1
* 2942 553
* 12378 1
* 127 9814
= 12850 12851
all 7150
spec 86 112 3007
spec 12853 247 12854
spec 12852 553 12855
* 247 112
* 12857 553
* 553 127
* 12859 590
= 12860 10445
spec 9834 112 9835
refl 12858
law 12863
subst 12861 12857 2942 12862 12864
= 1 12860
* 12859 1
* 553 5347
= 12867 12868
spec 9863 112 9864
spec 12869 553 12870
subst 12866 12858 12843 12871 12864
subst 12848 12858 12849 12865 12872
subst 12848 12849 12367 12856 12873
refl 12844
law 12875
subst 12847 12843 12367 12874 12876
* 7072 11828
spec 9844 11828 9845
* 7105 11828
* 9847 12411
* 1 12411
= 12881 12882
refl 12880
law 12884
subst 12883 7105 7072 9851 12885
= 1 12881
spec 9858 11828 9865
subst 12887 12880 12837 12888 12885
subst 12842 12880 12878 12886 12889
subst 12842 12878 12844 12879 12890
subst 12842 12844 12368 12877 12891
refl 12838
law 12893
subst 12841 12837 12368 12892 12894
* 7084 12370
* 10465 1
* 5 9814
= 12897 12898
spec 85 247 7080
spec 12899 12370 12900
* 6807 12370
* 7151 12412
* 1 12412
= 12903 12904
spec 9834 1 9835
refl 12902
law 12907
subst 12905 6807 7084 12906 12908
= 1 12903
spec 9863 1 9864
spec 7154 12370 12911
subst 12910 12902 12827 12912 12908
subst 12836 12902 12896 12909 12913
subst 12836 12896 12838 12901 12914
subst 12836 12838 12369 12895 12915
refl 12833
law 12917
subst 12835 12827 12369 12916 12918
+ 1 12830
= 12831 12920
= 12829 1
* 247 3012
* 1 12923
* 553 2928
* 5 12925
= 12926 59
= 12925 1
* 5 12857
* 17 12859
= 12930 70
refl 12929
law 12932
subst 12931 12857 2942 12862 12933
* 7072 112
spec 9844 112 9845
* 7105 112
* 9847 127
= 12938 7070
refl 12937
law 12940
subst 12939 7105 7072 9851 12941
= 1 12938
spec 9858 112 9865
subst 12943 12937 12923 12944 12941
subst 12928 12937 12935 12942 12945
subst 12928 12935 12929 12936 12946
subst 12928 12929 12364 12934 12947
refl 12924
law 12949
subst 12927 12923 12364 12948 12950
* 7084 3012
spec 12899 3012 12900
* 6807 3012
* 7151 2928
* 1 2928
= 12955 12956
refl 12954
law 12958
subst 12957 6807 7084 12906 12959
= 1 12955
spec 7154 3012 12911
subst 12961 12954 12826 12962 12959
subst 12922 12954 12952 12960 12963
subst 12922 12952 12924 12953 12964
subst 12922 12924 12365 12951 12965
refl 12828
law 12967
subst 12921 12826 12365 12966 12968
subst 12832 12833 12761 12919 12969
* 553 12434
+ 12829 9814
= 12971 12972
* 590 8
+ 9859 9813
= 12974 12975
all 12976
spec 74 247 3007
spec 12977 12363 12978
spec 12973 12371 12979
subst 12825 12828 12761 12970 12980
refl 12822
law 12982
subst 12824 12816 12761 12981 12983
+ 1 12819
= 12820 12985
= 12818 1
* 51 12363
* 51 12371
+ 12988 12989
* 51 12405
* 51 12413
+ 12991 12992
= 12993 1
+ 12363 12989
+ 12405 12992
= 12996 12434
spec 56 12371 3007
refl 12995
law 12999
subst 12997 12989 12371 12998 13000
+ 1 12992
= 12993 13002
spec 56 12363 3007
refl 12990
law 13005
subst 13003 12988 12363 13004 13006
subst 12994 12995 12756 13001 13007
* 51 12434
+ 12991 55
= 13009 13010
* 51 8
+ 456 55
= 13012 13013
all 13014
spec 74 51 3007
spec 13015 12363 13016
spec 13011 12371 13017
subst 12987 12990 12756 13008 13018
refl 12817
law 13020
subst 12986 12815 12756 13019 13021
subst 12821 12822 12762 12984 13022
spec 11972 12756 11973
subst 12760 12817 12762 13023 13024
subst 12760 12762 12391 12814 13025
* 4788 11767
* 11494 11774
= 13028 11970
= 11774 1
* 1 10465
+ 64 13031
* 13032 112
* 5 10467
+ 7076 13034
* 13035 127
= 13036 1
* 64 112
* 13031 112
+ 13038 13039
* 7076 127
* 13034 127
+ 13041 13042
= 13043 1
+ 12363 13039
+ 12405 13042
= 13046 12434
= 13042 1
* 10465 112
* 1 13049
* 10467 127
* 5 13051
= 13052 59
= 13051 1
* 5 9830
* 590 127
* 17 13056
= 13057 70
spec 10459 112 10460
refl 13055
law 13060
subst 13058 9830 11828 13059 13061
spec 10470 112 10471
subst 13054 13055 12370 13062 13063
refl 13050
law 13065
subst 13053 13049 12370 13064 13066
* 13034 1
* 5 10468
= 13068 13069
spec 85 10465 7080
spec 13070 112 13071
subst 13048 13050 12371 13067 13072
refl 13045
law 13074
subst 13047 13039 12371 13073 13075
+ 1 13042
= 13043 13077
spec 7079 112 7081
refl 13040
law 13080
subst 13078 13038 12363 13079 13081
subst 13044 13045 12756 13076 13082
* 13035 1
+ 7077 13068
= 13084 13085
+ 9827 5
* 13087 1
+ 9881 59
= 13088 13089
all 13090
spec 80 64 3007
spec 13091 13031 13092
spec 13086 112 13093
subst 13037 13040 12756 13083 13094
= 11774 7070
= 11773 1
+ 5 10465
* 13098 1
+ 17 10467
* 13100 5
= 13101 1
+ 59 12897
* 10467 5
+ 69 13104
= 13105 1
+ 64 12897
+ 7076 13104
+ 7076 1
= 13108 13109
= 13104 1
* 5 9833
* 5 590
* 17 13113
= 13114 1
* 64 553
spec 7079 553 7081
* 69 590
= 13118 10445
refl 2501
law 13120
subst 13119 59 64 7089 13121
= 1 13118
spec 84 553 7099
subst 13123 2501 13112 13124 13121
subst 13115 2501 13116 13122 13125
subst 13115 13116 13031 13117 13126
* 17 9859
= 13128 70
spec 10459 1 10460
refl 12898
law 13131
subst 13129 9814 9833 13130 13132
spec 10470 1 10471
subst 13111 12898 13112 13133 13134
subst 13111 13112 13031 13127 13135
refl 13107
law 13137
subst 13110 12897 13031 13136 13138
+ 1 13104
= 13105 13140
refl 13103
law 13142
subst 13141 59 64 7089 13143
subst 13106 13107 13032 13139 13144
* 13100 1
+ 70 10468
= 13146 13147
* 135 1
+ 696 59
= 13149 13150
all 13151
spec 80 5 3007
spec 13152 10465 13153
spec 13148 1 13154
subst 13102 13103 13032 13145 13155
= 11773 64
= 10662 1
* 11494 5
* 11557 17
= 13160 1
+ 456 7151
+ 11804 10474
= 13163 1
+ 5 7151
+ 17 10474
= 13166 25
refl 13165
law 13168
subst 13167 7151 10465 10477 13169
+ 1 10474
= 13163 13171
spec 56 5 3007
refl 13162
law 13174
subst 13172 456 5 13173 13175
subst 13164 13165 13098 13170 13176
spec 12006 5 12007
subst 13161 13162 13098 13177 13178
= 10662 7086
refl 1153
law 13181
subst 13180 554 11494 11594 13182
subst 13158 13159 13098 13179 13183
refl 11766
law 13185
subst 13157 1153 13098 13184 13186
subst 13097 13099 13032 13156 13187
subst 13096 11766 13032 13188 12358
subst 13030 13033 12756 13095 13189
refl 13027
law 13191
subst 13029 11767 12756 13190 13192
* 1 11774
= 11775 13194
refl 11768
law 13196
subst 13195 248 4788 11650 13197
subst 12755 13027 12757 13193 13198
subst 12755 12757 12391 13026 13199
refl 12752
law 13201
subst 12754 11768 12391 13200 13202
+ 1 11775
= 11776 13204
= 11772 1
+ 7067 12374
* 11494 13207
+ 9823 12394
* 11557 13209
= 13210 1
+ 13207 12381
+ 13209 1
+ 9823 12526
= 13213 13214
spec 12746 12374 12747
spec 13215 12381 13216
* 51 13207
* 553 13207
+ 13218 13219
* 51 13209
* 590 13209
+ 13221 13222
= 13223 1
+ 13207 13219
+ 13209 13222
= 13226 13213
= 13222 1
+ 12380 12377
spec 12668 12377 12669
* 553 7067
* 553 12374
+ 13231 13232
* 590 9823
* 590 12394
+ 13234 13235
= 13236 1
+ 12380 13232
+ 12401 13235
= 13239 12666
= 13235 1
* 553 12373
* 1 13242
* 590 12393
* 5 13244
= 13245 59
= 13244 1
* 553 12372
* 5 13248
* 590 12366
* 17 13250
= 13251 70
= 13250 1
* 553 247
* 127 13254
* 590 553
* 247 13256
= 13257 6807
spec 10459 247 10460
refl 13255
law 13260
subst 13258 13254 12366 13259 13261
* 12378 247
* 12399 1
* 247 9813
= 13264 13265
spec 7155 553 7156
spec 13266 247 13267
* 12859 247
* 590 247
* 13270 553
= 13271 9833
spec 10459 127 10460
refl 13269
law 13274
subst 13272 12859 12378 13273 13275
= 1 13271
* 13270 1
* 590 6807
= 13278 13279
spec 10489 127 10490
spec 13280 247 13281
subst 13277 13269 13248 13282 13275
subst 13253 13269 13263 13276 13283
subst 13253 13263 13255 13268 13284
subst 13253 13255 12375 13262 13285
refl 13249
law 13287
subst 13252 13248 12375 13286 13288
* 10465 12372
spec 10470 12372 10471
* 7151 12372
* 10474 12366
* 1 12366
= 13293 13294
refl 13292
law 13296
subst 13295 7151 10465 10477 13297
= 1 13293
spec 10484 12372 10491
subst 13299 13292 13242 13300 13297
subst 13247 13292 13290 13298 13301
subst 13247 13290 13249 13291 13302
subst 13247 13249 12376 13289 13303
refl 13243
law 13305
subst 13246 13242 12376 13304 13306
* 9833 12373
* 13113 1
* 5 9813
= 13309 13310
spec 85 553 7080
spec 13311 12373 13312
* 9814 12373
* 9859 12393
* 1 12393
= 13315 13316
refl 13314
law 13318
subst 13317 9814 9833 13130 13319
= 1 13315
spec 10489 1 10490
spec 9862 12373 13322
subst 13321 13314 13232 13323 13319
subst 13241 13314 13308 13320 13324
subst 13241 13308 13243 13313 13325
subst 13241 13243 12377 13307 13326
refl 13238
law 13328
subst 13240 13232 12377 13327 13329
+ 1 13235
= 13236 13331
= 13234 1
* 553 6249
* 1 13334
* 590 6808
* 5 13336
= 13337 59
= 13336 1
* 5 12859
* 17 13270
= 13341 70
refl 13340
law 13343
subst 13342 12859 12378 13273 13344
* 10465 127
spec 10470 127 10471
* 7151 127
* 10474 247
= 13349 7084
refl 13348
law 13351
subst 13350 7151 10465 10477 13352
= 1 13349
spec 10484 127 10491
subst 13354 13348 13334 13355 13352
subst 13339 13348 13346 13353 13356
subst 13339 13346 13340 13347 13357
subst 13339 13340 12379 13345 13358
refl 13335
law 13360
subst 13338 13334 12379 13359 13361
* 9833 6249
spec 13311 6249 13312
* 9814 6249
* 9859 6808
* 1 6808
= 13366 13367
refl 13365
law 13369
subst 13368 9814 9833 13130 13370
= 1 13366
spec 9862 6249 13322
subst 13372 13365 13231 13373 13370
subst 13333 13365 13363 13371 13374
subst 13333 13363 13335 13364 13375
subst 13333 13335 12380 13362 13376
refl 13233
law 13378
subst 13332 13231 12380 13377 13379
subst 13237 13238 13229 13330 13380
* 590 12452
+ 13234 9813
= 13382 13383
* 968 8
* 968 1
+ 10485 13386
= 13385 13387
all 13388
spec 74 553 3007
spec 13389 7067 13390
spec 13384 12374 13391
subst 13228 13233 13229 13381 13392
subst 13228 13229 12381 13230 13393
refl 13225
law 13395
subst 13227 13219 12381 13394 13396
+ 1 13222
= 13223 13398
= 13221 1
* 51 7067
* 51 12374
+ 13401 13402
* 51 9823
* 51 12394
+ 13404 13405
= 13406 1
+ 7067 13402
+ 9823 13405
= 13409 12452
spec 56 12374 3007
refl 13408
law 13412
subst 13410 13402 12374 13411 13413
+ 1 13405
= 13406 13415
spec 56 7067 3007
refl 13403
law 13418
subst 13416 13401 7067 13417 13419
subst 13407 13408 13207 13414 13420
* 51 12452
+ 13404 55
= 13422 13423
spec 13015 7067 13016
spec 13424 12374 13425
subst 13400 13403 13207 13421 13426
refl 13220
law 13428
subst 13399 13218 13207 13427 13429
subst 13224 13225 13212 13397 13430
spec 12006 13207 12007
subst 13211 13220 13212 13431 13432
subst 13211 13212 12383 13217 13433
* 11494 11764
* 11557 11771
= 13436 12004
= 11771 1
* 1 7072
+ 64 13439
* 13440 127
+ 7076 10441
* 13442 247
= 13443 1
* 13439 127
+ 7075 13445
* 10441 247
+ 9880 13447
= 13448 1
+ 7067 13445
+ 9823 13447
= 13451 12452
= 13447 1
* 7072 127
* 1 13454
* 9841 247
* 5 13456
= 13457 59
= 13456 1
* 5 6247
* 17 13254
= 13461 70
spec 9834 127 9835
refl 13460
law 13464
subst 13462 6247 12372 13463 13465
spec 9844 127 9845
subst 13459 13460 12373 13466 13467
refl 13455
law 13469
subst 13458 13454 12373 13468 13470
* 10441 1
* 5 9842
= 13472 13473
spec 85 7072 7080
spec 13474 127 13475
subst 13453 13455 12374 13471 13476
refl 13450
law 13478
subst 13452 13445 12374 13477 13479
+ 1 13447
= 13448 13481
refl 13446
law 13483
subst 13482 7075 7067 7082 13484
subst 13449 13450 13207 13480 13485
* 13442 1
+ 7077 13472
= 13487 13488
spec 13091 13439 13092
spec 13489 127 13490
subst 13444 13446 13207 13486 13491
= 11771 7084
= 11770 1
+ 1 7084
* 5 13495
* 17 13098
= 13497 1
* 5 7084
+ 59 13499
* 17 10465
+ 69 13501
= 13502 1
+ 64 13499
+ 7076 13501
= 13505 13109
= 13501 1
* 64 247
spec 7079 247 7081
= 9818 9833
refl 1622
law 13511
subst 13510 59 64 7089 13512
= 1 9818
spec 84 247 7099
subst 13514 1622 13499 13515 13512
subst 13507 1622 13508 13513 13516
subst 13507 13508 13439 13509 13517
refl 13504
law 13519
subst 13506 13499 13439 13518 13520
+ 1 13501
= 13502 13522
refl 13500
law 13524
subst 13523 59 64 7089 13525
subst 13503 13504 13440 13521 13526
* 112 8
+ 148 696
= 13528 13529
all 13530
spec 74 5 3007
spec 13531 1 13532
spec 72 7084 13533
subst 13498 13500 13440 13527 13534
= 11770 70
= 1153 1
* 4788 1
= 13159 1
+ 55 6807
= 13162 1
+ 1 6807
= 13165 8
refl 13542
law 13544
subst 13543 6807 7084 12906 13545
+ 1 7151
= 13162 13547
spec 56 1 3007
refl 13540
law 13550
subst 13548 55 1 13549 13551
subst 13541 13542 13495 13546 13552
spec 11972 1 11973
subst 13539 13540 13495 13553 13554
= 1153 64
refl 10659
law 13557
subst 13556 248 4788 11650 13558
subst 13537 13538 13495 13555 13559
refl 11763
law 13561
subst 13536 10659 13495 13560 13562
subst 13494 13496 13440 13535 13563
subst 13493 11763 13440 13564 12105
subst 13438 13441 13207 13492 13565
refl 13435
law 13567
subst 13437 11764 13207 13566 13568
* 1 11771
= 11772 13570
refl 11765
law 13572
subst 13571 554 11494 11594 13573
subst 13206 13435 13208 13569 13574
subst 13206 13208 12383 13434 13575
refl 11769
law 13577
subst 13205 11765 12383 13576 13578
subst 11777 12752 12392 13203 13579
subst 11777 12392 12387 12751 13580
subst 12388 11769 12387 13581 13578
* 5 12366
* 1 13583
+ 13584 13031
+ 13439 13585
+ 64 13586
* 13587 3869
* 17 12395
* 5 13589
+ 13590 13034
+ 10441 13591
+ 7076 13592
* 13593 3884
= 13594 1
+ 12363 7067
+ 13596 12421
+ 12405 9823
+ 13598 12426
= 13599 1
+ 13598 1
= 13601 12486
spec 12810 7067 12811
spec 13602 12421 13603
subst 13600 12431 12387 12484 13604
* 64 3869
* 13586 3869
+ 13606 13607
* 7076 3884
* 13592 3884
+ 13609 13610
= 13611 1
+ 13596 13607
+ 13598 13610
= 13614 13601
= 13610 1
+ 12365 12374
+ 13617 12498
+ 12407 12394
+ 13619 12503
= 13620 1
+ 13619 1
= 13622 12552
* 112 12399
* 17 13624
+ 13625 5
+ 13626 1
+ 13625 8
= 13627 13628
all 13629
spec 23 12365 3007
spec 13630 12374 13631
spec 13623 12498 13632
subst 13621 12515 12421 12550 13633
* 13439 3869
* 13585 3869
+ 13635 13636
* 10441 3884
* 13591 3884
+ 13638 13639
= 13640 1
+ 13617 13636
+ 13619 13639
= 13643 13622
= 13639 1
+ 12369 12377
+ 13646 12572
+ 12410 12398
+ 13648 12577
= 13649 1
+ 13648 1
= 13651 12620
* 247 12604
* 112 13653
* 17 13654
+ 13655 5
+ 13656 1
+ 13655 8
= 13657 13658
all 13659
spec 23 12369 3007
spec 13660 12377 13661
spec 13652 12572 13662
subst 13650 12596 12498 12618 13663
* 13584 3869
* 13031 3869
+ 13665 13666
* 13590 3884
* 13034 3884
+ 13668 13669
= 13670 1
+ 13646 13666
+ 13648 13669
= 13673 13651
= 13669 1
* 13031 127
+ 13039 13676
* 13034 247
+ 13042 13678
= 13679 1
+ 12371 13676
+ 12413 13678
= 13682 12450
= 13678 1
* 1 13346
* 10467 247
* 5 13686
= 13687 59
= 13686 1
subst 13689 13340 12379 13345 13347
refl 13685
law 13691
subst 13688 13346 12379 13690 13692
spec 13070 127 13071
subst 13684 13685 12380 13693 13694
refl 13681
law 13696
subst 13683 13676 12380 13695 13697
+ 1 13678
= 13679 13699
refl 13677
law 13701
subst 13700 13039 12371 13073 13702
subst 13680 13681 12572 13698 13703
* 13034 128
+ 13042 13068
= 13705 13706
* 112 968
* 17 13708
* 13709 8
* 13709 5
* 13709 1
+ 13711 13712
= 13710 13713
all 13714
spec 74 13031 3007
spec 13715 112 13716
spec 13707 127 13717
subst 13675 13677 12572 13704 13718
refl 13672
law 13720
subst 13674 13666 12572 13719 13721
+ 1 13669
= 13670 13723
= 13668 1
* 13584 112
* 13584 127
+ 13726 13727
* 13590 127
* 13590 247
+ 13729 13730
= 13731 1
+ 12369 13727
+ 12410 13730
= 13734 12448
= 13730 1
* 13583 127
* 1 13737
* 13589 247
* 5 13739
= 13740 59
= 13739 1
* 12366 127
* 5 13743
* 12395 247
* 17 13745
= 13746 70
= 13745 1
* 247 12378
* 553 12399
= 13750 1
* 12372 553
* 12366 1
* 247 9814
= 13753 13754
spec 7155 247 7156
spec 13755 553 13756
* 6247 553
* 13254 590
= 13759 10445
refl 13758
law 13761
subst 13760 6247 12372 13463 13762
= 1 13759
* 13254 1
* 553 6807
= 13765 13766
spec 9863 127 9864
spec 13767 553 13768
subst 13764 13758 13749 13769 13762
subst 13751 13758 13752 13763 13770
subst 13751 13752 12375 13757 13771
* 247 12859
* 553 13270
= 13774 9814
refl 13773
law 13776
subst 13775 12859 12378 13273 13777
* 12395 1
* 553 9813
= 13779 13780
spec 9863 553 9864
spec 13781 127 13782
subst 13748 13773 13749 13778 13783
subst 13748 13749 12375 13772 13784
refl 13744
law 13786
subst 13747 13743 12375 13785 13787
* 13589 1
* 17 13779
= 13789 13790
spec 7097 12366 7098
spec 13791 127 13792
subst 13742 13744 12376 13788 13793
refl 13738
law 13795
subst 13741 13737 12376 13794 13796
* 13590 1
* 5 13789
= 13798 13799
spec 85 13583 7080
spec 13800 127 13801
subst 13736 13738 12377 13797 13802
refl 13733
law 13804
subst 13735 13727 12377 13803 13805
+ 1 13730
= 13731 13807
= 13729 1
* 13583 112
* 1 13810
* 13589 127
* 5 13812
= 13813 59
= 13812 1
* 12366 112
* 5 13816
* 12395 127
* 17 13818
= 13819 70
= 13818 1
* 247 9830
* 553 13056
= 13823 9814
refl 13822
law 13825
subst 13824 9830 11828 13059 13826
spec 13781 112 13782
subst 13821 13822 12843 13827 13828
subst 13821 12843 12367 12874 13829
refl 13817
law 13831
subst 13820 13816 12367 13830 13832
spec 13791 112 13792
subst 13815 13817 12368 13833 13834
refl 13811
law 13836
subst 13814 13810 12368 13835 13837
spec 13800 112 13801
subst 13809 13811 12369 13838 13839
refl 13728
law 13841
subst 13808 13726 12369 13840 13842
subst 13732 13733 13646 13806 13843
* 13590 128
+ 13729 13798
= 13845 13846
* 112 12604
* 17 13848
* 13849 8
* 13849 5
* 13849 1
+ 13851 13852
= 13850 13853
all 13854
spec 74 13584 3007
spec 13855 112 13856
spec 13847 127 13857
subst 13725 13728 13646 13844 13858
refl 13667
law 13860
subst 13724 13665 13646 13859 13861
subst 13671 13672 13647 13722 13862
* 13591 1
+ 13798 13068
= 13864 13865
+ 13849 5
* 13867 1
+ 13852 59
= 13868 13869
all 13870
spec 80 13584 3007
spec 13871 13031 13872
spec 13866 3869 13873
subst 13645 13667 13647 13863 13874
subst 13645 13647 12498 13664 13875
refl 13642
law 13877
subst 13644 13636 12498 13876 13878
+ 1 13639
= 13640 13880
= 13638 1
* 13439 112
+ 13883 13445
* 10441 127
+ 13885 13447
= 13886 1
+ 12365 13445
+ 12407 13447
= 13889 12441
refl 13888
law 13891
subst 13890 13445 12374 13477 13892
= 13886 13481
= 13885 1
* 1 12935
* 9841 127
* 5 13897
= 13898 59
= 13897 1
subst 13900 12929 12364 12934 12936
refl 13896
law 13902
subst 13899 12935 12364 13901 13903
spec 13474 112 13475
subst 13895 13896 12365 13904 13905
refl 13884
law 13907
subst 13894 13883 12365 13906 13908
subst 13887 13888 13617 13893 13909
* 10441 128
+ 13885 13472
= 13911 13912
* 17 11897
* 13914 8
* 13914 5
* 13914 1
+ 13916 13917
= 13915 13918
all 13919
spec 74 13439 3007
spec 13920 112 13921
spec 13913 127 13922
subst 13882 13884 13617 13910 13923
refl 13637
law 13925
subst 13881 13635 13617 13924 13926
subst 13641 13642 13618 13879 13927
* 13592 1
+ 13472 13864
= 13929 13930
+ 13914 5
* 13932 1
+ 13917 59
= 13933 13934
all 13935
spec 80 13439 3007
spec 13936 13585 13937
spec 13931 3869 13938
subst 13616 13637 13618 13928 13939
subst 13616 13618 12421 13634 13940
refl 13613
law 13942
subst 13615 13607 12421 13941 13943
+ 1 13610
= 13611 13945
= 13609 1
+ 13038 7075
+ 13041 9880
= 13949 1
+ 12363 7075
+ 12405 9880
= 13952 12434
refl 13951
law 13954
subst 13953 7075 7067 7082 13955
+ 1 9880
= 13949 13957
refl 13948
law 13959
subst 13958 13038 12363 13079 13960
subst 13950 13951 13596 13956 13961
* 7076 128
+ 13041 7077
= 13963 13964
* 9827 8
* 9827 5
+ 13967 9881
= 13966 13968
all 13969
spec 74 64 3007
spec 13970 112 13971
spec 13965 127 13972
subst 13947 13948 13596 13962 13973
refl 13608
law 13975
subst 13946 13606 13596 13974 13976
subst 13612 13613 13597 13944 13977
* 13593 1
+ 7077 13929
= 13979 13980
spec 13091 13586 13092
spec 13981 3869 13982
subst 13595 13608 13597 13978 13983
subst 13595 13597 12387 13605 13984
* 13587 1072
* 13593 1769
= 13987 13979
refl 13986
law 13989
subst 13988 1072 3869 4506 13990
* 1 1769
= 11761 13992
= 11760 1
* 13098 13495
* 13100 13098
= 13996 1
+ 13440 13585
+ 13442 1
+ 10441 1
+ 7076 14000
= 13999 14001
+ 13087 1
+ 9827 8
= 14003 14004
all 14005
spec 23 64 3007
spec 14006 13439 14007
spec 14002 13585 14008
* 10465 13495
+ 13496 14010
* 10467 13098
+ 13497 14012
= 14013 1
+ 13440 14010
+ 13442 14012
= 14016 13999
= 14012 1
+ 13031 13584
+ 13034 1
+ 1 13034
= 14020 14021
spec 15 13031 3007
spec 14022 13584 14023
* 10465 7084
+ 12897 14025
* 10467 10465
+ 13104 14027
= 14028 1
+ 13031 14025
+ 13034 14027
= 14031 14020
= 14027 1
* 5 13294
* 5 12395
* 17 14035
= 14036 1
* 64 12366
spec 7079 12366 7081
* 59 12366
* 69 12395
* 1 12395
= 14041 14042
refl 14040
law 14044
subst 14043 59 64 7089 14045
= 1 14041
spec 84 12366 7099
subst 14047 14040 14034 14048 14045
subst 14037 14040 14038 14046 14049
subst 14037 14038 13584 14039 14050
* 553 7084
* 5 14052
* 590 10465
* 17 14054
= 14055 70
= 14054 1
* 1 13254
* 5 13256
= 14059 59
refl 14058
law 14061
subst 14060 13254 12366 13259 14062
* 9833 247
spec 13311 247 13312
* 9814 247
* 9859 553
= 14067 9833
refl 14066
law 14069
subst 14068 9814 9833 13130 14070
= 1 14067
spec 9862 247 13322
subst 14072 14066 14052 14073 14070
subst 14057 14066 14064 14071 14074
subst 14057 14064 14058 14065 14075
subst 14057 14058 13294 14063 14076
refl 14053
law 14078
subst 14056 14052 13294 14077 14079
spec 10470 7084 10471
subst 14033 14053 14034 14080 14081
subst 14033 14034 13584 14051 14082
refl 14030
law 14084
subst 14032 14025 13584 14083 14085
+ 1 14027
= 14028 14087
refl 14026
law 14089
subst 14088 12897 13031 13136 14090
subst 14029 14030 14019 14086 14091
* 10467 8
+ 13104 10468
= 14093 14094
* 13708 8
* 13708 5
* 13708 1
+ 14097 14098
= 14096 14099
all 14100
spec 74 10465 3007
spec 14101 1 14102
spec 14095 7084 14103
subst 14018 14026 14019 14092 14104
subst 14018 14019 13585 14024 14105
refl 14015
law 14107
subst 14017 14010 13585 14106 14108
+ 1 14012
= 14013 14110
refl 14011
law 14112
subst 14111 13496 13440 13535 14113
subst 14014 14015 13998 14109 14114
spec 13148 13495 13154
subst 13997 14011 13998 14115 14116
subst 13997 13998 13587 14009 14117
* 13098 10659
* 13100 1153
= 14120 13146
refl 14119
law 14122
subst 14121 10659 13495 13560 14123
* 1 1153
= 11760 14125
refl 10660
law 14127
subst 14126 1153 13098 13184 14128
subst 13994 14119 13995 14124 14129
subst 13994 13995 13587 14118 14130
refl 10661
law 14132
subst 13993 10660 13587 14131 14133
subst 11762 13986 13588 13991 14134
subst 11762 13588 12387 13985 14135
subst 11762 12387 11769 13582 14136
subst 11762 11769 10662 12362 14137
mp 10663 11759 14138
mp 10658 3007 14139
intro 14140
gen 14141
mp 6180 6181 14142
intro 14143
dne 14144
mp 10627 3007 14145
intro 14146
gen 14147
mp 6180 6181 14148
intro 14149
dne 14150
mp 10595 3007 14151
intro 14152
gen 14153
mp 6180 6181 14154
intro 14155
dne 14156
intro 14157
intro 14158
intro 14159
gen 14160
gen 14161
gen 14162
gen 14163
gen 14164
mp 1807 10570 14165
intro 14166
mp 1391 3007 3007
intro 14168
intro 14169
mp 1393 3007 14170
intro 14171
dne 14172
spec 1286 112 3007
mp 1214 14174 3007
intro 14175
mp 1288 14173 14176
= 7083 112
= 9821 127
* 274 590
= 14180 247
* 6247 968
= 14182 553
* 13254 1001
= 14184 1
= 1 590
= 6185 1302
imp 14187 89
all 14188
imp 14189 89
+ 1307 1001
= 17 14191
imp 14192 89
all 14193
imp 14194 89
imp 14195 89
imp 14190 14196
imp 14197 89
imp 14198 89
imp 1298 14199
imp 14200 89
imp 14201 89
imp 470 14202
imp 14203 89
imp 14204 89
all 14205
imp 14206 89
imp 14207 89
all 14208
imp 14209 89
= 6339 2281
imp 14211 89
all 14212
imp 14213 89
+ 2286 1074
= 17 14215
imp 14216 89
all 14217
imp 14218 89
imp 14219 89
imp 14214 14220
imp 14221 89
imp 14222 89
imp 2278 14223
imp 14224 89
imp 14225 89
imp 470 14226
imp 14227 89
imp 14228 89
all 14229
imp 14230 89
imp 14231 89
all 14232
imp 14233 89
= 269 2281
imp 14235 89
all 14236
imp 14237 89
+ 2286 112
= 17 14239
imp 14240 89
all 14241
imp 14242 89
imp 14243 89
imp 14238 14244
imp 14245 89
imp 14246 89
imp 2278 14247
imp 14248 89
imp 14249 89
imp 470 14250
imp 14251 89
imp 14252 89
all 14253
imp 14254 89
imp 14255 89
all 14256
imp 14257 89
= 590 1
imp 14258 14259
imp 14234 14260
= 269 3232
imp 14262 89
all 14263
imp 14264 89
+ 3237 112
= 17 14266
imp 14267 89
all 14268
imp 14269 89
imp 14270 89
imp 14265 14271
imp 14272 89
imp 14273 89
imp 3229 14274
imp 14275 89
imp 14276 89
imp 470 14277
imp 14278 89
imp 14279 89
all 14280
imp 14281 89
imp 14282 89
all 14283
imp 14284 89
imp 14285 104
imp 3257 14286
all 14287
spec 1525 1074 3007
spec 14288 553 14289
spec 14261 17 14290
mp 14210 14291 3007
mp 1327 14292 3007
refl 553
law 14294
subst 14186 553 17 14293 14295
* 7084 1001
= 14297 112
= 1 553
= 2258 1339
imp 14300 89
all 14301
imp 14302 89
+ 1344 968
= 17 14304
imp 14305 89
all 14306
imp 14307 89
imp 14308 89
imp 14303 14309
imp 14310 89
imp 14311 89
imp 1335 14312
imp 14313 89
imp 14314 89
imp 470 14315
imp 14316 89
imp 14317 89
all 14318
imp 14319 89
imp 14320 89
all 14321
imp 14322 89
= 269 1302
imp 14324 89
all 14325
imp 14326 89
+ 1307 112
= 17 14328
imp 14329 89
all 14330
imp 14331 89
imp 14332 89
imp 14327 14333
imp 14334 89
imp 14335 89
imp 1298 14336
imp 14337 89
imp 14338 89
imp 470 14339
imp 14340 89
imp 14341 89
all 14342
imp 14343 89
imp 14344 89
all 14345
imp 14346 89
= 553 1
imp 14347 14348
imp 14210 14349
imp 14258 104
imp 3150 14351
all 14352
spec 1525 1001 3007
spec 14353 247 14354
spec 14350 5 14355
mp 14323 14356 3007
mp 1364 14357 3007
refl 247
law 14359
subst 14299 247 5 14358 14360
* 70 1001
= 14362 112
= 1 247
= 1277 1596
imp 14365 89
all 14366
imp 14367 89
+ 1601 590
= 17 14369
imp 14370 89
all 14371
imp 14372 89
imp 14373 89
imp 14368 14374
imp 14375 89
imp 14376 89
imp 1593 14377
imp 14378 89
imp 14379 89
imp 470 14380
imp 14381 89
imp 14382 89
all 14383
imp 14384 89
imp 14385 89
all 14386
imp 14387 89
= 2258 1561
imp 14389 89
all 14390
imp 14391 89
+ 1566 968
= 17 14393
imp 14394 89
all 14395
imp 14396 89
imp 14397 89
imp 14392 14398
imp 14399 89
imp 14400 89
imp 1558 14401
imp 14402 89
imp 14403 89
imp 470 14404
imp 14405 89
imp 14406 89
all 14407
imp 14408 89
imp 14409 89
all 14410
imp 14411 89
imp 6511 5307
imp 14412 14413
= 269 1339
imp 14415 89
all 14416
imp 14417 89
+ 1344 112
= 17 14419
imp 14420 89
all 14421
imp 14422 89
imp 14423 89
imp 14418 14424
imp 14425 89
imp 14426 89
imp 1335 14427
imp 14428 89
imp 14429 89
imp 470 14430
imp 14431 89
imp 14432 89
all 14433
imp 14434 89
imp 14435 89
all 14436
imp 14437 89
imp 14438 104
imp 1364 14439
all 14440
spec 1525 590 3007
spec 14441 127 14442
spec 14414 1 14443
mp 14388 14444 3007
imp 884 494
all 14446
all 14447
* 268 5
s 14449
= 246 14450
imp 14451 89
all 14452
imp 14453 89
* 1 14450
+ 14455 127
= 17 14456
imp 14457 89
all 14458
imp 14459 89
imp 14460 89
imp 14454 14461
imp 14462 89
imp 14463 89
imp 14448 14464
imp 14465 89
imp 14466 89
imp 470 14467
imp 14468 89
imp 14469 89
all 14470
imp 14471 89
imp 14472 89
all 14473
imp 14474 89
+ 1001 590
= 1289 14476
+ 1 968
= 4807 14478
= 127 968
imp 14479 14480
= 4503 13
= 247 5
imp 14482 14483
all 14484
spec 46 112 3007
spec 14485 590 14486
spec 14481 1001 14487
= 5045 1
+ 1074 968
= 1 14490
refl 14476
law 14492
subst 14491 14476 1074 3007 14493
subst 14489 1074 14476 14494 3007
mp 14477 14488 14495
subst 14475 112 590 14496 3007
mp 5335 14445 14497
refl 127
law 14499
subst 14364 127 1 14498 14500
subst 14363 1 127 14501 3007
subst 14298 5 247 14361 14502
subst 14185 17 553 14296 14503
intro 14504
mp 1366 3007 3007
intro 14506
intro 14507
mp 1368 3007 14508
intro 14509
dne 14510
mp 1366 14505 14511
intro 14512
mp 1179 3007 3007
intro 14514
intro 14515
mp 1368 3007 14516
intro 14517
dne 14518
mp 1179 14513 14519
intro 14520
mp 1369 3007 3007
intro 14522
intro 14523
mp 1371 3007 14524
intro 14525
dne 14526
mp 1369 14521 14527
intro 14528
mp 1364 3007 3007
intro 14530
intro 14531
mp 1371 3007 14532
intro 14533
dne 14534
mp 1364 14529 14535
intro 14536
mp 1372 3007 3007
intro 14538
intro 14539
mp 1374 3007 14540
intro 14541
dne 14542
mp 1372 14537 14543
intro 14544
mp 1327 3007 3007
intro 14546
intro 14547
mp 1374 3007 14548
intro 14549
dne 14550
mp 1327 14545 14551
intro 14552
mp 1375 3007 3007
intro 14554
intro 14555
mp 1377 3007 14556
intro 14557
dne 14558
mp 1375 14553 14559
intro 14560
mp 1290 3007 3007
intro 14562
intro 14563
mp 1377 3007 14564
intro 14565
dne 14566
mp 1290 14561 14567
intro 14568
mp 1378 14569 3007
mp 14183 3007 14570
intro 14571
gen 14572
mp 1380 3007 14573
intro 14574
dne 14575
mp 14181 3007 14576
intro 14577
gen 14578
mp 1383 3007 14579
intro 14580
dne 14581
mp 14179 3007 14582
intro 14583
gen 14584
mp 1386 3007 14585
intro 14586
dne 14587
mp 14178 3007 14588
intro 14589
gen 14590
mp 1389 14177 14591
intro 14592
dne 14593
intro 14594
intro 14595
intro 14596
intro 14597
intro 14598
gen 14599
gen 14600
gen 14601
gen 14602
gen 14603
gen 14604
gen 14605
mp 1538 14167 14606
intro 14607
= 169 1118
imp 14609 89
all 14610
imp 14611 89
imp 14612 494
all 14613
all 14614
* 1726 5
s 14616
= 246 14617
imp 14618 89
all 14619
imp 14620 89
* 1 14617
+ 14622 127
= 17 14623
imp 14624 89
all 14625
imp 14626 89
imp 14627 89
imp 14621 14628
imp 14629 89
imp 14630 89
imp 14615 14631
imp 14632 89
imp 14633 89
imp 470 14634
imp 14635 89
imp 14636 89
all 14637
imp 14638 89
imp 14639 89
all 14640
imp 14641 89
= 269 14617
imp 14643 89
all 14644
imp 14645 89
+ 14622 112
= 17 14647
imp 14648 89
all 14649
imp 14650 89
imp 14651 89
imp 14646 14652
imp 14653 89
imp 14654 89
imp 14615 14655
imp 14656 89
imp 14657 89
imp 470 14658
imp 14659 89
imp 14660 89
all 14661
imp 14662 89
imp 14663 89
all 14664
imp 14665 89
imp 14666 104
imp 14642 14667
all 14668
all 14669
imp 1525 14670
all 14671
imp 521 104
imp 1462 14673
all 14674
all 14675
ind 1525
spec 523 1 3007
mp 521 14678 3007
subst 5349 1 51 14679 5460
spec 523 5 3007
mp 1462 14681 3007
subst 291 51 1 14680 14682
intro 14683
intro 14684
gen 14685
gen 14686
mp 14676 14677 14687
= 17 364
imp 14689 89
imp 1179 14690
imp 14691 89
imp 14692 89
all 14693
= 169 1083
imp 14695 89
all 14696
imp 14697 89
imp 14698 494
all 14699
all 14700
* 7764 5
s 14702
= 269 14703
imp 14704 89
all 14705
imp 14706 89
* 1 14703
+ 14708 112
= 17 14709
imp 14710 89
all 14711
imp 14712 89
imp 14713 89
imp 14707 14714
imp 14715 89
imp 14716 89
imp 14701 14717
imp 14718 89
imp 14719 89
imp 470 14720
imp 14721 89
imp 14722 89
all 14723
imp 14724 89
imp 14725 89
all 14726
imp 14727 89
= 5 256
imp 14729 89
imp 9783 14730
imp 14731 89
imp 14732 89
all 14733
imp 14734 89
imp 14728 14735
spec 634 17 3007
spec 14736 5 14737
mp 14642 14738 3007
= 17 256
imp 14740 89
imp 9783 14741
imp 14742 89
imp 14743 89
all 14744
= 246 14703
imp 14746 89
all 14747
imp 14748 89
+ 14708 127
= 17 14750
imp 14751 89
all 14752
imp 14753 89
imp 14754 89
imp 14749 14755
imp 14756 89
imp 14757 89
imp 14701 14758
imp 14759 89
imp 14760 89
imp 470 14761
imp 14762 89
imp 14763 89
all 14764
imp 14765 89
imp 14766 89
all 14767
imp 14768 89
= 169 1223
imp 14770 89
all 14771
imp 14772 89
imp 14773 494
all 14774
all 14775
* 8121 5
s 14777
= 269 14778
imp 14779 89
all 14780
imp 14781 89
* 1 14778
+ 14783 112
= 17 14784
imp 14785 89
all 14786
imp 14787 89
imp 14788 89
imp 14782 14789
imp 14790 89
imp 14791 89
imp 14776 14792
imp 14793 89
imp 14794 89
imp 470 14795
imp 14796 89
imp 14797 89
all 14798
imp 14799 89
imp 14800 89
all 14801
imp 14802 89
= 5 10659
imp 14804 89
imp 2391 14805
imp 14806 89
imp 14807 89
all 14808
imp 14809 89
imp 14803 14810
spec 634 112 3007
spec 14811 5 14812
mp 14769 14813 3007
= 11779 1
mp 14740 3007 3007
intro 14816
intro 14817
mp 14742 3007 14818
intro 14819
dne 14820
subst 8491 17 256 14821 8493
= 11779 10659
imp 2391 291
imp 1110 14824
imp 3055 104
imp 1900 14826
all 14827
spec 14828 5 3007
spec 14825 1 14829
= 112 253
imp 14831 89
imp 1145 14832
intro 4957
intro 14834
mp 14833 3007 14835
intro 14836
dne 14837
mp 1145 14830 14838
mp 9783 3007 3007
intro 14840
intro 14841
mp 14742 3007 14842
intro 14843
dne 14844
mp 9783 14839 14845
refl 253
law 14847
subst 14823 5 1 14846 14848
subst 14815 256 17 14822 14849
mp 14831 3007 3007
intro 14851
intro 14852
mp 14833 3007 14853
intro 14854
dne 14855
subst 2955 253 17 14850 14856
mp 8468 3007 14857
intro 14858
gen 14859
mp 14745 14814 14860
intro 14861
dne 14862
mp 37 3007 14863
intro 14864
gen 14865
mp 14694 14739 14866
intro 14867
dne 14868
intro 14869
intro 14870
gen 14871
gen 14872
intro 14873
gen 14874
mp 14672 14688 14875
mp 1526 14608 14876
intro 14877
imp 204 89
spec 243 1 3007
spec 242 5 14880
mp 14879 14881 3007
mp 186 3007 14882
intro 14883
dne 14884
intro 14885
gen 14886
gen 14887
mp 1497 14878 14888
intro 14889
imp 474 1411
= 2 17
imp 14892 89
all 14893
imp 14894 89
= 1413 247
imp 1110 1471
imp 14897 89
imp 14898 89
imp 14896 14899
imp 14900 89
imp 14901 89
all 14902
imp 14903 89
imp 14904 89
all 14905
imp 14906 89
imp 14907 89
all 14908
imp 14909 89
imp 14910 89
all 14911
imp 14912 89
imp 14895 14913
imp 14914 89
imp 14891 14915
imp 14916 89
* 55 51
= 14918 1
+ 0 5
= 14920 5
+ 0 17
= 14922 17
= 14918 5
= 269 0
imp 14925 89
all 14926
imp 14927 89
imp 14928 1411
= 2 112
imp 14930 89
all 14931
imp 14932 89
= 1413 553
imp 1250 1471
imp 14935 89
imp 14936 89
imp 14934 14937
imp 14938 89
imp 14939 89
all 14940
imp 14941 89
imp 14942 89
all 14943
imp 14944 89
imp 14945 89
all 14946
imp 14947 89
imp 14948 89
all 14949
imp 14950 89
imp 14933 14951
imp 14952 89
imp 14929 14953
imp 14954 89
imp 14924 14955
imp 624 14956
imp 695 14957
imp 1521 14958
imp 14923 14959
= 1413 112
= 246 0
imp 14962 89
all 14963
imp 14964 89
imp 14965 1411
= 2 127
imp 14967 89
all 14968
imp 14969 89
= 1413 590
imp 1876 1471
imp 14972 89
imp 14973 89
imp 14971 14974
imp 14975 89
imp 14976 89
all 14977
imp 14978 89
imp 14979 89
all 14980
imp 14981 89
imp 14982 89
all 14983
imp 14984 89
imp 14985 89
all 14986
imp 14987 89
imp 14970 14988
imp 14989 89
imp 14966 14990
imp 14991 89
imp 1464 14992
imp 1179 14993
imp 1462 14994
imp 2257 14995
imp 14961 14996
all 14997
+ 0 127
= 14999 127
= 1082 0
imp 15001 89
all 15002
imp 15003 89
imp 15004 1411
= 2 247
imp 15006 89
all 15007
imp 15008 89
= 1413 968
imp 1586 1471
imp 15011 89
imp 15012 89
imp 15010 15013
imp 15014 89
imp 15015 89
all 15016
imp 15017 89
imp 15018 89
all 15019
imp 15020 89
imp 15021 89
all 15022
imp 15023 89
imp 15024 89
all 15025
imp 15026 89
imp 15009 15027
imp 15028 89
imp 15005 15029
imp 15030 89
imp 1464 15031
imp 9783 15032
imp 1462 15033
imp 1438 15034
imp 15000 15035
all 15036
all 15037
= 3341 0
imp 15039 89
all 15040
imp 15041 89
imp 15042 1411
= 2 553
imp 15044 89
all 15045
imp 15046 89
= 1413 1001
imp 3681 1471
imp 15049 89
imp 15050 89
imp 15048 15051
imp 15052 89
imp 15053 89
all 15054
imp 15055 89
imp 15056 89
all 15057
imp 15058 89
imp 15059 89
all 15060
imp 15061 89
imp 15062 89
all 15063
imp 15064 89
imp 15047 15065
imp 15066 89
imp 15043 15067
imp 15068 89
imp 1464 15069
imp 1179 15070
imp 1462 15071
imp 1110 15072
imp 14896 15073
all 15074
all 15075
all 15076
= 1277 0
imp 15078 89
all 15079
imp 15080 89
imp 15081 1282
= 2 590
imp 15083 89
all 15084
imp 15085 89
= 1413 1074
imp 1462 1370
imp 15088 89
imp 15089 89
imp 1327 15090
imp 15091 89
imp 15092 89
imp 15087 15093
imp 15094 89
imp 15095 89
all 15096
imp 15097 89
imp 15098 89
all 15099
imp 15100 89
imp 15101 89
all 15102
imp 15103 89
imp 15104 89
all 15105
imp 15106 89
imp 15086 15107
imp 15108 89
imp 15082 15109
imp 15110 89
imp 1276 15111
imp 1179 15112
imp 1462 15113
imp 1250 15114
imp 14934 15115
all 15116
all 15117
all 15118
all 15119
spec 9702 0 9703
spec 15120 51 15121
spec 15077 5 15122
spec 15038 1 15123
spec 14998 51 15124
spec 14960 1 15125
spec 3 5 3007
mp 14921 15126 15127
mp 680 15128 3007
mp 695 15129 3007
mp 680 15130 3007
* 456 51
= 15132 1
= 15132 52
refl 14918
law 15135
subst 15134 55 1 13549 15136
subst 15133 52 1 9719 15137
mp 14919 15131 15138
mp 14917 3007 15139
intro 15140
gen 15141
mp 1067 9464 15142
intro 15143
dne 15144
gen 15145
mp 1493 14890 15146
intro 15147
spec 181 553 3007
= 2258 5
imp 15150 89
all 15151
imp 15152 89
imp 2602 15153
imp 2262 15154
= 6185 5
imp 15156 89
all 15157
imp 15158 89
imp 108 15159
imp 6189 15160
all 15161
spec 125 554 3007
spec 15162 247 15163
spec 15155 553 15164
mp 1281 15165 3007
mp 1288 15166 14176
mp 9622 15149 15167
intro 15168
dne 15169
intro 15170
mp 1283 3007 15171
+ 968 553
= 15173 1001
imp 3055 5353
imp 15175 89
imp 15176 89
imp 2690 15177
imp 15178 89
imp 15179 89
imp 3681 15180
imp 15181 89
imp 15182 89
imp 15174 15183
imp 15184 89
imp 15185 89
all 15186
imp 15187 89
imp 15188 89
all 15189
imp 15190 89
imp 15191 89
all 15192
imp 15193 89
spec 1388 112 3007
+ 590 247
= 15196 968
= 1277 1561
imp 15198 89
all 15199
imp 15200 89
+ 1566 590
= 17 15202
imp 15203 89
all 15204
imp 15205 89
imp 15206 89
imp 15201 15207
imp 15208 89
imp 15209 89
imp 1558 15210
imp 15211 89
imp 15212 89
imp 470 15213
imp 15214 89
imp 15215 89
all 15216
imp 15217 89
imp 15218 89
all 15219
imp 15220 89
imp 12061 89
imp 2391 15222
imp 15223 89
imp 15224 89
imp 1621 15225
imp 15226 89
imp 15227 89
imp 15221 15228
imp 15229 89
imp 15230 89
imp 15197 15231
imp 15232 89
imp 15233 89
all 15234
imp 15235 89
imp 15236 89
all 15237
imp 15238 89
spec 15192 17 3007
= 8002 590
imp 12053 89
imp 9783 15242
imp 15243 89
imp 15244 89
imp 1250 15245
imp 15246 89
imp 15247 89
imp 3365 15248
imp 15249 89
imp 15250 89
imp 15241 15251
imp 15252 89
imp 15253 89
all 15254
imp 15255 89
spec 15237 5 3007
spec 15254 1 3007
mp 1214 3007 3007
mp 1250 3007 3007
mp 1276 14514 3007
intro 15261
mp 1700 5492 15262
intro 15263
mp 1814 15260 15264
intro 15265
mp 1817 15259 15266
intro 15267
mp 1820 15258 15268
intro 15269
mp 15256 15257 15270
intro 15271
mp 15239 15240 15272
intro 15273
mp 15194 15195 15274
intro 15275
intro 15276
mp 1391 15172 15277
intro 15278
intro 15279
intro 15280
intro 15281
intro 15282
intro 15283
gen 15284
gen 15285
gen 15286
gen 15287
gen 15288
gen 15289
gen 15290
mp 1406 15148 15291
intro 15292
mp 1071 3007 6165
spec 181 5 3007
= 269 5
imp 15296 89
all 15297
imp 15298 89
imp 108 15299
imp 1811 15300
imp 108 8476
imp 7605 15302
all 15303
spec 125 6 3007
spec 15304 1 15305
spec 15301 5 15306
mp 186 15307 3007
mp 204 15308 3007
mp 9468 15295 15309
intro 15310
dne 15311
intro 15312
mp 1206 15294 15313
intro 15314
intro 15315
gen 15316
gen 15317
mp 1212 15293 15318
intro 15319
imp 589 89
all 15321
imp 15322 89
imp 1068 15323
all 15324
imp 521 89
all 15326
imp 15327 89
ind 1068
spec 15326 51 3007
mp 695 15330 3007
intro 15331
mp 15328 15329 15332
imp 14666 89
all 15334
imp 15335 89
spec 15334 58 3007
* 248 112
s 15338
+ 15339 1
= 15340 14617
imp 15341 89
all 15342
imp 15343 89
+ 14622 15338
= 17 15345
imp 15346 89
all 15347
imp 15348 89
imp 15349 89
imp 15344 15350
imp 15351 89
imp 15352 89
imp 14615 15353
imp 15354 89
imp 15355 89
imp 470 15356
imp 15357 89
imp 15358 89
all 15359
imp 15360 89
imp 15361 89
all 15362
imp 15363 89
imp 624 15364
spec 1064 5 3007
spec 15365 1 15366
mp 680 15367 3007
mp 1062 15337 15368
intro 15369
mp 15336 3007 15370
intro 15371
gen 15372
mp 1067 3007 15373
intro 15374
dne 15375
intro 15376
gen 15377
mp 15325 15333 15378
mp 1069 15320 15379
intro 15380
* 248 127
s 15382
+ 15383 1
= 15384 14617
imp 15385 89
all 15386
imp 15387 89
+ 14622 15382
= 17 15389
imp 15390 89
all 15391
imp 15392 89
imp 15393 89
imp 15388 15394
imp 15395 89
imp 15396 89
imp 14615 15397
imp 15398 89
imp 15399 89
imp 470 15400
imp 15401 89
imp 15402 89
all 15403
imp 15404 89
imp 15405 89
all 15406
imp 15407 89
* 554 247
s 15409
+ 15410 1
= 15411 14703
imp 15412 89
all 15413
imp 15414 89
+ 14708 15409
= 17 15416
imp 15417 89
all 15418
imp 15419 89
imp 15420 89
imp 15415 15421
imp 15422 89
imp 15423 89
imp 14701 15424
imp 15425 89
imp 15426 89
imp 470 15427
imp 15428 89
imp 15429 89
all 15430
imp 15431 89
imp 15432 89
all 15433
imp 15434 89
= 7 777
imp 15436 89
all 15437
imp 15438 89
* 1 777
+ 15440 5
= 553 15441
imp 15442 89
all 15443
imp 15444 89
imp 15445 89
imp 15439 15446
imp 15447 89
imp 15448 405
imp 14698 15449
all 15450
all 15451
imp 15452 89
imp 15423 15453
imp 15454 89
imp 15455 89
all 15456
imp 15457 89
imp 15458 89
all 15459
imp 899 405
imp 14773 15461
all 15462
all 15463
imp 15464 89
imp 14791 15465
imp 15466 89
imp 15467 89
all 15468
imp 15469 89
imp 15470 89
all 15471
imp 15472 89
* 268 17
= 1001 970
imp 15475 89
all 15476
imp 15477 89
imp 15478 89
imp 967 15479
imp 15480 89
imp 15481 405
imp 651 15482
all 15483
all 15484
imp 15485 89
imp 668 15486
imp 15487 89
imp 15488 89
all 15489
imp 15490 89
imp 15491 89
all 15492
imp 15493 89
all 15494
all 15495
spec 993 5 3007
spec 15496 1 15497
spec 991 268 15498
spec 15473 15474 15499
* 1118 553
s 15501
+ 15502 1
= 15503 14778
imp 15504 89
all 15505
imp 15506 89
+ 14783 15501
= 17 15508
imp 15509 89
all 15510
imp 15511 89
imp 15512 89
imp 15507 15513
imp 15514 89
imp 15515 89
imp 14776 15516
imp 15517 89
imp 15518 89
imp 470 15519
imp 15520 89
imp 15521 89
all 15522
imp 15523 89
imp 15524 89
all 15525
imp 15526 89
* 1083 590
s 15528
+ 15529 1
= 15530 8373
imp 15531 89
all 15532
imp 15533 89
+ 8378 15528
= 17 15535
imp 15536 89
all 15537
imp 15538 89
imp 15539 89
imp 15534 15540
imp 15541 89
imp 15542 89
imp 8371 15543
imp 15544 89
imp 15545 89
imp 470 15546
imp 15547 89
imp 15548 89
all 15549
imp 15550 89
imp 15551 89
all 15552
imp 15553 89
= 112 463
imp 15555 89
all 15556
imp 15557 89
imp 15558 89
imp 461 15559
imp 15560 89
= 247 398
imp 15562 89
all 15563
imp 15564 89
imp 15565 89
imp 396 15566
imp 15567 89
= 247 486
imp 15569 89
all 15570
imp 15571 89
imp 15572 89
imp 484 15573
imp 15574 89
imp 15568 15575
imp 14773 15576
all 15577
all 15578
= 112 15508
imp 15580 89
all 15581
imp 15582 89
imp 15583 89
imp 15507 15584
imp 15585 89
imp 15586 89
imp 15579 15587
imp 15588 89
imp 15589 89
imp 15561 15590
imp 15591 89
imp 15592 89
all 15593
imp 15594 89
spec 15552 5 3007
spec 15593 1 3007
s 11807
= 455 15598
imp 15599 89
all 15600
imp 15601 89
* 1 15598
+ 15603 51
= 127 15604
imp 15605 89
all 15606
imp 15607 89
imp 15608 89
imp 15602 15609
imp 15610 89
= 231 554
imp 15612 89
all 15613
imp 15614 89
= 231 1118
imp 15616 89
all 15617
imp 15618 89
* 51 127
s 15620
= 7 15621
imp 15622 89
all 15623
imp 15624 89
* 1 15621
+ 15626 5
= 247 15627
imp 15628 89
all 15629
imp 15630 89
imp 15631 89
imp 15625 15632
imp 15633 89
s 11804
= 7 15635
imp 15636 89
all 15637
imp 15638 89
* 1 15635
+ 15640 5
= 112 15641
imp 15642 89
all 15643
imp 15644 89
imp 15645 89
imp 15639 15646
imp 15647 89
imp 15634 15648
imp 15619 15649
spec 15451 0 3007
spec 15650 51 15651
spec 528 247 3007
mp 15615 15652 15653
mp 15611 15654 3007
mp 470 3007 15655
= 5 590
imp 15657 89
* 478 247
s 15659
= 477 15660
imp 15661 89
all 15662
imp 15663 89
* 1 15660
+ 15665 475
= 553 15666
imp 15667 89
all 15668
imp 15669 89
imp 15670 89
imp 15664 15671
imp 15672 89
= 8354 1083
imp 15674 89
all 15675
imp 15676 89
= 7367 1223
imp 15678 89
all 15679
imp 15680 89
* 7366 553
s 15682
= 7 15683
imp 15684 89
all 15685
imp 15686 89
* 1 15683
+ 15688 5
= 590 15689
imp 15690 89
all 15691
imp 15692 89
imp 15693 89
imp 15687 15694
imp 15695 89
* 7366 127
s 15697
= 7 15698
imp 15699 89
all 15700
imp 15701 89
* 1 15698
+ 15703 5
= 247 15704
imp 15705 89
all 15706
imp 15707 89
imp 15708 89
imp 15702 15709
imp 15710 89
imp 15696 15711
imp 15681 15712
imp 977 15448
imp 8368 15714
all 15715
spec 15716 6 3007
spec 15713 58 15717
= 7367 6
imp 15719 89
all 15720
imp 15721 89
imp 15299 15722
spec 175 6 3007
spec 15723 590 15724
mp 1149 15725 3007
mp 15677 15718 15726
= 269 1001
imp 15728 89
all 15729
imp 15730 89
* 268 553
s 15732
= 7 15733
imp 15734 89
all 15735
imp 15736 89
* 1 15733
+ 15738 5
= 590 15739
imp 15740 89
all 15741
imp 15742 89
imp 15743 89
imp 15737 15744
imp 15745 89
+ 14450 1
= 15747 15683
imp 15748 89
all 15749
imp 15750 89
+ 15688 14449
= 590 15752
imp 15753 89
all 15754
imp 15755 89
imp 15756 89
imp 15751 15757
imp 15758 89
imp 15746 15759
imp 15731 15760
* 478 590
s 15762
= 477 15763
imp 15764 89
all 15765
imp 15766 89
* 1 15763
+ 15768 475
= 968 15769
imp 15770 89
all 15771
imp 15772 89
imp 15773 89
imp 15767 15774
imp 15775 89
imp 977 15776
imp 1078 15777
all 15778
spec 15779 5 3007
spec 15761 1 15780
mp 1149 15781 3007
all 15716
imp 1997 1011
all 15784
all 15785
= 269 1223
imp 15787 89
all 15788
imp 15789 89
imp 446 15746
imp 15790 15791
imp 15786 15792
* 168 1001
s 15794
= 7 15795
imp 15796 89
all 15797
imp 15798 89
* 1 15795
+ 15800 5
= 1074 15801
imp 15802 89
all 15803
imp 15804 89
imp 15805 89
imp 15799 15806
imp 15807 89
imp 15808 977
imp 1666 15809
all 15810
all 15811
imp 15448 977
imp 8368 15813
imp 15812 15814
all 15815
* 168 1074
s 15817
= 7 15818
imp 15819 89
all 15820
imp 15821 89
* 1 15818
+ 15823 5
= 1215 15824
imp 15825 89
all 15826
imp 15827 89
imp 15828 89
imp 15822 15829
imp 15830 89
imp 15831 1010
imp 884 15832
all 15833
all 15834
imp 899 1010
imp 1018 15836
imp 15835 15837
all 15838
all 15839
* 168 1215
s 15841
= 7 15842
imp 15843 89
all 15844
imp 15845 89
* 1 15842
+ 15847 5
= 1336 15848
imp 15849 89
all 15850
imp 15851 89
imp 15852 89
imp 15846 15853
imp 15854 89
= 1074 892
imp 15856 89
all 15857
imp 15858 89
imp 15859 89
imp 890 15860
imp 15861 89
imp 15855 15862
imp 884 15863
all 15864
all 15865
= 968 940
imp 15867 89
all 15868
imp 15869 89
imp 15870 89
imp 938 15871
imp 15872 89
imp 15873 15808
imp 1018 15874
imp 15866 15875
all 15876
all 15877
all 15878
* 168 1336
s 15880
= 7 15881
imp 15882 89
all 15883
imp 15884 89
* 1 15881
+ 15886 5
= 1299 15887
imp 15888 89
all 15889
imp 15890 89
imp 15891 89
imp 15885 15892
imp 15893 89
imp 15894 899
imp 884 15895
all 15896
all 15897
imp 1025 15831
imp 1018 15899
imp 15898 15900
all 15901
all 15902
all 15903
all 15904
= 1328 1003
imp 15906 89
all 15907
imp 15908 89
imp 15909 89
imp 1000 15910
imp 15911 89
imp 15912 899
imp 884 15913
all 15914
all 15915
= 1336 892
imp 15917 89
all 15918
imp 15919 89
imp 15920 89
imp 890 15921
imp 15922 89
imp 1025 15923
imp 1018 15924
imp 15916 15925
all 15926
all 15927
all 15928
all 15929
all 15930
spec 1034 247 3007
spec 15931 127 15932
spec 15905 112 15933
spec 15879 17 15934
spec 15840 1118 15935
spec 15816 5 15936
spec 15793 1 15937
mp 15783 15938 3007
mp 14698 15939 3007
mp 405 15940 3007
mp 15448 15782 15941
mp 15673 15727 15942
intro 15943
= 25 968
imp 15945 89
all 15946
imp 15947 89
imp 292 15299
imp 121 15949
spec 210 5 3007
spec 15950 590 15951
= 269 6
imp 15953 89
all 15954
imp 15955 89
imp 15956 121
spec 710 5 3007
spec 15957 590 15958
mp 14698 15959 3007
mp 15948 15952 15960
mp 15658 15961 3007
mp 1149 15944 15962
mp 493 3007 15963
intro 15964
* 6 17
s 15966
+ 15967 1
s 6
* 15969 127
s 15970
= 15968 15971
imp 15972 89
all 15973
imp 15974 89
* 1 15971
+ 15976 15966
= 247 15977
imp 15978 89
all 15979
imp 15980 89
imp 15981 89
imp 15975 15982
imp 15983 89
subst 5309 5 590 3007 5345
+ 1225 1
* 2001 127
s 15987
= 15986 15988
imp 15989 89
all 15990
imp 15991 89
* 1 15988
+ 15993 1224
= 247 15994
imp 15995 89
all 15996
imp 15997 89
imp 15998 89
imp 15992 15999
imp 16000 89
= 7 10665
imp 16002 89
all 16003
imp 16004 89
* 1 10665
+ 16006 5
= 127 16007
imp 16008 89
all 16009
imp 16010 89
imp 16011 89
imp 16005 16012
imp 16013 89
= 1277 10665
imp 16015 89
all 16016
imp 16017 89
+ 16006 590
= 127 16019
imp 16020 89
all 16021
imp 16022 89
imp 16023 89
imp 16018 16024
imp 16025 89
= 2258 10692
imp 16027 89
all 16028
imp 16029 89
* 1 10692
+ 16031 968
= 247 16032
imp 16033 89
all 16034
imp 16035 89
imp 16036 89
imp 16030 16037
imp 16038 89
= 7 10692
imp 16040 89
all 16041
imp 16042 89
+ 16031 5
= 247 16044
imp 16045 89
all 16046
imp 16047 89
imp 16048 89
imp 16043 16049
imp 16050 89
imp 16051 14259
imp 16039 16052
= 169 10719
imp 16054 89
all 16055
imp 16056 89
* 1 10719
+ 16058 17
= 553 16059
imp 16060 89
all 16061
imp 16062 89
imp 16063 89
imp 16057 16064
imp 16065 89
= 7 10719
imp 16067 89
all 16068
imp 16069 89
+ 16058 5
= 553 16071
imp 16072 89
all 16073
imp 16074 89
imp 16075 89
imp 16070 16076
imp 16077 89
imp 16078 104
imp 16066 16079
all 16080
= 169 15733
imp 16082 89
all 16083
imp 16084 89
+ 15738 17
= 590 16086
imp 16087 89
all 16088
imp 16089 89
imp 16090 89
imp 16085 16091
imp 16092 89
imp 15746 104
imp 16093 16094
all 16095
all 16096
= 968 427
imp 16098 89
all 16099
imp 16100 89
imp 16101 89
imp 425 16102
imp 16103 89
= 968 439
imp 16105 89
all 16106
imp 16107 89
imp 16108 89
imp 438 16109
imp 16110 89
imp 16111 104
imp 16104 16112
all 16113
all 16114
all 16115
spec 452 112 3007
spec 16116 17 16117
spec 16097 590 16118
spec 16081 553 16119
spec 16053 1 16120
* 1083 247
s 16122
= 1277 16123
imp 16124 89
all 16125
imp 16126 89
* 1 16123
+ 16128 590
= 553 16129
imp 16130 89
all 16131
imp 16132 89
imp 16133 89
imp 16127 16134
imp 16135 89
= 2258 1083
imp 16137 89
all 16138
imp 16139 89
= 6185 1223
imp 16141 89
all 16142
imp 16143 89
* 1223 553
s 16145
= 7 16146
imp 16147 89
all 16148
imp 16149 89
* 1 16146
+ 16151 5
= 590 16152
imp 16153 89
all 16154
imp 16155 89
imp 16156 89
imp 16150 16157
imp 16158 89
imp 16159 16051
imp 16144 16160
spec 15716 590 3007
spec 16161 553 16162
spec 92 1118 3007
mp 16140 16163 16164
mp 16136 16165 3007
mp 16026 16121 16166
= 169 817
imp 16168 89
all 16169
imp 16170 89
* 1 817
+ 16172 17
= 247 16173
imp 16174 89
all 16175
imp 16176 89
imp 16177 89
imp 16171 16178
imp 16179 89
subst 16180 5 590 3007 3007
mp 16014 16167 16181
subst 16001 553 1 16182 3007
subst 15984 590 5 15985 16183
mp 493 3007 16184
intro 16185
mp 15658 15965 16186
intro 16187
dne 16188
intro 16189
intro 16190
gen 16191
gen 16192
mp 14701 3007 16193
mp 15423 16194 3007
intro 16195
mp 15426 15656 16196
intro 16197
mp 15429 15597 16198
intro 16199
mp 15595 15596 16200
intro 16201
intro 16202
mp 15452 3007 3007
intro 16204
intro 16205
mp 15454 3007 16206
intro 16207
dne 16208
mp 15452 16203 16209
intro 16210
mp 15423 3007 3007
intro 16212
intro 16213
mp 15454 3007 16214
intro 16215
dne 16216
mp 15423 16211 16217
intro 16218
mp 15455 16219 3007
mp 15554 3007 16220
intro 16221
gen 16222
mp 15457 3007 16223
intro 16224
dne 16225
mp 15527 3007 16226
intro 16227
gen 16228
mp 15460 15500 16229
intro 16230
dne 16231
intro 16232
mp 668 3007 3007
intro 16234
intro 16235
mp 670 3007 16236
intro 16237
dne 16238
mp 668 16233 16239
intro 16240
mp 654 3007 3007
intro 16242
intro 16243
mp 670 3007 16244
intro 16245
dne 16246
mp 654 16241 16247
intro 16248
mp 671 3007 3007
intro 16250
intro 16251
mp 673 3007 16252
intro 16253
dne 16254
mp 671 16249 16255
intro 16256
mp 470 3007 3007
intro 16258
intro 16259
mp 673 3007 16260
intro 16261
dne 16262
mp 470 16257 16263
intro 16264
mp 674 16265 3007
mp 15435 3007 16266
intro 16267
gen 16268
mp 676 3007 16269
intro 16270
dne 16271
mp 15408 3007 16272
intro 16273
gen 16274
mp 679 3007 16275
intro 16276
dne 16277
intro 16278
gen 16279
gen 16280
mp 1065 15381 16281
intro 16282
* 268 590
s 16284
= 7 16285
imp 16286 89
all 16287
imp 16288 89
* 1 16285
+ 16290 5
= 968 16291
imp 16292 89
all 16293
imp 16294 89
imp 16295 89
imp 16289 16296
imp 16297 89
imp 16298 89
all 16299
imp 1010 89
all 16301
imp 16302 89
= 1074 398
imp 16304 89
all 16305
imp 16306 89
imp 16307 89
imp 396 16308
imp 16309 89
imp 16310 89
all 16311
imp 16312 89
all 16313
spec 551 553 3007
spec 16314 247 16315
spec 16303 5 16316
= 169 16285
imp 16318 89
all 16319
imp 16320 89
+ 16290 17
= 968 16322
imp 16323 89
all 16324
imp 16325 89
imp 16326 89
imp 16321 16327
imp 16328 89
* 245 968
s 16330
= 7 16331
imp 16332 89
all 16333
imp 16334 89
* 1 16331
+ 16336 5
= 1001 16337
imp 16338 89
all 16339
imp 16340 89
imp 16341 89
imp 16335 16342
imp 16343 89
= 169 780
imp 16345 89
all 16346
imp 16347 89
* 1 780
+ 16349 17
= 553 16350
imp 16351 89
all 16352
imp 16353 89
imp 16354 89
imp 16348 16355
imp 16356 89
= 7 780
imp 16358 89
all 16359
imp 16360 89
+ 16349 5
= 553 16362
imp 16363 89
all 16364
imp 16365 89
imp 16366 89
imp 16361 16367
imp 16368 89
* 245 553
s 16370
= 169 16371
imp 16372 89
all 16373
imp 16374 89
* 1 16371
+ 16376 17
= 590 16377
imp 16378 89
all 16379
imp 16380 89
imp 16381 89
imp 16375 16382
imp 16383 89
= 7 16371
imp 16385 89
all 16386
imp 16387 89
+ 16376 5
= 590 16389
imp 16390 89
all 16391
imp 16392 89
imp 16393 89
imp 16388 16394
imp 16395 89
imp 16396 104
imp 16384 16397
* 248 590
s 16399
= 169 16400
imp 16401 89
all 16402
imp 16403 89
* 1 16400
+ 16405 17
= 968 16406
imp 16407 89
all 16408
imp 16409 89
imp 16410 89
imp 16404 16411
imp 16412 89
= 7 16400
imp 16414 89
all 16415
imp 16416 89
+ 16405 5
= 968 16418
imp 16419 89
all 16420
imp 16421 89
imp 16422 89
imp 16417 16423
imp 16424 89
imp 16425 104
imp 16413 16426
all 16427
* 268 968
s 16429
= 169 16430
imp 16431 89
all 16432
imp 16433 89
* 1 16430
+ 16435 17
= 1001 16436
imp 16437 89
all 16438
imp 16439 89
imp 16440 89
imp 16434 16441
imp 16442 89
= 7 16430
imp 16444 89
all 16445
imp 16446 89
+ 16435 5
= 1001 16448
imp 16449 89
all 16450
imp 16451 89
imp 16452 89
imp 16447 16453
imp 16454 89
imp 16455 104
imp 16443 16456
all 16457
all 16458
= 1074 427
imp 16460 89
all 16461
imp 16462 89
imp 16463 89
imp 425 16464
imp 16465 89
= 1074 439
imp 16467 89
all 16468
imp 16469 89
imp 16470 89
imp 438 16471
imp 16472 89
imp 16473 104
imp 16466 16474
all 16475
all 16476
all 16477
spec 452 247 3007
spec 16478 127 16479
spec 16459 17 16480
spec 16428 1 16481
spec 16398 5 16482
imp 16344 16396
imp 1660 16484
imp 651 15809
all 16486
spec 16487 17 3007
spec 16485 1 16488
mp 1991 16489 3007
mp 16298 16490 3007
mp 16369 16483 16491
mp 16357 16492 3007
subst 16344 1 5 16493 3007
mp 16329 3007 16494
intro 16495
gen 16496
mp 16300 16317 16497
intro 16498
dne 16499
intro 16500
intro 16501
intro 16502
gen 16503
gen 16504
gen 16505
gen 16506
gen 16507
gen 16508
gen 16509
mp 1035 16283 16510
intro 16511
imp 764 726
imp 235 16513
all 16514
+ 247 17
+ 16516 1
= 16517 5
imp 16518 89
all 16519
imp 16520 89
imp 16521 89
imp 16515 16522
imp 16523 89
imp 16524 89
imp 235 16525
imp 16526 89
imp 16527 89
all 16528
+ 1851 1
= 16530 5
imp 16531 89
all 16532
imp 16533 89
imp 16534 89
imp 729 16535
imp 16536 89
imp 16537 89
imp 235 16538
imp 16539 89
imp 16540 89
all 16541
imp 16542 89
spec 739 113 3007
spec 16543 5 16544
imp 1010 405
imp 594 16546
all 16547
all 16548
imp 16549 89
imp 1509 16550
imp 16551 89
imp 16552 89
all 16553
imp 16554 89
imp 16555 89
all 16556
imp 16557 89
imp 977 947
imp 651 16559
all 16560
all 16561
imp 16562 89
all 16563
imp 5914 726
imp 235 16565
all 16566
imp 1010 947
imp 594 16568
all 16569
all 16570
imp 16571 89
all 16572
imp 16573 89
imp 2750 16574
imp 16567 16575
imp 235 16576
imp 15808 947
imp 884 16578
all 16579
all 16580
imp 16581 89
all 16582
imp 16583 89
imp 2602 16584
imp 729 16585
imp 235 16586
all 16587
= 1215 892
imp 16589 89
all 16590
imp 16591 89
imp 16592 89
imp 890 16593
imp 16594 89
imp 16595 947
imp 884 16596
all 16597
all 16598
imp 16599 89
all 16600
imp 16601 89
imp 3124 16602
imp 729 16603
imp 235 16604
all 16605
all 16606
spec 960 127 3007
spec 16607 112 16608
spec 16588 17 16609
spec 16577 1 16610
mp 235 16611 3007
mp 16515 16612 3007
= 2219 16516
imp 16614 89
all 16615
imp 16616 89
= 1284 1851
imp 16618 89
all 16619
imp 16620 89
imp 16534 2750
imp 16621 16622
= 2264 17
imp 16624 89
all 16625
imp 16626 89
imp 108 2602
imp 16627 16628
all 16629
spec 125 127 3007
spec 16630 11939 16631
spec 16623 1 16632
= 11939 11939
spec 16615 5 3007
refl 11939
law 16636
mp 16634 16635 16637
intro 16638
mp 16617 16633 16639
mp 16521 16640 3007
mp 2664 16613 16641
imp 15808 405
imp 1149 16643
all 16644
all 16645
imp 16646 89
imp 2245 16647
imp 16648 89
imp 16649 89
all 16650
imp 16651 89
imp 16652 89
all 16653
imp 16654 89
= 246 15339
imp 16656 89
all 16657
imp 16658 89
* 1 15339
+ 16660 127
= 5 16661
imp 16662 89
all 16663
imp 16664 89
imp 16665 89
imp 16659 16666
imp 16667 89
= 127 15441
imp 16669 89
all 16670
imp 16671 89
imp 16672 89
imp 15439 16673
imp 16674 89
= 112 15441
imp 16676 89
all 16677
imp 16678 89
imp 16679 89
imp 15439 16680
imp 16681 89
imp 16675 16682
imp 594 16683
all 16684
all 16685
imp 16686 89
imp 16668 16687
imp 16688 89
imp 16689 89
all 16690
imp 5914 812
imp 235 16692
all 16693
= 8 553
imp 16695 89
all 16696
imp 16697 89
imp 16698 870
imp 235 16699
all 16700
* 554 127
s 16702
= 169 16703
imp 16704 89
all 16705
imp 16706 89
* 1 16703
+ 16708 17
= 5 16709
imp 16710 89
all 16711
imp 16712 89
imp 16713 89
imp 16707 16714
imp 16715 89
= 247 892
imp 16717 89
all 16718
imp 16719 89
imp 16720 89
imp 890 16721
imp 16722 89
imp 16723 906
imp 1149 16724
all 16725
all 16726
imp 16727 89
imp 16716 16728
imp 16729 89
imp 16730 89
all 16731
imp 16732 89
imp 722 16733
imp 16701 16734
imp 309 16735
imp 722 768
imp 235 16737
all 16738
= 5 16350
imp 16740 89
all 16741
imp 16742 89
imp 16743 89
imp 16348 16744
imp 16745 89
= 553 970
imp 16747 89
all 16748
imp 16749 89
imp 16750 89
imp 967 16751
imp 16752 89
= 112 970
imp 16754 89
all 16755
imp 16756 89
imp 16757 89
imp 967 16758
imp 16759 89
imp 16753 16760
imp 884 16761
all 16762
all 16763
imp 16764 89
imp 16746 16765
imp 16766 89
imp 16767 89
all 16768
imp 16769 89
imp 764 16770
imp 16739 16771
imp 760 16772
all 16773
spec 922 1 3007
spec 921 5 16775
spec 16774 112 16776
spec 16736 17 16777
mp 639 16778 3007
mp 16694 16779 3007
= 16530 17
imp 16781 89
all 16782
imp 16783 89
= 113 1851
imp 16785 89
all 16786
imp 16787 89
= 128 8641
imp 16789 89
all 16790
imp 16791 89
+ 8641 1
= 16793 5
imp 16794 89
all 16795
imp 16796 89
imp 16797 932
imp 16792 16798
imp 108 2664
imp 5527 16800
all 16801
spec 125 17 3007
spec 16802 16516 16803
spec 16799 5 16804
+ 17 247
= 16806 16516
spec 16786 247 3007
= 113 5895
spec 15 17 3007
spec 16809 247 16810
mp 16807 16808 16811
intro 16812
mp 16788 16805 16813
mp 16784 16814 3007
mp 117 16780 16815
= 3341 1120
imp 16817 89
all 16818
imp 16819 89
+ 1125 553
= 17 16821
imp 16822 89
all 16823
imp 16824 89
imp 16825 89
imp 16820 16826
imp 16827 89
imp 15831 405
imp 1114 16829
all 16830
all 16831
imp 16832 89
imp 16828 16833
imp 16834 89
imp 16835 89
all 16836
imp 16837 89
imp 16838 89
all 16839
imp 16840 89
spec 16839 1 3007
imp 1010 16682
imp 594 16843
all 16844
all 16845
imp 16846 89
imp 16668 16847
imp 16848 89
spec 16650 17 3007
mp 16668 3007 3007
= 247 15739
imp 16852 89
all 16853
imp 16854 89
imp 16855 89
imp 15737 16856
imp 16857 89
= 127 15739
imp 16859 89
all 16860
imp 16861 89
imp 16862 89
imp 15737 16863
imp 16864 89
imp 16858 16865
imp 4660 16866
= 247 970
imp 16868 89
all 16869
imp 16870 89
imp 16871 89
imp 967 16872
imp 16873 89
imp 16753 16874
imp 1114 16875
all 16876
spec 16877 5 3007
spec 16867 1 16878
mp 594 16879 3007
* 268 1001
s 16881
= 7 16882
imp 16883 89
all 16884
imp 16885 89
* 1 16882
+ 16887 5
= 1074 16888
imp 16889 89
all 16890
imp 16891 89
imp 16892 89
imp 16886 16893
imp 16894 89
imp 16895 16858
imp 4660 16896
imp 15831 16753
imp 1114 16898
all 16899
spec 16900 5 3007
spec 16897 1 16901
mp 594 16902 3007
mp 1010 16903 3007
mp 16675 16880 16904
intro 16905
intro 16906
gen 16907
gen 16908
mp 16846 16851 16909
intro 16910
mp 16849 16850 16911
intro 16912
mp 16652 16842 16913
intro 16914
intro 16915
mp 16686 3007 3007
intro 16917
intro 16918
mp 16688 3007 16919
intro 16920
dne 16921
mp 16686 16916 16922
intro 16923
intro 16851
intro 16925
mp 16688 3007 16926
intro 16927
dne 16928
mp 16668 16924 16929
intro 16930
mp 16689 16931 3007
mp 16841 3007 16932
intro 16933
gen 16934
mp 16691 16816 16935
intro 16936
dne 16937
mp 16655 3007 16938
intro 16939
gen 16940
mp 16564 16642 16941
intro 16942
dne 16943
intro 16944
mp 16521 3007 3007
intro 16946
intro 16947
mp 16523 3007 16948
intro 16949
dne 16950
mp 16521 16945 16951
intro 16952
mp 16515 3007 3007
intro 16954
intro 16955
mp 16523 3007 16956
intro 16957
dne 16958
mp 16515 16953 16959
intro 16960
mp 16524 3007 3007
intro 16962
intro 16963
mp 16526 3007 16964
intro 16965
dne 16966
mp 16524 16961 16967
intro 16968
mp 235 3007 3007
intro 16970
intro 16971
mp 16526 3007 16972
intro 16973
dne 16974
mp 235 16969 16975
intro 16976
mp 16527 16977 3007
mp 16558 3007 16978
intro 16979
gen 16980
mp 16529 16545 16981
intro 16982
dne 16983
gen 16984
gen 16985
gen 16986
gen 16987
mp 994 16512 16988
intro 16989
imp 977 16682
imp 5770 16991
all 16992
all 16993
imp 16994 89
all 16995
imp 16996 89
imp 722 16997
all 16998
spec 16998 5 3007
spec 92 5 3007
mp 9473 17000 17001
intro 17002
= 169 245
imp 17004 89
all 17005
imp 17006 89
imp 17007 16991
all 17008
all 17009
imp 17010 89
all 17011
imp 17012 89
imp 349 17013
imp 16998 17014
all 17015
imp 474 948
all 17017
all 17018
imp 17019 89
all 17020
imp 17021 89
imp 14895 17022
ind 16998
= 0 398
imp 17025 89
all 17026
imp 17027 89
imp 17028 89
imp 396 17029
imp 17030 89
imp 15448 17031
imp 474 17032
all 17033
all 17034
spec 17020 0 3007
imp 97 15299
imp 14928 17037
spec 15304 0 15305
spec 17038 5 17039
mp 474 17040 3007
spec 97 5 3007
mp 14895 17041 17042
mp 9468 15295 17043
intro 17044
dne 17045
intro 17046
intro 17047
gen 17048
gen 17049
mp 17035 17036 17050
intro 17051
intro 17052
mp 17023 17024 17053
mp 722 3007 3007
= 169 248
imp 17056 89
all 17057
imp 17058 89
imp 1010 906
imp 17059 17060
all 17061
all 17062
imp 17063 89
all 17064
imp 17065 89
imp 15746 89
all 17067
imp 977 89
all 17069
imp 17070 89
= 1001 398
imp 17072 89
all 17073
imp 17074 89
imp 17075 89
imp 396 17076
imp 17077 89
imp 17078 89
all 17079
imp 17080 89
all 17081
spec 551 247 3007
spec 17082 127 17083
spec 17071 5 17084
imp 15808 16760
imp 558 17086
all 17087
all 17088
imp 17089 89
all 17090
imp 17091 89
* 245 247
s 17093
= 169 17094
imp 17095 89
all 17096
imp 17097 89
* 1 17094
+ 17099 17
= 5 17100
imp 17101 89
all 17102
imp 17103 89
imp 17104 89
imp 17098 17105
imp 17106 89
imp 16874 16760
imp 651 17108
all 17109
all 17110
imp 17111 89
imp 17107 17112
imp 17113 89
imp 17114 89
all 17115
= 231 247
imp 17117 89
all 17118
imp 17119 89
= 59 553
imp 17121 89
all 17122
imp 17123 89
imp 5914 17124
imp 235 17125
all 17126
* 248 553
s 17128
= 169 17129
imp 17130 89
all 17131
imp 17132 89
* 1 17129
+ 17134 17
= 5 17135
imp 17136 89
all 17137
imp 17138 89
imp 17139 89
imp 17133 17140
imp 17141 89
= 553 1003
imp 17143 89
all 17144
imp 17145 89
imp 17146 89
imp 1000 17147
imp 17148 89
= 112 1003
imp 17150 89
all 17151
imp 17152 89
imp 17153 89
imp 1000 17154
imp 17155 89
imp 17149 17156
imp 594 17157
all 17158
all 17159
imp 17160 89
imp 17142 17161
imp 17162 89
imp 17163 89
all 17164
imp 17165 89
imp 5914 17166
imp 17127 17167
imp 17120 17168
= 231 553
imp 17170 89
all 17171
imp 17172 89
= 59 590
imp 17174 89
all 17175
imp 17176 89
imp 722 17177
imp 235 17178
all 17179
= 5 16322
imp 17181 89
all 17182
imp 17183 89
imp 17184 89
imp 16321 17185
imp 17186 89
= 590 15801
imp 17188 89
all 17189
imp 17190 89
imp 17191 89
imp 15799 17192
imp 17193 89
= 112 15801
imp 17195 89
all 17196
imp 17197 89
imp 17198 89
imp 15799 17199
imp 17200 89
imp 17194 17201
imp 884 17202
all 17203
all 17204
imp 17205 89
imp 17187 17206
imp 17207 89
imp 17208 89
all 17209
imp 17210 89
imp 16698 17211
imp 17180 17212
imp 17173 17213
all 17214
= 968 892
imp 17216 89
all 17217
imp 17218 89
imp 17219 89
imp 890 17220
imp 17221 89
imp 17222 906
imp 884 17223
all 17224
all 17225
imp 17226 89
imp 880 17227
imp 17228 89
imp 17229 89
all 17230
imp 17231 89
imp 722 17232
imp 873 17233
imp 309 17234
all 17235
all 17236
spec 922 5 3007
spec 17237 112 17238
spec 17215 17 17239
spec 17169 1 17240
mp 760 17241 3007
= 8 590
imp 17243 89
all 17244
imp 17245 89
imp 17246 17124
imp 235 17247
spec 17248 1 3007
mp 235 17249 3007
imp 2664 108
imp 6069 17251
spec 125 1 3007
spec 124 112 17253
spec 17252 247 17254
mp 764 17255 3007
mp 7942 17256 3007
mp 16698 17250 17257
intro 17258
intro 17259
gen 17260
mp 771 17242 17261
= 2264 127
imp 17263 89
all 17264
imp 17265 89
imp 3124 108
imp 15948 17267
spec 124 553 17253
spec 17268 112 17269
* 245 590
s 17271
= 7 17272
imp 17273 89
all 17274
imp 17275 89
* 1 17272
+ 17277 5
= 968 17278
imp 17279 89
all 17280
imp 17281 89
imp 17282 89
imp 17276 17283
imp 17284 89
= 8 968
imp 17286 89
all 17287
imp 17288 89
imp 17285 17289
= 8 1001
imp 17291 89
all 17292
imp 17293 89
imp 1010 17294
all 17295
= 8 1074
imp 17297 89
all 17298
imp 17299 89
imp 16310 17300
all 17301
all 17302
spec 927 553 3007
spec 17303 247 17304
spec 17296 17 17305
spec 17290 1 17306
mp 15746 17307 3007
mp 17246 17270 17308
mp 17266 17309 3007
mp 764 17262 17310
imp 15831 17156
imp 14612 17312
all 17313
all 17314
imp 17315 89
all 17316
imp 17317 89
spec 17316 1 3007
= 5 247
imp 17320 89
= 553 16448
imp 17322 89
all 17323
imp 17324 89
imp 17325 89
imp 16447 17326
imp 17327 89
= 127 16448
imp 17329 89
all 17330
imp 17331 89
imp 17332 89
imp 16447 17333
imp 17334 89
imp 17328 17335
imp 4592 17336
= 247 15801
imp 17338 89
all 17339
imp 17340 89
imp 17341 89
imp 15799 17342
imp 17343 89
imp 17194 17344
imp 1149 17345
all 17346
spec 17347 5 3007
spec 17337 1 17348
mp 651 17349 3007
* 268 1074
s 17351
= 7 17352
imp 17353 89
all 17354
imp 17355 89
* 1 17352
+ 17357 5
= 1215 17358
imp 17359 89
all 17360
imp 17361 89
imp 17362 89
imp 17356 17363
imp 17364 89
imp 17365 17328
imp 4592 17366
imp 15855 17194
imp 1149 17368
all 17369
spec 17370 5 3007
spec 17367 1 17371
mp 651 17372 3007
mp 15808 17373 3007
mp 16874 17350 17374
intro 17375
spec 15950 247 15951
spec 15957 247 15958
mp 558 17378 3007
mp 7737 17377 17379
mp 17321 17380 3007
mp 651 17376 17381
mp 16760 3007 17382
intro 17383
* 6 968
s 17385
= 169 17386
imp 17387 89
all 17388
imp 17389 89
* 1 17386
+ 17391 17
= 127 17392
imp 17393 89
all 17394
imp 17395 89
imp 17396 89
imp 17390 17397
imp 17398 89
subst 5309 5 247 3007 5345
* 554 1001
s 17401
= 7 17402
imp 17403 89
all 17404
imp 17405 89
* 1 17402
+ 17407 5
= 1074 17408
imp 17409 89
all 17410
imp 17411 89
imp 17412 89
imp 17406 17413
imp 17414 89
* 1118 968
s 17416
= 7 17417
imp 17418 89
all 17419
imp 17420 89
* 1 17417
+ 17422 5
= 127 17423
imp 17424 89
all 17425
imp 17426 89
imp 17427 89
imp 17421 17428
imp 17429 89
= 246 17402
imp 17431 89
all 17432
imp 17433 89
+ 17407 127
= 1074 17435
imp 17436 89
all 17437
imp 17438 89
imp 17439 89
imp 17434 17440
imp 17441 89
* 1118 1074
s 17443
= 1082 17444
imp 17445 89
all 17446
imp 17447 89
* 1 17444
+ 17449 247
= 1215 17450
imp 17451 89
all 17452
imp 17453 89
imp 17454 89
imp 17448 17455
imp 17456 89
= 7 17444
imp 17458 89
all 17459
imp 17460 89
+ 17449 5
= 1215 17462
imp 17463 89
all 17464
imp 17465 89
imp 17466 89
imp 17461 17467
imp 17468 89
imp 17469 2955
imp 17457 17470
* 1083 1215
s 17472
= 169 17473
imp 17474 89
all 17475
imp 17476 89
* 1 17473
+ 17478 17
= 1336 17479
imp 17480 89
all 17481
imp 17482 89
imp 17483 89
imp 17477 17484
imp 17485 89
= 7 17473
imp 17487 89
all 17488
imp 17489 89
+ 17478 5
= 1336 17491
imp 17492 89
all 17493
imp 17494 89
imp 17495 89
imp 17490 17496
imp 17497 89
imp 17498 104
imp 17486 17499
all 17500
* 268 1336
s 17502
= 169 17503
imp 17504 89
all 17505
imp 17506 89
* 1 17503
+ 17508 17
= 1299 17509
imp 17510 89
all 17511
imp 17512 89
imp 17513 89
imp 17507 17514
imp 17515 89
= 7 17503
imp 17517 89
all 17518
imp 17519 89
+ 17508 5
= 1299 17521
imp 17522 89
all 17523
imp 17524 89
imp 17525 89
imp 17520 17526
imp 17527 89
imp 17528 104
imp 17516 17529
all 17530
all 17531
= 1328 427
imp 17533 89
all 17534
imp 17535 89
imp 17536 89
imp 425 17537
imp 17538 89
= 1328 439
imp 17540 89
all 17541
imp 17542 89
imp 17543 89
imp 438 17544
imp 17545 89
imp 17546 104
imp 17539 17547
all 17548
all 17549
all 17550
spec 452 1001 3007
spec 17551 968 17552
spec 17532 247 17553
spec 17501 112 17554
spec 17471 1 17555
mp 17442 17556 3007
mp 17415 17557 3007
subst 17430 112 1 17558 3007
intro 17559
* 6 1074
s 17561
= 169 17562
imp 17563 89
all 17564
imp 17565 89
* 1 17562
+ 17567 17
= 1215 17568
imp 17569 89
all 17570
imp 17571 89
imp 17572 89
imp 17566 17573
imp 17574 89
subst 14299 247 5 17400 14360
subst 17575 5 247 17576 3007
mp 17415 17560 17577
subst 17399 247 5 17400 17578
mp 16760 3007 17579
intro 17580
mp 17321 17384 17581
intro 17582
dne 17583
intro 17584
intro 17585
gen 17586
gen 17587
mp 17089 17319 17588
intro 17589
intro 17590
mp 17111 3007 3007
intro 17592
intro 17593
mp 17113 3007 17594
intro 17595
dne 17596
mp 17111 17591 17597
intro 17598
mp 17107 3007 3007
intro 17600
intro 17601
mp 17113 3007 17602
intro 17603
dne 17604
mp 17107 17599 17605
intro 17606
mp 17114 17607 3007
mp 17318 3007 17608
intro 17609
gen 17610
mp 17116 17311 17611
intro 17612
dne 17613
mp 17092 3007 17614
intro 17615
gen 17616
mp 17068 17085 17617
intro 17618
dne 17619
mp 17066 3007 17620
intro 17621
gen 17622
mp 16996 17055 17623
intro 17624
dne 17625
intro 17626
= 25 168
imp 17628 89
all 17629
imp 17630 89
imp 186 108
imp 17631 17632
spec 124 193 17253
spec 17633 17 17634
spec 102 1 3007
mp 102 17635 17636
mp 349 17637 3007
mp 722 17627 17638
intro 17639
intro 17640
gen 17641
mp 17016 17054 17642
mp 16999 17003 17643
intro 17644
intro 17645
intro 17646
gen 17647
gen 17648
gen 17649
gen 17650
mp 961 16990 17651
intro 17652
mp 402 3007 3007
intro 17654
intro 17655
mp 404 3007 17656
intro 17657
dne 17658
+ 5 397
= 17660 127
spec 6067 397 3007
* 5 421
+ 17 17663
= 17664 1
subst 14364 127 398 3007 14500
= 25 42
spec 15 5 3007
spec 17667 397 17668
subst 17665 398 127 17666 17669
mp 17661 17662 17670
intro 17671
mp 6069 3007 17672
intro 17673
gen 17674
mp 401 17659 17675
intro 17676
dne 17677
intro 17678
gen 17679
gen 17680
gen 17681
gen 17682
mp 928 17653 17683
intro 17684
* 6 247
s 17686
* 17687 1
* 17094 17
s 17689
= 17688 17690
imp 17691 89
all 17692
imp 17693 89
imp 313 17694
all 17695
imp 17696 89
all 17697
imp 204 768
imp 235 17699
all 17700
* 6 553
s 17702
* 17703 1
* 15733 17
s 17705
= 17704 17706
imp 17707 89
all 17708
imp 17709 89
imp 349 17710
all 17711
imp 17712 89
all 17713
imp 17714 89
imp 17701 17715
imp 760 17716
spec 832 17 3007
spec 17717 5 17718
mp 309 17719 3007
mp 873 17720 3007
= 269 17094
imp 17722 89
all 17723
imp 17724 89
+ 17099 112
= 5 17726
imp 17727 89
all 17728
imp 17729 89
imp 17730 89
imp 17725 17731
imp 17732 89
imp 977 16760
imp 651 17734
all 17735
all 17736
imp 17737 89
imp 17733 17738
imp 17739 89
imp 17740 89
all 17741
imp 17742 89
* 421 5
s 17744
* 420 247
+ 17746 17
* 17745 17747
+ 247 17748
= 17749 427
imp 17750 89
all 17751
imp 17752 89
imp 17753 89
imp 425 17754
imp 17755 89
* 17129 112
s 17757
* 17128 590
+ 17759 127
* 17758 17760
+ 590 17761
= 17762 892
imp 17763 89
all 17764
imp 17765 89
imp 17766 89
imp 890 17767
imp 17768 89
imp 899 17769
imp 884 17770
all 17771
all 17772
imp 17773 89
imp 17756 17774
imp 17775 89
s 406
* 391 127
+ 17778 5
* 17777 17779
+ 127 17780
spec 17741 17781 3007
= 25 420
imp 17783 89
all 17784
imp 17785 89
imp 121 15956
spec 175 5 3007
spec 17787 391 17788
= 128 420
imp 17790 89
all 17791
imp 17792 89
imp 2664 121
imp 7911 17794
imp 108 932
imp 5775 17796
all 17797
spec 125 5 3007
spec 17798 112 17799
spec 17795 391 17800
mp 7610 17801 3007
+ 15620 1
= 17803 420
imp 17804 89
all 17805
imp 17806 89
= 128 15620
imp 17808 89
all 17809
imp 17810 89
* 51 247
= 2219 17812
imp 17813 89
all 17814
imp 17815 89
+ 17812 1
= 17817 5
imp 17818 89
all 17819
imp 17820 89
imp 17821 2664
imp 17816 17822
= 1284 17
imp 17824 89
all 17825
imp 17826 89
imp 108 2750
imp 17827 17828
all 17829
spec 125 112 3007
spec 17830 11807 17831
spec 17823 391 17832
= 112 11807
imp 2955 2664
spec 110 112 3007
spec 17835 11807 17836
= 1 15620
spec 56 112 3007
refl 11807
law 17840
subst 17838 11807 112 17839 17841
mp 17834 17837 17842
mp 17811 17833 17843
= 231 268
imp 17845 89
all 17846
imp 17847 89
= 231 245
imp 17849 89
all 17850
imp 17851 89
= 17817 253
imp 17853 89
all 17854
imp 17855 89
imp 2664 17856
imp 17852 17857
= 231 248
imp 17859 89
all 17860
imp 17861 89
+ 11804 1
= 17863 598
imp 17864 89
all 17865
imp 17866 89
imp 108 17867
imp 17862 17868
all 17869
= 17863 148
imp 17871 89
all 17872
imp 17873 89
imp 108 17874
imp 309 17875
all 17876
all 17877
spec 157 51 3007
spec 17878 168 17879
spec 17870 112 17880
spec 17858 112 17881
spec 528 17 3007
mp 17848 17882 17883
spec 92 112 3007
mp 9136 17884 17885
mp 17807 17844 17886
mp 17793 17802 17887
mp 17786 17789 17888
mp 425 3007 17889
* 1 17779
+ 17891 127
* 17892 392
+ 17893 5
= 17781 17894
spec 17751 17892 3007
s 847
* 17897 17747
+ 247 17898
* 1 17747
+ 17900 247
* 17901 421
+ 17902 17
= 17899 17903
* 17094 1
s 17905
* 17093 553
+ 17907 5
* 17906 17908
+ 553 17909
* 1 17908
+ 17911 553
* 17912 17094
+ 17913 5
= 17910 17914
all 17915
* 17129 1
s 17917
* 17128 17
+ 17919 5
* 17918 17920
+ 17 17921
* 1 17920
+ 17923 17
* 17924 17129
+ 17925 5
= 17922 17926
all 17927
all 17928
spec 845 391 3007
spec 17929 127 17930
spec 17916 5 17931
spec 17904 1 17932
mp 17895 17896 17933
intro 17934
mp 17753 17890 17935
intro 17936
mp 17756 3007 17937
* 886 1
= 17939 17761
imp 17940 89
all 17941
imp 17942 89
* 16285 1
= 17944 5
imp 17945 89
all 17946
imp 17947 89
+ 968 5
= 17949 16322
imp 17950 89
all 17951
imp 17952 89
imp 17953 89
imp 16321 17954
imp 17955 89
imp 17948 17956
imp 16329 17957
+ 17907 112
* 17690 17959
= 169 16331
imp 17961 89
all 17962
imp 17963 89
+ 16336 17
= 1001 17965
imp 17966 89
all 17967
imp 17968 89
imp 17969 89
imp 17964 17970
imp 17971 89
* 16331 1
= 17973 5
imp 17974 89
all 17975
imp 17976 89
+ 1001 5
= 17978 17965
imp 17979 89
all 17980
imp 17981 89
imp 17982 89
imp 17964 17983
imp 17984 89
imp 17977 17985
imp 17972 17986
all 17987
= 169 16882
imp 17989 89
all 17990
imp 17991 89
+ 16887 17
= 1074 17993
imp 17994 89
all 17995
imp 17996 89
imp 17997 89
imp 17992 17998
imp 17999 89
* 16882 1
= 18001 5
imp 18002 89
all 18003
imp 18004 89
+ 1074 5
= 18006 17993
imp 18007 89
all 18008
imp 18009 89
imp 18010 89
imp 17992 18011
imp 18012 89
imp 18005 18013
imp 18000 18014
all 18015
all 18016
= 1215 427
imp 18018 89
all 18019
imp 18020 89
imp 18021 89
imp 425 18022
imp 18023 89
+ 1215 5
= 18025 427
imp 18026 89
all 18027
imp 18028 89
imp 18029 89
imp 425 18030
imp 18031 89
imp 851 18032
imp 18024 18033
all 18034
all 18035
all 18036
spec 865 553 3007
spec 18037 247 18038
spec 18017 5 18039
spec 17988 1 18040
spec 17958 17960 18041
mp 899 18042 3007
= 17939 17758
imp 18044 89
all 18045
imp 18046 89
* 554 590
s 18048
* 18049 127
s 18050
= 17944 18051
imp 18052 89
all 18053
imp 18054 89
* 18051 5
= 17944 18056
imp 18057 89
all 18058
imp 18059 89
imp 18055 18060
= 17973 17
imp 18062 89
all 18063
imp 18064 89
= 17973 69
imp 18066 89
all 18067
imp 18068 89
imp 18065 18069
all 18070
spec 707 17687 3007
spec 18071 17690 18072
spec 18061 17959 18073
* 6 590
s 18075
* 18076 1
= 18077 18051
imp 18078 89
all 18079
imp 18080 89
imp 2745 18081
spec 18082 5 3007
mp 884 18083 3007
mp 18047 18074 18084
mp 17943 18043 18085
intro 18086
intro 18087
gen 18088
gen 18089
mp 17773 17938 18090
intro 18091
mp 17776 17782 18092
intro 18093
mp 17743 3007 18094
intro 18095
gen 18096
mp 17698 17721 18097
intro 18098
dne 18099
intro 18100
intro 18101
intro 18102
gen 18103
gen 18104
gen 18105
gen 18106
mp 923 17685 18107
intro 18108
mp 425 3007 3007
intro 18110
intro 18111
mp 433 3007 18112
intro 18113
dne 18114
mp 425 3007 18115
mp 431 3007 3007
intro 18117
intro 18118
mp 433 3007 18119
intro 18120
dne 18121
+ 553 17
= 18123 17726
imp 18124 89
all 18125
imp 18126 89
= 17905 17
imp 18128 89
all 18129
+ 17134 127
= 1550 18131
imp 18132 89
all 18133
imp 18134 89
* 8 17094
+ 18136 112
= 18123 18137
spec 18133 8 3007
* 18 17129
+ 18140 127
= 5895 18141
* 5 17094
+ 18143 112
subst 14186 553 18144 3007 14295
* 17 17129
+ 18146 127
+ 18147 1
= 18148 18141
* 17129 5
= 1 18150
refl 17905
law 18152
subst 18151 17905 17 3007 18153
subst 8491 17 17905 18154 8493
+ 18147 18150
= 18156 1
* 1 12372
+ 7072 112
+ 12373 18159
+ 5 18160
+ 7084 18161
+ 18158 18162
+ 1 18163
= 1 18141
= 18141 1
+ 12373 7072
+ 5 18167
+ 7084 18168
+ 18158 18169
+ 1 18170
+ 18171 112
+ 12393 9841
+ 17 18173
+ 10465 18174
+ 13583 18175
+ 5 18176
+ 18177 127
= 18178 1
+ 18170 112
+ 1 18180
+ 18176 127
+ 5 18182
= 18183 8
= 18182 1
+ 18169 112
+ 18158 18186
+ 18175 127
+ 13583 18188
+ 13583 1
= 18189 18190
= 18188 1
+ 18168 112
+ 7084 18193
+ 18174 127
+ 10465 18195
+ 10465 1
= 18196 18197
= 18195 1
+ 18167 112
+ 5 18200
+ 18173 127
+ 17 18202
= 18203 25
+ 18173 1
+ 9841 1
+ 12393 18206
= 18205 18207
+ 12529 5
+ 18209 1
+ 12529 8
= 18210 18211
all 18212
spec 23 12373 3007
spec 18213 7072 18214
spec 18208 112 18215
refl 18201
law 18217
subst 18204 18200 18160 18216 18218
+ 18174 1
+ 17 18205
= 18220 18221
+ 112 8
= 159 18223
all 18224
spec 23 5 3007
spec 18225 18167 18226
spec 18222 112 18227
subst 18199 18201 18161 18219 18228
refl 18194
law 18230
subst 18198 18193 18161 18229 18231
+ 18175 1
+ 10465 18220
= 18233 18234
+ 10467 5
+ 18236 1
+ 10467 8
= 18237 18238
all 18239
spec 23 7084 3007
spec 18240 18168 18241
spec 18235 112 18242
subst 18192 18194 18162 18232 18243
refl 18187
law 18245
subst 18191 18186 18162 18244 18246
+ 18176 1
+ 13583 18233
= 18248 18249
+ 13589 5
+ 18251 1
+ 13589 8
= 18252 18253
all 18254
spec 23 18158 3007
spec 18255 18169 18256
spec 18250 112 18257
subst 18185 18187 18163 18247 18258
refl 18181
law 18260
subst 18184 18180 18163 18259 18261
+ 18177 1
+ 5 18248
= 18263 18264
spec 23 1 3007
spec 22 18170 18266
spec 18265 112 18267
subst 18179 18181 18164 18262 18268
= 18141 4807
= 18140 1
+ 12372 247
+ 51 18272
* 13 18273
+ 5 17
+ 12366 553
+ 51 18276
* 18275 18277
= 18278 1
+ 18158 7084
+ 1 18280
+ 18281 18168
+ 13583 10465
+ 5 18283
+ 18284 18174
= 18285 1
+ 18280 18168
+ 1 18287
+ 18283 18174
+ 5 18289
= 18290 8
+ 18283 1
+ 13583 18197
= 18292 18293
spec 18255 7084 18256
spec 18294 18168 18295
refl 18288
law 18297
subst 18291 18287 18170 18296 18298
+ 18284 1
+ 5 18292
= 18300 18301
spec 22 18280 18266
spec 18302 18168 18303
subst 18286 18288 18171 18299 18304
* 1 18273
* 5 18273
+ 18306 18307
* 5 18277
* 17 18277
+ 18309 18310
= 18311 1
+ 18281 18307
+ 18284 18310
= 18314 18300
= 18310 1
* 5 18272
+ 9716 18317
* 17 51
* 17 18276
+ 18319 18320
= 18321 1
+ 5 18317
+ 17 18320
= 18324 25
+ 12366 1
* 17 18326
+ 12393 70
= 18327 18328
spec 13531 12372 13532
spec 18329 247 18330
refl 18323
law 18332
subst 18325 18317 18167 18331 18333
+ 1 18320
= 18321 18335
spec 53 5 3007
refl 18318
law 18338
subst 18336 9716 5 18337 18339
subst 18322 18323 18168 18334 18340
* 17 231
+ 18319 70
= 18342 18343
spec 13531 51 13532
spec 18344 18272 18345
subst 18316 18318 18168 18341 18346
refl 18313
law 18348
subst 18315 18307 18168 18347 18349
+ 1 18310
= 18311 18351
= 18309 1
* 1 18272
+ 52 18354
* 5 18276
+ 9716 18356
= 18357 1
+ 1 18354
+ 5 18356
= 18360 8
* 5 18326
+ 13583 59
= 18362 18363
spec 74 1 3007
spec 73 12372 18365
spec 18364 247 18366
refl 18359
law 18368
subst 18361 18354 18280 18367 18369
+ 1 18356
= 18357 18371
refl 18355
law 18373
subst 18372 52 1 9719 18374
subst 18358 18359 18281 18370 18375
* 5 231
+ 9716 59
= 18377 18378
spec 73 51 18365
spec 18379 18272 18380
subst 18353 18355 18281 18376 18381
refl 18308
law 18383
subst 18352 18306 18281 18382 18384
subst 18312 18313 18282 18350 18385
* 18275 1
+ 59 70
= 18387 18388
spec 80 1 3007
spec 79 5 18390
spec 18389 18273 18391
subst 18279 18308 18282 18386 18392
subst 18279 18282 18171 18305 18393
* 13 17094
* 18275 17129
= 18396 18387
= 17129 1
+ 18272 51
+ 18276 51
= 18400 1
+ 12372 4788
+ 12366 231
+ 51 18326
= 18403 18404
+ 12395 8
+ 12395 1
+ 5 18407
= 18406 18408
all 18409
spec 34 12372 3007
spec 18410 51 18411
spec 18405 247 18412
+ 12372 4541
+ 12366 4573
= 18415 18326
refl 18414
law 18417
subst 18416 4541 4788 11633 18418
+ 18276 1
+ 12366 1284
= 18420 18421
+ 12395 5
+ 18423 1
= 18424 18406
all 18425
spec 23 12372 3007
spec 18426 247 18427
spec 18422 51 18428
subst 18401 18414 18402 18419 18429
subst 18401 18402 18273 18413 18430
s 18272
= 1 18400
+ 18272 0
s 18434
+ 18276 0
s 18436
= 18437 193
add0 18272
law 18439
refl 18435
law 18441
subst 18438 18434 18272 18440 18442
addS 18272 0
law 18444
subst 18401 18435 18432 18443 18445
refl 18399
law 18447
subst 18433 18399 18432 18446 18448
= 17129 193
= 17128 1
* 4786 247
* 4788 553
= 18453 1
+ 247 12372
spec 11631 12372 11632
+ 17812 12372
* 51 553
+ 18458 12366
+ 1 12366
= 18459 18460
spec 56 247 3007
refl 18457
law 18463
subst 18461 17812 247 18462 18464
= 13538 13540
spec 11868 127 11869
spec 18466 247 18467
subst 18454 18457 18455 18465 18468
subst 18454 18455 18272 18456 18469
= 17128 9833
= 248 1
= 1 4541
= 4541 1
s 9543
= 11637 193
add0 127
law 18477
refl 18475
law 18479
subst 18476 9543 127 18478 18480
addS 127 0
law 18482
subst 18474 18475 245 18481 18483
refl 4548
law 18485
subst 18473 4548 245 18484 18486
subst 18472 4548 4786 4809 18487
refl 17093
law 18489
subst 18471 245 4786 18488 18490
subst 18451 18452 18272 18470 18491
refl 17094
law 18493
subst 18450 17093 18272 18492 18494
subst 18398 18432 18399 18449 18495
subst 18398 18399 18273 18431 18496
refl 18395
law 18498
subst 18397 17094 18273 18497 18499
= 18140 17134
spec 17667 1 17668
refl 18136
law 18503
subst 18501 8 13 18502 18504
subst 18271 18395 18274 18500 18505
subst 18271 18274 18171 18394 18506
refl 18137
law 18508
subst 18270 18136 18171 18507 18509
subst 18166 18172 18164 18269 18510
subst 18165 18137 18164 18511 18509
+ 18161 18281
+ 9841 127
+ 12393 18514
+ 17 18515
+ 18516 18284
= 18517 1
+ 7084 18160
+ 18158 18519
+ 1 18520
+ 5 18521
+ 10465 18515
+ 13583 18523
+ 5 18524
+ 17 18525
= 18526 1
+ 5 18520
+ 1 18528
+ 17 18524
+ 5 18530
= 18531 8
= 18530 1
+ 5 18519
+ 18158 18534
+ 17 18523
+ 13583 18536
= 18537 18190
+ 17 18197
+ 10465 25
= 18539 18540
+ 5 113
= 18223 18542
all 18543
spec 34 5 3007
spec 18544 7084 18545
spec 18541 18160 18546
refl 18535
law 18548
subst 18538 18534 18162 18547 18549
+ 17 18190
+ 13583 25
= 18551 18552
spec 18544 18158 18545
spec 18553 18519 18554
subst 18533 18535 18163 18550 18555
refl 18529
law 18557
subst 18532 18528 18163 18556 18558
spec 18544 1 18545
spec 32 18520 18560
subst 18527 18529 18164 18559 18561
+ 18160 18281
+ 5 18563
+ 18515 18284
+ 17 18565
= 18566 25
= 18565 1
+ 7084 18159
+ 18158 18569
+ 1 18570
+ 12373 18571
+ 10465 18514
+ 13583 18573
+ 5 18574
+ 12393 18575
= 18576 1
+ 12373 18570
+ 1 18578
+ 12393 18574
+ 5 18580
= 18581 8
= 18580 1
+ 12373 18569
+ 18158 18584
+ 12393 18573
+ 13583 18586
= 18587 18190
+ 12393 18197
+ 12393 1
+ 10465 18590
= 18589 18591
+ 12529 1
+ 5 18593
= 18211 18594
all 18595
spec 34 12373 3007
spec 18596 7084 18597
spec 18592 18159 18598
refl 18585
law 18600
subst 18588 18584 18519 18599 18601
+ 12393 18190
+ 13583 18590
= 18603 18604
spec 18596 18158 18597
spec 18605 18569 18606
subst 18583 18585 18520 18602 18607
refl 18579
law 18609
subst 18582 18578 18520 18608 18610
+ 12393 8
+ 5 18590
= 18612 18613
spec 18596 1 18597
spec 18614 18570 18615
subst 18577 18579 18521 18611 18616
+ 18159 18281
+ 12373 18618
+ 18514 18284
+ 12393 18620
= 18621 18590
= 18620 1
+ 7084 112
+ 18158 18624
+ 1 18625
+ 7072 18626
+ 10465 127
+ 13583 18628
+ 5 18629
+ 9841 18630
= 18631 1
+ 7072 18625
+ 1 18633
+ 9841 18629
+ 5 18635
= 18636 8
= 18635 1
+ 7072 18624
+ 18158 18639
+ 9841 18628
+ 13583 18641
= 18642 18190
+ 9841 18197
+ 10465 18206
= 18644 18645
+ 11897 8
+ 5 11913
= 18647 18648
all 18649
spec 34 7072 3007
spec 18650 7084 18651
spec 18646 112 18652
refl 18640
law 18654
subst 18643 18639 18569 18653 18655
+ 9841 18190
+ 13583 18206
= 18657 18658
spec 18650 18158 18651
spec 18659 18624 18660
subst 18638 18640 18570 18656 18661
refl 18634
law 18663
subst 18637 18633 18570 18662 18664
+ 9841 8
+ 5 18206
= 18666 18667
spec 18650 1 18651
spec 18668 18625 18669
subst 18632 18634 18571 18665 18670
+ 112 18281
+ 7072 18672
+ 127 18284
+ 9841 18674
= 18675 18206
= 18674 1
+ 112 18280
+ 1 18678
+ 127 18283
+ 5 18680
= 18681 8
= 18680 1
+ 112 7084
+ 18158 18684
+ 127 10465
+ 13583 18686
= 18687 18190
= 128 4807
spec 15 112 3007
spec 18689 7084 18690
refl 18685
law 18692
subst 18688 18684 18624 18691 18693
+ 127 18190
+ 13583 128
= 18695 18696
+ 247 8
+ 5 2219
= 18698 18699
all 18700
spec 34 112 3007
spec 18701 18158 18702
spec 18697 7084 18703
subst 18683 18685 18625 18694 18704
refl 18679
law 18706
subst 18682 18678 18625 18705 18707
+ 5 128
= 11941 18709
spec 18701 1 18702
spec 18710 18280 18711
subst 18677 18679 18626 18708 18712
refl 18673
law 18714
subst 18676 18672 18626 18713 18715
+ 18514 1
+ 9841 128
= 18717 18718
+ 11897 5
+ 18720 1
= 18721 18647
all 18722
spec 23 7072 3007
spec 18723 112 18724
spec 18719 18281 18725
subst 18623 18673 18627 18716 18726
subst 18623 18627 18571 18671 18727
refl 18619
law 18729
subst 18622 18618 18571 18728 18730
+ 18515 1
+ 12393 18717
= 18732 18733
spec 18213 18159 18214
spec 18734 18281 18735
subst 18568 18619 18572 18731 18736
subst 18568 18572 18521 18617 18737
refl 18564
law 18739
subst 18567 18563 18521 18738 18740
+ 18516 1
+ 17 18732
= 18742 18743
spec 18225 18160 18226
spec 18744 18281 18745
subst 18518 18564 18522 18741 18746
subst 18518 18522 18164 18562 18747
+ 18161 17905
+ 18516 18150
= 18750 18742
= 18150 1
* 18273 1
* 18277 5
= 18754 1
* 18272 1
+ 55 18756
* 18276 5
+ 456 18758
= 18759 1
+ 1 18756
+ 5 18758
= 18762 8
= 18758 1
* 12372 1
+ 18765 6807
* 12366 5
+ 18767 7151
= 18768 1
+ 18158 6807
+ 13583 7151
= 18771 18190
refl 18770
law 18773
subst 18772 6807 7084 12906 18774
= 18768 13547
= 18767 1
* 127 7084
* 247 10465
= 18779 1
* 7070 247
spec 7138 247 7139
* 5347 247
* 7105 553
= 18784 9833
refl 18783
law 18786
subst 18785 5347 7070 7110 18787
= 1 18784
spec 7150 247 7157
subst 18789 18783 18778 18790 18787
subst 18780 18783 18781 18788 18791
subst 18780 18781 18158 18782 18792
* 127 6807
* 247 7151
= 18795 6807
refl 18794
law 18797
subst 18796 6807 7084 12906 18798
spec 13755 1 13756
subst 18777 18794 18778 18799 18800
subst 18777 18778 18158 18793 18801
refl 18766
law 18803
subst 18776 18765 18158 18802 18804
subst 18769 18770 18280 18775 18805
* 18276 1
+ 13753 9814
= 18807 18808
* 18423 1
+ 13779 59
= 18810 18811
all 18812
spec 80 12372 3007
spec 18813 247 18814
spec 18809 1 18815
subst 18764 18766 18280 18806 18816
refl 18761
law 18818
subst 18763 18756 18280 18817 18819
+ 1 18758
= 18759 18821
refl 18757
law 18823
subst 18822 55 1 13549 18824
subst 18760 18761 18281 18820 18825
* 18277 1
+ 55 18807
= 18827 18828
spec 11868 18272 11869
spec 18829 1 18830
subst 18755 18757 18281 18826 18831
= 18150 64
subst 18833 17094 18273 18497 18153
subst 18752 18753 18281 18832 18834
refl 18749
law 18836
subst 18751 17905 18281 18835 18837
+ 1 18150
= 18156 18839
= 18147 1
= 18147 4807
= 18146 1
= 18146 70
refl 18143
law 18845
subst 18844 17094 18273 18497 18846
subst 18843 18307 18168 18347 18847
refl 18144
law 18849
subst 18842 18143 18168 18848 18850
subst 18841 18193 18161 18229 18851
+ 18144 17905
refl 18853
law 18854
subst 18840 18144 18161 18852 18855
subst 18157 18749 18513 18838 18856
subst 18157 18513 18164 18748 18857
subst 18157 18164 18137 18512 18858
subst 18149 17905 17 18155 18859
subst 18142 18144 553 18145 18860
mp 18138 18139 18861
intro 18862
mp 18135 3007 18863
intro 18864
gen 18865
mp 18130 3007 18866
intro 18867
dne 18868
mp 18127 3007 18869
intro 18870
gen 18871
mp 430 18122 18872
intro 18873
dne 18874
mp 856 18116 18875
intro 18876
intro 18877
intro 18878
gen 18879
gen 18880
gen 18881
gen 18882
gen 18883
mp 866 18109 18884
intro 18885
* 655 275
+ 112 18887
= 18888 1
* 1 9827
* 112 112
* 17 18891
* 1 18892
+ 17 9827
+ 5 18894
+ 18893 18895
+ 18890 18896
+ 12363 18897
+ 64 18898
* 5 275
+ 18900 112
* 18901 245
+ 18902 17
= 1 18903
= 18903 1
+ 18893 18894
+ 18890 18906
+ 12363 18907
+ 64 18908
+ 18909 5
* 112 127
* 5 18911
* 127 127
* 112 18913
* 5 18914
+ 112 18911
+ 18915 18916
+ 18912 18917
+ 12405 18918
+ 7076 18919
+ 18920 17
= 18921 1
+ 18908 5
+ 64 18923
+ 18919 17
+ 7076 18925
= 18926 13109
= 18925 1
+ 18907 5
+ 12363 18929
+ 18918 17
+ 12405 18931
= 18932 12434
= 18931 1
+ 18906 5
+ 18890 18935
+ 18917 17
+ 18912 18937
+ 18912 1
= 18938 18939
= 18937 1
+ 18894 5
+ 18893 18942
+ 18916 17
+ 18915 18944
+ 18915 1
= 18945 18946
= 18944 1
+ 5 9827
+ 17 18949
+ 112 25
+ 17 113
= 18951 18952
all 18710
spec 34 17 3007
spec 18954 5 18955
spec 18953 9827 18956
+ 17 13087
+ 18911 17
+ 112 18959
= 18960 113
+ 18911 1
+ 1 18911
= 18962 18963
spec 15 9827 3007
spec 18964 5 18965
refl 18958
law 18967
subst 18961 13087 18949 18966 18968
+ 18916 1
+ 112 18962
= 18970 18971
spec 11943 9827 11944
spec 18972 5 18973
subst 18948 18958 18950 18969 18974
subst 18948 18950 18895 18957 18975
refl 18943
law 18977
subst 18947 18942 18895 18976 18978
+ 18917 1
+ 18915 18970
= 18980 18981
* 247 247
* 127 18983
* 17 18984
+ 18985 5
+ 18986 1
+ 18985 8
= 18987 18988
all 18989
spec 23 18893 3007
spec 18990 18894 18991
spec 18982 5 18992
subst 18941 18943 18896 18979 18993
refl 18936
law 18995
subst 18940 18935 18896 18994 18996
+ 18918 1
+ 18912 18980
= 18998 18999
* 17 12372
+ 19001 5
+ 19002 1
+ 19001 8
= 19003 19004
all 19005
spec 23 18890 3007
spec 19006 18906 19007
spec 19000 5 19008
subst 18934 18936 18897 18997 19009
refl 18930
law 19011
subst 18933 18929 18897 19010 19012
+ 18919 1
+ 12405 18998
= 19014 19015
spec 12810 18907 12811
spec 19016 5 19017
subst 18928 18930 18898 19013 19018
refl 18924
law 19020
subst 18927 18923 18898 19019 19021
+ 18920 1
+ 7076 19014
= 19023 19024
spec 14006 18908 14007
spec 19025 5 19026
subst 18922 18924 18899 19022 19027
= 18903 42
= 18902 1
+ 18890 17
+ 64 19031
+ 51 112
* 19032 19033
+ 18912 112
+ 7076 19035
* 19036 4786
= 19037 1
+ 64 12363
+ 19039 18907
+ 7076 12405
+ 19041 1
+ 7076 12434
= 19042 19043
spec 14006 12363 14007
spec 19044 18907 19045
* 64 19033
* 19031 19033
+ 19047 19048
* 7076 4786
* 19035 4786
+ 19050 19051
= 19052 1
+ 19039 19048
+ 19041 19051
= 19055 19042
= 19051 1
+ 18890 18893
+ 19058 18894
+ 18912 18915
+ 19060 1
+ 18912 18946
= 19061 19062
spec 19006 18893 19007
spec 19063 18894 19064
* 18890 19033
* 17 19033
+ 19066 19067
* 18912 4786
* 112 4786
+ 19069 19070
= 19071 1
+ 19058 19067
+ 19060 19070
= 19074 19061
= 19070 1
+ 18319 9827
* 112 51
+ 19078 18911
= 19079 18963
spec 53 17 3007
refl 19077
law 19082
subst 19080 18319 17 19081 19083
* 112 231
+ 19078 696
= 19085 19086
* 127 8
+ 284 5347
= 19088 19089
all 19090
spec 74 17 3007
spec 19091 51 19092
spec 19087 112 19093
subst 19076 19077 18894 19084 19094
refl 19073
law 19096
subst 19075 19067 18894 19095 19097
+ 1 19070
= 19071 19099
= 19069 1
* 18890 51
* 18890 112
+ 19102 19103
* 18912 51
* 18912 127
+ 19105 19106
= 19107 1
+ 18890 19103
+ 18912 19106
= 19110 18939
= 19106 1
* 9827 112
* 1 19113
* 18911 127
* 5 19115
= 19116 59
* 18911 1
* 112 5347
= 19118 19119
* 284 1
= 19121 7164
all 19122
spec 86 17 3007
spec 19123 112 19124
spec 19120 112 19125
refl 19114
law 19127
subst 19117 19113 18892 19126 19128
* 18912 1
* 5 19118
= 19130 19131
spec 85 9827 7080
spec 19132 112 19133
subst 19112 19114 18893 19129 19134
refl 19109
law 19136
subst 19111 19103 18893 19135 19137
+ 1 19106
= 19107 19139
spec 53 18890 3007
refl 19104
law 19142
subst 19140 19102 18890 19141 19143
subst 19108 19109 19058 19138 19144
* 18912 231
+ 19105 19130
= 19146 19147
* 19001 8
* 19001 5
* 19001 1
+ 19150 19151
= 19149 19152
all 19153
spec 74 18890 3007
spec 19154 51 19155
spec 19148 112 19156
subst 19101 19104 19058 19145 19157
refl 19068
law 19159
subst 19100 19066 19058 19158 19160
subst 19072 19073 19059 19098 19161
* 19035 1
+ 19130 696
= 19163 19164
* 19002 1
+ 19151 59
= 19166 19167
all 19168
spec 80 18890 3007
spec 19169 17 19170
spec 19165 19033 19171
subst 19057 19068 19059 19162 19172
subst 19057 19059 18907 19065 19173
refl 19054
law 19175
subst 19056 19048 18907 19174 19176
+ 1 19051
= 19052 19178
= 19050 1
* 64 51
+ 19181 13038
* 7076 51
+ 19183 13041
= 19184 1
+ 64 13038
+ 7076 13041
= 19187 13109
refl 19186
law 19189
subst 19188 13038 12363 13079 19190
+ 1 13041
= 19184 19192
spec 53 64 3007
refl 19182
law 19195
subst 19193 19181 64 19194 19196
subst 19185 19186 19039 19191 19197
* 7076 231
+ 19183 7077
= 19199 19200
spec 13970 51 13971
spec 19201 112 19202
subst 19180 19182 19039 19198 19203
refl 19049
law 19205
subst 19179 19047 19039 19204 19206
subst 19053 19054 19040 19177 19207
* 19036 1
+ 7077 19163
= 19209 19210
spec 13091 19031 13092
spec 19211 19033 19212
subst 19038 19049 19040 19208 19213
subst 19038 19040 18909 19046 19214
* 19032 268
* 19036 245
= 19217 19209
= 245 1
+ 112 51
spec 18689 51 18690
= 1 4548
= 4548 1
s 9510
= 18475 193
add0 112
law 19226
refl 19224
law 19228
subst 19225 9510 112 19227 19229
addS 112 0
law 19231
subst 19223 19224 268 19230 19232
refl 19220
law 19234
subst 19222 19220 268 19233 19235
subst 19219 19220 19033 19221 19236
refl 19216
law 19238
subst 19218 268 19033 19237 19239
* 1 245
= 18902 19241
= 18901 1
+ 64 18890
+ 19244 17
+ 7076 18912
+ 19246 1
+ 7076 18939
= 19247 19248
spec 14006 18890 14007
spec 19249 17 19250
= 18901 5895
= 18900 1
* 1 18949
* 5 25
+ 7076 59
= 19255 19256
spec 73 5 18365
spec 19257 9827 19258
= 18900 59
= 275 1
= 275 42
= 5347 7070
spec 66 112 3007
spec 19263 17 19264
refl 835
law 19266
subst 19262 314 9827 19265 19267
subst 19261 13087 18949 18966 19268
refl 838
law 19270
subst 19260 835 18949 19269 19271
subst 19253 19254 19244 19259 19272
refl 839
law 19274
subst 19252 838 19244 19273 19275
subst 19243 19245 19032 19251 19276
refl 840
law 19278
subst 19242 839 19032 19277 19279
subst 19030 19216 19034 19240 19280
subst 19030 19034 18909 19215 19281
refl 841
law 19283
subst 19029 840 18909 19282 19284
subst 18905 18910 18899 19028 19285
subst 18904 841 18899 19286 19284
+ 18893 18949
+ 18890 19288
+ 12363 19289
+ 64 19290
+ 17 19291
+ 17 18911
+ 18915 19293
+ 18912 19294
+ 12405 19295
+ 7076 19296
+ 112 19297
= 19298 1
+ 17 19290
+ 64 19300
+ 112 19296
+ 7076 19302
= 19303 13109
= 19302 1
+ 17 19289
+ 12363 19306
+ 112 19295
+ 12405 19308
= 19309 12434
= 19308 1
+ 17 19288
+ 18890 19312
+ 112 19294
+ 18912 19314
= 19315 18939
= 19314 1
+ 18893 18950
+ 112 19293
+ 18915 19319
= 19320 18946
refl 19318
law 19322
subst 19321 18950 18895 18957 19323
+ 112 18946
+ 18915 113
= 19325 19326
spec 18954 18893 18955
spec 19327 18949 19328
subst 19317 19318 18896 19324 19329
refl 19313
law 19331
subst 19316 19312 18896 19330 19332
+ 112 18939
+ 18912 113
= 19334 19335
spec 18954 18890 18955
spec 19336 19288 19337
subst 19311 19313 18897 19333 19338
refl 19307
law 19340
subst 19310 19306 18897 19339 19341
+ 112 12434
+ 12405 113
= 19343 19344
spec 18954 12363 18955
spec 19345 19289 19346
subst 19305 19307 18898 19342 19347
refl 19301
law 19349
subst 19304 19300 18898 19348 19350
+ 112 13109
+ 7076 113
= 19352 19353
spec 18954 64 18955
spec 19354 19290 19355
subst 19299 19301 18899 19351 19356
= 18888 113
= 18887 1
+ 1 9849
+ 51 19360
* 19361 18949
+ 5 6249
+ 51 19363
* 19364 19293
= 19365 1
+ 12363 19058
+ 64 19367
+ 18949 19368
+ 12405 19060
+ 7076 19370
+ 19293 19371
= 19372 1
+ 18893 9827
+ 18890 19374
+ 12363 19375
+ 64 19376
+ 5 19377
+ 18915 18911
+ 18912 19379
+ 12405 19380
+ 7076 19381
+ 17 19382
= 19383 1
+ 5 19376
+ 64 19385
+ 17 19381
+ 7076 19387
= 19388 13109
= 19387 1
+ 5 19375
+ 12363 19391
+ 17 19380
+ 12405 19393
= 19394 12434
= 19393 1
+ 5 19374
+ 18890 19397
+ 17 19379
+ 18912 19399
= 19400 18939
+ 17 18946
+ 18915 25
= 19402 19403
spec 18544 18893 18545
spec 19404 9827 19405
refl 19398
law 19407
subst 19401 19397 19288 19406 19408
+ 17 18939
+ 18912 25
= 19410 19411
spec 18544 18890 18545
spec 19412 19374 19413
subst 19396 19398 19289 19409 19414
refl 19392
law 19416
subst 19395 19391 19289 19415 19417
+ 17 12434
+ 12405 25
= 19419 19420
spec 18544 12363 18545
spec 19421 19375 19422
subst 19390 19392 19290 19418 19423
refl 19386
law 19425
subst 19389 19385 19290 19424 19426
+ 17 13109
+ 7076 25
= 19428 19429
spec 18544 64 18545
spec 19430 19376 19431
subst 19384 19386 19291 19427 19432
+ 9827 19368
+ 5 19434
+ 18911 19371
+ 17 19436
= 19437 25
= 19436 1
+ 9827 19367
+ 64 19440
+ 18911 19370
+ 7076 19442
= 19443 13109
= 19442 1
+ 9827 19058
+ 12363 19446
+ 18911 19060
+ 12405 19448
= 19449 12434
= 19448 1
+ 9827 18893
+ 18890 19452
+ 18911 18915
+ 18912 19454
= 19455 18939
spec 18964 18893 18965
refl 19453
law 19458
subst 19456 19452 19374 19457 19459
+ 18911 18939
+ 18912 18962
= 19461 19462
+ 12372 8
+ 12372 1
+ 5 19465
= 19464 19466
all 19467
spec 34 9827 3007
spec 19468 18890 19469
spec 19463 18893 19470
subst 19451 19453 19375 19460 19471
refl 19447
law 19473
subst 19450 19446 19375 19472 19474
+ 18911 12434
+ 12405 18962
= 19476 19477
spec 19468 12363 19469
spec 19478 19058 19479
subst 19445 19447 19376 19475 19480
refl 19441
law 19482
subst 19444 19440 19376 19481 19483
+ 18911 13109
+ 7076 18962
= 19485 19486
spec 19468 64 19469
spec 19487 19367 19488
subst 19439 19441 19377 19484 19489
refl 19435
law 19491
subst 19438 19434 19377 19490 19492
+ 19293 1
+ 17 18962
= 19494 19495
spec 18225 9827 18226
spec 19496 19368 19497
subst 19373 19435 19378 19493 19498
subst 19373 19378 19291 19433 19499
* 51 18949
* 19360 18949
+ 19501 19502
* 51 19293
* 19363 19293
+ 19504 19505
= 19506 1
+ 18949 19502
+ 19293 19505
= 19509 19494
= 19505 1
+ 12363 18893
+ 19244 19512
+ 12405 18915
+ 19246 19514
= 19515 1
+ 18890 19512
+ 64 19517
+ 18912 19514
+ 7076 19519
= 19520 13109
+ 18912 12434
+ 12405 18939
= 19522 19523
+ 19001 1
+ 5 19525
= 19004 19526
all 19527
spec 34 18890 3007
spec 19528 12363 19529
spec 19524 18893 19530
refl 19518
law 19532
subst 19521 19517 19367 19531 19533
spec 19249 19512 19250
subst 19516 19518 19368 19534 19535
* 9849 18949
+ 19254 19537
* 5 19293
* 6249 19293
+ 19539 19540
= 19541 1
+ 19244 19537
+ 19246 19540
= 19544 19247
= 19540 1
* 9849 5
* 9849 9827
+ 19547 19548
* 6249 17
* 6249 18911
+ 19550 19551
= 19552 1
+ 12363 19548
+ 12405 19551
= 19555 12434
= 19551 1
* 112 9827
* 1 19558
* 127 18911
* 5 19560
= 19561 59
= 19560 1
* 314 112
* 274 127
= 19565 7070
refl 19564
law 19567
subst 19566 314 9827 19265 19568
= 1 19565
* 274 1
* 127 696
= 19571 19572
spec 12853 17 12854
spec 19573 112 19574
subst 19570 19564 19558 19575 19568
subst 19563 19564 19113 19569 19576
subst 19563 19113 18892 19126 19577
refl 19559
law 19579
subst 19562 19558 18892 19578 19580
= 6250 7104
spec 85 112 7080
spec 19582 9827 19583
subst 19557 19559 18893 19581 19584
refl 19554
law 19586
subst 19556 19548 18893 19585 19587
+ 1 19551
= 19552 19589
= 19550 1
* 1 148
* 5 146
= 19593 59
spec 19263 5 19264
refl 19592
law 19596
subst 19594 148 3012 19595 19597
spec 19582 5 19583
subst 19591 19592 12363 19598 19599
refl 19549
law 19601
subst 19590 19547 12363 19600 19602
subst 19553 19554 19512 19588 19603
* 6249 25
+ 19550 6250
= 19605 19606
* 6808 8
+ 6809 7114
= 19608 19609
all 19610
spec 74 9849 3007
spec 19611 5 19612
spec 19607 9827 19613
subst 19546 19549 19512 19604 19614
refl 19543
law 19616
subst 19545 19537 19512 19615 19617
+ 1 19540
= 19541 19619
refl 19538
law 19621
subst 19620 19254 19244 19259 19622
subst 19542 19543 19513 19618 19623
* 19363 1
+ 59 6250
= 19625 19626
spec 79 9849 18390
spec 19627 18949 19628
subst 19511 19538 19513 19624 19629
subst 19511 19513 19368 19536 19630
refl 19508
law 19632
subst 19510 19502 19368 19631 19633
+ 1 19505
= 19506 19635
= 19504 1
* 51 9827
+ 456 19638
* 51 18911
+ 11804 19640
= 19641 1
+ 5 19638
+ 17 19640
= 19644 25
spec 56 9827 3007
refl 19643
law 19647
subst 19645 19638 9827 19646 19648
+ 1 19640
= 19641 19650
refl 19639
law 19652
subst 19651 456 5 13173 19653
subst 19642 19643 18949 19649 19654
* 51 25
+ 11804 55
= 19656 19657
spec 13015 5 13016
spec 19658 9827 19659
subst 19637 19639 18949 19655 19660
refl 19503
law 19662
subst 19636 19501 18949 19661 19663
subst 19507 19508 19369 19634 19664
* 19364 1
+ 55 19625
= 19666 19667
spec 11868 19360 11869
spec 19668 18949 19669
subst 19366 19503 19369 19665 19670
subst 19366 19369 19291 19500 19671
* 19361 835
* 19364 275
= 19674 19666
refl 19673
law 19676
subst 19675 835 18949 19269 19677
* 1 275
= 18887 19679
= 655 1
+ 19360 51
+ 19363 51
= 19683 1
+ 51 9849
+ 1 19685
+ 5 231
= 19687 4800
spec 34 1 3007
spec 33 51 19689
spec 19688 9849 19690
+ 9849 51
+ 1 19692
+ 6249 51
+ 5 19694
= 19695 8
+ 6249 1
+ 1 6249
= 19697 19698
spec 15 9849 3007
spec 19699 51 19700
refl 19693
law 19702
subst 19696 19692 19685 19701 19703
+ 19363 1
+ 5 19697
= 19705 19706
spec 22 9849 18266
spec 19707 51 19708
subst 19684 19693 19686 19704 19709
subst 19684 19686 19361 19691 19710
s 19360
= 1 19683
+ 19360 0
s 19714
+ 19363 0
s 19716
= 19717 193
add0 19360
law 19719
refl 19715
law 19721
subst 19718 19714 19360 19720 19722
addS 19360 0
law 19724
subst 19684 19715 19712 19723 19725
refl 19682
law 19727
subst 19713 19682 19712 19726 19728
= 655 193
= 253 1
* 19033 1
* 4786 5
= 19733 1
+ 55 696
+ 456 284
= 19736 1
+ 1 696
+ 5 284
= 19739 8
spec 19263 1 19264
refl 19738
law 19742
subst 19740 696 9849 19741 19743
+ 1 284
= 19736 19745
refl 19735
law 19747
subst 19746 55 1 13549 19748
subst 19737 19738 19360 19744 19749
* 4786 1
+ 55 5347
= 19751 19752
spec 11868 112 11869
spec 19753 1 19754
subst 19734 19735 19360 19750 19755
= 253 64
refl 364
law 19758
subst 19757 268 19033 19237 19759
subst 19731 19732 19360 19756 19760
refl 834
law 19762
subst 19730 364 19360 19761 19763
subst 19681 19712 19682 19729 19764
subst 19681 19682 19361 19711 19765
refl 836
law 19767
subst 19680 834 19361 19766 19768
subst 19359 19673 19362 19678 19769
subst 19359 19362 19291 19672 19770
refl 837
law 19772
subst 19358 836 19291 19771 19773
subst 18889 19292 18899 19357 19774
subst 18889 18899 841 19287 19775
gen 19776
gen 19777
gen 19778
gen 19779
mp 846 18886 19780
intro 19781
imp 349 17694
all 19783
imp 19784 89
all 19785
imp 19786 89
imp 204 19787
all 19788
spec 19788 1 3007
spec 92 1 3007
mp 92 19790 19791
intro 19792
imp 376 17694
all 19794
imp 19795 89
all 19796
imp 19797 89
imp 241 19798
imp 19788 19799
all 19800
imp 1410 824
all 19802
imp 19803 89
all 19804
imp 19805 89
imp 97 19806
ind 19788
* 6 112
s 19809
* 19810 1
* 392 0
s 19812
= 19811 19813
imp 19814 89
all 19815
imp 19816 89
imp 1410 19817
all 19818
spec 19804 0 3007
spec 181 1 3007
imp 97 186
imp 474 19822
all 15301
spec 125 193 3007
spec 19824 0 19825
spec 19823 1 19826
mp 1410 19827 3007
mp 97 19828 7520
mp 180 19821 19829
intro 19830
dne 19831
intro 19832
gen 19833
mp 19819 19820 19834
intro 19835
intro 19836
mp 19807 19808 19837
spec 17633 5 17634
mp 102 19839 17636
mp 241 19840 3007
mp 204 3007 19841
* 17129 17
s 19843
= 17704 19844
imp 19845 89
all 19846
imp 19847 89
imp 9317 19848
all 19849
imp 19850 89
all 19851
imp 19852 89
* 780 5
= 19854 17906
imp 19855 89
all 19856
imp 19857 89
imp 19858 89
all 19859
* 886 5
= 19861 17918
imp 19862 89
all 19863
imp 19864 89
imp 19865 89
all 19866
imp 19867 89
imp 313 19868
imp 9136 19869
imp 17127 19870
imp 17120 19871
imp 16698 17177
imp 235 19873
all 19874
* 963 5
s 17944
= 19876 19877
imp 19878 89
all 19879
imp 19880 89
imp 19881 89
all 19882
imp 19883 89
imp 241 19884
imp 6069 19885
imp 19875 19886
imp 17173 19887
all 19888
= 231 590
imp 19890 89
all 19891
imp 19892 89
= 59 968
imp 19894 89
all 19895
imp 19896 89
imp 764 19897
imp 235 19898
all 19899
* 996 5
* 16430 1
s 19902
= 19901 19903
imp 19904 89
all 19905
imp 19906 89
imp 19907 89
all 19908
imp 19909 89
imp 241 19910
imp 775 19911
imp 19900 19912
imp 19893 19913
all 19914
all 19915
spec 796 112 3007
spec 19916 17 19917
spec 19889 17 19918
spec 19872 5 19919
mp 760 19920 3007
mp 771 19921 3007
spec 92 17 3007
mp 9080 19922 19923
mp 1018 19924 3007
= 7 248
imp 19926 89
all 19927
imp 19928 89
* 18049 17
s 19930
= 18077 19931
imp 19932 89
all 19933
imp 19934 89
imp 19929 19935
all 19936
imp 19937 89
all 19938
imp 19939 89
= 7 554
imp 19941 89
all 19942
imp 19943 89
* 17386 1
* 17417 17
s 19946
= 19945 19947
imp 19948 89
all 19949
imp 19950 89
imp 19944 19951
all 19952
imp 19953 89
all 19954
imp 19955 89
* 127 19931
+ 19957 17
* 18049 19958
s 19959
= 18077 19960
imp 19961 89
all 19962
imp 19963 89
imp 19929 19964
all 19965
* 17 17906
+ 19967 1
spec 19954 19968 3007
* 996 1
= 19970 5
imp 19971 89
all 19972
imp 19973 89
s 18150
* 17758 19975
* 112 19975
+ 19977 5
* 17129 19978
s 19979
= 1 19960
* 18049 1
s 19982
* 127 19983
+ 19984 1
* 18049 19985
s 19986
* 18051 19983
= 19987 19988
* 17417 1
s 19990
* 5 19991
+ 19992 1
* 17417 19993
s 19994
* 17417 5
s 19996
* 19997 19991
= 19995 19998
all 19999
spec 807 17129 3007
spec 20000 112 20001
spec 19989 5 20002
refl 19980
law 20004
subst 19981 19980 19976 20003 20005
imp 6811 89
* 18051 19931
= 18077 20008
imp 20009 89
all 20010
imp 20011 89
* 17417 247
s 20013
= 19970 20014
imp 20015 89
all 20016
imp 20017 89
* 20014 5
= 19970 20019
imp 20020 89
all 20021
imp 20022 89
imp 20018 20023
= 18001 17
imp 20025 89
all 20026
imp 20027 89
= 18001 69
imp 20029 89
all 20030
imp 20031 89
imp 20028 20032
all 20033
* 193 553
s 20035
spec 707 20036 3007
spec 20034 17758 20037
spec 20024 19975 20038
= 19945 20014
imp 20040 89
all 20041
imp 20042 89
imp 2745 20043
spec 20044 1 3007
spec 210 1 3007
spec 209 127 20046
spec 710 1 3007
spec 709 127 20048
mp 19929 20049 3007
mp 5914 20047 20050
mp 20007 20051 3007
mp 283 20045 20052
mp 18081 20039 20053
mp 20012 3007 20054
intro 20055
* 17417 112
s 20057
* 20014 20058
= 19945 20059
imp 20060 89
all 20061
imp 20062 89
subst 5349 1 127 3007 5460
* 554 968
s 20065
* 20066 1
= 20067 5
imp 20068 89
all 20069
imp 20070 89
* 19975 17758
= 1 20008
* 18051 1
* 1 18051
= 20074 20075
spec 66 17758 3007
spec 20076 19975 20077
refl 19976
law 20079
subst 20073 19976 20072 20078 20080
* 16400 1
= 20082 19931
imp 20083 89
all 20084
imp 20085 89
= 20067 20058
imp 20087 89
all 20088
imp 20089 89
* 20058 5
= 20067 20091
imp 20092 89
all 20093
imp 20094 89
imp 20090 20095
* 1118 1001
s 20097
* 20098 1
= 20099 17
imp 20100 89
all 20101
imp 20102 89
= 20099 69
imp 20104 89
all 20105
imp 20106 89
imp 20103 20107
all 20108
spec 707 16371 3007
spec 20109 19975 20110
spec 20096 17758 20111
* 16371 17
= 20113 19975
spec 20084 17 3007
mp 20114 20115 3007
intro 20116
mp 20086 20112 20117
subst 20071 20072 19976 20081 20118
subst 20063 127 1 20064 20119
mp 20012 3007 20120
intro 20121
mp 20007 20056 20122
intro 20123
dne 20124
subst 19974 19976 19980 20006 20125
intro 20126
gen 20127
mp 19966 19969 20128
intro 20129
mp 19956 3007 20130
intro 20131
gen 20132
mp 19857 3007 20133
intro 20134
dne 20135
mp 19940 3007 20136
intro 20137
gen 20138
mp 19860 19925 20139
intro 20140
dne 20141
mp 19853 3007 20142
intro 20143
gen 20144
mp 19786 19842 20145
intro 20146
dne 20147
intro 20148
intro 20149
gen 20150
mp 19801 19838 20151
mp 19789 19793 20152
intro 20153
intro 20154
gen 20155
gen 20156
mp 833 19782 20157
intro 20158
s 148
* 17 20160
+ 20161 5
* 112 20162
s 20163
= 20164 1
* 17 17
* 5 20166
* 1 20167
+ 7086 7076
+ 20168 20169
+ 51 20170
s 314
* 20172 20160
= 1 20173
= 20173 1
+ 51 7076
+ 51 7086
* 20176 20177
+ 51 9827
+ 51 3012
* 20179 20180
= 20181 1
+ 20168 7076
+ 20177 20183
* 5 18892
+ 20185 9827
+ 20180 20186
= 20187 1
+ 7086 20183
+ 51 20189
+ 3012 20186
+ 51 20191
= 20192 231
+ 20185 1
+ 3012 20194
+ 3012 1
+ 20185 20196
= 20195 20197
+ 2928 8
+ 5 2929
= 20199 20200
all 20201
spec 34 7086 3007
spec 20202 20168 20203
spec 20198 7076 20204
refl 20190
law 20206
subst 20193 20189 20170 20205 20207
+ 20180 1
+ 51 20196
= 20209 20210
spec 4802 7086 4803
spec 20211 20183 20212
subst 20188 20190 20171 20208 20213
* 51 20177
* 7076 20177
+ 20215 20216
* 51 20180
* 9827 20180
+ 20218 20219
= 20220 1
+ 20177 20216
+ 20180 20219
= 20223 20209
= 20219 1
+ 7076 20168
+ 9827 1
+ 1 9827
= 20227 20228
spec 15 7076 3007
spec 20229 20168 20230
* 7076 7086
+ 19183 20232
* 9827 51
* 9827 3012
+ 20234 20235
= 20236 1
+ 7076 20232
+ 9827 20235
= 20239 20227
= 20235 1
* 1 20166
* 5 20242
* 5 18891
* 17 20244
= 20245 1
* 64 20166
spec 7079 20166 7081
* 59 20166
* 69 18891
* 1 18891
= 20250 20251
refl 20249
law 20253
subst 20252 59 64 7089 20254
= 1 20250
spec 84 20166 7099
subst 20256 20249 20243 20257 20254
subst 20246 20249 20247 20255 20258
subst 20246 20247 20168 20248 20259
* 17 7086
* 5 20261
* 112 3012
* 17 20263
= 20264 70
= 20263 1
* 7086 17
* 3012 1
* 5 696
= 20268 20269
spec 85 17 7080
spec 20270 17 20271
* 70 17
* 148 112
= 20274 9849
spec 9872 1 9873
refl 20273
law 20277
subst 20275 70 7086 20276 20278
= 1 20274
spec 19123 1 19124
spec 7096 17 20281
subst 20280 20273 20261 20282 20278
subst 20266 20273 20267 20279 20283
subst 20266 20267 20242 20272 20284
refl 20262
law 20286
subst 20265 20261 20242 20285 20287
spec 9883 7086 9884
subst 20241 20262 20243 20288 20289
subst 20241 20243 20168 20260 20290
refl 20238
law 20292
subst 20240 20232 20168 20291 20293
+ 1 20235
= 20236 20295
spec 53 7076 3007
refl 20233
law 20298
subst 20296 19183 7076 20297 20299
subst 20237 20238 20226 20294 20300
* 9827 231
+ 20234 9881
= 20302 20303
* 18911 8
* 18911 5
+ 20306 19118
= 20305 20307
all 20308
spec 74 7076 3007
spec 20309 51 20310
spec 20304 7086 20311
subst 20225 20233 20226 20301 20312
subst 20225 20226 20183 20231 20313
refl 20222
law 20315
subst 20224 20216 20183 20314 20316
+ 1 20219
= 20220 20318
= 20218 1
* 51 51
* 51 7086
+ 20321 20322
* 51 3012
+ 20321 20324
= 20325 1
+ 51 20322
+ 51 20324
= 20328 231
spec 56 7086 3007
refl 20327
law 20331
subst 20329 20322 7086 20330 20332
+ 1 20324
= 20325 20334
spec 56 51 3007
refl 20323
law 20337
subst 20335 20321 51 20336 20338
subst 20326 20327 20177 20333 20339
* 51 231
+ 20321 55
= 20341 20342
spec 13015 51 13016
spec 20343 7086 20344
subst 20320 20323 20177 20340 20345
refl 20217
law 20347
subst 20319 20215 20177 20346 20348
subst 20221 20222 20184 20317 20349
* 20179 1
+ 55 9881
= 20351 20352
spec 11868 7076 11869
spec 20353 20177 20354
subst 20182 20217 20184 20350 20355
subst 20182 20184 20171 20214 20356
* 20176 798
* 20179 20160
= 20359 20351
= 20160 1
+ 7086 51
+ 1 3012
= 20196 20363
spec 15 7086 3007
spec 20364 51 20365
s 7086
+ 3012 51
= 1 20368
= 20368 1
+ 7086 0
s 20371
s 3013
= 20373 193
add0 7086
law 20375
refl 20372
law 20377
subst 20374 20371 7086 20376 20378
addS 7086 0
law 20380
subst 20370 20372 20367 20379 20381
refl 20362
law 20383
subst 20369 20362 20367 20382 20384
= 20160 193
refl 798
law 20387
subst 20386 70 7086 20276 20388
subst 20361 20367 20362 20385 20389
subst 20361 20362 20177 20366 20390
refl 20358
law 20392
subst 20360 798 20177 20391 20393
* 1 20160
= 20173 20395
= 20172 1
+ 7076 51
spec 20229 51 20230
s 7076
+ 9827 51
= 1 20401
= 20401 1
+ 7076 0
s 20404
+ 9827 0
s 20406
= 20407 193
add0 7076
law 20409
refl 20405
law 20411
subst 20408 20404 7076 20410 20412
addS 7076 0
law 20414
subst 20403 20405 20400 20413 20415
refl 20398
law 20417
subst 20402 20398 20400 20416 20418
= 20172 193
refl 803
law 20421
subst 20420 69 7076 9874 20422
subst 20397 20400 20398 20419 20423
subst 20397 20398 20176 20399 20424
refl 804
law 20426
subst 20396 803 20176 20425 20427
subst 20175 20358 20178 20394 20428
subst 20175 20178 20171 20357 20429
subst 20174 804 20171 20430 20427
+ 20170 51
+ 3012 9827
+ 20185 20433
+ 20434 51
= 20435 1
+ 51 20169
+ 20168 20437
+ 20185 231
+ 51 20194
= 20439 20440
* 17 18914
+ 20442 8
+ 20442 1
+ 5 20444
= 20443 20445
all 20446
spec 34 20168 3007
spec 20447 51 20448
spec 20441 20169 20449
+ 20169 51
+ 20168 20451
+ 20433 51
+ 20185 20453
= 20454 20194
= 20453 1
+ 7086 20176
+ 3012 231
= 20458 20210
spec 20202 51 20203
spec 20459 7076 20460
+ 7086 20398
+ 3012 20401
= 20463 20196
refl 20462
law 20465
subst 20464 20398 20176 20399 20466
+ 20433 1
+ 3012 20227
= 20468 20469
+ 2928 5
+ 20471 1
= 20472 20199
all 20473
spec 23 7086 3007
spec 20474 7076 20475
spec 20470 51 20476
subst 20456 20462 20457 20467 20477
subst 20456 20457 20437 20461 20478
refl 20452
law 20480
subst 20455 20451 20437 20479 20481
+ 20434 1
+ 20185 20468
= 20483 20484
+ 20442 5
+ 20486 1
= 20487 20443
all 20488
spec 23 20168 3007
spec 20489 20169 20490
spec 20485 51 20491
subst 20436 20452 20438 20482 20492
subst 20436 20438 20171 20450 20493
s 20170
= 1 20435
+ 20170 0
s 20497
+ 20434 0
s 20499
= 20500 193
add0 20170
law 20502
refl 20498
law 20504
subst 20501 20497 20170 20503 20505
addS 20170 0
law 20507
subst 20436 20498 20495 20506 20508
refl 20432
law 20510
subst 20496 20432 20495 20509 20511
= 20164 193
= 20163 1
* 1 7076
+ 20515 5
+ 1 20516
* 17 20517
* 5 9827
+ 20519 17
+ 5 20520
* 112 20521
= 20522 1
* 17 20516
+ 70 20524
* 112 20520
+ 148 20526
= 20527 1
+ 7086 20524
+ 3012 20526
= 20530 20196
= 20526 1
* 17 20515
+ 20533 69
* 112 20519
+ 20535 314
= 20536 1
+ 20168 69
+ 20185 314
= 20539 20194
refl 20538
law 20541
subst 20540 69 7076 9874 20542
+ 1 314
= 20536 20544
= 20535 1
* 17 7076
* 1 20547
* 5 19558
= 20549 59
= 19558 1
* 7076 17
spec 9883 17 9884
* 69 17
= 19564 9849
refl 20554
law 20556
subst 20555 69 7076 9874 20557
= 1 19564
* 314 1
* 112 70
= 20560 20561
spec 19123 5 19124
spec 20562 17 20563
subst 20559 20554 20547 20564 20557
subst 20551 20554 20552 20558 20565
subst 20551 20552 20167 20553 20566
refl 20548
law 20568
subst 20550 20547 20167 20567 20569
* 7086 7076
spec 20270 7076 20271
* 70 7076
* 148 9827
= 20574 18890
refl 20573
law 20576
subst 20575 70 7086 20276 20577
= 1 20574
spec 7096 7076 20281
subst 20579 20573 20533 20580 20577
subst 20546 20573 20571 20578 20581
subst 20546 20571 20548 20572 20582
subst 20546 20548 20168 20570 20583
refl 20534
law 20585
subst 20545 20533 20168 20584 20586
subst 20537 20538 20183 20543 20587
+ 20519 1
* 112 20589
+ 20535 696
= 20590 20591
spec 19091 20515 19092
spec 20592 5 20593
subst 20532 20534 20183 20588 20594
refl 20529
law 20596
subst 20531 20524 20183 20595 20597
+ 1 20526
= 20527 20599
refl 20525
law 20601
subst 20600 70 7086 20276 20602
subst 20528 20529 20189 20598 20603
spec 19091 1 19092
spec 13530 20516 20605
subst 20523 20525 20189 20604 20606
subst 20523 20189 20170 20205 20607
= 20163 696
= 20162 1
+ 20516 1
+ 20520 5
= 20612 1
+ 20515 13
+ 20519 8
+ 5 20589
= 20615 20616
* 17 18911
+ 20618 8
+ 20618 1
+ 5 20620
= 20619 20621
all 20622
spec 34 20515 3007
spec 20623 1 20624
spec 20617 5 20625
+ 20515 8
+ 20519 18
= 20628 20589
refl 20627
law 20630
subst 20629 8 13 18502 20631
+ 20520 1
+ 20519 25
= 20633 20634
+ 20618 5
+ 20636 1
= 20637 20619
all 20638
spec 23 20515 3007
spec 20639 5 20640
spec 20635 1 20641
subst 20613 20627 20614 20632 20642
subst 20613 20614 20517 20626 20643
= 20162 13
= 20161 1
* 5 20177
* 17 20180
= 20648 1
+ 5 20515
spec 17667 20515 17668
* 5 7086
+ 9716 20652
* 17 3012
+ 18319 20654
= 20655 1
+ 5 20652
+ 17 20654
= 20658 25
= 20654 1
* 64 17
spec 7079 17 7081
* 69 112
= 20663 9849
refl 6420
law 20665
subst 20664 59 64 7089 20666
= 1 20663
spec 84 17 7099
subst 20668 6420 20652 20669 20666
subst 20660 6420 20661 20667 20670
subst 20660 20661 20515 20662 20671
refl 20657
law 20673
subst 20659 20652 20515 20672 20674
+ 1 20654
= 20655 20676
refl 20653
law 20678
subst 20677 9716 5 18337 20679
subst 20656 20657 20650 20675 20680
spec 18344 7086 18345
subst 20649 20653 20650 20681 20682
subst 20649 20650 20516 20651 20683
= 20161 70
refl 799
law 20686
subst 20685 798 20177 20391 20687
subst 20646 20647 20516 20684 20688
refl 800
law 20690
subst 20645 799 20516 20689 20691
subst 20610 20611 20517 20644 20692
refl 801
law 20694
subst 20609 800 20517 20693 20695
subst 20514 20518 20170 20608 20696
refl 802
law 20698
subst 20513 801 20170 20697 20699
subst 20165 20495 20432 20512 20700
subst 20165 20432 20171 20494 20701
subst 20165 20171 804 20431 20702
gen 20703
gen 20704
gen 20705
mp 808 20159 20706
intro 20707
* 15733 5
* 16371 1
s 20710
= 20709 20711
imp 20712 89
all 20713
imp 20714 89
imp 20715 89
all 20716
imp 20717 89
= 58 247
imp 20719 89
all 20720
spec 17126 193 3007
spec 528 1 3007
mp 528 20722 20723
imp 932 186
imp 5770 20725
spec 19824 17 19825
spec 20726 112 20727
+ 193 5
= 20729 17
spec 347 5 3007
+ 6 17
= 20732 1
+ 51 13
+ 168 5
= 1 20735
= 20735 1
+ 4958 5
= 20738 1
+ 51 18
= 20740 231
refl 4800
law 20742
subst 20741 8 13 18502 20743
+ 4958 1
+ 51 25
= 20745 20746
spec 4802 5 4803
spec 20747 1 20748
subst 20739 4800 20734 20744 20749
= 20735 13
= 168 1
+ 5 51
spec 17667 51 17668
+ 17 51
= 1 20755
= 20755 1
s 6152
s 9502
= 20759 193
refl 20758
law 20761
subst 20760 6152 5 9711 20762
addS 5 0
law 20764
subst 20757 20758 6 20763 20765
refl 20753
law 20767
subst 20756 20753 6 20766 20768
subst 20752 20753 4798 20754 20769
refl 7
law 20771
subst 20751 6 4798 20770 20772
subst 20737 4799 20734 20750 20773
subst 20736 7 20734 20774 20772
+ 231 5
spec 4802 1 4803
spec 4801 5 20777
= 20732 42
= 6 1
+ 1 51
spec 15 1 3007
spec 14 51 20782
= 1 20753
= 20753 1
s 6144
= 20758 193
refl 20786
law 20788
subst 20787 6144 1 6159 20789
addS 1 0
law 20791
subst 20785 20786 193 20790 20792
refl 20781
law 20794
subst 20784 20781 193 20793 20795
subst 20780 20781 231 20783 20796
refl 20729
law 20798
subst 20779 193 231 20797 20799
subst 20733 20776 20734 20778 20800
subst 20733 20734 7 20775 20801
subst 20733 7 17 3007 20802
mp 20730 20731 20803
intro 20804
mp 349 20728 20805
mp 1850 20806 3007
mp 313 20724 20807
* 17272 5
s 20082
= 20809 20810
imp 20811 89
all 20812
imp 20813 89
imp 20814 89
all 20815
imp 20816 89
* 15733 1
* 15732 15732
* 15732 20819
s 20820
= 20818 20821
imp 20822 89
all 20823
= 231 15732
imp 20825 89
all 20826
imp 20827 89
spec 748 776 3007
= 231 253
imp 20830 89
all 20831
imp 20832 89
imp 235 20833
imp 17852 20834
spec 646 168 3007
spec 20835 247 20836
mp 17848 20837 17883
mp 17173 20838 3007
mp 20828 20829 20839
* 248 968
s 20841
* 20842 5
s 20067
= 20843 20844
imp 20845 89
all 20846
imp 20847 89
imp 20848 89
all 20849
imp 20850 89
* 245 17
* 245 17271
* 20852 20853
+ 20854 5
* 17272 20855
= 20856 20810
imp 20857 89
all 20858
imp 20859 89
* 268 15732
* 14449 20861
+ 20862 1
spec 20849 20863 3007
* 15733 20863
* 16371 20862
s 20866
= 20865 20867
spec 20858 20862 3007
= 20856 1
* 15733 20862
+ 20871 20818
* 17272 20854
+ 20873 20809
= 20874 1
+ 20871 20821
* 17271 17271
* 17271 20877
s 20878
+ 20873 20879
= 20880 1
* 885 20862
s 20882
+ 20871 20883
* 16284 20854
s 20885
+ 20873 20886
= 20887 1
+ 15733 885
* 20889 20862
s 20890
+ 17272 16284
* 20892 20854
s 20893
* 1 20854
s 20895
= 20894 20896
= 1 16400
= 16400 1
+ 268 168
* 20900 553
s 20901
+ 245 268
* 20903 590
s 20904
= 20905 1
+ 15732 885
s 20907
= 1 20892
+ 17272 1
+ 17271 1
s 20911
= 20910 20912
spec 11 15732 3007
spec 20913 885 20914
refl 20889
law 20916
subst 20909 20889 20908 20915 20917
= 20905 193
* 20903 1
+ 256 364
= 20920 20921
+ 248 5
* 20923 1
+ 10659 59
= 20924 20925
all 20926
spec 80 268 3007
spec 20927 168 20928
spec 20922 553 20929
refl 20902
law 20931
subst 20919 20901 20907 20930 20932
subst 20906 20908 20889 20918 20933
s 10445
= 16400 20935
s 1539
= 1 20903
addS 268 17
law 20939
refl 20900
law 20941
subst 20938 20900 20937 20940 20942
= 248 193
+ 245 112
= 1 20945
refl 1539
law 20947
subst 20946 1539 127 3007 20948
refl 245
law 20950
subst 20944 127 1539 20949 20951
subst 18472 20937 20900 20943 20952
refl 16371
law 20954
subst 20936 245 20900 20953 20955
subst 20899 20902 20889 20934 20956
subst 20898 16371 20889 20957 20955
refl 20891
law 20959
subst 20897 20889 16371 20958 20960
+ 20871 20882
s 20962
+ 20873 20885
s 20964
= 20965 193
= 1 20893
* 20892 1
* 17272 1
* 16284 1
+ 20969 20970
= 20968 20971
+ 20842 5
* 20973 1
* 20842 1
+ 20975 59
= 20974 20976
all 20977
spec 80 15733 3007
spec 20978 885 20979
spec 20972 20862 20980
refl 20890
law 20982
subst 20967 20890 20962 20981 20983
refl 20963
law 20985
subst 20966 20962 20890 20984 20986
addS 20871 20882
law 20988
subst 20888 20963 20891 20987 20989
subst 20888 20891 20867 20961 20990
+ 20873 193
= 20880 20992
= 1 20885
= 20885 1
* 168 14449
* 553 20861
* 20996 20997
* 590 20853
* 1 20999
= 21000 20878
* 268 20852
= 1 21002
= 21002 1
* 268 475
* 245 15474
= 21006 256
refl 21005
law 21008
subst 21007 475 553 3007 21009
+ 20519 3012
+ 7076 21011
+ 5 21012
= 1 21006
= 21006 1
+ 5 7076
* 19033 21016
* 4786 18894
= 21018 1
+ 21016 21011
+ 18894 1
+ 17 20227
= 21021 21022
spec 18225 7076 18226
spec 21023 21011 21024
* 51 21016
* 112 21016
+ 21026 21027
* 51 18894
* 127 18894
+ 21029 21030
= 21031 1
+ 21016 21027
+ 18894 21030
= 21034 21021
= 21030 1
+ 3012 20519
+ 1 2928
= 2929 21038
spec 15 3012 3007
spec 21039 20519 21040
* 112 7076
+ 148 21042
* 127 9827
+ 146 21044
= 21045 1
+ 3012 21042
+ 2928 21044
= 21048 2929
= 21044 1
* 5 314
* 17 274
= 21052 70
refl 21051
law 21054
subst 21053 314 9827 19265 21055
* 3012 17
* 2928 1
* 17 5347
= 21058 21059
spec 7097 112 7098
spec 21060 17 21061
* 148 17
* 146 112
= 21064 9849
refl 21063
law 21066
subst 21065 148 3012 19595 21067
= 1 21064
* 146 1
* 127 70
= 21070 21071
spec 12853 5 12854
spec 21072 17 21073
subst 21069 21063 21042 21074 21067
subst 21050 21063 21057 21068 21075
subst 21050 21057 21051 21062 21076
subst 21050 21051 20519 21056 21077
refl 21047
law 21079
subst 21049 21042 20519 21078 21080
+ 1 21044
= 21045 21082
refl 21043
law 21084
subst 21083 148 3012 19595 21085
subst 21046 21047 21037 21081 21086
* 127 25
+ 146 5347
= 21088 21089
* 247 8
+ 7105 6807
= 21091 21092
all 21093
spec 74 112 3007
spec 21094 5 21095
spec 21090 7076 21096
subst 21036 21043 21037 21087 21097
subst 21036 21037 21011 21041 21098
refl 21033
law 21100
subst 21035 21027 21011 21099 21101
+ 1 21030
= 21031 21103
= 21029 1
* 51 7076
+ 456 21106
+ 11804 19638
= 21108 1
+ 5 21106
+ 17 19638
= 21111 25
spec 56 7076 3007
refl 21110
law 21114
subst 21112 21106 7076 21113 21115
+ 1 19638
= 21108 21117
refl 21107
law 21119
subst 21118 456 5 13173 21120
subst 21109 21110 21016 21116 21121
spec 19658 7076 19659
subst 21105 21107 21016 21122 21123
refl 21028
law 21125
subst 21104 21026 21016 21124 21126
subst 21032 21033 21020 21102 21127
spec 19753 21016 19754
subst 21019 21028 21020 21128 21129
subst 21019 21020 21013 21025 21130
* 19033 475
* 4786 15474
= 21133 19751
= 15474 1
* 4958 5
* 19033 17
= 21137 1
+ 456 69
+ 11804 314
= 21140 1
+ 5 69
+ 17 314
= 21143 25
refl 21142
law 21145
subst 21144 69 7076 9874 21146
= 21140 20544
refl 21139
law 21149
subst 21148 456 5 13173 21150
subst 21141 21142 21016 21147 21151
= 19732 19735
spec 11868 17 11869
spec 21153 5 21154
subst 21138 21139 21016 21152 21155
= 15474 7086
= 268 1
spec 16809 51 16810
= 1 19220
= 19220 1
= 19224 193
add0 17
law 21163
refl 20759
law 21165
subst 21162 9502 17 21164 21166
addS 17 0
law 21168
subst 21161 20759 168 21167 21169
refl 20755
law 21171
subst 21160 20755 168 21170 21172
subst 21158 20755 4958 21159 21173
refl 475
law 21175
subst 21157 168 4958 21174 21176
subst 21135 21136 21016 21156 21177
refl 21132
law 21179
subst 21134 475 21016 21178 21180
* 1 15474
= 21006 21182
subst 21183 268 19033 19237 21009
subst 21015 21132 21017 21181 21184
subst 21015 21017 21013 21131 21185
subst 21014 21005 21013 21186 21009
+ 5 3012
* 4958 21188
+ 17 2928
* 19033 21190
= 21191 1
+ 7076 20519
+ 21188 21193
+ 9827 20618
+ 21190 21195
= 21196 1
+ 3012 21193
+ 5 21198
+ 2928 21195
+ 17 21200
= 21201 25
= 21200 1
+ 7076 21037
+ 2928 20618
+ 9827 21205
= 21206 20227
refl 21204
law 21208
subst 21207 21037 21011 21041 21209
+ 2928 20227
+ 9827 2929
= 21211 21212
+ 2942 8
+ 5 2943
= 21214 21215
all 21216
spec 34 3012 3007
spec 21217 7076 21218
spec 21213 20519 21219
subst 21203 21204 21012 21210 21220
refl 21199
law 21222
subst 21202 21198 21012 21221 21223
+ 21190 1
+ 17 2929
= 21225 21226
spec 18225 3012 18226
spec 21227 21193 21228
subst 21197 21199 21013 21224 21229
* 51 21188
* 17 21188
+ 21231 21232
* 51 21190
* 112 21190
+ 21234 21235
= 21236 1
+ 21188 21232
+ 21190 21235
= 21239 21225
= 21235 1
+ 69 20654
* 112 2928
+ 314 21243
= 21244 1
+ 7076 20654
+ 9827 21243
= 21247 20227
= 21243 1
* 7076 112
spec 9883 112 9884
* 314 127
= 21252 7070
refl 20663
law 21254
subst 21253 69 7076 9874 21255
= 1 21252
spec 20562 112 20563
subst 21257 20663 20654 21258 21255
subst 21249 20663 21250 21256 21259
subst 21249 21250 20519 21251 21260
refl 21246
law 21262
subst 21248 20654 20519 21261 21263
+ 1 21243
= 21244 21265
refl 21242
law 21267
subst 21266 69 7076 9874 21268
subst 21245 21246 21193 21264 21269
* 112 25
+ 314 696
= 21271 21272
spec 19091 5 19092
spec 21273 3012 21274
subst 21241 21242 21193 21270 21275
refl 21238
law 21277
subst 21240 21232 21193 21276 21278
+ 1 21235
= 21236 21280
= 21234 1
+ 456 20324
* 51 2928
+ 11804 21284
= 21285 1
+ 5 20324
+ 17 21284
= 21288 25
spec 56 3012 3007
refl 21287
law 21291
subst 21289 20324 3012 21290 21292
+ 1 21284
= 21285 21294
refl 21283
law 21296
subst 21295 456 5 13173 21297
subst 21286 21287 21188 21293 21298
spec 19658 3012 19659
subst 21282 21283 21188 21299 21300
refl 21233
law 21302
subst 21281 21231 21188 21301 21303
subst 21237 21238 21194 21279 21304
spec 21153 21188 21154
subst 21192 21233 21194 21305 21306
subst 21192 21194 21013 21230 21307
* 4958 14449
* 19033 20852
= 21310 19732
= 20852 1
* 19033 5
* 4786 17
= 21314 1
+ 456 148
+ 11804 146
= 21317 1
+ 5 148
+ 17 146
= 21320 25
refl 21319
law 21322
subst 21321 148 3012 19595 21323
+ 1 146
= 21317 21325
refl 21316
law 21327
subst 21326 456 5 13173 21328
subst 21318 21319 21188 21324 21329
spec 19753 5 19754
subst 21315 21316 21188 21330 21331
= 20852 7086
refl 14449
law 21334
subst 21333 268 19033 19237 21335
subst 21312 21313 21188 21332 21336
refl 21309
law 21338
subst 21311 14449 21188 21337 21339
* 1 20852
= 21002 21341
refl 20996
law 21343
subst 21342 168 4958 21174 21344
subst 21004 21309 21189 21340 21345
subst 21004 21189 21013 21308 21346
subst 21004 21013 21005 21187 21347
subst 21004 21005 15732 21010 21348
subst 21003 20996 15732 21349 21344
* 17271 1
= 21351 20878
= 1 20999
= 20999 1
* 553 268
* 21355 15732
* 590 245
* 21357 17271
* 1 17271
= 21358 21359
spec 10459 268 10460
refl 21356
law 21362
subst 21360 21355 15732 21361 21363
= 1 21358
* 21357 1
* 590 256
= 21366 21367
spec 10489 268 10490
spec 21368 15732 21369
subst 21365 21356 20997 21370 21363
subst 21354 21356 20819 21364 21371
refl 20997
law 21373
subst 21353 20997 20819 21372 21374
refl 20820
law 21376
subst 21352 20819 20997 21375 21377
subst 21001 15732 20996 21350 21378
* 20852 1
* 16284 21380
* 21002 9813
= 21381 21382
* 16330 59
* 253 13386
= 21384 21385
all 21386
* 11779 59
* 598 70
= 21388 21389
all 21390
all 21391
spec 755 168 3007
spec 21392 553 21393
spec 21387 14449 21394
spec 21383 20861 21395
subst 20995 20998 20820 21379 21396
refl 20882
law 21398
subst 20994 20882 20820 21397 21399
refl 20876
law 21401
subst 20993 20820 20882 21400 21402
subst 20881 20884 20867 20991 21403
+ 20873 1
= 20874 21405
refl 20872
law 21407
subst 21406 20818 20821 3007 21408
subst 20875 20876 20867 21404 21409
+ 20854 1
* 17272 21411
+ 20873 20969
= 21412 21413
* 20842 8
+ 20843 20975
= 21415 21416
all 21417
spec 74 15733 3007
spec 21418 20862 21419
spec 21414 1 21420
subst 20870 20872 20867 21410 21421
mp 20868 20869 21422
intro 21423
mp 20860 20864 21424
intro 21425
mp 20851 3007 21426
intro 21427
gen 21428
mp 20824 20840 21429
intro 21430
dne 21431
mp 20817 3007 21432
intro 21433
gen 21434
mp 20721 20808 21435
intro 21436
dne 21437
mp 20718 3007 21438
intro 21439
gen 21440
mp 240 3007 21441
intro 21442
dne 21443
intro 21444
intro 21445
intro 21446
intro 21447
gen 21448
gen 21449
gen 21450
gen 21451
mp 797 20708 21452
intro 21453
* 274 69
= 21455 1
* 112 83
* 112 69
* 127 21458
= 21459 1
* 112 7078
* 146 148
= 1 21462
spec 21072 70 21073
refl 751
law 21465
subst 21463 751 21461 21464 21466
= 21459 5347
= 21458 1
* 17 148
= 1 21470
= 21470 1
= 21470 70
refl 7078
law 21474
subst 21473 70 7086 20276 21475
subst 21472 20652 20515 20672 21476
subst 21471 7078 20515 21477 21475
* 17 64
= 21042 1
* 1 69
= 21051 59
refl 21481
law 21483
subst 21482 69 7076 9874 21484
* 7086 5
spec 20270 5 20271
= 21063 7086
refl 6332
law 21489
subst 21488 70 7086 20276 21490
= 1 21063
spec 7096 5 20281
subst 21492 6332 21479 21493 21490
subst 21480 6332 21486 21491 21494
subst 21480 21486 21481 21487 21495
subst 21480 21481 20515 21485 21496
= 21458 696
refl 83
law 21499
subst 21498 59 64 7089 21500
subst 21469 21479 20515 21497 21501
subst 21469 20515 7078 21478 21502
refl 21457
law 21504
subst 21468 83 7078 21503 21505
subst 21460 21461 751 21467 21506
spec 19573 59 19574
subst 21456 21457 751 21507 21508
gen 21509
gen 21510
gen 21511
gen 21512
mp 756 21454 21513
intro 21514
spec 236 1 3007
mp 235 21516 3007
* 17 20166
s 21518
= 625 21519
imp 21520 89
all 21521
imp 21522 89
s 59
* 6 21524
= 21525 743
spec 21521 21524 3007
s 64
* 193 21528
* 1 1
* 1 21530
s 21531
= 21529 21532
subst 5309 5 193 3007 5345
* 6 5
s 21535
* 15969 21536
= 21537 1
+ 21530 21531
+ 21530 21539
+ 21530 21540
+ 1 21541
+ 1 21542
+ 1 21543
+ 51 21544
+ 51 21545
* 193 193
* 193 21547
s 21548
* 6 6
* 6 21550
s 21551
= 1 21552
= 21552 1
+ 21545 51
+ 741 742
+ 741 21556
+ 741 21557
+ 5 21558
+ 5 21559
+ 5 21560
+ 51 21561
+ 21562 51
= 21563 1
+ 21544 51
+ 51 21565
+ 21561 51
+ 51 21567
= 21568 231
= 21567 1
+ 51 21543
+ 1 21571
spec 19688 21543 19690
+ 21543 51
+ 1 21574
+ 21560 51
+ 5 21576
= 21577 8
= 21576 1
+ 51 21542
+ 1 21580
spec 19688 21542 19690
+ 21542 51
+ 1 21583
+ 21559 51
+ 5 21585
= 21586 8
= 21585 1
+ 51 21541
+ 1 21589
spec 19688 21541 19690
+ 21541 51
+ 1 21592
+ 21558 51
+ 5 21594
= 21595 8
= 21594 1
+ 51 21540
+ 21530 21598
+ 741 231
+ 741 1
+ 51 21601
= 21600 21602
+ 20166 8
+ 20166 1
+ 5 21605
= 21604 21606
all 21607
spec 34 21530 3007
spec 21608 51 21609
spec 21603 21540 21610
+ 21540 51
+ 21530 21612
+ 21557 51
+ 741 21614
= 21615 21601
= 21614 1
+ 51 21539
+ 21530 21618
spec 21603 21539 21610
+ 21539 51
+ 21530 21621
+ 21556 51
+ 741 21623
= 21624 21601
= 21623 1
+ 51 21531
+ 21530 21627
spec 21603 21531 21610
+ 21531 51
+ 21530 21630
+ 742 51
+ 741 21632
= 21633 21601
+ 742 1
+ 1 742
= 21635 21636
spec 15 21531 3007
spec 21637 51 21638
refl 21631
law 21640
subst 21634 21630 21627 21639 21641
+ 21556 1
+ 741 21635
= 21643 21644
+ 20166 5
+ 21646 1
= 21647 21604
all 21648
spec 23 21530 3007
spec 21649 21531 21650
spec 21645 51 21651
subst 21626 21631 21628 21642 21652
subst 21626 21628 21618 21629 21653
refl 21622
law 21655
subst 21625 21621 21618 21654 21656
+ 21557 1
+ 741 21643
= 21658 21659
spec 21649 21539 21650
spec 21660 51 21661
subst 21617 21622 21619 21657 21662
subst 21617 21619 21598 21620 21663
refl 21613
law 21665
subst 21616 21612 21598 21664 21666
+ 21558 1
+ 741 21658
= 21668 21669
spec 21649 21540 21650
spec 21670 51 21671
subst 21597 21613 21599 21667 21672
subst 21597 21599 21589 21611 21673
refl 21593
law 21675
subst 21596 21592 21589 21674 21676
+ 21559 1
+ 5 21668
= 21678 21679
spec 22 21541 18266
spec 21680 51 21681
subst 21588 21593 21590 21677 21682
subst 21588 21590 21580 21591 21683
refl 21584
law 21685
subst 21587 21583 21580 21684 21686
+ 21560 1
+ 5 21678
= 21688 21689
spec 22 21542 18266
spec 21690 51 21691
subst 21579 21584 21581 21687 21692
subst 21579 21581 21571 21582 21693
refl 21575
law 21695
subst 21578 21574 21571 21694 21696
+ 21561 1
+ 5 21688
= 21698 21699
spec 22 21543 18266
spec 21700 51 21701
subst 21570 21575 21572 21697 21702
subst 21570 21572 21545 21573 21703
refl 21566
law 21705
subst 21569 21565 21545 21704 21706
+ 21562 1
+ 51 21698
= 21708 21709
spec 4802 21544 4803
spec 21710 51 21711
subst 21564 21566 21546 21707 21712
s 21545
= 1 21563
+ 21545 0
s 21716
+ 21562 0
s 21718
= 21719 193
add0 21545
law 21721
refl 21717
law 21723
subst 21720 21716 21545 21722 21724
addS 21545 0
law 21726
subst 21564 21717 21714 21725 21727
refl 21555
law 21729
subst 21715 21555 21714 21728 21730
= 21552 193
= 21551 1
+ 1 21530
+ 1 21734
+ 51 21735
* 231 21736
+ 5 741
+ 5 21738
+ 51 21739
* 4798 21740
= 21741 1
+ 1 21540
+ 21736 21743
+ 5 21557
+ 21740 21745
= 21746 1
+ 21735 21743
+ 51 21748
+ 21739 21745
+ 51 21750
= 21751 231
= 21750 1
+ 21734 21743
+ 1 21754
+ 21738 21745
+ 5 21756
= 21757 8
= 21756 1
+ 21530 21743
+ 1 21760
+ 741 21745
+ 5 21762
= 21763 8
+ 741 8
+ 5 21601
= 21765 21766
spec 21608 1 21609
spec 21767 21540 21768
refl 21761
law 21770
subst 21764 21760 21542 21769 21771
+ 21738 1
= 21773 21766
spec 22 21530 18266
spec 21774 21743 21775
subst 21759 21761 21543 21772 21776
refl 21755
law 21778
subst 21758 21754 21543 21777 21779
+ 21739 1
+ 5 21773
= 21781 21782
spec 22 21734 18266
spec 21783 21743 21784
subst 21753 21755 21544 21780 21785
refl 21749
law 21787
subst 21752 21748 21544 21786 21788
+ 21740 1
+ 51 21781
= 21790 21791
spec 4802 21735 4803
spec 21792 21743 21793
subst 21747 21749 21545 21789 21794
* 51 21736
* 1 21736
+ 21796 21797
* 51 21740
* 5 21740
+ 21799 21800
= 21801 1
+ 21736 21797
+ 21740 21800
= 21804 21790
= 21800 1
* 1 21735
+ 52 21807
* 5 21739
+ 9716 21809
= 21810 1
+ 1 21807
+ 5 21809
= 21813 8
= 21809 1
* 1 21734
+ 21530 21816
* 5 21738
+ 741 21818
= 21819 21601
* 5 8
+ 741 59
= 21821 21822
spec 73 1 18365
spec 21823 21530 21824
refl 21817
law 21826
subst 21820 21816 21539 21825 21827
spec 21823 21734 21824
subst 21815 21817 21540 21828 21829
refl 21812
law 21831
subst 21814 21807 21540 21830 21832
+ 1 21809
= 21810 21834
refl 21808
law 21836
subst 21835 52 1 9719 21837
subst 21811 21812 21743 21833 21838
spec 18379 21735 18380
subst 21806 21808 21743 21839 21840
refl 21803
law 21842
subst 21805 21797 21743 21841 21843
+ 1 21800
= 21801 21845
= 21799 1
* 51 21735
+ 20321 21848
* 51 21739
+ 20321 21850
= 21851 1
+ 51 21848
+ 51 21850
= 21854 231
= 21850 1
* 51 21734
+ 55 21857
* 51 21738
+ 456 21859
= 21860 1
+ 1 21857
+ 5 21859
= 21863 8
= 21859 1
* 51 21530
+ 55 21866
* 51 741
+ 456 21868
= 21869 1
+ 1 21866
+ 5 21868
= 21872 8
spec 56 21530 3007
refl 21871
law 21875
subst 21873 21866 21530 21874 21876
+ 1 21868
= 21869 21878
refl 21867
law 21880
subst 21879 55 1 13549 21881
subst 21870 21871 21734 21877 21882
spec 13015 1 13016
spec 13014 21530 21884
subst 21865 21867 21734 21883 21885
refl 21862
law 21887
subst 21864 21857 21734 21886 21888
+ 1 21859
= 21860 21890
refl 21858
law 21892
subst 21891 55 1 13549 21893
subst 21861 21862 21735 21889 21894
spec 13014 21734 21884
subst 21856 21858 21735 21895 21896
refl 21853
law 21898
subst 21855 21848 21735 21897 21899
+ 1 21850
= 21851 21901
refl 21849
law 21903
subst 21902 20321 51 20336 21904
subst 21852 21853 21736 21900 21905
spec 20343 21735 20344
subst 21847 21849 21736 21906 21907
refl 21798
law 21909
subst 21846 21796 21736 21908 21910
subst 21802 21803 21744 21844 21911
spec 11868 1 11869
spec 11867 21736 21913
subst 21742 21798 21744 21912 21914
subst 21742 21744 21545 21795 21915
* 231 21547
* 4798 21550
= 21918 11865
= 21550 1
* 231 231
* 4798 4798
= 21922 1
+ 231 21734
spec 4801 21734 20777
* 1 231
+ 20341 21926
* 51 4798
* 5 4798
+ 21928 21929
= 21930 1
+ 231 21926
+ 4798 21929
= 21933 4799
= 21929 1
+ 52 21530
+ 9716 741
+ 1 741
= 21937 21938
refl 21936
law 21940
subst 21939 52 1 9719 21941
spec 18379 1 18380
subst 21935 21936 21734 21942 21943
refl 21932
law 21945
subst 21934 21926 21734 21944 21946
+ 1 21929
= 21930 21948
= 21928 1
+ 20321 456
= 21951 1
+ 51 55
+ 51 456
= 21954 231
refl 21953
law 21956
subst 21955 55 1 13549 21957
+ 1 456
= 21951 21959
refl 20342
law 21961
subst 21960 20321 51 20336 21962
subst 21952 21953 231 21958 21963
spec 20343 1 20344
subst 21950 20342 231 21964 21965
refl 21927
law 21967
subst 21949 20341 231 21966 21968
subst 21931 21932 21924 21947 21969
spec 11867 231 21913
subst 21923 21927 21924 21970 21971
subst 21923 21924 21736 21925 21972
* 231 193
* 4798 6
= 21975 11865
refl 21974
law 21977
subst 21976 193 231 20797 21978
* 1 6
= 21550 21980
refl 21547
law 21982
subst 21981 193 231 20797 21983
subst 21920 21974 21921 21979 21984
subst 21920 21921 21736 21973 21985
refl 21917
law 21987
subst 21919 21547 21736 21986 21988
* 1 21550
= 21551 21990
refl 21548
law 21992
subst 21991 193 231 20797 21993
subst 21733 21917 21737 21989 21994
subst 21733 21737 21545 21916 21995
refl 21549
law 21997
subst 21732 21548 21545 21996 21998
subst 21554 21714 21555 21731 21999
subst 21554 21555 21546 21713 22000
subst 21553 21549 21546 22001 21998
+ 51 231
+ 51 21734
* 22003 22004
+ 51 4798
+ 51 21738
* 22006 22007
= 22008 1
+ 1 21743
+ 51 22010
+ 22004 22011
+ 5 21745
+ 51 22013
+ 22007 22014
= 22015 1
+ 21734 22011
+ 51 22017
+ 21738 22014
+ 51 22019
= 22020 231
= 22019 1
+ 21530 22011
+ 1 22023
+ 741 22014
+ 5 22025
= 22026 8
= 22025 1
+ 21530 22010
+ 51 22029
+ 741 22013
+ 51 22031
= 22032 231
= 22031 1
spec 21767 21743 21768
subst 22034 21761 21543 21772 22035
refl 22030
law 22037
subst 22033 22029 21543 22036 22038
spec 21603 22010 21610
subst 22028 22030 21571 22039 22040
refl 22024
law 22042
subst 22027 22023 21571 22041 22043
spec 21774 22011 21775
subst 22022 22024 21572 22044 22045
subst 22022 21572 21545 21573 22046
refl 22018
law 22048
subst 22021 22017 21545 22047 22049
+ 22007 1
+ 51 21773
= 22051 22052
spec 4802 21734 4803
spec 22053 22011 22054
subst 22016 22018 21546 22050 22055
* 51 22004
* 231 22004
+ 22057 22058
* 51 22007
* 4798 22007
+ 22060 22061
= 22062 1
+ 22004 22058
+ 22007 22061
= 22065 22051
= 22061 1
+ 1 21539
+ 22004 22068
+ 5 21556
+ 22007 22070
= 22071 1
+ 21734 22068
+ 51 22073
+ 21738 22070
+ 51 22075
= 22076 231
= 22075 1
+ 21530 22068
+ 1 22079
+ 741 22070
+ 5 22081
= 22082 8
spec 21767 21539 21768
refl 22080
law 22085
subst 22083 22079 21743 22084 22086
spec 21774 22068 21775
subst 22078 22080 22010 22087 22088
refl 22074
law 22090
subst 22077 22073 22010 22089 22091
spec 22053 22068 22054
subst 22072 22074 22011 22092 22093
* 1 22004
+ 22057 22095
* 5 22007
+ 22060 22097
= 22098 1
+ 22004 22095
+ 22007 22097
= 22101 22051
= 22097 1
+ 52 21816
+ 9716 21818
= 22105 1
+ 1 21816
+ 5 21818
= 22108 8
refl 22107
law 22110
subst 22109 21816 21539 21825 22111
+ 1 21818
= 22105 22113
refl 22104
law 22115
subst 22114 52 1 9719 22116
subst 22106 22107 22068 22112 22117
spec 18379 21734 18380
subst 22103 22104 22068 22118 22119
refl 22100
law 22121
subst 22102 22095 22068 22120 22122
+ 1 22097
= 22098 22124
= 22060 1
+ 20321 21857
+ 20321 21859
= 22128 1
+ 51 21857
+ 51 21859
= 22131 231
refl 22130
law 22133
subst 22132 21857 21734 21886 22134
= 22128 21890
refl 22127
law 22137
subst 22136 20321 51 20336 22138
subst 22129 22130 22004 22135 22139
spec 20343 21734 20344
subst 22126 22127 22004 22140 22141
refl 22096
law 22143
subst 22125 22057 22004 22142 22144
subst 22099 22100 22069 22123 22145
spec 11867 22004 21913
subst 22067 22096 22069 22146 22147
subst 22067 22069 22011 22094 22148
refl 22064
law 22150
subst 22066 22058 22011 22149 22151
+ 1 22061
= 22062 22153
refl 22059
law 22155
subst 22154 22057 22004 22142 22156
subst 22063 22064 22012 22152 22157
* 22006 1
+ 55 11865
= 22159 22160
spec 11868 231 11869
spec 22161 22004 22162
subst 22009 22059 22012 22158 22163
subst 22009 22012 21546 22056 22164
* 193 1
s 22166
* 22003 22167
* 22006 21536
= 22169 22159
= 21536 1
+ 21734 51
+ 21738 51
= 22173 1
+ 51 21530
+ 1 22175
spec 19688 21530 19690
+ 21530 51
+ 1 22178
+ 741 51
+ 5 22180
= 22181 8
= 21601 21938
spec 15 21530 3007
spec 22183 51 22184
refl 22179
law 22186
subst 22182 22178 22175 22185 22187
spec 21774 51 21775
subst 22174 22179 22176 22188 22189
subst 22174 22176 22004 22177 22190
s 21734
= 1 22173
+ 21734 0
s 22194
+ 21738 0
s 22196
= 22197 193
add0 21734
law 22199
refl 22195
law 22201
subst 22198 22194 21734 22200 22202
addS 21734 0
law 22204
subst 22174 22195 22192 22203 22205
refl 22172
law 22207
subst 22193 22172 22192 22206 22208
= 21536 193
= 21535 1
* 231 1
* 4798 5
= 22213 1
+ 55 21530
+ 456 741
= 22216 21938
refl 22215
law 22218
subst 22217 55 1 13549 22219
spec 11867 1 21913
subst 22214 22215 21734 22220 22221
= 21535 64
refl 22166
law 22224
subst 22223 193 231 20797 22225
subst 22211 22212 21734 22222 22226
refl 22167
law 22228
subst 22210 22166 21734 22227 22229
subst 22171 22192 22172 22209 22230
subst 22171 22172 22004 22191 22231
refl 22168
law 22233
subst 22170 22167 22004 22232 22234
* 1 21536
= 21537 22236
s 193
= 15969 1
+ 231 51
+ 4798 51
= 22241 1
+ 51 20781
+ 51 20753
= 22244 231
refl 22243
law 22246
subst 22245 20781 231 20783 22247
spec 4801 51 20777
subst 22242 22243 22003 22248 22249
s 231
= 1 22241
+ 231 0
s 22253
+ 4798 0
s 22255
= 22256 193
add0 231
law 22258
refl 22254
law 22260
subst 22257 22253 231 22259 22261
addS 231 0
law 22263
subst 22242 22254 22251 22262 22264
refl 22240
law 22266
subst 22252 22240 22251 22265 22267
= 15969 193
refl 22238
law 22270
subst 22269 193 231 20797 22271
subst 22239 22251 22240 22268 22272
subst 22239 22240 22003 22250 22273
* 22238 22167
refl 22275
law 22276
subst 22237 22238 22003 22274 22277
subst 21538 22168 22005 22235 22278
subst 21538 22005 21546 22165 22279
subst 21538 21546 21549 22002 22280
subst 21533 193 5 21534 22281
mp 21526 21527 22282
intro 22283
mp 21523 3007 22284
intro 22285
gen 22286
mp 196 21517 22287
intro 22288
dne 22289
intro 22290
gen 22291
mp 749 21515 22292
intro 22293
imp 8429 726
imp 235 22295
all 22296
imp 22297 730
imp 22298 89
imp 22299 89
imp 235 22300
imp 22301 89
imp 22302 89
all 22303
imp 22304 89
imp 738 22305
all 22306
imp 7488 726
imp 235 22308
all 22309
imp 22310 200
imp 22311 89
imp 22312 89
imp 235 22313
imp 22314 89
imp 22315 89
all 22316
imp 22317 89
ind 738
= 59 168
imp 22320 89
all 22321
imp 22322 89
imp 7488 22323
imp 235 22324
all 22325
imp 102 89
imp 22326 22327
imp 22328 89
imp 22329 89
imp 528 22330
imp 22331 89
spec 22316 193 3007
mp 528 3007 20723
= 231 0
imp 22335 89
all 22336
imp 22337 89
spec 181 0 3007
imp 108 235
imp 639 22340
all 22341
spec 125 51 3007
spec 22342 1 22343
spec 22341 0 22344
mp 235 22345 3007
mp 7488 22346 3007
mp 22338 22339 22347
intro 22348
dne 22349
intro 22350
intro 22351
gen 22352
mp 22326 3007 22353
mp 102 22354 17636
intro 22355
mp 22329 22334 22356
intro 22357
mp 22332 22333 22358
intro 22359
mp 22318 22319 22360
= 8 245
imp 22362 89
all 22363
imp 22364 89
imp 22365 726
imp 235 22366
all 22367
imp 932 89
imp 22368 22369
imp 22370 89
imp 22371 89
imp 235 22372
imp 22373 89
imp 22374 89
all 22375
imp 22376 89
* 5 168
= 231 22378
imp 22379 89
all 22380
imp 22381 89
* 17 268
= 59 22383
imp 22384 89
all 22385
imp 22386 89
imp 8429 22387
imp 235 22388
all 22389
= 113 22378
imp 22391 89
all 22392
imp 22393 89
imp 22394 89
imp 22390 22395
imp 22396 89
imp 22397 89
imp 22382 22398
imp 22399 89
spec 22375 21980 3007
= 231 168
imp 22402 89
all 22403
imp 22404 89
spec 646 1 3007
spec 645 6 22406
mp 235 22407 3007
spec 528 5 3007
mp 22405 22408 22409
mp 22382 3007 22410
= 1 168
imp 22412 89
= 70 112
imp 22414 89
all 22415
imp 22416 89
= 70 148
imp 22418 89
all 22419
imp 22420 89
imp 22417 22421
spec 707 1 3007
spec 706 5 22423
spec 22422 168 22424
imp 764 812
imp 235 22426
spec 22427 1 3007
mp 235 22428 3007
spec 709 17 20048
spec 209 168 20046
mp 8429 22431 3007
mp 22413 22432 3007
mp 376 22430 22433
mp 722 22429 22434
mp 726 22425 22435
mp 22387 3007 22436
intro 22437
= 64 22378
spec 22385 5 3007
= 7086 22383
subst 5349 1 168 3007 5460
* 1 268
= 364 22443
spec 66 168 3007
spec 22444 5 22445
subst 22441 168 1 22442 22446
mp 22439 22440 22447
intro 22448
mp 22387 3007 22449
intro 22450
mp 22413 22438 22451
intro 22452
dne 22453
intro 22454
intro 22455
gen 22456
mp 22390 3007 22457
= 8 22378
imp 22459 89
all 22460
imp 22461 89
spec 16802 1 16803
spec 17797 21980 22463
mp 121 22464 3007
spec 717 1 3007
spec 716 6 22466
mp 22405 22467 22409
mp 22462 22465 22468
mp 22394 22458 22469
intro 22470
mp 22397 22411 22471
intro 22472
mp 22400 22401 22473
intro 22474
intro 22475
mp 121 3007 3007
intro 22477
intro 22478
mp 731 3007 22479
intro 22480
dne 22481
mp 121 22476 22482
intro 22483
mp 729 3007 3007
intro 22485
intro 22486
mp 731 3007 22487
intro 22488
dne 22489
mp 729 22484 22490
intro 22491
mp 732 3007 3007
intro 22493
intro 22494
mp 734 3007 22495
intro 22496
dne 22497
mp 732 22492 22498
intro 22499
mp 734 3007 16972
intro 22501
dne 22502
mp 235 22500 22503
intro 22504
mp 735 22505 3007
mp 22377 3007 22506
intro 22507
gen 22508
mp 737 3007 22509
intro 22510
dne 22511
intro 22512
gen 22513
mp 22307 22361 22514
gen 22515
mp 740 22294 22516
intro 22517
+ 18319 1
= 22519 69
imp 22520 89
all 22521
imp 22522 89
= 25 18319
imp 22524 89
all 22525
imp 22526 89
= 113 19078
imp 22528 89
all 22529
imp 22530 89
+ 19078 1
= 22532 5
imp 22533 89
all 22534
imp 22535 89
imp 22536 121
imp 22531 22537
spec 17798 9716 17799
spec 22538 59 22539
= 5 9716
imp 291 121
spec 110 5 3007
spec 22542 9716 22543
= 1 18319
refl 9716
law 22546
subst 22545 9716 5 18337 22547
mp 22541 22544 22548
mp 22527 22540 22549
= 22532 148
imp 22551 89
all 22552
imp 22553 89
imp 235 22554
imp 9080 22555
= 147 284
imp 22557 89
all 22558
imp 22559 89
imp 108 22560
imp 9136 22561
all 22562
+ 7128 1
= 22564 148
imp 22565 89
all 22566
imp 22567 89
imp 108 22568
imp 2797 22569
all 22570
all 22571
spec 157 5 3007
spec 22572 5 22573
spec 22563 51 22574
spec 22556 1 22575
mp 9473 22576 17001
mp 235 22577 3007
mp 22523 22550 22578
intro 22579
gen 22580
gen 22581
mp 718 22518 22582
intro 22583
+ 20755 1
= 22585 20753
imp 22586 89
all 22587
imp 22588 89
= 11940 18
imp 22590 89
all 22591
imp 22592 89
imp 22593 5775
all 22594
spec 166 5 3007
spec 22595 1 22596
spec 164 51 22597
= 169 20753
imp 22599 89
all 22600
imp 22601 89
= 22585 168
imp 22603 89
all 22604
imp 22605 89
+ 19220 1
= 22607 268
imp 22608 89
all 22609
imp 22610 89
= 22607 5
imp 22612 89
all 22613
imp 22614 89
imp 15299 22615
imp 22611 22616
+ 4548 1
= 22618 17
imp 22619 89
all 22620
imp 22621 89
= 22618 5
imp 22623 89
all 22624
imp 22625 89
imp 108 22626
imp 22622 22627
all 22628
spec 125 20753 3007
spec 22629 6 22630
spec 22617 20781 22631
= 20753 6
imp 20757 22615
spec 110 20753 3007
spec 22634 6 22635
refl 6
law 22637
subst 22412 6 4798 20770 22638
subst 20757 4798 6 22639 20754
mp 22633 22636 22640
mp 22606 22632 22641
= 7 20753
imp 22643 89
all 22644
imp 22645 89
= 269 168
imp 22647 89
all 22648
imp 22649 89
imp 186 15299
imp 22650 22651
spec 15304 193 15305
spec 22652 20781 22653
mp 173 22654 3007
= 193 20781
imp 20780 186
spec 110 193 3007
spec 22657 20781 22658
subst 20784 20781 231 20783 20795
subst 20780 231 20781 22660 20797
mp 22656 22659 22661
mp 22646 22655 22662
mp 22602 22642 22663
mp 22589 22598 22664
intro 22665
gen 22666
gen 22667
mp 711 22584 22668
intro 22669
= 5347 314
imp 22671 89
all 22672
imp 22673 89
* 112 64
= 22675 69
spec 22672 64 3007
* 127 7076
= 22678 1
* 696 5
* 284 17
= 22681 7086
refl 22680
law 22683
subst 22682 696 17 3007 22684
= 1 22681
spec 12853 1 12854
spec 19122 5 22687
subst 22686 22680 22675 22688 22684
subst 22679 22680 69 22685 22689
mp 22676 22677 22690
intro 22691
mp 22674 3007 22692
intro 22693
gen 22694
mp 699 3007 22695
intro 22696
dne 22697
intro 22698
gen 22699
gen 22700
gen 22701
mp 708 22670 22702
intro 22703
= 51 463
imp 22705 89
all 22706
imp 22707 89
imp 22708 89
imp 461 22709
imp 22710 89
= 51 398
imp 22712 89
all 22713
imp 22714 89
imp 22715 89
imp 396 22716
imp 22717 89
= 51 486
imp 22719 89
all 22720
imp 22721 89
imp 22722 89
imp 484 22723
imp 22724 89
imp 22718 22725
imp 474 22726
all 22727
all 22728
imp 22711 89
imp 22729 22730
imp 22731 89
imp 22732 89
imp 22711 22733
imp 22734 89
imp 22735 89
all 22736
imp 22737 89
spec 693 51 3007
s 20321
= 455 22740
imp 22741 89
all 22742
imp 22743 89
* 1 22740
+ 22745 51
= 51 22746
imp 22747 89
all 22748
imp 22749 89
imp 22750 89
imp 22744 22751
imp 22752 89
* 168 51
s 22754
= 7 22755
imp 22756 89
all 22757
imp 22758 89
* 1 22755
+ 22760 5
= 51 22761
imp 22762 89
all 22763
imp 22764 89
imp 22765 89
imp 22759 22766
imp 22767 89
* 478 51
s 22769
= 477 22770
imp 22771 89
all 22772
imp 22773 89
* 1 22770
+ 22775 475
= 51 22776
imp 22777 89
all 22778
imp 22779 89
imp 22780 89
imp 22774 22781
imp 22782 89
imp 22768 22783
imp 474 22784
all 22785
all 22786
imp 22753 89
imp 22787 22788
imp 22789 89
imp 22790 89
imp 22753 22791
imp 22792 89
spec 22736 51 3007
+ 454 0
= 22795 22740
spec 22742 0 3007
= 22795 1
+ 51 51
= 1 22740
= 22740 1
= 1 22799
= 22799 1
+ 51 0
s 22804
= 22805 193
refl 22805
law 22807
subst 22806 22804 51 9325 22808
addS 51 0
law 22810
subst 22803 22805 454 22809 22811
refl 22799
law 22813
subst 22802 22799 454 22812 22814
= 22740 193
refl 22740
law 22817
subst 22816 20321 51 20336 22818
subst 22801 454 22799 22815 22819
subst 22800 22740 22799 22820 22818
+ 22799 0
add0 22799
law 22823
= 22795 6144
refl 22795
law 22826
subst 22825 454 22799 22815 22827
subst 22798 22822 22799 22824 22828
subst 22798 22799 22740 22821 22829
mp 22796 22797 22830
intro 22831
mp 22744 3007 22832
* 0 22740
+ 22834 51
= 51 22835
spec 22748 0 3007
= 1 22835
= 22835 1
+ 0 51
spec 3 51 3007
= 22835 20781
= 22834 1
* 0 22799
spec 49 22799 3007
= 22834 48
refl 22834
law 22847
subst 22846 22740 22799 22820 22848
subst 22843 22844 0 22845 22849
refl 22835
law 22851
subst 22842 22834 0 22850 22852
subst 22839 22840 51 22841 22853
subst 22838 22835 51 22854 22852
mp 22836 22837 22855
intro 22856
mp 22750 22833 22857
intro 22858
mp 22753 3007 22859
mp 22787 3007 17050
mp 22753 22861 22859
intro 22862
mp 22790 22860 22863
intro 22864
mp 22793 22794 22865
intro 22866
mp 22738 22739 22867
intro 22868
mp 695 22704 22869
intro 22870
imp 589 235
all 22872
imp 682 22873
all 22874
imp 521 235
all 22876
ind 682
spec 528 0 3007
subst 235 51 1 14680 22879
intro 22880
gen 22881
mp 22877 22878 22882
= 5 364
imp 22884 89
imp 1179 22885
imp 22886 89
imp 22887 89
all 22888
imp 22889 89
imp 14666 22890
spec 634 5 3007
spec 22891 1 22892
mp 589 22893 3007
subst 5309 5 625 3007 5345
spec 20835 1 20836
mp 17848 22896 17883
imp 1179 235
spec 22898 1 3007
mp 624 22899 3007
mp 235 22897 22900
subst 235 625 5 22895 22901
intro 22902
mp 626 3007 3007
intro 22904
intro 22905
mp 628 3007 22906
intro 22907
dne 22908
mp 626 22903 22909
intro 22910
mp 624 3007 3007
intro 22912
intro 22913
mp 628 3007 22914
intro 22915
dne 22916
mp 624 22911 22917
intro 22918
mp 629 22919 3007
mp 639 3007 22920
intro 22921
gen 22922
mp 631 22894 22923
intro 22924
dne 22925
intro 22926
gen 22927
intro 22928
gen 22929
mp 22875 22883 22930
mp 683 22871 22931
intro 22932
+ 20321 1
= 22934 69
imp 22935 89
all 22936
imp 22937 89
= 231 20321
imp 22939 89
all 22940
imp 22941 89
= 22934 5
imp 22943 89
all 22944
imp 22945 89
imp 22946 235
imp 22942 22947
spec 22342 20321 22343
spec 22948 59 22949
= 51 20321
= 51 1
imp 22952 235
spec 110 51 3007
spec 22953 20321 22954
= 1 20321
refl 20321
law 22957
subst 22956 20321 51 20336 22958
mp 22951 22955 22959
mp 22942 22950 22960
= 22934 148
imp 22962 89
all 22963
imp 22964 89
imp 235 22965
imp 309 22966
= 17863 284
imp 22968 89
all 22969
imp 22970 89
imp 108 22971
imp 760 22972
all 22973
spec 17878 5 17879
spec 22974 51 22975
spec 22967 1 22976
mp 639 22977 3007
mp 235 22978 3007
mp 22938 22961 22979
intro 22980
intro 22981
gen 22982
gen 22983
mp 647 22933 22984
intro 22985
imp 14694 89
= 112 256
imp 22988 89
imp 9783 22989
imp 22990 89
imp 22991 89
all 22992
imp 22993 89
s 11779
= 7 22995
imp 22996 89
all 22997
imp 22998 89
* 1 22995
+ 23000 5
= 112 23001
imp 23002 89
all 23003
imp 23004 89
imp 23005 89
imp 22999 23006
imp 23007 89
imp 23008 89
all 23009
imp 15568 89
all 23011
imp 23012 89
all 23013
spec 551 5 3007
spec 23014 1 23015
spec 549 112 23016
= 127 10659
imp 23018 89
imp 2391 23019
imp 23020 89
imp 23021 89
all 23022
imp 23023 89
spec 23022 1 3007
= 127 463
imp 23026 89
all 23027
imp 23028 89
imp 23029 89
imp 461 23030
imp 23031 89
= 553 398
imp 23033 89
all 23034
imp 23035 89
imp 23036 89
imp 396 23037
imp 23038 89
= 553 486
imp 23040 89
all 23041
imp 23042 89
imp 23043 89
imp 484 23044
imp 23045 89
imp 23039 23046
imp 1149 23047
all 23048
all 23049
= 169 1154
imp 23051 89
all 23052
imp 23053 89
+ 1159 17
= 127 23055
imp 23056 89
all 23057
imp 23058 89
imp 23059 89
imp 23054 23060
imp 23061 89
imp 23062 89
imp 23050 23063
imp 23064 89
imp 23065 89
imp 23032 23066
imp 23067 89
imp 23068 89
all 23069
imp 23070 89
spec 9781 17 3007
= 455 15635
imp 23073 89
all 23074
imp 23075 89
+ 15640 51
= 112 23077
imp 23078 89
all 23079
imp 23080 89
imp 23081 89
imp 23076 23082
imp 23083 89
* 478 127
s 23085
= 477 23086
imp 23087 89
all 23088
imp 23089 89
* 1 23086
+ 23091 475
= 247 23092
imp 23093 89
all 23094
imp 23095 89
imp 23096 89
imp 23090 23097
imp 23098 89
imp 1025 23099
imp 594 23100
all 23101
all 23102
imp 23103 23009
imp 23104 89
imp 23105 89
imp 23084 23106
imp 23107 89
spec 23069 5 3007
mp 23084 3007 3007
* 7366 247
s 23111
= 15747 23112
imp 23113 89
all 23114
imp 23115 89
* 1 23112
+ 23117 14449
= 553 23118
imp 23119 89
all 23120
imp 23121 89
imp 23122 89
imp 23116 23123
imp 23124 89
imp 16369 23125
imp 8263 23126
* 478 553
s 23128
= 477 23129
imp 23130 89
all 23131
imp 23132 89
* 1 23129
+ 23134 475
= 590 23135
imp 23136 89
all 23137
imp 23138 89
imp 23139 89
imp 23133 23140
imp 23141 89
imp 899 23142
imp 14773 23143
all 23144
spec 23145 5 3007
spec 23127 1 23146
= 2264 1118
imp 23148 89
all 23149
imp 23150 89
imp 3124 15299
imp 4660 23152
spec 15304 553 15305
spec 23153 554 23154
mp 594 23155 3007
spec 102 553 3007
mp 23151 23156 23157
mp 14612 23147 23158
mp 1025 23159 3007
intro 23160
intro 23161
gen 23162
gen 23163
mp 23103 3007 23164
mp 23008 23165 3007
intro 23166
mp 23105 23110 23167
intro 23168
mp 23108 23109 23169
intro 23170
mp 23071 23072 23171
intro 23172
mp 9783 3007 23173
+ 599 1
* 1726 17
s 23176
= 23175 23177
imp 23178 89
all 23179
imp 23180 89
* 1 23177
+ 23182 598
= 112 23183
imp 23184 89
all 23185
imp 23186 89
imp 23187 89
imp 23181 23188
imp 23189 89
= 246 23177
imp 23191 89
all 23192
imp 23193 89
+ 23182 127
= 112 23195
imp 23196 89
all 23197
imp 23198 89
imp 23199 89
imp 23194 23200
imp 23201 89
* 7764 112
s 23203
= 1082 23204
imp 23205 89
all 23206
imp 23207 89
* 1 23204
+ 23209 247
= 127 23210
imp 23211 89
all 23212
imp 23213 89
imp 23214 89
imp 23208 23215
imp 23216 89
= 7 23204
imp 23218 89
all 23219
imp 23220 89
+ 23209 5
= 127 23222
imp 23223 89
all 23224
imp 23225 89
imp 23226 89
imp 23221 23227
imp 23228 89
imp 23229 2955
imp 23217 23230
* 8121 127
s 23232
= 169 23233
imp 23234 89
all 23235
imp 23236 89
* 1 23233
+ 23238 17
= 247 23239
imp 23240 89
all 23241
imp 23242 89
imp 23243 89
imp 23237 23244
imp 23245 89
= 7 23233
imp 23247 89
all 23248
imp 23249 89
+ 23238 5
= 247 23251
imp 23252 89
all 23253
imp 23254 89
imp 23255 89
imp 23250 23256
imp 23257 89
imp 23258 104
imp 23246 23259
all 23260
imp 16369 104
imp 16357 23262
all 23263
all 23264
= 590 427
imp 23266 89
all 23267
imp 23268 89
imp 23269 89
imp 425 23270
imp 23271 89
= 590 439
imp 23273 89
all 23274
imp 23275 89
imp 23276 89
imp 438 23277
imp 23278 89
imp 23279 104
imp 23272 23280
all 23281
all 23282
all 23283
spec 452 17 3007
spec 23284 5 23285
spec 23265 245 23286
spec 23261 112 23287
spec 23231 256 23288
mp 23202 23289 3007
= 1082 248
imp 23291 89
all 23292
imp 23293 89
= 3341 554
imp 23295 89
all 23296
imp 23297 89
s 11782
= 7 23299
imp 23300 89
all 23301
imp 23302 89
* 1 23299
+ 23304 5
= 127 23305
imp 23306 89
all 23307
imp 23308 89
imp 23309 89
imp 23303 23310
imp 23311 89
+ 1154 1
= 23313 23204
imp 23314 89
all 23315
imp 23316 89
+ 23209 1153
= 127 23318
imp 23319 89
all 23320
imp 23321 89
imp 23322 89
imp 23317 23323
imp 23324 89
imp 23312 23325
imp 23298 23326
imp 14612 23100
all 23328
spec 23329 127 3007
spec 23327 1 23330
spec 92 245 3007
mp 23294 23331 23332
mp 23008 23333 3007
mp 23190 23290 23334
mp 22988 23174 23335
intro 23336
mp 22991 23025 23337
intro 23338
mp 23024 3007 23339
intro 23340
gen 23341
mp 23010 23017 23342
intro 23343
dne 23344
intro 23345
mp 577 3007 3007
intro 23347
intro 23348
mp 579 3007 23349
intro 23350
dne 23351
mp 577 23346 23352
intro 23353
mp 561 3007 3007
intro 23355
intro 23356
mp 579 3007 23357
intro 23358
dne 23359
mp 561 23354 23360
intro 23361
mp 580 3007 3007
intro 23363
intro 23364
mp 582 3007 23365
intro 23366
dne 23367
mp 580 23362 23368
intro 23369
mp 582 3007 16260
intro 23371
dne 23372
mp 470 23370 23373
intro 23374
mp 583 23375 3007
mp 22994 3007 23376
intro 23377
gen 23378
mp 585 3007 23379
intro 23380
dne 23381
mp 22987 3007 23382
intro 23383
gen 23384
mp 588 3007 23385
intro 23386
dne 23387
intro 23388
gen 23389
gen 23390
mp 635 22986 23391
intro 23392
imp 414 89
all 23394
+ 847 5
= 23396 17
imp 23397 89
all 23398
imp 23399 89
imp 23400 89
imp 438 23401
imp 23402 89
imp 23403 89
all 23404
imp 23405 89
* 193 5
spec 540 23407 3007
spec 23406 17 23408
imp 446 89
all 23410
imp 23411 89
spec 23410 1 3007
= 23396 247
imp 23414 89
all 23415
imp 23416 89
imp 23417 89
imp 438 23418
imp 23419 89
imp 23420 446
* 777 1
+ 23422 5
= 23423 553
imp 23424 89
all 23425
imp 23426 89
imp 23427 89
imp 15439 23428
imp 23429 89
imp 23430 15448
all 23431
= 407 590
imp 23433 89
all 23434
imp 23435 89
imp 23436 89
imp 396 23437
imp 23438 89
= 590 398
imp 23440 89
all 23441
imp 23442 89
imp 23443 89
imp 396 23444
imp 23445 89
imp 23439 23446
all 23447
all 23448
spec 545 112 3007
spec 23449 17 23450
spec 23432 5 23451
spec 23421 1 23452
mp 414 23453 3007
mp 405 23413 23454
intro 23455
mp 23412 3007 23456
intro 23457
gen 23458
mp 23395 23409 23459
intro 23460
dne 23461
gen 23462
gen 23463
gen 23464
mp 552 23393 23465
intro 23466
mp 396 3007 3007
intro 23468
intro 23469
mp 413 3007 23470
intro 23471
dne 23472
mp 396 3007 23473
mp 411 3007 3007
intro 23475
intro 23476
mp 413 3007 23477
intro 23478
dne 23479
spec 429 1 3007
+ 17744 17
= 23482 42
= 847 426
spec 66 392 3007
spec 23484 1 23485
refl 407
law 23487
subst 23483 406 397 23486 23488
= 1 23482
subst 23490 407 127 3007 23488
subst 5307 407 398 23489 23491
mp 399 23481 23492
intro 23493
mp 431 3007 23494
intro 23495
gen 23496
mp 410 23480 23497
intro 23498
dne 23499
mp 402 23474 23500
intro 23501
intro 23502
gen 23503
gen 23504
gen 23505
gen 23506
mp 546 23467 23507
intro 23508
= 377 168
imp 23510 89
all 23511
imp 23512 89
imp 23513 89
imp 376 23514
imp 23515 89
imp 23516 89
all 23517
imp 23518 89
imp 539 23519
all 23520
= 7 168
imp 23522 89
all 23523
imp 23524 89
+ 625 5
= 23526 0
imp 23527 89
all 23528
imp 23529 89
imp 23530 89
imp 23525 23531
imp 23532 89
imp 23533 89
all 23534
imp 23535 89
ind 539
+ 58 0
= 23538 0
imp 23539 89
all 23540
imp 23541 89
imp 23542 89
imp 528 23543
imp 23544 89
spec 23534 0 3007
* 193 0
+ 23547 0
= 23548 0
spec 23540 0 3007
* 6 0
+ 23551 0
= 23552 1
mul0 193
law 23554
add0 23547
law 23556
subst 23553 23547 0 23555 23557
mp 23549 23550 23558
intro 23559
mp 23542 22334 23560
intro 23561
mp 23545 23546 23562
intro 23563
mp 23536 23537 23564
+ 256 5
= 23566 268
imp 23567 89
all 23568
imp 23569 89
imp 23570 89
imp 9317 23571
imp 23572 89
imp 23573 89
all 23574
imp 23575 89
mp 533 3007 3007
intro 23577
intro 23578
mp 535 3007 23579
intro 23580
dne 23581
+ 10659 5
= 23583 245
imp 23584 89
all 23585
imp 23586 89
imp 23587 89
imp 19929 23588
imp 23589 89
imp 23590 89
all 23591
imp 23592 89
= 6 268
imp 23594 89
= 8354 245
imp 23596 89
all 23597
imp 23598 89
+ 256 168
= 23600 268
imp 23601 89
all 23602
imp 23603 89
imp 23604 89
imp 23599 23605
imp 23606 89
spec 23591 6 3007
imp 20752 89
imp 23609 8424
imp 15299 23610
spec 210 6 3007
spec 23611 268 23612
mp 17007 23613 3007
mp 23595 23614 3007
mp 23599 3007 23615
+ 364 6
= 23617 168
spec 23602 1 3007
+ 253 168
= 23620 1
s 377
+ 253 17
s 23623
= 23624 193
refl 23622
law 23626
subst 23625 377 17 3007 23627
addS 364 5
law 23629
subst 23621 23622 168 23628 23630
mp 23618 23619 23631
intro 23632
mp 23604 23616 23633
intro 23634
mp 23607 23608 23635
intro 23636
mp 23593 3007 23637
intro 23638
+ 256 0
= 23640 268
imp 23641 89
all 23642
imp 23643 89
imp 23644 89
imp 17852 23645
imp 23646 89
spec 23591 0 3007
spec 528 112 3007
mp 17852 3007 23649
* 268 193
+ 23651 0
= 23652 168
spec 23642 193 3007
* 245 6
+ 23655 0
= 23656 1
+ 364 268
+ 253 245
= 23659 1
+ 64 1
+ 64 168
= 23661 23662
= 1 245
subst 22412 6 268 3007 22638
refl 268
law 23666
subst 23664 268 6 23665 23667
+ 58 6
refl 23669
law 23670
subst 23663 6 268 23668 23671
subst 23660 23617 168 23631 23672
mulS 268 1
law 23674
add0 23651
law 23676
subst 23657 23651 23658 23675 23677
subst 23657 23658 168 23673 23678
mp 23653 23654 23679
intro 23680
mp 23644 23650 23681
intro 23682
mp 23647 23648 23683
intro 23684
mp 23593 3007 23685
intro 23686
mp 23595 23639 23687
intro 23688
dne 23689
mp 23593 3007 23690
intro 23691
gen 23692
mp 532 23582 23693
intro 23694
dne 23695
intro 23696
mp 376 3007 3007
intro 23698
intro 23699
mp 535 3007 23700
intro 23701
dne 23702
mp 376 23697 23703
mp 23576 3007 23704
intro 23705
gen 23706
mp 538 3007 23707
intro 23708
dne 23709
intro 23710
gen 23711
mp 23521 23565 23712
gen 23713
mp 541 23509 23714
intro 23715
imp 97 528
spec 175 0 3007
spec 23717 1 23718
mp 97 23719 7520
gen 23720
mp 529 23716 23721
intro 23722
= 5 51
= 17 51
= 246 15635
imp 23726 89
all 23727
imp 23728 89
+ 15640 127
= 112 23730
imp 23731 89
all 23732
imp 23733 89
imp 23734 89
imp 23729 23735
imp 23736 89
imp 15648 5575
imp 23737 23738
= 169 15598
imp 23740 89
all 23741
imp 23742 89
+ 15603 17
= 127 23744
imp 23745 89
all 23746
imp 23747 89
imp 23748 89
imp 23743 23749
imp 23750 89
= 7 15598
imp 23752 89
all 23753
imp 23754 89
+ 15603 5
= 127 23756
imp 23757 89
all 23758
imp 23759 89
imp 23760 89
imp 23755 23761
imp 23762 89
imp 23763 104
imp 23751 23764
all 23765
= 553 427
imp 23767 89
all 23768
imp 23769 89
imp 23770 89
imp 425 23771
imp 23772 89
= 553 439
imp 23774 89
all 23775
imp 23776 89
imp 23777 89
imp 438 23778
imp 23779 89
imp 23780 104
imp 23773 23781
all 23782
all 23783
all 23784
spec 452 5 3007
spec 23785 1 23786
spec 450 0 23787
spec 23766 17 23788
spec 23739 51 23789
mp 509 23790 3007
mp 470 23791 3007
intro 23792
mp 509 3007 3007
intro 23794
intro 23795
mp 511 3007 23796
intro 23797
dne 23798
mp 509 23793 23799
intro 23800
mp 497 3007 3007
intro 23802
intro 23803
mp 511 3007 23804
intro 23805
dne 23806
mp 497 23801 23807
intro 23808
mp 512 3007 3007
intro 23810
intro 23811
mp 514 3007 23812
intro 23813
dne 23814
mp 512 23809 23815
intro 23816
mp 514 3007 16260
intro 23818
dne 23819
mp 470 23817 23820
intro 23821
mp 515 23822 3007
mp 23725 3007 23823
intro 23824
gen 23825
mp 517 3007 23826
intro 23827
dne 23828
mp 23724 3007 23829
intro 23830
gen 23831
mp 520 3007 23832
intro 23833
dne 23834
intro 23835
gen 23836
mp 524 23723 23837
intro 23838
+ 847 17
= 23840 247
imp 23841 89
all 23842
imp 23843 89
imp 23844 89
imp 425 23845
imp 23846 89
+ 17905 112
= 23848 553
imp 23849 89
all 23850
imp 23851 89
imp 23852 89
imp 17725 23853
imp 23854 89
= 7 17094
imp 23856 89
all 23857
imp 23858 89
+ 17905 5
= 23860 553
imp 23861 89
all 23862
imp 23863 89
imp 23864 89
imp 23859 23865
imp 23866 89
imp 23867 291
imp 23855 23868
+ 17917 17
= 23870 590
imp 23871 89
all 23872
imp 23873 89
imp 23874 89
imp 17133 23875
imp 23876 89
= 7 17129
imp 23878 89
all 23879
imp 23880 89
+ 17917 5
= 23882 590
imp 23883 89
all 23884
imp 23885 89
imp 23886 89
imp 23881 23887
imp 23888 89
imp 23889 104
imp 23877 23890
all 23891
= 365 968
imp 23893 89
all 23894
imp 23895 89
imp 23896 89
imp 363 23897
imp 23898 89
= 377 968
imp 23900 89
all 23901
imp 23902 89
imp 23903 89
imp 376 23904
imp 23905 89
imp 23906 104
imp 23899 23907
all 23908
all 23909
spec 389 127 3007
spec 23910 391 23911
spec 23892 5 23912
spec 23869 1 23913
+ 17099 5
= 553 23915
imp 23916 89
all 23917
imp 23918 89
imp 23919 89
imp 23859 23920
imp 23921 89
imp 23922 23867
+ 17939 5
= 23924 590
imp 23925 89
all 23926
imp 23927 89
imp 23928 89
imp 890 23929
imp 23930 89
imp 899 23931
all 23932
= 968 398
imp 23934 89
all 23935
imp 23936 89
imp 23937 89
imp 396 23938
imp 23939 89
= 407 968
imp 23941 89
all 23942
imp 23943 89
imp 23944 89
imp 396 23945
imp 23946 89
imp 23940 23947
all 23948
all 23949
spec 418 127 3007
spec 23950 112 23951
spec 23933 17 23952
spec 23923 5 23953
mp 434 23954 3007
mp 23847 23914 23955
spec 23923 1 23953
mp 446 23957 3007
mp 23420 23956 23958
intro 23959
intro 23960
gen 23961
gen 23962
gen 23963
gen 23964
gen 23965
mp 453 23839 23966
intro 23967
mp 404 3007 23470
intro 23969
dne 23970
mp 396 3007 23971
spec 23842 1 3007
= 23482 1
subst 23974 398 127 17666 23489
mp 408 23973 23975
intro 23976
mp 23844 3007 23977
intro 23978
gen 23979
mp 401 17659 23980
intro 23981
dne 23982
mp 411 23972 23983
intro 23984
intro 23985
gen 23986
gen 23987
gen 23988
gen 23989
mp 419 23968 23990
intro 23991
imp 258 89
all 23993
= 254 23623
= 4807 5895
imp 23996 9735
spec 14485 17 14486
spec 23997 253 23998
+ 11779 127
= 24000 1
+ 10659 112
+ 11779 112
= 24002 24003
imp 722 291
imp 121 24005
spec 214 5 3007
spec 24006 1 24007
= 269 248
imp 24009 89
all 24010
imp 24011 89
+ 598 112
= 24013 553
+ 10659 127
= 24015 553
imp 24016 204
imp 24014 24017
imp 8000 24018
+ 1153 127
= 24020 590
+ 12107 247
= 24022 590
imp 24023 204
imp 24021 24024
imp 8131 24025
all 24026
= 3341 1083
imp 24028 89
all 24029
imp 24030 89
+ 1119 247
= 24032 968
+ 12022 17
= 24034 968
imp 24035 204
imp 24033 24036
imp 24031 24037
all 24038
all 24039
+ 1084 112
= 24041 1001
* 1083 1
+ 24043 17
= 24044 1001
imp 24045 204
imp 24042 24046
imp 8968 24047
all 24048
all 24049
all 24050
= 254 1074
= 257 1074
imp 24053 204
imp 24052 24054
imp 252 24055
all 24056
all 24057
all 24058
all 24059
spec 266 247 3007
spec 24060 127 24061
spec 24051 17 24062
spec 24040 112 24063
spec 24027 1 24064
spec 24019 5 24065
mp 24012 24066 3007
mp 258 24067 3007
mp 255 24068 3007
mp 108 24008 24069
= 24000 553
= 24002 553
imp 24072 722
imp 24071 24073
imp 8639 24074
+ 1153 247
= 24076 590
+ 12107 127
= 24078 590
imp 24079 204
imp 24077 24080
imp 8766 24081
all 24082
+ 1119 553
= 24084 968
imp 24085 24036
imp 8865 24086
all 24087
all 24088
spec 24051 112 24062
spec 24089 17 24090
spec 24083 5 24091
spec 24075 1 24092
mp 252 24093 3007
mp 255 24094 3007
mp 258 24095 3007
mp 204 24070 24096
subst 5309 5 1 24097 5345
subst 5349 1 5 24098 5460
refl 23623
law 24100
subst 24004 5 1 24099 24101
= 1 24013
refl 257
law 24104
subst 24103 257 247 3007 24105
subst 14348 257 23623 24102 24106
subst 24001 247 23623 24107 3007
mp 23995 23999 24108
mp 8468 3007 24109
intro 24110
gen 24111
mp 23994 3007 24112
intro 24113
dne 24114
mp 37 3007 24115
intro 24116
gen 24117
mp 368 3007 24118
intro 24119
dne 24120
intro 24121
mp 381 3007 3007
intro 24123
intro 24124
mp 383 3007 24125
intro 24126
dne 24127
mp 381 24122 24128
intro 24129
mp 383 3007 23700
intro 24131
dne 24132
mp 376 24130 24133
intro 24134
mp 384 24135 3007
intro 24136
mp 369 3007 3007
intro 24138
intro 24139
mp 371 3007 24140
intro 24141
dne 24142
mp 369 24137 24143
intro 24144
mp 363 3007 3007
intro 24146
intro 24147
mp 371 3007 24148
intro 24149
dne 24150
mp 363 24145 24151
intro 24152
mp 372 24153 3007
intro 24154
intro 24155
gen 24156
gen 24157
gen 24158
gen 24159
mp 390 23992 24160
intro 24161
= 0 17
spec 9744 17 9745
imp 186 235
imp 22405 24165
spec 22342 193 22343
spec 24166 17 24167
mp 528 24168 23720
mp 349 3007 3007
intro 24170
intro 24171
mp 353 3007 24172
intro 24173
dne 24174
mp 349 24169 24175
mp 309 24164 24176
subst 8491 17 0 3007 8493
mp 24163 24177 24178
intro 24179
dne 24180
intro 24181
mp 305 3007 24182
spec 320 1 3007
mp 354 24184 3007
intro 24185
intro 24186
mp 323 24183 24187
intro 24188
intro 24189
gen 24190
gen 24191
gen 24192
gen 24193
mp 359 24162 24194
intro 24195
imp 303 89
mp 323 3007 3007
intro 24198
intro 24199
mp 325 3007 24200
intro 24201
dne 24202
imp 24163 89
spec 7517 17 7518
spec 97 17 3007
mp 14933 24205 24206
subst 191 0 17 3007 6164
mp 303 3007 24208
intro 24209
mp 24204 24207 24210
mp 309 24203 24211
mp 2966 3007 3007
intro 24213
intro 24214
mp 2968 3007 24215
intro 24216
dne 24217
= 0 112
imp 24219 89
spec 7517 112 7518
spec 97 112 3007
mp 14970 24221 24222
subst 191 0 112 3007 6164
mp 2229 3007 24224
intro 24225
mp 24220 24223 24226
mp 760 24218 24227
imp 8468 187
+ 274 5
= 24230 247
imp 24231 89
imp 884 24232
imp 24233 89
+ 6247 17
= 24235 553
imp 24236 89
imp 5581 24237
imp 24238 89
+ 12857 1
= 24240 553
imp 24241 89
imp 2745 24242
imp 24243 89
imp 9735 292
imp 24245 89
imp 24244 24246
imp 24239 24247
= 246 590
imp 24249 89
all 24250
imp 24251 89
+ 13254 112
= 24253 590
imp 24254 89
imp 24252 24255
imp 24256 89
+ 7151 1
= 24258 590
imp 24259 89
imp 2597 24260
imp 24261 89
imp 14483 8472
imp 24263 89
imp 24262 24264
imp 24257 24265
all 24266
+ 13256 17
= 24268 968
imp 24269 89
imp 4660 24270
imp 24271 89
+ 9859 1
= 24273 968
imp 24274 89
imp 3118 24275
imp 24276 89
= 553 5
imp 24278 292
imp 24279 89
imp 24277 24280
imp 24272 24281
all 24282
all 24283
* 968 112
+ 24285 17
= 24286 1001
imp 24287 89
imp 15731 24288
imp 24289 89
+ 10485 1
= 24291 1001
imp 24292 89
imp 3213 24293
imp 24294 89
imp 24295 294
imp 24290 24296
all 24297
all 24298
all 24299
= 275 1074
imp 24301 89
imp 273 24302
imp 24303 89
= 285 1074
imp 24305 89
imp 283 24306
imp 24307 89
imp 24308 294
imp 24304 24309
all 24310
all 24311
all 24312
all 24313
spec 301 247 3007
spec 24314 127 24315
spec 24300 112 24316
spec 24284 5 24317
spec 24267 17 24318
spec 24248 1 24319
mp 24234 24320 3007
mp 2962 24321 3007
mp 8468 3007 3007
intro 24323
intro 24324
mp 24229 24322 24325
intro 24326
dne 24327
intro 24328
mp 2959 3007 3007
intro 24330
intro 24331
mp 2961 3007 24332
intro 24333
dne 24334
mp 2959 24329 24335
intro 24336
mp 283 3007 3007
intro 24338
intro 24339
mp 2961 3007 24340
intro 24341
dne 24342
mp 283 24337 24343
intro 24344
mp 2962 24345 3007
mp 8468 3007 24346
intro 24347
gen 24348
mp 2964 24228 24349
intro 24350
dne 24351
intro 24352
mp 316 3007 3007
intro 24354
intro 24355
mp 318 3007 24356
intro 24357
dne 24358
mp 316 24353 24359
intro 24360
mp 313 3007 3007
intro 24362
intro 24363
mp 318 3007 24364
intro 24365
dne 24366
mp 313 24361 24367
intro 24368
mp 319 24369 3007
mp 37 3007 24370
intro 24371
gen 24372
mp 321 24212 24373
intro 24374
dne 24375
mp 104 3007 24376
intro 24377
mp 327 3007 3007
intro 24379
intro 24380
mp 338 3007 24381
intro 24382
dne 24383
mp 303 24384 3007
subst 5349 1 0 24385 5460
mp 305 3007 3007
intro 24387
intro 24388
mp 325 3007 24389
intro 24390
dne 24391
mp 303 24392 3007
subst 291 0 1 24386 24393
mp 104 3007 24394
intro 24395
mp 24197 24378 24396
intro 24397
dne 24398
intro 24399
intro 24400
gen 24401
gen 24402
gen 24403
gen 24404
mp 345 24196 24405
intro 24406
= 247 193
imp 24408 89
all 24409
spec 236 127 3007
imp 8476 235
imp 17852 24412
spec 22342 168 22343
spec 24413 127 24414
spec 23717 17 23718
mp 14933 24416 24206
mp 17848 24415 24417
mp 273 3007 3007
intro 24419
intro 24420
mp 278 3007 24421
intro 24422
dne 24423
mp 273 24418 24424
mp 17120 24411 24425
= 127 17
imp 290 89
imp 24427 24428
imp 24429 89
= 246 6
imp 24431 89
all 24432
imp 24433 89
* 193 127
+ 24435 112
= 24436 553
imp 24437 89
imp 24434 24438
imp 24439 89
* 193 17
+ 24441 5
= 24442 553
imp 24443 89
imp 173 24444
imp 24445 89
imp 16698 5307
imp 2750 24447
spec 214 127 3007
spec 24448 17 24449
+ 19809 17
= 24451 590
+ 58 127
= 24453 590
imp 24454 764
imp 24452 24455
imp 22650 24456
+ 475 112
= 24458 968
+ 625 247
= 24460 968
imp 24461 204
imp 24459 24462
imp 1986 24463
all 24464
+ 14449 127
= 24466 1001
= 365 1001
imp 24468 204
imp 24467 24469
imp 1655 24470
all 24471
all 24472
= 254 1215
= 257 1215
imp 24475 204
imp 24474 24476
imp 252 24477
all 24478
all 24479
all 24480
all 24481
spec 266 553 3007
spec 24482 1 24483
spec 24059 5 24484
spec 24473 112 24485
spec 24465 17 24486
spec 24457 127 24487
mp 173 24488 3007
mp 24443 24489 3007
mp 24437 24490 3007
mp 2797 24450 24491
= 1082 168
imp 24493 89
all 24494
imp 24495 89
+ 17686 127
= 24497 590
+ 58 17
= 24499 590
imp 24500 16698
imp 24498 24501
imp 24496 24502
= 3341 268
imp 24504 89
all 24505
imp 24506 89
+ 475 247
= 24508 968
+ 625 112
= 24510 968
imp 24511 204
imp 24509 24512
imp 24507 24513
all 24514
= 1277 245
imp 24516 89
all 24517
imp 24518 89
+ 14449 553
= 24520 1001
imp 24521 24469
imp 24519 24522
all 24523
all 24524
spec 24059 112 24484
spec 24525 5 24526
spec 24515 127 24527
spec 24503 17 24528
mp 24434 24529 3007
mp 24437 24530 3007
mp 24443 24531 3007
mp 7911 24492 24532
mp 24427 3007 24533
+ 24435 5
= 24436 24535
= 4807 42
imp 24537 24427
spec 14485 5 14486
spec 24538 24435 24539
= 24497 1
= 24451 24499
subst 14364 127 17 24533 14500
refl 24442
law 24544
subst 24542 17 127 24543 24545
= 1 24451
subst 24547 24442 553 3007 24545
subst 14259 24442 24535 24546 24548
subst 24541 553 24535 24549 3007
mp 24536 24540 24550
mp 290 24534 24551
intro 24552
intro 24553
mp 24443 3007 3007
intro 24555
intro 24556
mp 24445 3007 24557
intro 24558
dne 24559
mp 24443 24554 24560
intro 24561
mp 173 3007 3007
intro 24563
intro 24564
mp 24445 3007 24565
intro 24566
dne 24567
mp 173 24562 24568
intro 24569
+ 9849 17
= 24571 590
imp 24572 89
imp 15299 24573
imp 24574 89
subst 24575 247 193 3007 3007
mp 24446 24570 24576
intro 24577
mp 24437 3007 3007
intro 24579
intro 24580
mp 24439 3007 24581
intro 24582
dne 24583
mp 24437 24578 24584
intro 24585
mp 24434 3007 3007
intro 24587
intro 24588
mp 24439 3007 24589
intro 24590
dne 24591
mp 24434 24586 24592
intro 24593
+ 7084 127
= 24595 590
imp 24596 89
imp 8484 24597
imp 24598 89
subst 24599 247 193 3007 3007
mp 24440 24594 24600
mp 24430 3007 24601
intro 24602
gen 24603
mp 24410 24426 24604
intro 24605
dne 24606
intro 24607
intro 24608
gen 24609
gen 24610
gen 24611
gen 24612
gen 24613
gen 24614
mp 302 24407 24615
intro 24616
s 24000
+ 24618 1
= 24619 24000
imp 24620 89
all 24621
imp 24622 89
spec 181 254 3007
+ 24013 1
= 24625 24000
imp 24626 89
all 24627
imp 24628 89
= 24619 24013
imp 24630 89
all 24631
imp 24632 89
+ 11782 247
s 24634
+ 24635 1
+ 11778 127
= 24636 24637
imp 24638 89
all 24639
imp 24640 89
+ 24637 1
= 24642 5
imp 24643 89
all 24644
imp 24645 89
= 24636 5
imp 24647 89
all 24648
imp 24649 89
imp 24646 24650
imp 24641 24651
* 1118 127
+ 24653 553
s 24654
+ 24655 1
= 24656 17
imp 24657 89
all 24658
imp 24659 89
= 24656 5
imp 24661 89
all 24662
imp 24663 89
imp 108 24664
imp 24660 24665
all 24666
s 254
spec 125 24668 3007
spec 24667 257 24669
spec 24652 254 24670
+ 11779 248
+ 24672 1
= 24673 24013
imp 24674 89
all 24675
imp 24676 89
= 24619 24672
imp 24678 89
all 24679
imp 24680 89
+ 11782 554
= 24636 24682
imp 24683 89
all 24684
imp 24685 89
+ 24682 1
= 24687 5
imp 24688 89
all 24689
imp 24690 89
imp 24691 24650
imp 24686 24692
spec 24667 23659 24669
spec 24693 257 24694
+ 11779 245
+ 24696 1
= 24697 24672
imp 24698 89
all 24699
imp 24700 89
= 24619 24696
imp 24702 89
all 24703
imp 24704 89
+ 11782 248
= 24636 24706
imp 24707 89
all 24708
imp 24709 89
+ 24706 1
= 24711 5
imp 24712 89
all 24713
imp 24714 89
imp 24715 24650
imp 24710 24716
+ 253 268
spec 24667 24718 24669
spec 24717 23659 24719
= 24668 24718
= 24618 1
imp 24722 24650
spec 110 24668 3007
spec 24723 24718 24724
= 1 24696
addS 253 112
law 24727
refl 24718
law 24729
subst 24726 24718 24668 24728 24730
mp 24721 24725 24731
mp 24705 24720 24732
+ 11779 1
= 24734 11779
imp 24735 89
all 24736
imp 24737 89
+ 11782 1
= 24739 11782
imp 24740 89
all 24741
imp 24742 89
+ 11782 5
= 24711 24744
imp 24745 89
all 24746
imp 24747 89
imp 8484 24748
imp 24743 24749
+ 24653 1
= 24751 24653
imp 24752 89
all 24753
imp 24754 89
+ 24653 17
+ 24756 1
+ 24653 5
= 24757 24758
imp 24759 89
all 24760
imp 24761 89
imp 108 24762
imp 24755 24763
all 24764
+ 16122 1
= 24766 112
imp 24767 89
all 24768
imp 24769 89
+ 16122 17
+ 24771 1
= 24772 135
imp 24773 89
all 24774
imp 24775 89
imp 108 24776
imp 24770 24777
all 24778
all 24779
spec 144 253 3007
spec 24780 253 24781
spec 24765 268 24782
spec 24750 245 24783
spec 92 253 3007
mp 24738 24784 24785
mp 252 24786 3007
mp 24701 24733 24787
mp 24681 24695 24788
+ 598 1
= 24790 24013
imp 24791 89
all 24792
imp 24793 89
= 24673 598
imp 24795 89
all 24796
imp 24797 89
= 24687 11778
imp 24799 89
all 24800
imp 24801 89
+ 11778 1
= 24803 5
imp 24804 89
all 24805
imp 24806 89
imp 24807 24691
imp 24802 24808
+ 24653 1118
+ 24810 1
= 24811 17
imp 24812 89
all 24813
imp 24814 89
= 24811 5
imp 24816 89
all 24817
imp 24818 89
imp 108 24819
imp 24815 24820
all 24821
spec 125 23659 3007
spec 24822 256 24823
spec 24809 257 24824
* 248 168
+ 24826 1
= 24827 598
imp 24828 89
all 24829
imp 24830 89
= 24673 24826
imp 24832 89
all 24833
imp 24834 89
* 554 268
= 24687 24836
imp 24837 89
all 24838
imp 24839 89
+ 24836 1
= 24841 5
imp 24842 89
all 24843
imp 24844 89
imp 24845 24691
imp 24840 24846
spec 24822 23655 24823
spec 24847 256 24848
= 23659 23655
= 24672 1
imp 24851 24691
spec 110 23659 3007
spec 24852 23655 24853
= 1 24826
mulS 245 5
law 24856
refl 23655
law 24858
subst 24855 23655 23659 24857 24859
mp 24850 24854 24860
mp 24835 24849 24861
= 24841 1153
imp 24863 89
all 24864
imp 24865 89
imp 15299 24866
imp 23298 24867
= 1277 1118
imp 24869 89
all 24870
imp 24871 89
+ 10662 1
= 24873 1119
imp 24874 89
all 24875
imp 24876 89
imp 108 24877
imp 24872 24878
all 24879
* 1083 17
+ 24881 1
= 24882 148
imp 24883 89
all 24884
imp 24885 89
imp 108 24886
imp 8198 24887
all 24888
all 24889
spec 157 245 3007
spec 24890 245 24891
spec 24880 6 24892
spec 24868 1 24893
mp 23294 24894 23332
mp 186 24895 3007
mp 24831 24862 24896
mp 24798 24825 24897
= 257 257
spec 24792 17 3007
mp 24899 24900 24105
intro 24901
mp 24794 24898 24902
mp 24677 24789 24903
mp 24633 24671 24904
= 257 254
= 24013 1
imp 24907 24646
spec 110 257 3007
spec 24908 254 24909
= 1 24000
refl 254
law 24912
subst 24911 254 247 3007 24913
subst 24907 247 254 24914 3007
mp 24906 24910 24915
mp 24629 24905 24916
mp 24623 24624 24917
intro 24918
mp 186 24919 14882
intro 24920
dne 24921
intro 24922
intro 24923
intro 24924
gen 24925
gen 24926
gen 24927
gen 24928
gen 24929
gen 24930
mp 267 24617 24931
intro 24932
imp 5349 89
spec 209 5 20046
mp 204 24935 6123
spec 22542 1 22543
subst 5349 1 5 3007 5460
mp 104 24937 24938
mp 108 3007 24939
intro 24940
mp 24934 24936 24941
intro 24942
gen 24943
gen 24944
mp 244 24933 24945
intro 24946
spec 9744 1 9745
mp 235 24948 3007
mp 7514 24949 7554
intro 24950
mp 192 7566 24951
intro 24952
gen 24953
mp 237 24947 24954
intro 24955
imp 117 89
= 221 220
* 112 193
= 220 24959
imp 24960 8470
imp 1850 24961
= 24959 221
imp 24963 290
imp 5775 24964
all 24965
spec 226 5 3007
spec 24966 17 24967
spec 24962 1 24968
imp 22369 764
spec 206 17 3007
spec 24970 5 24971
mp 24957 24972 3007
mp 775 24969 24973
* 112 6
= 1 24975
refl 220
law 24977
subst 24976 220 221 3007 24978
mp 24958 24974 24979
subst 5309 5 17 24980 5345
mp 37 3007 24981
intro 24982
= 24959 220
imp 24984 8468
imp 132 24985
* 127 193
= 24987 221
= 127 5
imp 24988 24989
imp 5527 24990
all 24991
spec 226 17 3007
spec 24992 5 24993
spec 24986 1 24994
mp 117 24995 3007
mp 222 24996 3007
mp 37 3007 24997
intro 24998
mp 24957 24983 24999
intro 25000
dne 25001
intro 25002
gen 25003
gen 25004
gen 25005
mp 230 24956 25006
intro 25007
= 21980 0
= 127 128
= 1 9543
refl 9510
law 25012
subst 25011 9510 112 19227 25013
subst 25010 0 1 7554 25014
subst 2955 113 17 3007 25015
intro 25016
= 23661 0
= 13109 0
imp 25019 191
spec 218 64 3007
spec 25020 1 25021
+ 7076 5
= 25023 1
= 1 22378
mulS 1 5
law 25026
refl 21980
law 25028
subst 25025 21980 23661 25027 25029
subst 25024 21980 0 3007 25030
mp 25018 25022 25031
mp 191 25017 25032
intro 25033
+ 24975 21980
+ 24975 0
= 25035 25036
+ 1 22378
= 25038 6144
= 22378 0
imp 25039 25040
+ 1 22383
= 25042 13
= 22383 5
imp 25043 25044
all 25045
spec 46 21980 3007
spec 25046 0 25047
spec 25041 24975 25048
* 127 168
+ 25050 22378
= 25051 1
* 113 6
* 11939 168
= 25054 1
* 17 6
* 112 168
= 25057 1
+ 25050 0
= 1 25059
add0 24975
law 25061
refl 25036
law 25063
subst 25060 25036 24975 25062 25064
= 1 25050
refl 24975
law 25067
subst 25066 24975 25056 3007 25068
subst 25058 24975 25036 25065 25069
* 1 168
= 25054 25071
refl 25053
law 25073
subst 25072 113 17 3007 25074
subst 25055 25056 25036 25070 25075
+ 3012 112
+ 64 25077
+ 1 25078
= 1 25054
* 5895 4798
+ 5 127
* 25082 4958
= 25083 1
+ 1 64
+ 25085 25077
+ 21016 1
+ 5 13109
= 25087 25088
spec 22 64 18266
spec 25089 25077 25090
* 1 4798
* 112 4798
+ 25092 25093
* 5 4958
* 127 4958
+ 25095 25096
= 25097 1
+ 25085 25093
+ 21016 25096
= 25100 25087
= 25096 1
+ 112 3012
spec 18689 3012 18690
+ 19078 148
* 127 51
+ 25106 146
= 25107 1
+ 112 148
+ 127 146
= 25110 128
refl 25109
law 25112
subst 25111 148 3012 19595 25113
= 25107 21325
spec 53 112 3007
refl 25105
law 25117
subst 25115 19078 112 25116 25118
subst 25108 25109 25103 25114 25119
* 127 231
+ 25106 5347
= 25121 25122
spec 21094 51 21095
spec 25123 5 25124
subst 25102 25105 25103 25120 25125
subst 25102 25103 25077 25104 25126
refl 25099
law 25128
subst 25101 25093 25077 25127 25129
+ 1 25096
= 25097 25131
= 25095 1
+ 52 64
+ 9716 7076
+ 1 7076
= 25135 25136
refl 25134
law 25138
subst 25137 52 1 9719 25139
spec 18379 5 18380
subst 25133 25134 25085 25140 25141
refl 25094
law 25143
subst 25132 25092 25085 25142 25144
subst 25098 25099 25086 25130 25145
* 25082 1
+ 59 5347
= 25147 25148
spec 79 112 18390
spec 25149 4798 25150
subst 25084 25094 25086 25146 25151
subst 25084 25086 25079 25091 25152
* 5895 6
* 25082 168
= 25155 25147
refl 25154
law 25157
subst 25156 6 4798 20770 25158
spec 18689 1 18690
subst 25072 113 5895 25160 25074
subst 25055 25154 25081 25159 25161
subst 25055 25081 25079 25153 25162
subst 25080 25053 25079 25163 25074
+ 25077 25085
+ 2928 127
+ 25166 21016
= 25167 1
+ 64 112
+ 1 25169
+ 3012 25170
+ 7076 127
+ 5 25172
+ 2928 25173
= 25174 1
+ 3012 25169
+ 1 25176
+ 2928 25172
+ 5 25178
= 25179 8
+ 2928 13109
+ 7076 2929
= 25181 25182
spec 21217 64 21218
spec 25183 112 25184
refl 25177
law 25186
subst 25180 25176 25078 25185 25187
spec 21217 1 21218
spec 20201 25169 25189
subst 25175 25177 25079 25188 25190
+ 112 25085
+ 3012 25192
+ 127 21016
+ 2928 25194
= 25195 2929
= 25194 1
+ 112 64
+ 1 25198
+ 127 7076
+ 5 25200
= 25201 8
spec 18689 64 18690
refl 25199
law 25204
subst 25202 25198 25169 25203 25205
spec 18710 64 18711
subst 25197 25199 25170 25206 25207
refl 25193
law 25209
subst 25196 25192 25170 25208 25210
+ 25166 1
+ 2928 128
= 25212 25213
+ 2942 5
+ 25215 1
= 25216 21214
all 25217
spec 23 3012 3007
spec 25218 112 25219
spec 25214 25085 25220
subst 25168 25193 25171 25211 25221
subst 25168 25171 25079 25191 25222
+ 25077 21980
+ 25166 22378
= 25225 25212
= 22378 1
= 22378 59
subst 25228 6 4798 20770 25029
subst 25227 25092 25085 25142 25229
refl 25224
law 25231
subst 25226 21980 25085 25230 25232
= 25051 25038
= 25050 1
= 25050 5347
subst 25236 6 4798 20770 25068
subst 25235 25093 25077 25127 25237
refl 25035
law 25239
subst 25234 24975 25077 25238 25240
subst 25052 25224 25165 25233 25241
subst 25052 25165 25079 25223 25242
subst 25052 25079 25053 25164 25243
subst 25052 25053 25036 25076 25244
mp 25037 25049 25245
mp 25009 25034 25246
mp 8468 3007 25247
intro 25248
gen 25249
mp 116 3007 25250
intro 25251
dne 25252
intro 25253
intro 25254
gen 25255
gen 25256
gen 25257
mp 227 25008 25258
intro 25259
+ 5 193
= 25261 0
= 193 0
imp 25262 25263
imp 217 25264
all 25265
= 6144 0
imp 25267 1070
ind 217
mp 25268 25269 6165
= 9 0
nz 8
law 25272
s 18
= 25274 1
+ 17 6
= 1 25276
addS 5 1
law 25278
refl 25261
law 25280
subst 25277 25261 9 25279 25281
subst 25275 25261 0 3007 25282
mp 25271 25273 25283
intro 25284
dne 25285
intro 25286
intro 25287
gen 25288
mp 25266 25270 25289
gen 25290
mp 219 25260 25291
intro 25292
spec 15950 1 15951
mp 108 25294 3007
mp 187 25295 3007
mp 186 15307 25296
mp 204 25297 3007
mp 9468 15295 25298
intro 25299
dne 25300
intro 25301
intro 25302
gen 25303
gen 25304
mp 215 25293 25305
intro 25306
spec 1843 1 3007
= 8570 1
= 1 133
refl 135
law 25311
subst 25310 135 17 3007 25312
subst 8491 17 135 25313 8493
= 8570 128
+ 51 5895
+ 112 193
+ 127 6
= 1 25318
= 25318 1
+ 112 231
+ 127 4798
= 25322 1
+ 51 113
+ 51 11939
= 25325 231
refl 25324
law 25327
subst 25326 113 5895 25160 25328
+ 127 231
+ 51 128
= 25330 25331
spec 18701 51 18702
spec 25332 1 25333
subst 25323 25324 25316 25329 25334
= 25318 128
refl 25317
law 25337
subst 25336 193 231 20797 25338
subst 25320 25321 25316 25335 25339
subst 25319 25317 25316 25340 25338
+ 19033 1
+ 4786 5
= 25343 1
+ 4786 1
= 25345 25331
spec 4802 112 4803
spec 25346 1 25347
subst 25344 25324 25316 25329 25348
= 8570 13
refl 269
law 25351
subst 25350 268 19033 19237 25352
subst 25309 25342 25316 25349 25353
subst 25309 25316 25317 25341 25354
subst 25315 193 5 21534 25355
subst 25309 135 17 25314 25356
mp 1808 25308 25357
intro 25358
mp 1845 3007 25359
intro 25360
gen 25361
mp 196 7567 25362
intro 25363
dne 25364
mp 1811 3007 25365
intro 25366
= 112 113
= 1 9510
refl 9502
law 25370
subst 25369 9502 17 21164 25371
subst 25368 0 1 7554 25372
subst 5575 25 5 3007 25373
mp 37 3007 25374
intro 25375
dne 25376
mp 1811 3007 25377
intro 25378
mp 192 25367 25379
intro 25380
dne 25381
mp 1811 3007 25382
intro 25383
gen 25384
mp 107 3007 25385
intro 25386
dne 25387
intro 25388
intro 25389
gen 25390
gen 25391
mp 211 25307 25392
intro 25393
imp 1494 8363
all 25395
imp 206 25396
all 25397
imp 97 89
imp 25399 7488
all 25400
ind 206
mp 97 3007 7520
intro 25403
dne 25404
intro 25405
gen 25406
mp 25401 25402 25407
spec 175 1 3007
spec 174 17 25409
spec 24970 1 3007
imp 932 24434
spec 175 17 3007
spec 25412 1 25413
mp 121 25414 3007
subst 8476 193 5 21534 25415
mp 1811 3007 25416
intro 25417
mp 730 25411 25418
mp 722 25410 25419
subst 22365 193 5 21534 25420
mp 7376 3007 25421
intro 25422
gen 25423
mp 196 7567 25424
intro 25425
dne 25426
mp 8363 3007 25427
intro 25428
spec 97 6 3007
subst 8429 0 1 7554 25430
mp 8363 3007 25431
intro 25432
mp 192 25429 25433
intro 25434
dne 25435
intro 25436
gen 25437
intro 25438
gen 25439
mp 25398 25408 25440
mp 207 25394 25441
intro 25442
imp 25263 89
= 6 193
imp 25445 89
all 25446
imp 25447 89
imp 25444 25448
imp 198 25449
all 25450
imp 1070 89
= 0 193
imp 25453 89
all 25454
imp 25455 89
imp 25452 25456
ind 198
mp 1070 3007 6164
intro 25459
dne 25460
intro 25461
mp 25457 25458 25462
= 193 193
spec 25446 1 3007
refl 193
law 25466
mp 25464 25465 25467
intro 25468
intro 25469
intro 25470
gen 25471
mp 25451 25463 25472
mp 199 25443 25473
intro 25474
spec 110 1 3007
spec 109 5 25476
subst 5309 5 1 3007 5345
mp 5349 25477 25478
mp 204 15308 25479
mp 9468 15295 25480
intro 25481
intro 25482
gen 25483
gen 25484
mp 190 25475 25485
intro 25486
nz 1
law 25488
= 25261 6152
+ 1 6
= 25491 6144
= 6 0
imp 25492 25493
+ 1 168
= 25495 13
= 168 5
imp 25496 25497
all 25498
spec 46 193 3007
spec 25499 0 25500
spec 25494 5 25501
= 25276 1
= 1 9502
refl 6152
law 25505
subst 25504 6152 5 9711 25506
subst 20737 5 6152 25507 3007
+ 17 4798
= 25509 1
+ 17 231
= 25511 20746
spec 18544 51 18545
spec 25512 1 25513
subst 25510 4800 20734 20744 25514
= 25276 25
subst 25516 193 231 20797 25281
subst 25503 19687 20734 25515 25517
subst 25503 20734 7 20775 25518
subst 25503 7 6152 25508 25519
mp 25490 25502 25520
mp 25263 25489 25521
mp 89 3007 25522
intro 25523
gen 25524
mp 179 3007 25525
intro 25526
dne 25527
intro 25528
gen 25529
mp 182 25487 25530
intro 25531
spec 22648 1 3007
+ 268 5
= 25534 193
subst 5903 25 5 3007 5921
subst 5309 5 25 25536 5345
= 25534 1
+ 51 42
s 25
s 135
= 1 25541
= 25541 1
+ 42 51
+ 5 112
+ 25545 51
= 25546 1
+ 1 4958
spec 19688 17 19690
+ 1 20755
+ 5 19220
= 25551 8
refl 25550
law 25553
subst 25552 20755 4958 21159 25554
+ 25545 1
= 25556 18542
spec 22 17 18266
spec 25557 51 25558
subst 25547 25550 25548 25555 25559
subst 25547 25548 25539 25549 25560
s 42
= 1 25546
+ 42 0
s 25564
+ 25545 0
s 25566
= 25567 193
add0 42
law 25569
refl 25565
law 25571
subst 25568 25564 42 25570 25572
addS 42 0
law 25574
subst 25547 25565 25562 25573 25575
refl 25544
law 25577
subst 25563 25544 25562 25576 25578
= 25541 193
spec 16809 1 16810
refl 25540
law 25582
subst 25580 25 42 25581 25583
subst 25543 25562 25544 25579 25584
subst 25543 25544 25539 25561 25585
subst 25542 25540 25539 25586 25583
+ 19033 5
= 25588 1
+ 51 135
= 25590 231
refl 20746
law 25592
subst 25591 25 42 25581 25593
= 25342 25324
spec 4802 17 4803
spec 25595 1 25596
subst 25589 20746 25539 25594 25597
= 25534 13
refl 169
law 25600
subst 25599 168 4958 21174 25601
subst 25538 20745 25539 25598 25602
subst 25538 25539 25540 25587 25603
subst 25535 25 5 25537 25604
mp 170 25533 25605
intro 25606
mp 22650 3007 25607
intro 25608
gen 25609
mp 107 3007 25610
intro 25611
dne 25612
intro 25613
gen 25614
gen 25615
mp 176 25532 25616
intro 25617
spec 130 1 3007
+ 113 5
= 25620 18
= 11940 113
= 11939 112
imp 25622 25623
= 16517 8
= 16516 5
imp 25625 25626
all 25627
spec 40 113 3007
spec 25628 17 25629
spec 25624 5 25630
+ 11939 17
= 25632 1
+ 1 25545
+ 133 5
= 1 25635
= 25635 1
+ 17 127
+ 25638 5
= 25639 1
+ 5 5895
spec 32 112 18560
+ 17 11939
= 25643 25
refl 18542
law 25645
subst 25644 113 5895 25160 25646
+ 25638 1
+ 17 128
= 25648 25649
spec 18225 112 18226
spec 25650 1 25651
subst 25640 18542 25641 25647 25652
subst 25640 25641 25634 25642 25653
= 25635 13
spec 18689 5 18690
refl 159
law 25657
subst 25655 135 25545 25656 25658
subst 25637 25556 25634 25654 25659
subst 25636 159 25634 25660 25658
+ 5895 5
+ 25082 17
= 25663 1
+ 1 135
+ 5 133
= 25666 8
refl 25665
law 25668
subst 25667 135 25545 25656 25669
+ 25082 1
= 25671 18709
spec 22 112 18266
spec 25672 5 25673
subst 25664 25665 25634 25670 25674
= 25632 42
refl 25620
law 25677
subst 25676 113 5895 25160 25678
subst 25633 25662 25634 25675 25679
subst 25633 25634 159 25661 25680
subst 25633 159 18 3007 25681
mp 25621 25631 25682
mp 114 25619 25683
intro 25684
mp 132 3007 25685
intro 25686
gen 25687
mp 162 3007 25688
intro 25689
dne 25690
intro 25691
gen 25692
gen 25693
gen 25694
mp 167 25618 25695
intro 25696
= 24240 146
imp 25698 89
all 25699
imp 25700 89
+ 12859 1
= 25702 12857
imp 25703 89
all 25704
imp 25705 89
+ 3012 5347
+ 12857 25707
= 25708 146
spec 25704 25707 3007
+ 2928 64
+ 12859 25711
= 25712 9849
= 1 18123
refl 852
law 25715
subst 25714 852 127 3007 25716
subst 14364 127 852 25717 14500
* 18123 5
+ 2928 25719
+ 12859 25720
* 18123 1
= 25721 25722
= 1 11939
refl 113
law 25725
subst 25724 113 17 3007 25726
subst 8491 17 113 25727 8493
= 25721 1
+ 3012 2942
+ 7084 25730
+ 64 25731
* 852 113
* 18123 11939
= 1 25734
= 25734 1
+ 5 247
* 25737 5895
+ 17 553
* 25739 25082
= 25740 1
+ 64 3012
+ 7084 2942
+ 25742 25743
+ 7076 2928
+ 10465 12378
+ 25745 25746
= 25747 1
+ 3012 25743
+ 64 25749
+ 2928 25746
+ 7076 25751
= 25752 13109
+ 2928 18197
+ 10465 2929
= 25754 25755
spec 21217 7084 21218
spec 25756 2942 25757
refl 25750
law 25759
subst 25753 25749 25731 25758 25760
+ 25745 1
= 25762 25182
spec 14006 3012 14007
spec 25763 25743 25764
subst 25748 25750 25732 25761 25765
* 5 5895
* 247 5895
+ 25767 25768
* 17 25082
* 553 25082
+ 25770 25771
= 25772 1
+ 25742 25768
+ 25745 25771
= 25775 25762
= 25771 1
+ 6807 12857
+ 7151 12859
= 25779 1
+ 7084 12857
+ 10465 12859
= 25782 18197
refl 25781
law 25784
subst 25783 12857 2942 12862 25785
+ 1 12859
= 25779 25787
refl 25778
law 25789
subst 25788 6807 7084 12906 25790
subst 25780 25781 25743 25786 25791
* 553 8
+ 7151 9814
= 25793 25794
spec 12977 1 12978
spec 25795 112 25796
subst 25777 25778 25743 25792 25797
refl 25774
law 25799
subst 25776 25768 25743 25798 25800
+ 1 25771
= 25772 25802
= 25770 1
+ 59 3012
+ 69 2928
= 25806 21038
refl 25805
law 25808
subst 25807 59 64 7089 25809
spec 72 112 13533
subst 25804 25805 25742 25810 25811
refl 25769
law 25813
subst 25803 25767 25742 25812 25814
subst 25773 25774 25744 25801 25815
* 25739 1
+ 70 9814
= 25817 25818
spec 13152 247 13153
spec 25819 5895 25820
subst 25741 25769 25744 25816 25821
subst 25741 25744 25732 25766 25822
* 25737 113
* 25739 11939
= 25825 25817
refl 25824
law 25827
subst 25826 113 5895 25160 25828
* 1 11939
= 25734 25830
spec 11631 5 11632
refl 25733
law 25833
subst 25831 852 25737 25832 25834
subst 25736 25824 25738 25829 25835
subst 25736 25738 25732 25823 25836
subst 25735 25733 25732 25837 25834
+ 7084 3012
+ 64 25839
+ 2942 25840
+ 10465 2928
+ 7076 25842
+ 12378 25843
= 25844 1
+ 2942 25839
+ 64 25846
+ 12378 25842
+ 7076 25848
= 25849 13109
= 25848 1
+ 2942 3012
+ 7084 25852
+ 12378 2928
+ 10465 25854
= 25855 18197
+ 12378 1
+ 1 12378
= 25857 25858
spec 15 2942 3007
spec 25859 3012 25860
refl 25853
law 25862
subst 25856 25852 25730 25861 25863
+ 12378 18197
+ 10465 25857
= 25865 25866
+ 12399 8
+ 12399 1
+ 5 25869
= 25868 25870
all 25871
spec 34 2942 3007
spec 25872 7084 25873
spec 25867 3012 25874
subst 25851 25853 25731 25864 25875
refl 25847
law 25877
subst 25850 25846 25731 25876 25878
+ 12378 13109
+ 7076 25857
= 25880 25881
spec 25872 64 25873
spec 25882 25839 25883
subst 25845 25847 25732 25879 25884
* 852 1
+ 3012 25886
+ 2942 25887
+ 12378 25720
= 25889 25857
= 25720 1
+ 64 7084
+ 3012 25892
+ 7076 10465
+ 2928 25894
= 25895 1
+ 3012 7084
+ 64 25897
+ 2928 10465
+ 7076 25899
= 25900 13109
spec 21039 7084 21040
refl 25898
law 25903
subst 25901 25897 25839 25902 25904
spec 25183 7084 25184
subst 25896 25898 25840 25905 25906
= 25720 2929
= 25719 1
* 25737 1
* 25739 5
= 25911 1
+ 59 6807
+ 69 7151
= 25914 1
+ 64 6807
+ 7076 7151
= 25917 13109
refl 25916
law 25919
subst 25918 6807 7084 12906 25920
= 25914 13547
refl 25913
law 25923
subst 25922 59 64 7089 25924
subst 25915 25916 25892 25921 25925
spec 25819 1 25820
subst 25912 25913 25892 25926 25927
= 25719 64
refl 25886
law 25930
subst 25929 852 25737 25832 25931
subst 25909 25910 25892 25928 25932
refl 25887
law 25934
subst 25908 25886 25892 25933 25935
subst 25891 25893 25840 25907 25936
refl 25888
law 25938
subst 25890 25887 25840 25937 25939
+ 1 25720
= 25721 25941
+ 12857 25887
refl 25943
law 25944
subst 25942 12857 2942 12862 25945
subst 25729 25888 25841 25940 25946
subst 25729 25841 25732 25885 25947
subst 25729 25732 25733 25838 25948
subst 25723 113 17 25728 25949
subst 25713 852 127 25718 25950
mp 25709 25710 25951
intro 25952
mp 25706 3007 25953
intro 25954
gen 25955
mp 116 3007 25956
intro 25957
dne 25958
mp 25701 3007 25959
intro 25960
gen 25961
mp 131 3007 25962
intro 25963
dne 25964
intro 25965
intro 25966
gen 25967
gen 25968
gen 25969
gen 25970
mp 158 25697 25971
intro 25972
+ 1213 1
= 25974 133
imp 25975 89
all 25976
imp 25977 89
+ 8002 1
= 25979 1213
imp 25980 89
all 25981
imp 25982 89
+ 1213 8
= 25984 133
spec 25981 8 3007
+ 8002 18
= 25987 5895
+ 18123 1
= 25987 25989
= 25987 1
+ 112 247
+ 5 25992
+ 1 25993
+ 852 113
+ 18123 11939
= 1 25996
= 25996 1
+ 25737 5895
+ 25739 25082
= 26000 1
+ 1 25992
+ 5 26002
spec 32 25992 18560
+ 247 5895
+ 5 26005
+ 553 25082
+ 17 26007
= 26008 25
= 26007 1
+ 1 1213
+ 5 8002
= 26012 8
spec 11631 112 11632
refl 26011
law 26015
subst 26013 1213 25992 26014 26016
+ 553 8
+ 5 1284
= 26018 26019
spec 11502 1 11503
spec 26020 112 26021
subst 26010 26011 26002 26017 26022
refl 26006
law 26024
subst 26009 26005 26002 26023 26025
+ 25739 1
+ 17 1284
= 26027 26028
spec 18225 247 18226
spec 26029 5895 26030
subst 26001 26006 26003 26026 26031
subst 26001 26003 25994 26004 26032
+ 25737 113
+ 25739 11939
= 26035 26027
refl 26034
law 26037
subst 26036 113 5895 25160 26038
+ 1 11939
= 25996 26040
refl 25995
law 26042
subst 26041 852 25737 25832 26043
subst 25998 26034 25999 26039 26044
subst 25998 25999 25994 26033 26045
subst 25997 25995 25994 26046 26043
+ 25992 13
+ 127 553
+ 26049 18275
= 26050 1
+ 1 25737
+ 112 26052
+ 5 25739
+ 127 26054
= 26055 1
+ 112 25737
+ 1 26057
+ 127 25739
+ 5 26059
= 26060 8
+ 127 25
= 26062 25649
spec 18701 5 18702
spec 26063 247 26064
refl 26058
law 26066
subst 26061 26057 25993 26065 26067
spec 18710 25737 18711
subst 26056 26058 25994 26068 26069
+ 247 13
+ 112 26071
+ 553 18275
+ 127 26073
= 26074 128
= 26073 1
+ 1 852
+ 5 18123
= 26078 8
refl 26077
law 26080
subst 26079 852 25737 25832 26081
spec 26020 5 26021
subst 26076 26077 26052 26082 26083
refl 26072
law 26085
subst 26075 26071 26052 26084 26086
+ 26049 1
+ 127 1284
= 26088 26089
+ 852 1
= 26091 18698
all 26092
spec 23 112 3007
spec 26093 247 26094
spec 26090 13 26095
subst 26051 26072 26053 26087 26096
subst 26051 26053 25994 26070 26097
+ 25992 8
+ 26049 18
= 26100 26088
refl 26099
law 26102
subst 26101 8 13 18502 26103
+ 1 18
= 25987 26105
refl 25984
law 26107
subst 26106 1213 25992 26014 26108
subst 25991 26099 26048 26104 26109
subst 25991 26048 25994 26098 26110
subst 25991 25994 25995 26047 26111
subst 25990 113 17 25728 26112
subst 25988 852 127 25718 26113
mp 25985 25986 26114
intro 26115
mp 25983 3007 26116
intro 26117
gen 26118
mp 116 3007 26119
intro 26120
dne 26121
mp 25978 3007 26122
intro 26123
gen 26124
mp 131 3007 26125
intro 26126
dne 26127
intro 26128
intro 26129
gen 26130
gen 26131
gen 26132
gen 26133
mp 145 25973 26134
intro 26135
= 11941 17
spec 2795 8 3007
+ 247 18
= 26139 1
= 26139 13
= 1 16516
subst 26142 11939 112 3007 16637
subst 6811 112 11939 26143 7063
+ 1 25082
+ 16516 5
= 1 26146
= 26146 1
+ 16806 5
= 26149 1
+ 5 4807
spec 32 127 18560
+ 17 852
= 26153 25
spec 4504 1 4505
refl 18709
law 26156
subst 26154 128 4807 26155 26157
+ 16806 1
+ 17 2219
= 26159 26160
spec 18225 127 18226
spec 26161 1 26162
subst 26150 18709 26151 26158 26163
subst 26150 26151 26145 26152 26164
= 26146 13
spec 4504 5 4505
refl 11940
law 26168
subst 26166 11939 25082 26167 26169
subst 26148 25671 26145 26165 26170
subst 26147 11940 26145 26171 26169
+ 127 13
+ 247 18275
= 26174 1
+ 5 16516
= 26176 8
refl 26040
law 26178
subst 26177 11939 25082 26167 26179
all 26020
spec 34 127 3007
spec 26181 1 26182
spec 18700 5 26183
subst 26175 26040 26145 26180 26184
= 26139 2219
refl 11941
law 26187
subst 26186 8 13 18502 26188
subst 26140 26173 26145 26185 26189
subst 26140 26145 11940 26172 26190
subst 26141 11939 112 26144 26191
subst 26140 113 17 25728 26192
mp 26137 26138 26193
intro 26194
mp 2797 3007 26195
intro 26196
gen 26197
mp 116 3007 26198
intro 26199
dne 26200
mp 5775 3007 26201
intro 26202
gen 26203
mp 116 3007 26204
intro 26205
dne 26206
intro 26207
intro 26208
gen 26209
gen 26210
gen 26211
mp 126 26136 26212
intro 26213
spec 106 0 3007
= 9502 1
subst 26216 5 1 3007 9711
mp 6153 26215 26217
intro 26218
intro 26219
gen 26220
gen 26221
mp 111 26214 26222
intro 26223
= 20781 193
spec 100 51 3007
= 1 6
subst 26227 193 231 20797 25467
subst 20785 231 193 26228 20783
mp 26225 26226 26229
intro 26230
gen 26231
mp 103 26224 26232
intro 26233
spec 95 1 3007
spec 3 1 3007
mp 3 26235 26236
intro 26237
gen 26238
mp 98 26234 26239
intro 26240
= 6144 1
spec 90 0 3007
mp 26242 26243 6159
intro 26244
gen 26245
mp 93 26241 26246
intro 26247
* 69 193
* 17 221
= 26249 26250
imp 84 26251
all 26252
* 1 0
* 5 26254
= 1180 26255
ind 84
* 69 0
= 26258 1
* 5 0
* 17 0
= 26261 70
= 1 26260
mul0 1
law 26264
refl 26254
law 26266
subst 26263 26254 0 26265 26267
refl 26260
law 26269
subst 26262 0 26254 26268 26270
= 1 26261
mul0 5
law 26273
subst 26272 26260 0 26274 26270
subst 7514 26260 26255 26271 26275
mul0 59
law 26277
subst 26259 0 26255 26276 26278
mp 26256 26257 26279
* 314 6
= 26281 1
+ 82 69
* 314 5
+ 26284 314
= 26285 1
+ 83 69
+ 21458 314
= 26288 1
+ 59 5
* 17 26290
+ 69 17
* 112 26292
= 26293 696
= 1 25056
mulS 5 1
law 26296
refl 221
law 26298
subst 26295 221 26290 26297 26299
refl 26291
law 26301
subst 26294 26290 221 26300 26302
= 1 26293
* 112 350
+ 21458 696
= 26305 26306
spec 19091 59 19092
spec 26307 5 26308
subst 26304 26291 26287 26309 26302
subst 26289 26291 26250 26303 26310
= 26285 20544
refl 26283
law 26313
subst 26312 82 83 3007 26314
subst 26286 26287 26250 26311 26315
mulS 69 1
law 26317
subst 26282 26283 26250 26316 26318
intro 26319
gen 26320
mp 26253 26280 26321
gen 26322
gen 26323
mp 87 26248 26324
intro 26325
* 2422 5
= 26327 1
* 1 18
* 5 2422
= 26330 1
+ 7086 64
+ 3012 7076
= 26333 1
+ 70 64
+ 148 7076
= 26336 328
spec 66 1 3007
spec 65 5 26338
refl 26335
law 26340
subst 26337 64 59 26339 26341
= 26333 25136
spec 65 17 26338
refl 26332
law 26345
subst 26343 7086 70 26344 26346
subst 26334 26335 77 26342 26347
* 5 113
+ 3012 59
= 26349 26350
spec 73 17 18365
spec 26351 5 26352
subst 26331 26332 77 26348 26353
* 2422 1
* 1 2422
= 26355 26356
spec 66 18 3007
spec 26357 1 26358
subst 26328 26329 77 26354 26359
gen 26360
gen 26361
gen 26362
mp 81 26326 26363
intro 26364
* 17 25261
+ 69 220
= 26366 26367
imp 72 26368
all 26369
* 5 6144
+ 59 26260
= 26371 26372
ind 72
* 17 6152
= 26375 1
+ 59 0
+ 69 0
= 26378 350
refl 26377
law 26380
subst 26379 0 26260 26275 26381
= 1 26378
add0 59
law 26384
subst 26383 26377 59 26385 26381
subst 2392 26377 26372 26382 26386
= 26375 70
refl 26371
law 26389
subst 26388 6144 1 6159 26390
subst 26376 59 26372 26387 26391
mp 26373 26374 26392
* 112 25276
= 26394 1
* 17 9
* 112 25274
= 26397 1
+ 68 17
* 112 18
+ 26400 112
= 26401 1
+ 71 17
+ 314 148
+ 26404 112
= 26405 1
+ 70 17
+ 69 26407
+ 148 112
+ 314 26409
= 26410 315
mulS 17 1
law 26412
subst 24976 220 26407 26413 24978
refl 26408
law 26415
subst 26411 26407 220 26414 26416
+ 26404 1
+ 314 328
= 26418 26419
+ 24230 1
+ 274 8
= 26421 26422
all 26423
spec 23 69 3007
spec 26424 70 26425
spec 26420 17 26426
subst 26406 26408 26367 26417 26427
= 26401 5895
refl 26399
law 26430
subst 26429 68 71 3007 26431
subst 26402 26403 26367 26428 26432
mulS 17 8
law 26434
subst 26398 26399 26367 26433 26435
= 26394 696
refl 26366
law 26438
subst 26437 25261 9 25279 26439
subst 26395 26396 26367 26436 26440
intro 26441
gen 26442
mp 26370 26393 26443
gen 26444
gen 26445
mp 75 26365 26446
intro 26447
= 221 23407
imp 65 26449
all 26450
= 26254 48
ind 65
= 26260 1
* 0 5
= 1 26455
spec 49 1 3007
refl 48
law 26458
subst 26456 48 0 26457 26459
subst 26454 0 48 26460 26265
mp 26452 26453 26461
= 25056 1
= 26292 1
+ 64 5
= 1 15966
spec 62 1 3007
spec 61 5 26467
refl 23407
law 26469
subst 26466 23407 26465 26468 26470
= 26292 42
refl 26290
law 26473
subst 26472 59 64 3007 26474
subst 26464 26465 23407 26471 26475
subst 26463 26290 23407 26476 26297
intro 26477
gen 26478
mp 26451 26462 26479
gen 26480
mp 67 26448 26481
intro 26482
* 6 193
+ 221 193
= 26484 26485
imp 61 26486
all 26487
+ 26254 0
= 23547 26489
ind 61
= 23551 1
+ 26260 0
= 1 26493
add0 26254
law 26495
refl 26489
law 26497
subst 26494 26489 26254 26496 26498
subst 7514 26254 26489 26499 26268
subst 26492 0 26489 26500 23555
mp 26490 26491 26501
* 168 6
= 26503 1
+ 475 168
= 26505 1
+ 60 6
+ 69 5
+ 26508 168
= 26509 1
+ 60 5
s 26511
+ 26508 17
s 26513
= 26514 1
+ 26290 1
s 26516
+ 26292 5
s 26518
= 26519 1
+ 26290 193
+ 26292 6
= 26522 25491
refl 26521
law 26524
subst 26523 26290 221 26300 26525
= 1 26522
addS 26290 1
law 26528
subst 26527 26521 26517 26529 26525
subst 26520 26521 26485 26526 26530
= 26514 193
+ 26508 1
+ 350 5
= 26533 26534
+ 835 1
+ 315 5
= 26536 26537
all 26538
spec 29 59 3007
spec 26539 1 26540
spec 26535 5 26541
refl 26512
law 26543
subst 26532 26511 26516 26542 26544
subst 26515 26517 26485 26531 26545
addS 60 5
law 26547
subst 26510 26512 26485 26546 26548
= 26505 25495
subst 26550 58 60 3007 23671
subst 26506 26507 26485 26549 26551
mulS 6 1
law 26553
subst 26504 23669 26485 26552 26554
intro 26555
gen 26556
mp 26488 26502 26557
gen 26558
mp 63 26483 26559
intro 26560
* 51 193
= 26562 193
imp 56 26563
all 26564
* 51 0
= 26566 0
ind 56
mul0 51
law 26569
mp 26567 26568 26570
* 51 6
= 26572 1
+ 55 51
+ 456 51
= 26575 1
+ 55 0
s 26577
+ 456 0
s 26579
= 26580 1
s 55
= 457 193
refl 26582
law 26584
subst 26583 55 1 3007 26585
= 26580 193
add0 55
law 26588
refl 26578
law 26590
subst 26587 26577 55 26589 26591
subst 26581 26582 193 26586 26592
addS 55 0
law 26594
subst 26576 26578 193 26593 26595
mulS 51 1
law 26597
subst 26573 26574 193 26596 26598
intro 26599
gen 26600
mp 26565 26571 26601
mp 57 26561 26602
intro 26603
= 9716 1
+ 26254 1
+ 26260 5
= 26607 1
= 26607 13
refl 26606
law 26610
subst 26609 26254 0 26265 26611
subst 26608 2 1 26236 26612
mulS 1 0
law 26614
subst 26605 26606 1 26613 26615
gen 26616
mp 54 26604 26617
intro 26618
* 0 193
= 26620 0
imp 49 26621
all 26622
* 0 0
= 26624 0
ind 49
mul0 0
law 26627
mp 26625 26626 26628
* 0 6
= 26630 1
+ 48 0
+ 26455 0
= 26633 1
add0 48
law 26635
subst 26634 48 0 3007 26636
mulS 0 1
law 26638
subst 26631 26632 0 26637 26639
intro 26640
gen 26641
mp 26623 26629 26642
mp 50 26619 26643
intro 26644
= 113 25
imp 26646 8468
= 128 8
imp 26648 24989
all 26649
spec 40 17 3007
spec 26650 5 26651
spec 26647 1 26652
= 25545 1
spec 14 5 20782
subst 26654 13 8 26655 3007
subst 6096 42 8 26656 25581
mp 36 26653 26657
intro 26658
gen 26659
gen 26660
gen 26661
mp 47 26645 26662
intro 26663
+ 17 193
= 26665 25261
imp 26666 37
imp 38 26667
all 26668
= 6152 6144
imp 26670 104
ind 38
subst 26216 6144 1 6159 3007
subst 291 6152 1 26673 25507
intro 26674
mp 26671 26672 26675
= 25540 9
inj 25 8
law 26678
+ 112 6
= 26680 1
subst 26681 25261 9 25279 3007
= 1 26680
addS 17 1
law 26684
refl 26665
law 26686
subst 26683 26665 25540 26685 26687
subst 25543 26665 9 26682 26688
mp 26677 26679 26689
mp 36 3007 26690
intro 26691
intro 26692
gen 26693
mp 26669 26676 26694
gen 26695
gen 26696
mp 41 26664 26697
intro 26698
+ 112 18
= 26700 1
+ 2422 5
= 26702 1
+ 18275 1
+ 17 112
+ 26705 1
= 26706 18952
spec 18225 17 18226
spec 26707 1 26708
= 26702 13
spec 16809 5 16810
refl 19
law 26712
subst 26710 18 18275 26711 26713
subst 26703 26704 31 26709 26714
= 1 26702
= 5968 18951
spec 11943 5 11944
spec 26717 1 26718
subst 26716 19 20 26719 26713
subst 26701 19 31 26715 26720
gen 26721
gen 26722
gen 26723
mp 35 26699 26724
intro 26725
+ 17 13
+ 135 17
= 1 26728
spec 11943 1 11944
spec 18224 5 26730
refl 26
law 26732
subst 26729 26 26727 26731 26733
= 26700 113
refl 20
law 26736
subst 26735 8 13 18502 26737
subst 26701 26727 26 26734 26738
subst 26703 20 26 26739 26719
gen 26740
gen 26741
gen 26742
mp 30 26726 26743
intro 26744
+ 18 193
+ 17 25261
= 26746 26747
imp 21 26748
all 26749
+ 8 0
+ 5 6144
= 26751 26752
ind 21
+ 18 0
= 26755 1
= 1 6152
refl 6144
law 26758
subst 26757 6144 1 6159 26759
subst 5894 1 6144 26760 9329
add0 8
law 26762
subst 26756 8 26752 26761 26763
mp 26753 26754 26764
+ 2422 6
= 26766 1
s 19
s 26702
= 26769 1
s 20
s 26700
= 26772 1
+ 17 9
+ 112 25274
= 26775 113
refl 26774
law 26777
subst 26776 9 25261 25282 26778
= 1 26775
addS 17 8
law 26781
subst 26780 26774 26771 26782 26778
subst 26773 26774 26747 26779 26783
= 26769 193
refl 26768
law 26786
subst 26785 19 20 3007 26787
subst 26770 26771 26747 26784 26788
addS 18 1
law 26790
subst 26767 26768 26747 26789 26791
intro 26792
gen 26793
mp 26750 26765 26794
gen 26795
gen 26796
mp 24 26745 26797
intro 26798
= 25261 20729
imp 14 26800
all 26801
= 6144 2
ind 14
= 1 14920
refl 2
law 26806
subst 26805 2 1 26236 26807
subst 6153 1 2 26808 6159
mp 26803 26804 26809
s 13
= 1 20732
spec 11 1 3007
spec 10 5 26813
subst 26812 20729 26811 26814 20799
= 25274 193
refl 9
law 26817
subst 26816 8 13 3007 26818
subst 25275 26811 20729 26815 26819
subst 25503 9 20729 26820 25279
intro 26821
gen 26822
mp 26802 26810 26823
gen 26824
mp 16 26799 26825
intro 26826
+ 6 193
s 25261
= 26828 26829
imp 10 26830
all 26831
+ 193 0
= 26833 20786
ind 10
+ 6 0
= 26836 1
subst 25445 1 6144 26760 25467
add0 193
law 26839
subst 26837 193 20786 26838 26840
mp 26834 26835 26841
+ 168 6
= 26843 1
s 7
s 20735
= 26846 1
s 9
s 25274
= 26849 193
refl 26848
law 26851
subst 26850 9 25261 25282 26852
= 26846 193
refl 26845
law 26855
subst 26854 7 9 3007 26856
subst 26847 26848 26829 26853 26857
addS 6 1
law 26859
subst 26844 26845 26829 26858 26860
intro 26861
gen 26862
mp 26832 26842 26863
gen 26864
mp 12 26827 26865
intro 26866
+ 0 193
= 26868 193
imp 3 26869
all 26870
+ 0 0
= 26872 0
ind 3
mp 26873 26874 9403
+ 0 6
= 26876 1
s 2
s 14920
= 26879 193
refl 26878
law 26881
subst 26880 2 1 3007 26882
addS 0 1
law 26884
subst 26877 26878 193 26883 26885
intro 26886
gen 26887
mp 26871 26875 26888
mp 4 26867 26889"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 10
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 3
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 4
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 7
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 9
theorem result12 : part12.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part12.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 10 result3
    (link Peanis.Theory.pa target part3.rest 3 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 4 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 7 result11
    (link Peanis.Theory.pa target part11.rest 9 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = ((n0 + (Nat.succ 0)) + n1)) → False)) → False) → (((Nat.succ 0) + n8) = ((n0 + (Nat.succ 0)) + n1))) → ((((∀ n9 : Nat, (((((n0 + (Nat.succ 0)) + n1) + n9) = (Nat.succ 0)) → False)) → False) → (n8 = 0)) → False)) → False) → ((((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n1) → False)) → False) → (n7 = 0)) → ((((∀ n9 : Nat, (((n1 + n9) = n8) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((n1 + n9) = n8) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n8) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n8) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n8) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n1) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n1) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n1) * n14))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) * n7) = n10) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((n2 = (n6 * n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (n0 + n1)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ (n0 + n1)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (n0 + n1)) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n4 = 0) → (n5 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n4) → False)) → False) → ((((n4 * n5) + n6) = n3) → False)) → False) → False)) → False)) → False)) → False) → (n2 = n5))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, ((((∃ n9 : Nat, (((Nat.succ 0) + n9) = ((n0 + (Nat.succ 0)) + n1))) → (((Nat.succ 0) + n8) = ((n0 + (Nat.succ 0)) + n1))) ∧ ((∃ n9 : Nat, ((((n0 + (Nat.succ 0)) + n1) + n9) = (Nat.succ 0))) → (n8 = 0))) ∧ (((∃ n9 : Nat, (((Nat.succ n8) + n9) = n1)) → (n7 = 0)) ∧ ((∃ n9 : Nat, ((n1 + n9) = n8)) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((n1 + n9) = n8) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n8)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n8) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n8) * n14))) + n10)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n1)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n1) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n1) * n14))) + n11)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)))))))) ∧ (((n11 * n12) * n7) = n10))))))))))))) ∧ (n2 = (n6 * n7)))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (n0 + n1))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ (n0 + n1)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (n0 + n1)) * n7))) + n3)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n4)))))))) → ((((n4 = 0) → (n5 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n4)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n4)) ∧ (((n4 * n5) + n6) = n3))))) → (n2 = n5))))))))))) :=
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
